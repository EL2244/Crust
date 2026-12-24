import Refine.SeedEngine.Proof.Run.SafeBase
/-! # The steps on memory lose nothing that is read later -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me σ : ℕ} {m m' : Mem}

/-! ## Sums of bits -/
theorem isK_foldl {x : ℕ → Vec} (l : List Wire) (h : ∀ a ∈ l, IsK (x a.val)) {v : Vec} (hv : IsK v) :
    IsK (l.foldl (fun sum a => sum.add (x a.val)) v) := by
  induction l generalizing v with
  | nil => exact hv
  | cons a l ih => exact ih (fun b hb => h b (by simp [hb])) (hv.add (h a (by simp)))
theorem isK_linear {n : Node} {x u : ℕ → Vec} (hx : (∀ b, n.op ≠ .Low b) → ∀ a ∈ operands n.op, IsK (x a))
    (hu : (∀ l p, n.op ≠ .Pick l p) → ∀ p ∈ coefficients n.op, IsK (u p)) :
    IsK (linear n x u) := by
  unfold linear
  split <;> rename_i e
  · rw [e] at hx; exact (hx nofun _ (by simp [operands])).add (hx nofun _ (by simp [operands]))
  · rw [e] at hx; exact (hx nofun _ (by simp [operands])).add (isK_k _)
  · rw [e] at hx hu; exact (hx nofun _ (by simp [operands])).mul (hu nofun _ (by simp [coefficients]))
  · rw [e] at hx hu; exact (hx nofun _ (by simp [operands])).add (hu nofun _ (by simp [coefficients]))
  · rw [e] at hx; exact isK_foldl _ (fun a ha => hx nofun _ (List.mem_map.2 ⟨a, ha, rfl⟩)) (isK_k _)
  all_goals exact isK_k _
theorem local_bit {w : ℕ} (h : NodeOk P w) (hl : Local (node P w).op) : (node P w).ring = .Bit := by
  obtain ⟨-, -, -, -, h⟩ := h
  revert h hl
  cases (node P w).op <;> simp only [Local, IsEmpty.forall_iff, forall_true_left] <;> intro h <;> first | exact h.1 | exact h
theorem low_coefficients {o : Op} (h : ¬ ∀ b, o ≠ .Low b) : coefficients o = [] := by
  cases o <;> simp_all [coefficients]
theorem operand_bit {w : ℕ} (h : NodeOk P w) (nl : ∀ b, (node P w).op ≠ .Low b) :
    (∀ a ∈ operands (node P w).op, (node P a).ring = .Bit) ∧
      ((∀ l p, (node P w).op ≠ .Pick l p) → ∀ p ∈ coefficients (node P w).op, (shown P p).ring = .Bit) := by
  obtain ⟨-, -, -, -, h⟩ := h
  revert h
  revert nl
  cases (node P w).op <;> simp only [operands, coefficients, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.mem_map, implies_true, and_true, and_imp, forall_exists_index, IsEmpty.forall_iff] <;> intro nl
  all_goals try exact absurd rfl (nl _)
  · intro _ _ h a b hb e; subst e; exact (h b hb).1.2.1
  · intro _ a _ b _; exact ⟨a.2.1, b.2.1⟩
  · intro _ a _; exact a.2.1
  · intro _ a _ b _; exact ⟨a.2.1, fun _ => b.2.1⟩
  · intro _ a _ b _; exact ⟨a.2.1, fun _ => b.2.1⟩
  · intro _ _ h a b hb e; subst e; exact (h b hb).1.2.1
  · intro _ _ _ _ _ _ h _; exact ⟨fun a b hb e => e ▸ (h b hb).2.1, fun t => absurd rfl (t _ _)⟩
theorem not_drawn {w : ℕ} (h : Local (node P w).op) : ¬ IsDrawn P w := by
  rintro ⟨G, a, e | e⟩ <;> rw [e] at h <;> exact h
theorem formed_grows (hp : Framed P) {w : ℕ} (hw : w < P.nodes.val.length) (hl : Local (node P w).op) (b : Bits P m)
    (f : Formable P m w me) : Grows P me σ m (formed P m w me) ∧ Formed P me (formed P m w me) w := by
  have ob := operand_bit (hp.nodes w hw)
  have nz (t : IsZ P w) : σ ≤ (node P w).ready.val := by obtain ⟨n, t⟩ := t; rw [local_bit (hp.nodes w hw) hl] at t; cases t
  have other : (∀ U, (node P w).op ≠ .OfSet U) → Grows P me σ m (formed P m w me) ∧ Formed P me (formed P m w me) w := by
    intro ne
    have f' : (∀ a ∈ operands (node P w).op, (m.points a).There ∧ (Knows P w me → (m.values a).There)) ∧
        ∀ p ∈ coefficients (node P w).op, (m.publics p).There := by
      unfold Formable at f; split at f
      · exact absurd ‹_› (ne _)
      · exact f
    have hu : (∀ l p, (node P w).op ≠ .Pick l p) → ∀ p ∈ coefficients (node P w).op, IsK (m.publics p) := fun np p t => by
      by_cases nl : ∀ b, (node P w).op ≠ .Low b
      · exact b.publics p ((ob nl).2 np p t) (f'.2 p t)
      · rw [low_coefficients nl] at t; cases t
    have k1 := isK_linear (fun nl a t => b.points a ((ob nl).1 a t) (f'.1 a t).1) hu
    have e : formed P m w me = ⟨update m.points w (linear (node P w) m.points m.publics),
        if Knows P w me then update m.values w (linear (node P w) m.values m.publics) else m.values, m.publics, m.handed, m.stars⟩ := by
      unfold formed; dsimp only; split
      · exact absurd ‹_› (ne _)
      · rfl
    rw [e]
    have g := grows_points (m := m) (me := me) (σ := σ) (not_drawn hl) k1.there (fun _ => k1) nz
    by_cases kn : Knows P w me
    · have k2 := isK_linear (fun nl a t => b.values a ((ob nl).1 a t) ((f'.1 a t).2 kn)) hu
      rw [if_pos kn]
      exact ⟨g.trans (grows_values k2.there (fun _ => k2) kn), by simpa using k1.there, fun _ => by simpa using k2.there⟩
    · rw [if_neg kn]
      exact ⟨g, by simpa using k1.there, fun t => absurd t kn⟩
  by_cases e : ∃ U, (node P w).op = .OfSet U
  · obtain ⟨U, e⟩ := e
    have f' : Knows P w me → (m.values w).There := by simpa only [Formable, e] using f
    simp only [formed, e]
    exact ⟨grows_points (not_drawn hl) (k_there _) (fun _ => isK_k _) nz, by simpa using k_there _, f'⟩
  · exact other fun U t => e ⟨U, t⟩

/-- The pass over the sums that wait. -/
theorem form_pass (hp : Framed P) (l : List ℕ) (hl : ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) (m : Mem) (left : List ℕ)
    (b : Bits P m) :
    let a := l.foldl (init := (m, left)) fun a w => if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w])
    Grows P me σ m a.1 ∧ (∀ w ∈ a.2, w ∈ left ∨ w ∈ l) ∧ (∀ w ∈ left, w ∈ a.2) ∧ ∀ w ∈ l, w ∈ a.2 ∨ Formed P me a.1 w := by
  induction l generalizing m left with
  | nil => exact ⟨.refl P m, fun w h => .inl h, fun w h => h, by simp⟩
  | cons w l ih =>
    have hw := hl w (by simp)
    have hl' : ∀ u ∈ l, u < P.nodes.val.length ∧ Local (node P u).op := fun u h => hl u (by simp [h])
    simp only [List.foldl_cons]
    by_cases f : Formable P m w me
    · rw [if_pos f]
      obtain ⟨g, fo⟩ := formed_grows (σ := σ) hp hw.1 hw.2 b f
      obtain ⟨g', h1, h2, h3⟩ := ih hl' _ left (g.bits b)
      refine ⟨g.trans g', fun u t => (h1 u t).imp_right fun t => by simp [t], h2, fun u t => ?_⟩
      rcases List.mem_cons.1 t with rfl | t
      · exact .inr ⟨g'.points _ fo.1, fun k => g'.values _ (fo.2 k)⟩
      · exact h3 u t
    · rw [if_neg f]
      obtain ⟨g', h1, h2, h3⟩ := ih hl' m (left ++ [w]) b
      refine ⟨g', fun u t => ?_, fun u t => h2 u (by simp [t]), fun u t => ?_⟩
      · rcases h1 u t with t | t
        · rcases List.mem_append.1 t with t | t
          · exact .inl t
          · exact .inr (by simp at t; simp [t])
        · exact .inr (by simp [t])
      · rcases List.mem_cons.1 t with rfl | t
        · exact .inl (h2 _ (by simp))
        · exact h3 u t

/-! ## Draws -/
theorem shape_total (aes k rid G) (n : Node) (a h x y) : Shape n.ring (total aes k rid G n a h x y) := by
  unfold total Shape; cases n.ring <;> exact ⟨_, rfl⟩
theorem drawn_points (aes k u rid) (w : ℕ) : (DrawnFrom P w u ∧ Shape (node P w).ring ((drawn aes P k u rid m).points w)) ∨
    (¬ DrawnFrom P w u ∧ (drawn aes P k u rid m).points w = m.points w) := by
  simp only [drawn, drawnOn, DrawnFrom]
  split
  · rename_i G a e
    by_cases t : (region P G.val).stream = u
    · exact .inl ⟨⟨G, a, .inl e, t⟩, by rw [if_pos t]; exact shape_total ..⟩
    · exact .inr ⟨fun ⟨G', a', e', t'⟩ => t (by rw [e] at e'; rcases e' with ⟨⟨⟩⟩ | ⟨⟨⟩⟩; exact t'), if_neg t⟩
  · rename_i G a e
    by_cases t : (region P G.val).stream = u
    · exact .inl ⟨⟨G, a, .inr e, t⟩, by rw [if_pos t]; exact shape_total ..⟩
    · exact .inr ⟨fun ⟨G', a', e', t'⟩ => t (by rw [e] at e'; rcases e' with ⟨⟨⟩⟩ | ⟨⟨⟩⟩; exact t'), if_neg t⟩
  · rename_i ne ne'
    exact .inr ⟨fun ⟨G, a, e, _⟩ => e.elim (ne G a) (ne' G a), rfl⟩
theorem drawn_values (aes k u rid) (w : ℕ) : (Shape (node P w).ring ((drawn aes P k u rid m).values w) ∧
      ∃ G a, (node P w).op = .Drawn G a ∧ Owns (region P G.val).family k.me.val) ∨
    ((drawn aes P k u rid m).values w = m.values w ∧
      ∀ G a, (node P w).op = .Drawn G a → (region P G.val).stream = u → ¬ Owns (region P G.val).family k.me.val) := by
  simp only [drawn, drawnOn]
  split
  · rename_i G a e
    by_cases t : (region P G.val).stream = u ∧ Owns (region P G.val).family k.me.val
    · exact .inl ⟨by rw [if_pos t]; exact shape_total .., G, a, e, t.2⟩
    · exact .inr ⟨if_neg t, fun G' a' e' t' o => t (by rw [e] at e'; cases e'; exact ⟨t', o⟩)⟩
  · rename_i ne
    exact .inr ⟨rfl, fun G a e => absurd e (ne G a)⟩
theorem drawn_more (aes k u rid) : More m (drawn aes P k u rid m) := by
  refine ⟨fun w t => ?_, fun w t => ?_, fun _ t => t⟩
  · rcases drawn_points (P := P) (m := m) aes k u rid w with h | h
    · exact h.2.there
    · rwa [h.2]
  · rcases drawn_values (P := P) (m := m) aes k u rid w with h | h
    · exact h.1.there
    · rwa [h.1]
theorem drawn_bits (aes k u rid) (b : Bits P m) : Bits P (drawn aes P k u rid m) := by
  refine ⟨fun w r t => ?_, fun w r t => ?_, b.publics⟩
  · rcases drawn_points (P := P) (m := m) aes k u rid w with h | h
    · exact (r ▸ h.2).bit
    · rw [h.2] at t ⊢; exact b.points w r t
  · rcases drawn_values (P := P) (m := m) aes k u rid w with h | h
    · exact (r ▸ h.1).bit
    · rw [h.1] at t ⊢; exact b.values w r t
theorem drawn_point (aes k rid) {u w} (h : DrawnFrom P w u) : Shape (node P w).ring ((drawn aes P k u rid m).points w) :=
  (drawn_points aes k u rid w).elim (·.2) fun t => absurd h t.1
theorem drawn_value (hp : Framed P) (F : FlowOk P) (aes) {k : keys.Keys} (rid) {u w} (h : DrawnFrom P w u) (hw : w < P.nodes.val.length)
    (hj : k.me.val < P.terms.n.val) (kn : Knows P w k.me.val) : ((drawn aes P k u rid m).values w).There := by
  obtain ⟨G, a, e | e, t⟩ := h
  swap
  · obtain ⟨-, -, -, -, N⟩ := hp.nodes w hw
    rw [e] at N
    simp [Knows, N.2.2.2.1] at kn
  rcases drawn_values (P := P) (m := m) aes k u rid w with h | h
  · exact h.1.there
  · exact absurd ((F.drawn w hw G a e _ hj).1 kn) (h.2 G a e t)

theorem drawn_known (F : FlowOk P) (aes) {k : keys.Keys} (u rid) (hj : k.me.val < P.terms.n.val) (b : Known P k.me.val m) :
    Known P k.me.val (drawn aes P k u rid m) := by
  intro w hw t
  rcases drawn_values (P := P) (m := m) aes k u rid w with ⟨-, G, a, e, o⟩ | h
  · exact (F.drawn w hw G a e _ hj).2 o
  · exact b w hw (h.1 ▸ t)

/-! ## The link -/
theorem dealer_knows (F : FlowOk P) {d : Dealer} (hd : d ∈ dealers P) :
    ∀ w ∈ nuWires d ++ listMask P d :: listWire P d :: leafWires P d, Knows P w d.owner.val := by
  cases e : P.link with
  | none => simp [dealers, e] at hd
  | some l => exact ((F.link l e).2.2.2.2 d hd).2.2.2.1
theorem grows_asDealer (f : Mem → Dealer → Mem) (h : ∀ m, ∀ d ∈ dealers P, d.owner.val = me → Grows P me σ m (f m d)) :
    Grows P me σ m (asDealer P me f m) :=
  grows_foldl f _ (fun m d hd => h m d (List.mem_filter.1 hd).1 (by simpa using (List.mem_filter.1 hd).2)) m
theorem sums_known (F : FlowOk P) {d : Dealer} (hd : d ∈ dealers P) {u : Sums} (hu : u ∈ d.sums.val) :
    Knows P u.nu_bits.val d.owner.val ∧ Knows P u.quotients.val d.owner.val :=
  have a (w) (h : w ∈ [u.nu_bits.val, u.quotients.val]) := dealer_knows F hd w (List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨u, hu, h⟩)))))
  ⟨a _ (by simp), a _ (by simp)⟩
theorem grows_linkStart (F : FlowOk P) : Grows P me σ m (linkStart P me m) :=
  grows_asDealer _ fun _ _ hd e => grows_foldl _ _ (fun _ _ hu => grows_values (k_there _) (fun _ => isK_k _) (e ▸ (sums_known F hd hu).1)) _
theorem grows_enterK (F : FlowOk P) (y) : Grows P me σ m (asDealer P me (enterK P y) m) :=
  grows_asDealer _ fun _ _ hd e => grows_foldl _ _ (fun _ _ hu =>
    (grows_values (k_there _) (fun _ => isK_k _) (e ▸ (sums_known F hd hu).2)).trans (grows_handed _)) _
theorem grows_enterList (F : FlowOk P) (y g χ) : Grows P me σ m (asDealer P me (enterList P y g χ) m) :=
  grows_asDealer _ fun _ _ hd e => grows_values (k_there _) (fun _ => isK_k _) (e ▸ dealer_knows F hd _ (by simp))
theorem given_not_drawn {w c : ℕ} (h : IsGiven P w c) : ¬ IsDrawn P w := by
  rintro ⟨G, a, e | e⟩ <;> rw [h.2] at e <;> cases e
theorem given_grows {w c : ℕ} (h : IsGiven P w c) (l) : Grows P me σ m { m with points := update m.points w (.k l) } :=
  grows_points (given_not_drawn h) (k_there _) (fun _ => isK_k _) fun ⟨_, e⟩ => by rw [h.1.2.1] at e; cases e
theorem grows_fold_points {α : Type} (f : (ℕ → Vec) → α → ℕ → Vec) (l : List α)
    (h : ∀ m : Mem, ∀ a ∈ l, Grows P me σ m { m with points := f m.points a }) (m : Mem) :
    Grows P me σ m { m with points := l.foldl f m.points } := by
  induction l generalizing m with
  | nil => exact .refl P m
  | cons a l ih => exact (h m a (by simp)).trans (ih (fun m b hb => h m b (by simp [hb])) { m with points := f m.points a })
theorem grows_rowsOf (h : LinkOk P) (y g χ) : Grows P me σ m (rowsOf P y g χ m) := by
  refine (grows_fold_points (firstLine P g χ m) (dealers P) (fun m' d hd => ?_) m).trans
    (grows_fold_points _ (dealers P) (fun m' d hd => ?_) _)
  · have D := (h.dealers d hd).rows
    exact ((given_grows D.1 _).trans (given_grows D.2.1 _)).trans (given_grows D.2.2.1 _)
  · exact given_grows (h.dealers d hd).rows.2.2.2 _
theorem grows_linkRows (h : LinkOk P) (y) : Grows P me σ m (linkRows P y m).2 := by
  simp only [linkRows]
  cases y.coin with
  | none => exact .refl P m
  | some c => exact grows_rowsOf h ..

end Refine.SeedEngine.Batch.Proof.Safe
