import Refine.SeedEngineFirm.Proof.Safe.Flow
/-! # Firm parties: the steps on memory lose nothing that is read later -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof Refine.SeedEngine.Batch.Proof.Safe
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me σ : ℕ} {m m' : Mem}

/-- Points that are there have the form of their ring, and so have bits. -/
structure Shaped (P : Plan) (m : Mem) : Prop where
  points : ∀ w, (m.points w).There → Shape (node P w).ring (m.points w)
  values : ∀ w, (node P w).ring = .Bit → (m.values w).There → IsK (m.values w)
  publics : ∀ p, (shown P p).ring = .Bit → (m.publics p).There → IsK (m.publics p)
/-- Nothing is lost, forms and stars stay, and so do the points modulo 2^n that stand before round σ. -/
structure Grows (P : Plan) (σ : ℕ) (m m' : Mem) : Prop where
  points : ∀ w, (m.points w).There → (m'.points w).There
  values : ∀ w, (m.values w).There → (m'.values w).There
  publics : ∀ p, (m.publics p).There → (m'.publics p).There
  handed : ∀ p, (m.handed p).There → (m'.handed p).There
  shaped : Shaped P m → Shaped P m'
  stars : m'.stars = m.stars
  still : ∀ w, ¬ IsDrawn P w → IsZ P w → (node P w).ready.val < σ → m'.points w = m.points w
theorem Grows.refl (P : Plan) (m : Mem) : Grows P σ m m := ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, id, rfl, fun _ _ _ _ => rfl⟩
theorem Grows.trans {a b c : Mem} (h : Grows P σ a b) (h' : Grows P σ b c) : Grows P σ a c :=
  ⟨fun w t => h'.points w (h.points w t), fun w t => h'.values w (h.values w t), fun w t => h'.publics w (h.publics w t),
    fun w t => h'.handed w (h.handed w t), fun t => h'.shaped (h.shaped t), h'.stars.trans h.stars,
    fun w a b c => (h'.still w a b c).trans (h.still w a b c)⟩
theorem grows_foldl {α : Type} (f : Mem → α → Mem) (l : List α) (h : ∀ m, ∀ a ∈ l, Grows P σ m (f m a)) (m : Mem) :
    Grows P σ m (l.foldl f m) := by
  induction l generalizing m with
  | nil => exact .refl P m
  | cons a l ih => exact (h m a (by simp)).trans (ih (fun m b hb => h m b (by simp [hb])) _)
theorem shape_update {x : ℕ → Vec} {w : ℕ} {v : Vec} (hv : v.There → Shape (node P w).ring v)
    (h : ∀ u, (x u).There → Shape (node P u).ring (x u)) (u : ℕ) : (update x w v u).There → Shape (node P u).ring (update x w v u) := by
  by_cases e : u = w
  · subst e; simpa using hv
  · simpa [update_of_ne e] using h u
theorem grows_points {w : ℕ} {v : Vec} (hv : Shape (node P w).ring v) (hz : IsZ P w → σ ≤ (node P w).ready.val) :
    Grows P σ m { m with points := update m.points w v } :=
  ⟨fun _ => there_update hv.there, fun _ h => h, fun _ h => h, fun _ h => h,
    fun b => ⟨shape_update (fun _ => hv) b.points, b.values, b.publics⟩, rfl,
    fun u _ a b => update_of_ne (fun e : u = w => by subst e; have := hz a; omega) _ _⟩
theorem grows_values {w : ℕ} {v : Vec} (hv : v.There) (hk : (node P w).ring = .Bit → IsK v) :
    Grows P σ m { m with values := update m.values w v } :=
  ⟨fun _ h => h, fun _ => there_update hv, fun _ h => h, fun _ h => h,
    fun b => ⟨b.points, fun u => isK_update (p := fun u => (node P u).ring = .Bit) hk (b.values u), b.publics⟩, rfl, fun _ _ _ _ => rfl⟩
theorem grows_publics {p : ℕ} {v : Vec} (hv : v.There) (hk : (shown P p).ring = .Bit → IsK v) :
    Grows P σ m { m with publics := update m.publics p v } :=
  ⟨fun _ h => h, fun _ h => h, fun _ => there_update hv, fun _ h => h,
    fun b => ⟨b.points, b.values, fun u => isK_update (p := fun u => (shown P u).ring = .Bit) hk (b.publics u)⟩, rfl, fun _ _ _ _ => rfl⟩
theorem grows_handed {p : ℕ} {v : Vec} (hv : v.There) : Grows P σ m { m with handed := update m.handed p v } :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ => there_update hv, fun b => ⟨b.points, b.values, b.publics⟩, rfl, fun _ _ _ _ => rfl⟩
theorem shape_of_isVec {a b ring c d v} (h : IsVec a b ring c d v) (t : v.There) : Shape ring v := by
  cases v with
  | none => exact absurd rfl t
  | sized x =>
    obtain ⟨n, l⟩ := x
    cases d <;> simp only [IsVec] at h
    all_goals obtain ⟨⟨n, rfl, -⟩, -⟩ := h; exact ⟨_, rfl⟩
  | _ => cases d <;> simp only [IsVec] at h <;> obtain ⟨rfl, -⟩ := h <;> exact ⟨_, rfl⟩

/-! ## Sums of bits -/
/-- The wire was formed. -/
def Formed (P : Plan) (me : ℕ) (m : Mem) (w : ℕ) : Prop := (m.points w).There ∧ (Knows P w me → (m.values w).There)
theorem Formed.grows {w} (h : Formed P me m w) (g : Grows P σ m m') : Formed P me m' w := ⟨g.points w h.1, fun k => g.values w (h.2 k)⟩
theorem formed_grows {w : ℕ} (N : NodeOk P w) (hl : Local (node P w).op) (b : Shaped P m)
    (f : Formable P m w me) : Grows P σ m (formed P m w me) ∧ Formed P me (formed P m w me) w := by
  have ob := operand_bit N
  have bit := local_bit N hl
  have nz (t : IsZ P w) : σ ≤ (node P w).ready.val := by obtain ⟨n, t⟩ := t; rw [bit] at t; cases t
  by_cases e : ∃ U, (node P w).op = .OfSet U
  · obtain ⟨U, e⟩ := e
    have f' : Knows P w me → (m.values w).There := by simpa only [Formable, e] using f
    simp only [formed, e]
    exact ⟨grows_points (bit ▸ isK_k _) nz, by simpa using k_there _, f'⟩
  have f' : (∀ a ∈ operands (node P w).op, (m.points a).There ∧ (Knows P w me → (m.values a).There)) ∧
      ∀ p ∈ coefficients (node P w).op, (m.publics p).There := by
    unfold Formable at f; split at f
    · exact absurd ⟨_, ‹_›⟩ e
    · exact f
  have hu : (∀ l p, (node P w).op ≠ .Pick l p) → ∀ p ∈ coefficients (node P w).op, IsK (m.publics p) := fun np p t => by
    by_cases nl : ∀ b, (node P w).op ≠ .Low b
    · exact b.publics p ((ob nl).2 np p t) (f'.2 p t)
    · rw [low_coefficients nl] at t; cases t
  have k1 := isK_linear (fun nl a t => ((ob nl).1 a t ▸ b.points a (f'.1 a t).1).bit) hu
  have e : formed P m w me = ⟨update m.points w (linear (node P w) m.points m.publics),
      if Knows P w me then update m.values w (linear (node P w) m.values m.publics) else m.values, m.publics, m.handed, m.stars⟩ := by
    unfold formed; dsimp only; split
    · exact absurd ⟨_, ‹_›⟩ e
    · rfl
  rw [e]
  have g := grows_points (m := m) (σ := σ) (w := w) (v := linear (node P w) m.points m.publics) (by rw [bit]; exact k1) nz
  by_cases kn : Knows P w me
  · have k2 := isK_linear (fun nl a t => b.values a ((ob nl).1 a t) ((f'.1 a t).2 kn)) hu
    rw [if_pos kn]
    exact ⟨g.trans (grows_values k2.there fun _ => k2), by simpa using k1.there, fun _ => by simpa using k2.there⟩
  · rw [if_neg kn]
    exact ⟨g, by simpa using k1.there, fun t => absurd t kn⟩
/-- The pass over the sums that wait. -/
theorem form_pass (hp : Framed P) (l : List ℕ) (hl : ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) (m : Mem) (left : List ℕ)
    (b : Shaped P m) :
    let a := l.foldl (init := (m, left)) fun a w => if Formable P a.1 w me then (formed P a.1 w me, a.2) else (a.1, a.2 ++ [w])
    Grows P σ m a.1 ∧ (∀ w ∈ a.2, w ∈ left ∨ w ∈ l) ∧ (∀ w ∈ left, w ∈ a.2) ∧ ∀ w ∈ l, w ∈ a.2 ∨ Formed P me a.1 w := by
  induction l generalizing m left with
  | nil => exact ⟨.refl P m, fun w h => .inl h, fun w h => h, by simp⟩
  | cons w l ih =>
    have hw := hl w (by simp)
    have hl' : ∀ u ∈ l, u < P.nodes.val.length ∧ Local (node P u).op := fun u h => hl u (by simp [h])
    simp only [List.foldl_cons]
    by_cases f : Formable P m w me
    · rw [if_pos f]
      obtain ⟨g, fo⟩ := formed_grows (σ := σ) (hp.nodes w hw.1) hw.2 b f
      obtain ⟨g', h1, h2, h3⟩ := ih hl' _ left (g.shaped b)
      refine ⟨g.trans g', fun u t => (h1 u t).imp_right fun t => by simp [t], h2, fun u t => ?_⟩
      rcases List.mem_cons.1 t with rfl | t
      · exact .inr (fo.grows g')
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
theorem form_publics (x : Party) : x.form.mem.publics = x.mem.publics := by
  refine List.foldlRecOn (motive := fun a : Mem × List ℕ => a.1.publics = x.mem.publics) _ _ rfl fun a h w _ => ?_
  split
  · rw [← h]; unfold formed; dsimp only; split <;> rfl
  · exact h

/-! ## Draws -/
theorem drawn_at (aes k rid) {D : ℕ → Prop} {w G a} (e : (node P w).op = .Drawn G a ∨ (node P w).op = .Second G a) (h : D G.val) :
    ((drawnOn aes P k rid D m).points w).There := by
  rcases e with e | e <;> simp only [drawnOn, e, if_pos h] <;> exact (shape_total ..).there
theorem grows_drawn (aes k rid D) : Grows P σ m (drawnOn aes P k rid D m) := by
  have o (w) : IsDrawn P w ∧ Shape (node P w).ring ((drawnOn aes P k rid D m).points w) ∨ (drawnOn aes P k rid D m).points w = m.points w := by
    simp only [drawnOn]
    split
    · split
      exacts [.inl ⟨⟨_, _, .inl ‹_›⟩, shape_total ..⟩, .inr rfl]
    · split
      exacts [.inl ⟨⟨_, _, .inr ‹_›⟩, shape_total ..⟩, .inr rfl]
    · exact .inr rfl
  have v (w) : Shape (node P w).ring ((drawnOn aes P k rid D m).values w) ∨ (drawnOn aes P k rid D m).values w = m.values w := by
    simp only [drawnOn]
    split
    · split
      exacts [.inl (shape_total ..), .inr rfl]
    · exact .inr rfl
  refine ⟨fun w t => (o w).elim (·.2.there) fun e => e ▸ t, fun w t => (v w).elim (·.there) fun e => e ▸ t, fun _ t => t, fun _ t => t,
    fun b => ⟨fun w t => (o w).elim (·.2) fun e => e ▸ b.points w (e ▸ t), fun w r t => ?_, b.publics⟩, rfl,
    fun w n _ _ => (o w).resolve_left fun t => n t.1⟩
  exact (v w).elim (fun s => (r ▸ s).bit) fun e => e ▸ b.values w r (e ▸ t)
theorem drawn_from (aes k rid) {u w} (h : DrawnFrom P w u) : ((Batch.drawn aes P k u rid m).points w).There :=
  let ⟨_, _, e, t⟩ := h; drawn_at aes k rid e t
theorem drawn_known (h : FirmOk P) (F : FlowOk P) (aes) {k : keys.Keys} (rid) {u w} (d : DrawnFrom P w u) (hw : w < P.nodes.val.length)
    (hj : k.me.val < P.terms.n.val) (kn : Knows P w k.me.val) : ((Batch.drawn aes P k u rid m).values w).There := by
  obtain ⟨G, a, e | e, t⟩ := d
  · simp only [Batch.drawn, drawnOn, e, t, (F.drawn w hw G a e _ hj).1 kn, and_self, if_true]
    exact (shape_total ..).there
  · exact absurd e (no_second h hw G a)

/-! ## The link -/
theorem grows_asDealer (f : Mem → Dealer → Mem) (h : ∀ m d, Grows P σ m (f m d)) : Grows P σ m (asDealer P me f m) :=
  grows_foldl f _ (fun m d _ => h m d) m
theorem grows_linkStart : Grows P σ m (linkStart P me m) :=
  grows_asDealer _ fun _ _ => grows_foldl _ _ (fun _ _ _ => grows_values (k_there _) fun _ => isK_k _) _
theorem grows_enterK (y) : Grows P σ m (asDealer P me (enterK P y) m) :=
  grows_asDealer _ fun _ _ => grows_foldl _ _ (fun _ _ _ => (grows_values (k_there _) fun _ => isK_k _).trans
    (grows_handed (by unfold Batch.noteOf ofResidues; split <;> simp [Vec.There]))) _
theorem grows_enterList (y g χ) : Grows P σ m (asDealer P me (enterList P y g χ) m) :=
  grows_asDealer _ fun _ _ => grows_values (k_there _) fun _ => isK_k _
theorem given_grows {w c : ℕ} (h : IsGiven P w c) (l) : Grows P σ m { m with points := update m.points w (.k l) } :=
  grows_points (h.1.2.1 ▸ ⟨l, rfl⟩) fun ⟨_, e⟩ => by rw [h.1.2.1] at e; cases e
theorem grows_fold_points {α : Type} (f : (ℕ → Vec) → α → ℕ → Vec) (l : List α)
    (h : ∀ m : Mem, ∀ a ∈ l, Grows P σ m { m with points := f m.points a }) (m : Mem) :
    Grows P σ m { m with points := l.foldl f m.points } := by
  induction l generalizing m with
  | nil => exact .refl P m
  | cons a l ih => exact (h m a (by simp)).trans (ih (fun m b hb => h m b (by simp [hb])) { m with points := f m.points a })
theorem grows_linkRows (h : LinkOk P) (y) : Grows P σ m (linkRows P y m).2 := by
  simp only [linkRows]
  cases y.coin with
  | none => exact .refl P m
  | some c =>
    refine (grows_fold_points (firstLine P c.1 c.2 m) (dealers P) (fun m' d hd => ?_) m).trans
      (grows_fold_points _ (dealers P) (fun m' d hd => given_grows (h.dealers d hd).rows.2.2.2 _) _)
    have D := (h.dealers d hd).rows
    exact ((given_grows D.1 _).trans (given_grows D.2.1 _)).trans (given_grows D.2.2.1 _)

/-! ## Steps that may halt -/
section
variable {α β : Type} {Q : α → Prop} {R : β → Prop}
theorem fine_any (o : Option α) : Fine (Batch.draws o) fun _ => True := .draws fun _ _ => trivial
/-- The step finds all that it reads if S holds, and its result meets Q. -/
def Soft (S : Prop) (a : Halts α) (Q : α → Prop) : Prop := (S → a ≠ .error .missing) ∧ ∀ r, a = .ok r → Q r
variable {S : Prop}
theorem Soft.of {a : Halts α} (h : Fine a Q) : Soft S a Q := ⟨fun _ => h.1, h.2⟩
theorem Soft.pure {a : α} (h : Q a) : Soft S (pure a) Q := .of (.pure h)
theorem Soft.bind {a : Halts α} {f : α → Halts β} (h : Soft S a Q) (hf : ∀ r, Q r → Soft S (f r) R) : Soft S (a >>= f) R := by
  cases a with
  | ok r => exact hf r (h.2 r rfl)
  | error e => exact ⟨fun s c => h.1 s (by cases c; rfl), fun r c => by cases c⟩
theorem Soft.map {a : Halts α} {f : α → β} (h : Soft S a fun r => R (f r)) : Soft S (f <$> a) R := by
  cases a with
  | ok r => exact ⟨fun _ c => (by cases c), fun r' c => by cases c; exact h.2 r rfl⟩
  | error e => exact ⟨fun s c => h.1 s (by cases c; rfl), fun r c => by cases c⟩
theorem Soft.mono {a : Halts α} {Q' : α → Prop} (h : Soft S a Q) (i : ∀ r, Q r → Q' r) : Soft S a Q' := ⟨h.1, fun r e => i r (h.2 r e)⟩
theorem Soft.need {p : Prop} {f : Unit → Halts β} (hp : S → p) (hf : Soft S (f ()) R) : Soft S (need p >>= f) R := by
  by_cases c : p
  · simpa [Batch.need, c, Bind.bind, Except.bind] using hf
  · exact ⟨fun s => absurd (hp s) c, fun r e => by simp [Batch.need, c, Bind.bind, Except.bind] at e⟩
theorem Soft.weaken {S' : Prop} {a : Halts α} (h : Soft S a Q) (i : S' → S) : Soft S' a Q := ⟨fun s => h.1 (i s), h.2⟩
/-- A loop keeps an invariant on what is done. -/
theorem soft_loop (l : List β) (f : α → β → Halts α) (I : List β → α → Prop) (a : α) (h0 : I [] a)
    (hs : ∀ u b v, l = u ++ b :: v → ∀ a, I u a → Soft S (f a b) (I (u ++ [b]))) : Soft S (l.foldlM f a) (I l) := by
  suffices ∀ v u a, l = u ++ v → I u a → Soft S (v.foldlM f a) (I l) from this l [] a rfl h0
  intro v
  induction v with
  | nil => intro u a e h; rw [e, List.append_nil]; exact .pure h
  | cons b v ih =>
    intro u a e h
    rw [List.foldlM_cons]
    exact (hs u b v e a h).bind fun r hr => ih (u ++ [b]) r (by simp [e]) hr
theorem fine_loop (l : List β) (f : α → β → Halts α) (I : List β → α → Prop) (a : α) (h0 : I [] a)
    (hs : ∀ u b v, l = u ++ b :: v → ∀ a, I u a → Fine (f a b) (I (u ++ [b]))) : Fine (l.foldlM f a) (I l) :=
  let h := soft_loop (S := True) l f I a h0 fun u b v e a i => .of (hs u b v e a i); ⟨h.1 trivial, h.2⟩
theorem fine_branch {c : Prop} [Decidable c] {a b : Halts α} {f : α → Halts β}
    (h : Fine (if c then a else b) Q) (hf : ∀ r, Q r → Fine (f r) R) : Fine (if c then a >>= f else b >>= f) R := by
  split <;> rename_i t
  · exact (if_pos t ▸ h).bind hf
  · exact (if_neg t ▸ h).bind hf
end

end Refine.SeedEngineFirm.Proof.Safe
