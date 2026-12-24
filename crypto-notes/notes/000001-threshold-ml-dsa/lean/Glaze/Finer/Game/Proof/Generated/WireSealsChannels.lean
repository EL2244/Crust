import Glaze.Finer.Game.Proof.Generated.WireSealsChannelsReads
-- A copy of `Glaze.Game.Proof.Generated.WireSealsChannels` for cells of 11 bits and more signers.
/-! # Pads and masks that lie apart act as ideal channels -/
noncomputable section
namespace Glaze.Game.Generated.Seal
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
open scoped ENNReal
namespace Join
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} {C : Finset (Party Γ.ρ)} {test : Pair → Prop} {z₀ : Stock π R₀} {u : Link Γ R₀ → Shared32}
  {d : Desk π test} {t t' : Tabs Γ} {M : Name Γ → Option Part} {o : Prop} {n : Numbers} {Qr : ℕ} {i : Party Γ.ρ} {run : ℕ}
/-- The first run is lost, or both give one reply and related states. -/
def Alike (C : Finset (Party Γ.ρ)) (z : Stock π R₀) {β : Type} (r r' : (β × Desk π test) × Tabs Γ) : Prop :=
  Bad r.1.2 ∨ r.1.1 = r'.1.1 ∧ Rel C z r.1.2 r.2 r'.1.2 r'.2
theorem Calm.bad {d d' : Desk π test} (h : Calm d d') (b : Bad d) : Bad d' := b.imp (fun c => h.clash ▸ c) h.odd
theorem Inside.bad {d d' : Desk π test} : Inside d d' → Bad d → Bad d' | ⟨_, _, e, h⟩, b => by subst e; exact b.imp_right h

theorem board_sim {z : Stock π R₀} (h : Tie C z d t M t') (c) (x : Ask₅ Γ) (a : ¬ x matches .mask ..) (b : ∀ v U l s, x = .send v U l s → d.dealt (v, U, l) = none) :
    Sim (H C z) (d.ideal C c x) ((swap d M o).ideal C c x) t t' (Alike C z) := by
  have keep (b : Board Γ) (e : b.mail = d.board.mail) : Tie C z (d.setBoard b) t M t' := h.congr rfl (Subset.refl _) rfl fun _ _ => by rw [← e]; rfl
  cases x with
  | mask => simp at a
  | sign x => cases c <;> exact Sim.pure (.inr ⟨rfl, M, o, rfl, keep _ rfl⟩)
  | check => exact Sim.pure (.inr ⟨rfl, M, o, rfl, h⟩)
  | read => exact Sim.pure (.inr ⟨rfl, M, o, rfl, h⟩)
  | send v U l s =>
    simp only [Desk.ideal, board, map_pure]
    split_ifs
    · exact Sim.pure (.inr ⟨rfl, M, o, rfl, h.congr rfl (Subset.refl _) rfl fun y e => up_ne (by rintro rfl; exact e (b _ _ _ _ rfl)) ..⟩)
    · exact Sim.pure (.inr ⟨rfl, M, o, rfl, h⟩)
  | coins x y =>
    have e : (swap d M o).board.Certified x = d.board.Certified x := rfl
    simp only [Desk.ideal, board, e]
    split_ifs <;> simp only [Functor.map_map] <;> refine Sim.map (Sim.quiet fun _ => trivial) fun r r' ⟨a, b, c⟩ => ?_ <;> rw [← a, b, c]
    · exact .inr ⟨rfl, M, o, rfl, keep _ rfl⟩
    · exact .inr ⟨rfl, M, o, rfl, h⟩
theorem hosting_sim (p : i ∉ C) (y) (h : Tie C (rekey z₀ u) d t M t') :
    Sim (H C (rekey z₀ u)) (hosting C 1 z₀ i y d) (hosting C 2 z₀ i y (swap d M o)) t t' (Alike C (rekey z₀ u)) := by
  rcases y with y | x
  · exact (h.hash y).map fun r r' x => .inr ⟨x.1, M, o, rfl, x.2⟩
  cases x with
  | sign x => exact board_sim h _ (.sign x) (by simp) (by simp)
  | check l x => exact board_sim h _ (.check l x) (by simp) (by simp)
  | read v U => exact board_sim h _ (.read v U) (by simp) (by simp)
  | coins x y => exact board_sim h _ (.coins x y) (by simp) (by simp)
  | send v U l s =>
    by_cases e : d.dealt (v, U, l) = none
    · exact board_sim (d := d.flag (d.dealt (v, U, l) ≠ none)) (o := o ∨ d.dealt (v, U, l) ≠ none) (h.congr rfl (Subset.refl _) rfl fun _ _ => rfl) _ (.send v U l s)
        (by simp) fun _ _ _ _ q => by cases q; exact e
    · exact Sim.lost (ideal_inside C (some i) (.send v U l s) (d.flag (d.dealt (v, U, l) ≠ none))) fun _ _ x => .inl (Inside.bad x (.inr (.inr e)))
  | mask v l =>
    simp only [hosting, Nat.reduceLeDiff, if_false, le_refl, if_true]
    split_ifs with q
    · refine (h.mixed v p q).bind fun r r' ⟨_, a, b, _⟩ => ?_
      rcases e : r.1 with _ | κ
      · exact Sim.lost (B := fun r => Bad r.2) (.inr (.inr trivial)) fun _ _ => .inl
      · have := (a.boundMask (o := o) (b κ e) rfl).map (f := (·, d)) (g := id) (S := Alike C _) fun _ _ x => .inr x
        rwa [id_map] at this
    · by_cases hid : Hidden C z₀ (named v i l)
      · have := (h.apartMask (o := o) p q hid).map (f := (·, d.flag (¬ Hidden C z₀ (named v i l)))) (g := id) (S := Alike C _) fun _ _ ⟨a, M', o', e, x⟩ =>
          .inr ⟨a, M', o', by rw [id, e]; rfl, x.congr rfl (Subset.refl _) rfl fun _ _ => rfl⟩
        rwa [id_map] at this
      · exact Sim.lost (B := fun r => Bad r.2) (lv_map (lv_all _ fun _ => .inr (.inr hid))) fun _ _ => .inl
theorem play_sim (p : i ∉ C) (x) (h : Tie C (rekey z₀ u) d t M t') :
    Sim (H C (rekey z₀ u)) (play C n Qr 1 z₀ i run x d) (play C n Qr 2 z₀ i run x (swap d M o)) t t' (Alike C (rekey z₀ u)) := by
  unfold play
  split_ifs with c c' c'
  · refine (Sim.serve (B := Bad) (I := Rel C (rekey z₀ u)) (fun y d b => lv_mono (hosting_inside C 1 z₀ i y d) fun _ x => Inside.bad x b)
      (fun y d t d' t' ⟨M, o, e, h⟩ => e ▸ hosting_sim p y h) _ ⟨M, o, rfl, h⟩).map fun r r' x => ?_
    rcases x with b | ⟨a, M', o', e, x⟩
    · exact .inl b
    · exact .inr ⟨by rw [a], M', o', by rw [e, ← a]; rfl, x.congr rfl (Subset.refl _) rfl fun _ _ => rfl⟩
  · exact absurd (fun _ => c le_rfl) c'
  · exact absurd (fun _ => c' one_le_two) c
  · exact Sim.pure (.inr ⟨rfl, M, o, rfl, h⟩)
theorem acting_sim (p : i ∉ C) (x s) (h : Tie C (rekey z₀ u) d t M t') :
    Sim (H C (rekey z₀ u)) (acting C n Qr 1 z₀ i run x s d) (acting C n Qr 2 z₀ i run x s (swap d M o)) t t' (Alike C (rekey z₀ u)) := by
  refine (play_sim p x h).bind fun ⟨⟨y, d⟩, t⟩ ⟨⟨y', d'⟩, t'⟩ a => ?_
  rcases a with b | ⟨rfl, M, o, rfl, h⟩
  · refine Sim.lost (B := fun r => Bad r.2) ?_ fun _ _ => .inl
    dsimp only; split
    · exact lv_seq _ fun _ => b
    · exact b
    · exact b
    · refine lv_pure ?_; dsimp only; split_ifs <;> exact b
  · dsimp only; split
    · exact (Sim.quiet (only_closed _)).bind fun r r' ⟨a, b, c⟩ => by
        rw [← a, b, c]; exact Sim.pure (.inr ⟨rfl, M, o, rfl, h.congr rfl (Subset.refl _) rfl fun _ _ => rfl⟩)
    · exact Sim.pure (.inr ⟨rfl, M, o, rfl, h⟩)
    · exact Sim.pure (.inr ⟨rfl, M, o, rfl, h.congr rfl (Subset.refl _) rfl fun _ _ => rfl⟩)
    · refine Sim.pure (.inr ⟨rfl, M, o, ?_, ?_⟩) <;> dsimp only <;> split_ifs
      exacts [rfl, rfl, h.congr rfl (Subset.refl _) rfl fun _ _ => rfl, h]
theorem acting_lost {β : Type} {q : OnChan Γ (Reply₆ π × Desk π test)} {z : Stock π R₀} {p : OnChan Γ β} {f : β → Desk π test} {x : β → _} {s} (b : ∀ a, Bad (f a)) :
    Sim (H C z) (p >>= fun a => acting C n Qr 1 z₀ i run (x a) s (f a)) q t t' (Alike C z) :=
  Sim.lost (B := fun r => Bad r.2) (lv_seq _ fun a => lv_mono (acting_calm C n Qr 1 z₀ i run _ _ _) fun _ c => Calm.bad c (b a)) fun _ _ => .inl
theorem dealing_sim (p : i ∉ C) (v) (h : Tie C (rekey z₀ u) d t M t') :
    Sim (H C (rekey z₀ u)) (dealing C n Qr 1 z₀ i run v d) (dealing C n Qr 2 z₀ i run v (swap d M o)) t t' (Alike C (rekey z₀ u)) := by
  refine (play_sim p _ h).bind fun ⟨⟨y, d⟩, t⟩ ⟨⟨y', d'⟩, t'⟩ a => ?_
  rcases a with b | ⟨rfl, M, o, rfl, h⟩
  · exact Sim.lost (B := fun r => Bad r.2) (lv_seq _ fun _ => lv_seq _ fun _ => lv_mono (acting_calm C n Qr 1 z₀ i run _ _ _) fun _ c =>
      Calm.bad c (b.imp_right .inl)) fun _ _ => .inl
  refine (h.padded v p _).bind fun ⟨a, t⟩ ⟨a', t'⟩ ⟨e, h⟩ => ?_
  cases e
  dsimp only at h ⊢
  have g : (swap d M o).game.state = d.game.state := rfl
  have m : (swap d M o).board.mail = d.board.mail := rfl
  have q : (swap d M o).dealt = d.dealt := rfl
  simp only [g, m, q]
  by_cases bad : ∃ x : PieceSet Γ.ρ × Party Γ.ρ, ((∃ r ∈ ((d.game.state i).1 run).1, r.dealt = true) ∧ Deals i x.1 ∧ x.2 ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C) ∧
    (d.dealt (v, x) ≠ none ∨ d.board.mail (v, x) = none ∨ ¬ Hidden C z₀ (named v i x.2))
  · exact acting_lost fun _ => .inr (.inr bad)
  by_cases k : (∃ r ∈ ((d.game.state i).1 run).1, r.dealt = true)
  swap
  · simp only [k, and_false, false_and, if_false]
    refine (Sim.quiet (only_across fun x => ?_)).bind fun r r' ⟨a, b, c⟩ => ?_
    · split_ifs; exacts [trivial, trivial, fun _ => trivial]
    · rw [← a, b, c]; exact acting_sim (o := o ∨ _) p _ _ (h.congr rfl (Subset.refl _) rfl fun _ _ => rfl)
  simp only [k, true_and, not_exists, not_and, not_or, ne_eq, not_not, and_imp] at bad
  let c (x : PieceSet Γ.ρ × Party Γ.ρ) := Deals i x.1 ∧ x.2 ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C
  let w (x : PieceSet Γ.ρ × Party Γ.ρ) : B32 := if ¬ Deals i x.1 ∨ x.2 ∈ x.1.1 ∨ x.2 = i then 0 else (d.board.mail (v, x)).getD 0 + a x
  have shape (x : PieceSet Γ.ρ × Party Γ.ρ) (f : OnChan Γ B32) : (if ¬ Deals i x.1 ∨ x.2 ∈ x.1.1 ∨ x.2 = i then pure 0 else
      if x.2 ∈ C then pure ((d.board.mail (v, x)).getD 0 + a x) else f) = if c x then f else pure (w x) := by
    simp only [c, w]; split_ifs <;> first | rfl | tauto
  simp only [k, Nat.one_lt_ofNat, lt_irrefl, true_and, false_and, if_true, if_false, shape, across, bind_map_left]
  let E := Fintype.equivFin (PieceSet Γ.ρ × Party Γ.ρ)
  refine (seal_loop (c := fun k => c (E.symm k)) (x := fun k => named v i (E.symm k).2) (U := fun k => (E.symm k).1) (fun k a => ?_) fun k k' _ _ e => ?_).bind
    fun ⟨σ, s⟩ ⟨σ', s'⟩ ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ => ?_
  · have := bad _ a.1 a.2.1 a.2.2.1 a.2.2.2
    exact ⟨(honest_min p a.2.2.2).1, (honest_min p a.2.2.2).2, this.2.2, by_contra fun x => h.pads v _ i _ a.1 x this.1⟩
  · simp only [named, Prod.mk.injEq, true_and] at e
    exact E.symm.injective (Prod.ext e.2 (pair_inj e.1.1 e.1.2))
  cases a₁; cases a₂
  dsimp only at a₃ a₄ a₅ a₆ ⊢
  have set (x) (a : c x) : s.apart (named v i x.2, some x.1) = some (σ (E x) - (d.board.mail (v, x)).getD 0) := by
    obtain ⟨k, rfl⟩ := E.symm.surjective x; rw [E.apply_symm_apply]; exact a₅ k a
  have rest {v' U j l} (b : Deals j U) (a : ¬ (v' = v ∧ c (U, l))) : s.apart (named v' j l, some U) = t.apart (named v' j l, some U) := a₆ _ fun k x e => a (by
    simp only [named, Prod.mk.injEq, Option.some.injEq] at e
    obtain ⟨⟨rfl, e₁, e₂⟩, rfl⟩ := e
    obtain rfl := deals_inj b x.1
    obtain rfl := pair_inj e₁ e₂
    exact ⟨rfl, x⟩)
  refine acting_sim (o := o ∨ _) p _ _ ⟨a₃ ▸ h.five, a₄ ▸ h.six, a₄ ▸ h.bound, a₄ ▸ h.unread, fun x a b => (a₆ _ (by simp)).trans (h.masks x a b),
    fun v' U j l a b => ?_, fun v' U l τ a => ?_, h.seen⟩ <;> dsimp only [Desk.flag] at *
  · split_ifs with e
    · simp
    · exact h.pads v' U j l a (rest a e ▸ b)
  · split_ifs at a with e
    · obtain ⟨rfl, e⟩ := e
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (bad (U, l) e.1 e.2.1 e.2.2.1 e.2.2.2).2.1
      exact ⟨i, p, e.1, y, hy, by rw [set (U, l) e, hy, ← Option.some.inj a]; rfl⟩
    · obtain ⟨j, b₁, b₂, y, b₃, b₄⟩ := h.dealt v' U l τ a
      exact ⟨j, b₁, b₂, y, b₃, (rest b₂ e).trans b₄⟩
theorem mail_at (d : Desk π test) {v i P s v' U j} (h : ∀ l, Deals l U → v' = v → j = i → P (U, l) → d.board.mail (v', U, j) = some (s (U, l))) :
    (d.mail v i P s).board.mail (v', U, j) = d.board.mail (v', U, j) := by
  dsimp only [Desk.mail, Desk.board, Desk.setBoard]
  rcases e : anyOf (Deals · U) with _ | l
  · rfl
  · rw [Option.filter_some]; split_ifs with c
    · obtain ⟨a, b, c'⟩ := of_decide_eq_true c; exact (h l (dealer e) a b c').symm
    · rfl
theorem mail_same (d : Desk π test) {v i P s} (h : ∀ U l, Deals l U → P (U, l) → d.board.mail (v, U, i) = some (s (U, l))) : d.mail v i P s = d := by
  have : (d.mail v i P s).board.mail = d.board.mail := funext fun ⟨v', U, j⟩ => mail_at d fun l a b c e => by rw [b, c]; exact h U l a e
  show d.setBoard { d.board with mail := (d.mail v i P s).board.mail } = d
  rw [this]; rfl
theorem reading_sim (p : i ∉ C) (s es) (h : Tie C (rekey z₀ u) d t M t') :
    Sim (H C (rekey z₀ u)) (reading C n Qr 1 z₀ i run s es d) (reading C n Qr 2 z₀ i run s es (swap d M o)) t t' (Alike C (rekey z₀ u)) := by
  refine (h.padded (s.step 1) p _).bind fun ⟨a, t⟩ ⟨a', t'⟩ ⟨e, h⟩ => ?_
  cases e
  dsimp only at h ⊢
  have g (P w) : (swap d M o).mail (s.step 1) i P w = swap (d.mail (s.step 1) i P w) M o := rfl
  rw [g]
  have h : Tie C (rekey z₀ u) (d.mail (s.step 1) i (fun x => x.2 ∈ C ∧ i ∉ x.1.1) fun x => (es x.2).tag.2 (x.1, i) - a x) t M t' :=
    h.congr rfl (Subset.refl _) rfl fun ⟨v, U, l⟩ y => by
      obtain ⟨σ, y⟩ := Option.ne_none_iff_exists'.1 y
      obtain ⟨j, b₁, b₂, -⟩ := h.dealt _ _ _ _ y
      exact mail_at d fun l a _ _ c => absurd (deals_inj a b₂ ▸ c.1) b₁
  generalize d.mail (s.step 1) i _ _ = d at h ⊢
  let c (x : PieceSet Γ.ρ × Party Γ.ρ) := 1 < 2 ∧ (∀ l, .inl (s, es l) ∈ d.board.signed l) ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 ∧ x.2 ≠ i ∧ x.2 ∉ C
  by_cases bad : ∃ x, c x ∧ (d.dealt (s.step 1, x.1, i) ≠ some ((es x.2).tag.2 (x.1, i)) ∨ ¬ Hidden C z₀ (named (s.step 1) i x.2))
  · exact acting_lost fun _ => .inr (.inr bad)
  simp only [not_exists, not_and, not_or, ne_eq, not_not] at bad
  have got (x) (a : c x) : ∃ y, d.board.mail (s.step 1, x.1, i) = some y ∧ t.apart (named (s.step 1) i x.2, some x.1) = some ((es x.2).tag.2 (x.1, i) - y) := by
    obtain ⟨j, -, b, y, e⟩ := h.dealt _ _ _ _ (bad x a).1
    obtain rfl := deals_inj b a.2.2.1
    exact ⟨y, named_comm _ i _ ▸ e⟩
  let E := Fintype.equivFin (PieceSet Γ.ρ × Party Γ.ρ)
  have loop dc := open_loop (dc := dc) (z := rekey z₀ u) (C := C) (t := t) (c := fun k => c (E.symm k)) (x := fun k => named (s.step 1) i (E.symm k).2) (U := fun k => (E.symm k).1)
    (s := fun k => (es (E.symm k).2).tag.2 ((E.symm k).1, i) - (d.board.mail (s.step 1, (E.symm k).1, i)).getD 0) fun k a => by
      obtain ⟨y, b, e⟩ := got _ a
      exact ⟨(honest_min p a.2.2.2.2.2).1, (honest_min p a.2.2.2.2.2).2, (bad _ a).2, by rw [e, b]; rfl⟩
  simp only [lt_irrefl, false_and, if_false, across, each_pure, bind_map_left, map_pure]
  refine Sim.bind (P := fun r r' => r ∈ (lawWith (H C (rekey z₀ u)) _ t).support ∧ r'.2 = t') (Le.of_support fun r a r' b => ⟨a, by rw [mem_lawWith_pure.1 b]⟩) fun r r' ⟨a, b⟩ => ?_
  obtain ⟨a₁, a₂, a₃, a₄⟩ := loop _ r a
  rw [mail_same d fun U l _ x => ?_, mail_same _ fun _ _ _ => False.elim, b]
  · exact acting_sim (o := o ∨ _) p _ _ ((h.tables a₂ a₃ a₄).congr rfl (Subset.refl _) rfl fun _ _ => rfl)
  · obtain ⟨y, e, -⟩ := got (U, l) x
    have := a₁ (E (U, l)) (by rwa [Equiv.symm_apply_apply])
    simp only [Equiv.symm_apply_apply] at this
    rw [e, comp, this, e]; simp
theorem working_sim (p : i ∉ C) (x) (h : Tie C (rekey z₀ u) d t M t') (fresh : x.isLeft → d.first (i, run) = none) :
    Sim (H C (rekey z₀ u)) (working C n Qr 1 z₀ i run x d) (working C n Qr 2 z₀ i run x (swap d M o)) t t' (Alike C (rekey z₀ u)) := by
  have h₁ : Tie C (rekey z₀ u) { d with register.fixed := True } t M t' := h.congr rfl (Subset.refl _) rfl fun _ _ => rfl
  have h₂ (a) : Tie C (rekey z₀ u) (Desk.enter C { d with register.fixed := True } a) t M t' := h.congr rfl (Subset.refl _) rfl fun _ _ => rfl
  have key (c a) (e : x = .inl (.keygen c a)) : Sim (H C (rekey z₀ u)) (working C n Qr 1 z₀ i run x d) (working C n Qr 2 z₀ i run x (swap d M o)) t t' (Alike C (rekey z₀ u)) := by
    subst e
    have g : (swap d M o).register = d.register := rfl
    have m : (swap d M o).count = d.count := rfl
    simp only [working, g, m]
    split_ifs
    · refine (Sim.quiet (Only.each fun l => ?_)).bind fun ⟨e, s⟩ ⟨e', s'⟩ ⟨a₁, a₂, a₃⟩ => ?_
      · split_ifs; exacts [trivial, trivial, Only.map (only_closed _)]
      cases a₁; cases a₂; cases a₃
      refine ((acting_sim (o := o) (d := { d with register.fixed := True, count := update d.count i (d.count i + 1) }) p _ _
        (h.congr rfl (Subset.refl _) rfl fun _ _ => rfl)).left (acting_calm C n Qr 1 z₀ i run _ _ _)).bind fun ⟨⟨y, d'⟩, t⟩ ⟨⟨y', _⟩, t'⟩ ⟨c, a⟩ => Sim.pure ?_
      rcases a with b | ⟨rfl, M, o, rfl, h⟩
      · refine .inl ?_; dsimp only; split
        · exact b.imp_left .inl
        · exact b
      · dsimp only at h ⊢; split
        · rename_i b _
          by_cases s : (i, b.2.digest) ∈ d'.seen
          · exact .inl (.inl (.inr s))
          · exact .inr ⟨rfl, M, o, rfl, h.sent (c.first ▸ fresh rfl) s rfl rfl rfl rfl⟩
        · exact .inr ⟨rfl, M, o, rfl, h⟩
    · exact Sim.pure (.inr ⟨rfl, M, o, rfl, h₁⟩)
  rcases x with x | ⟨es, sigs⟩ | sigs | ⟨a, y⟩
  · cases x <;> first | exact key _ _ rfl | exact acting_sim p _ _ h₁
  · have g : (swap d M o).view = d.view := rfl
    have m : (swap d M o).register = d.register := rfl
    simp only [working, g, m]
    cases d.view (i, run) with
    | none => exact Sim.pure (.inr ⟨rfl, M, o, rfl, h₁⟩)
    | some s =>
      simp only [Option.elim_some]
      split_ifs
      exacts [dealing_sim p _ (h₂ _), reading_sim p _ _ (h₂ _), acting_sim p _ _ (h₂ _), acting_sim p _ _ h₁]
  · have g : (swap d M o).view = d.view := rfl
    have m : (swap d M o).register = d.register := rfl
    simp only [working, g, m]
    cases (d.view (i, run)).bind (·.2) with
    | none => exact acting_sim p _ _ h₁
    | some s =>
      simp only [Option.elim_some]
      split_ifs
      exacts [acting_sim p _ _ (h₂ _), acting_sim p _ _ h₁]
  · exact acting_sim p _ _ h₁
/-- Each first message belongs to a run that was started. -/
def Begun (d : Desk π test) : Prop := ∀ i run, d.first (i, run) ≠ none → ∃ c, d.log.Started i run c
theorem working_first (k) (z : Stock π R₀) (x) (d : Desk π test) :
    Leaves (fun r => ∀ y, r.2.first y ≠ d.first y → y = (i, run) ∧ x.isLeft) (working C n Qr k z i run x d) := by
  have calm {d' : Desk π test} {p : OnChan Γ (Reply₆ π × Desk π test)} (l : Leaves (fun r => Calm d' r.2) p) (e : d'.first = d.first) :
    Leaves (fun r => ∀ y, r.2.first y ≠ d.first y → y = (i, run) ∧ x.isLeft) p := lv_mono l fun _ c y a => absurd (by rw [c.first, e]) a
  unfold working; dsimp only; split
  · refine lv_ite (fun _ => lv_seq _ fun e => lv_bind (acting_calm C n Qr k z i run _ _ _) fun r c => lv_pure fun y a => ?_) fun _ _ a => absurd rfl a
    dsimp only at a; split at a
    · exact ⟨by_contra fun q => a (by dsimp only; rw [up_ne q, c.first]), rfl⟩
    · exact absurd (by rw [c.first]) a
  · exact calm (acting_calm ..) rfl
  · exact calm (acting_calm ..) rfl
  · cases (d.view (i, run)).bind (·.2) with
    | none => rw [Option.elim_none]; exact calm (acting_calm ..) rfl
    | some a => rw [Option.elim_some]; exact lv_ite (fun _ => calm (acting_calm ..) rfl) fun _ => calm (acting_calm ..) rfl
  · cases d.view (i, run) with
    | none => exact fun _ a => absurd rfl a
    | some t =>
      simp only [Option.elim_some]
      refine lv_ite (fun _ => ?_) fun _ => calm (acting_calm ..) rfl
      split_ifs
      exacts [calm (dealing_calm ..) rfl, calm (reading_calm ..) rfl, calm (acting_calm ..) rfl]
theorem desk_sim (x) (b : Begun d) (h : Tie C (rekey z₀ u) d t M t') :
    Sim (H C (rekey z₀ u)) (desk C n Qr 1 z₀ x d) (desk C n Qr 2 z₀ x (swap d M o)) t t' fun r r' =>
      Bad r.1.2 ∨ r.1.1 = r'.1.1 ∧ Begun r.1.2 ∧ Rel C (rekey z₀ u) r.1.2 r.2 r'.1.2 r'.2 := by
  have g : (swap d M o).register = d.register := rfl
  rcases x with (y | y) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact (h.hash y).map fun r r' x => .inr ⟨x.1, b, M, o, rfl, x.2⟩
  · cases y with
    | link => exact (h.pub fun _ _ _ _ _ _ e => by cases e).map fun r r' x => .inr ⟨x.1, b, M, o, rfl, x.2⟩
    | pad => exact (h.pub fun _ _ _ _ _ _ e => by cases e).map fun r r' x => .inr ⟨x.1, b, M, o, rfl, x.2⟩
    | mask κ v a a' =>
      simp only [desk]
      generalize e : (if a ∈ C then (a', a) else (a, a')) = p
      obtain ⟨i, l⟩ := p
      have more {t t'} (h : Tie C (rekey z₀ u) d t M t') : Tie C (rekey z₀ u) { d with seen := insert (i, (v i).digest) d.seen } t M t' :=
        h.congr rfl (subset_insert ..) rfl fun _ _ => rfl
      simp only [Nat.reduceLeDiff, false_and, if_false, le_refl, true_and]
      by_cases c : a < a' ∧ i ∉ C ∧ l ∈ C
      · have ends : a = min i l ∧ a' = max i l := by
          split_ifs at e <;> cases e
          exacts [⟨(min_eq_right c.1.le).symm, (max_eq_left c.1.le).symm⟩, ⟨(min_eq_left c.1.le).symm, (max_eq_right c.1.le).symm⟩]
        rw [if_pos c, if_pos c, ends.1, ends.2]
        refine (h.mixed v c.2.1 c.2.2).bind fun r r' ⟨a₁, a₂, a₃, a₄⟩ => ?_
        rw [← a₁]
        split_ifs with q
        · have := ((more a₂).boundMask (o := o) (a₃ κ q) (named_comm v l i)).map (f := (·, { d with seen := insert (i, (v i).digest) d.seen })) (g := id)
            (S := fun r r' => Bad r.1.2 ∨ r.1.1 = r'.1.1 ∧ Begun r.1.2 ∧ Rel C (rekey z₀ u) r.1.2 r.2 r'.1.2 r'.2) fun _ _ x => .inr ⟨x.1, b, x.2⟩
          rwa [id_map] at this
        · refine ((more a₂).pub fun κ' v' i' p l' p' y => ?_).map fun r r' x => .inr ⟨x.1, b, M, o, rfl, x.2⟩
          injection y with y₁ y₂ y₃ y₄
          obtain ⟨rfl, rfl⟩ := mixed_inj c.2.1 p c.2.2 p' y₃ y₄
          subst y₁ y₂
          rcases s : r.1 with _ | κ'
          · exact .inr ⟨a₄ s, mem_insert_self ..⟩
          · exact .inl ⟨κ', fun y => q (y ▸ s), a₃ κ' s⟩
      · rw [if_neg c, if_neg c, pure_bind, pure_bind, if_neg (by simp)]
        refine ((more h).pub fun κ' v' i' p l' p' y => absurd ?_ c).map fun r r' x => .inr ⟨x.1, b, M, o, rfl, x.2⟩
        injection y with y₁ y₂ y₃ y₄
        have ne : i' ≠ l' := fun y => p (y ▸ p')
        subst y₃ y₄
        rcases lt_or_gt_of_ne ne with y | y
        · rw [min_eq_left y.le, max_eq_right y.le] at e ⊢; rw [if_neg p] at e; cases e; exact ⟨y, p, p'⟩
        · rw [min_eq_right y.le, max_eq_left y.le] at e ⊢; rw [if_pos p'] at e; cases e; exact ⟨y, p, p'⟩
  · have m : (swap d M o).log = d.log := rfl
    simp only [desk, m]
    split_ifs with c
    · refine ((working_sim c.1 x h fun l => by_contra fun q => (b i run q).elim (c.2.2 l)).left (working_first 1 z₀ x d)).map fun r r' ⟨f, a⟩ => ?_
      rcases a with a | ⟨a, M', o', e, a'⟩
      · exact .inl a
      · refine .inr ⟨by rw [a], fun j k q => ?_, M', o', by rw [e, ← a]; rfl, a'.congr rfl (Subset.refl _) rfl fun _ _ => rfl⟩
        by_cases s : r.1.2.first (j, k) = d.first (j, k)
        · obtain ⟨c, y, ns, e⟩ := b j k (s ▸ q)
          exact ⟨c, y, ns, List.mem_cons_of_mem _ e⟩
        · obtain ⟨e, l⟩ := f _ s
          cases e; cases x with
          | inl x => exact ⟨x, _, _, List.mem_cons_self⟩
          | inr => cases l
    · exact Sim.pure (.inr ⟨rfl, b, M, o, rfl, h⟩)
  · exact Sim.pure (.inr ⟨rfl, b, M, o, rfl, h⟩)
  · have own (x : Ask₆ π) : Sim (H C (rekey z₀ u)) ((fun r => (some r.1, { d with register := r.2 })) <$> register (· ∈ C) c x d.register)
        ((fun r => (some r.1, { swap d M o with register := r.2 })) <$> register (· ∈ C) c x d.register) t t' fun r r' =>
        Bad r.1.2 ∨ r.1.1 = r'.1.1 ∧ Begun r.1.2 ∧ Rel C (rekey z₀ u) r.1.2 r.2 r'.1.2 r'.2 := by
      refine (Sim.quiet ?_).map fun r r' ⟨a₁, a₂, a₃⟩ => ?_
      · cases x <;> first | trivial | exact Only.ite (Only.map fun _ => trivial) (Only.map fun _ => trivial)
      · rw [← a₁, a₂, a₃]; exact .inr ⟨rfl, b, M, o, rfl, h.congr rfl (Subset.refl _) rfl fun _ _ => rfl⟩
    simp only [desk, g]
    split_ifs
    · cases x with
      | coins a y =>
        dsimp only; split_ifs
        · refine ((board_sim h c (.coins a y) (by simp) (by simp)).left (ideal_inside C c (.coins a y) d)).map fun r r' ⟨⟨_, _, e, _⟩, x⟩ => x.imp_right fun x =>
            ⟨congrArg some x.1, ?_, x.2⟩
          dsimp only [Prod.map, id]; rw [e]; exact b
        · exact own _
      | _ => exact own _
    · exact Sim.pure (.inr ⟨rfl, b, M, o, rfl, h⟩)
theorem hashes_sim {z : Stock π R₀} {α : Type} (p : P α) (h : Tie C z d t M t') :
    Sim (H C z) (p.via fun b => ask (.hash (.inl (.inl b)))) (p.via fun b => ask (.hash (.inl (.inl b)))) t t' fun r r' => r.1 = r'.1 := by
  induction p generalizing t t' with
  | ret a => exact Sim.pure rfl
  | draw l k ih => exact fun φ ψ e => by simp only [Prog.via, lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b h φ ψ e
  | ask x k ih => exact (h.hash _).bind fun r r' y => y.1 ▸ ih _ y.2

end Join
open Join in
theorem channels : Channels := fun Γ π test C n Qr R R₀ A _ _ => mean_mono _ fun z _ => mean_mono _ fun u _ => by
  have tie : Tie C (rekey z u) (start C z : Desk π test) {} (fun _ => none) {} :=
    ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => ⟨rfl, fun _ x => absurd rfl x⟩, fun _ _ _ => rfl, fun _ _ _ _ _ x => absurd rfl x,
      fun _ _ _ _ x => (by cases x), fun _ _ _ x => by cases x⟩
  refine Sim.bind (S := fun r r' => r.1 → r'.1) (Sim.serve (B := Bad) (I := fun d t d' t' => Begun d ∧ Rel C (rekey z u) d t d' t')
    (fun x d b => lv_mono (desk_noted C n Qr 1 z x d) fun _ h => b.imp h.clash h.1) (fun x d t d' t' ⟨b, M, o, e, h⟩ => e ▸ desk_sim x b h) _
    (d' := start C z) ⟨fun _ _ x => absurd rfl x, fun _ => none, False, rfl, tie⟩) (fun ⟨⟨y, d⟩, t⟩ ⟨⟨y', d'⟩, t'⟩ a => ?_) _ _ fun _ _ => ind_mono
  rcases a with b | ⟨rfl, -, M, o, rfl, h⟩
  · exact Sim.lost (B := Not) (lv_seq _ fun _ x => b.elim x.2.1 x.2.2) fun _ _ a x => absurd x a
  · have e (k m s) : accepts (fun b => ask (Γ := Γ) (.hash (.inl (.inl b)))) 55 k m s = (accepts call 55 k m s : P Prop).via fun b => ask (.hash (.inl (.inl b))) := by
      rw [via_accepts']; simp only [via_call]
    dsimp only; rw [e]
    exact (hashes_sim _ h).bind fun r r' a => Sim.pure fun x => a ▸ ⟨x.1, x.2.1⟩

end Glaze.Game.Generated.Seal
