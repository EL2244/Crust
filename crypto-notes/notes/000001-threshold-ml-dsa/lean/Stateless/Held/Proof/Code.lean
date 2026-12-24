import Stateless.Held.Statement
/-! # Two hooks that agree on what a place reads give one program -/
noncomputable section
namespace Stateless.Held
open Classical Function Common Stateless.Steps
open Nunatak.Engine (B32 B64)
variable {P : Setup} {Q Memo : Type} {R : Q → Type} {α β : Type}

/-- The hooks agree on all that the party in place `y` of the session reads. -/
structure Agree (h h' : Hook P Q R Memo) (A : Mat) (s : Sess) (l : Dig) (y : Place) : Prop where
  ro : h.ro = h'.ro
  unmask : h.unmask = h'.unmask
  settle : h.settle = h'.settle
  draw : ∀ x, (Draw.key P x).HeldBy (s.party y) → h.draw x = h'.draw x
  index : ∀ j ≠ s.party y, pieceIndex A s l h.pieces j = pieceIndex A s l h'.pieces j
  deal : y = 0 → ∀ p ≠ s.S.D, ∀ W ≠ s.S.D, h.dealTags l p W = h'.dealTags l p W
  six : y = 2 → ∀ g τ, h.step6 ⟨2, s, l, g, τ⟩ = h'.step6 ⟨2, s, l, g, τ⟩
  seven : y = 1 → ∀ g τ, h.step7 ⟨1, s, l, g, τ⟩ = h'.step7 ⟨1, s, l, g, τ⟩
  eight : y = 2 → ∀ g τ, h.step8 ⟨2, s, l, g, τ⟩ = h'.step8 ⟨2, s, l, g, τ⟩
  nine : y = 1 → ∀ g τ, h.step9 ⟨1, s, l, g, τ⟩ = h'.step9 ⟨1, s, l, g, τ⟩

variable {h h' : Hook P Q R Memo} {A : Mat} {s : Sess} {l : Dig} {y : Place}

theorem fail_bind (k : α → OptionT (Prog Q R) β) : (failure >>= k) = failure := rfl
/-- The call for a prover's view, with a type that does not read its input. -/
def proverView (h : Hook P Q R Memo) (y : Place) (V : B64) (x : Option (B32 × Planes)) : Prog Q R B64 := h.ro (.prover y V x)
theorem proverView_eq (y V x) : h.ro (.prover y V x) = proverView h y V x := rfl
theorem weights_eq (e : h.ro = h'.ro) : weightsAt h = weightsAt h' := by
  funext VP h₀; simp only [weightsAt, e]
theorem chain_eq (e : h.ro = h'.ro) : chain h = chain h' := by
  funext a b c; simp only [chain, e, weights_eq e]
theorem slotOf_eq (e : h.ro = h'.ro) : slotOf h = slotOf h' := by
  funext w; cases w <;> simp only [slotOf, e]
theorem prove_eq (a : Agree h h' A s l y) {k₁ k₂ : KeyName} (h₁ : k₁.HeldBy (s.party y)) (h₂ : k₂.HeldBy (s.party y)) :
    prove h k₁ k₂ = prove h' k₁ k₂ := by
  funext salt VP T₁ T₂
  simp only [prove, chain_eq a.ro, a.draw (.proofOne k₁ VP) h₁, a.draw (.proofTwo k₂ VP) h₂]
theorem verifyOne_eq (a : Agree h h' A s l y) {k : KeyName} (h₁ : k.HeldBy (s.party y)) : verifyOne h k = verifyOne h' k := by
  funext VP c T
  simp only [verifyOne, weights_eq a.ro, a.draw (.proofOne k VP) h₁]
theorem verifyTwo_eq (a : Agree h h' A s l y) {k : KeyName} (h₁ : k.HeldBy (s.party y)) : verifyTwo h k = verifyTwo h' k := by
  funext salt VP c T
  simp only [verifyTwo, chain_eq a.ro, a.draw (.proofTwo k VP) h₁]
theorem half₁_eq (a : Agree h h' A s l y) (e : s.S.E₂ ≠ s.party y) (z : Run P Memo) : z.half₁ h A s l = z.half₁ h' A s l := by
  funext k i; simp only [Run.half₁, a.index _ e]
theorem half₂_eq (a : Agree h h' A s l y) (e : s.S.E₁ ≠ s.party y) (z : Run P Memo) : z.half₂ h A s l = z.half₂ h' A s l := by
  funext k i; simp only [Run.half₂, a.index _ e]
theorem dealt₂_eq (a : Agree h h' A s l y) (e : s.S.E₁ ≠ s.party y) (e' : s.S.E₂ ≠ s.party y) (z : Run P Memo) :
    z.dealt₂ h A s l = z.dealt₂ h' A s l := by
  funext k i; simp only [Run.dealt₂, a.index _ e, half₁_eq a e']
theorem public_eq (a : Agree h h' A s l y) (e : s.party y = s.S.E₁ ∨ s.party y = s.S.E₂) (g) :
    publicPart A s l h.pieces g = publicPart A s l h'.pieces g := by
  funext k i
  unfold publicPart
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [a.index j]
  rintro rfl
  rcases e with e | e <;> simp [e] at hj

theorem dealer_eq (a : Agree h h' A s l 0) (hd : s.S.Distinct) (n inbox z) :
    dealerRound h A s l n inbox z = dealerRound h' A s l n inbox z := by
  have e1 : s.S.E₁ ≠ s.party 0 := hd.1.symm
  have e2 : s.S.E₂ ≠ s.party 0 := hd.2.1.symm
  have p1 : s.party 1 = s.S.E₁ := rfl
  have p2 : s.party 2 = s.S.E₂ := rfl
  have c1 : across 1 = 2 := rfl
  have c2 : across 2 = 1 := rfl
  have k1 : (KeyName.seed s.S.E₁).HeldBy (s.party 0) := e1
  have k2 : (KeyName.seed s.S.E₂).HeldBy (s.party 0) := e2
  have d1 (V) := a.draw (.salt (.seed s.S.E₁) V) k1
  have d2 (V) := a.draw (.etaKey (s.party 1) V) k1
  have d3 (V) := a.draw (.etaKey (s.party 2) V) k2
  unfold dealerRound
  simp only [p1, p2, c1, c2, half₁_eq a e2, dealt₂_eq a e1 e2, a.ro, d1, d2, d3, prove_eq a k2 k1, verifyOne_eq a k1,
    verifyOne_eq a k2, a.deal rfl _ e1 _ e2, a.deal rfl _ e2 _ e1]

theorem first_eq (a : Agree h h' A s l 1) (hd : s.S.Distinct) (g n inbox z)
    (hin : (inbox 2).isSome → n ≠ s.C.E + 6) :
    evaluatorRound h A s l g 1 n inbox z = evaluatorRound h' A s l g 1 n inbox z := by
  have e2 : s.S.E₂ ≠ s.party 1 := hd.2.2.symm
  have p2 : s.party 2 = s.S.E₂ := rfl
  have c1 : across 1 = 2 := rfl
  have n12 : ((1 : Place) = 2) = False := by decide
  have k2 : (KeyName.seed s.S.E₂).HeldBy (s.party 1) := e2
  have kp : (KeyName.pair s(s.S.E₁, s.S.E₂)).HeldBy (s.party 1) := Sym2.mem_mk_left _ _
  have d1 (V) := a.draw (.salt (.pair s(s.S.E₁, s.S.E₂)) V) kp
  have d3 (V) := a.draw (.etaKey (s.party (across 1)) V) k2
  unfold evaluatorRound
  rw [a.ro]
  simp only [p2, c1, n12, if_true, if_false, half₁_eq a e2, public_eq a (.inl rfl), a.unmask, a.settle, d1, d3,
    prove_eq a k2 kp, verifyOne_eq a k2, verifyTwo_eq a kp, a.seven rfl, a.nine rfl, proverView_eq]
  rcases hi : inbox 2 with _ | m
  · simp only []
  · have := hin (by simp [hi])
    cases m <;> simp only [need, this, if_false, fail_bind]

theorem second_eq (a : Agree h h' A s l 2) (hd : s.S.Distinct) (g n inbox z)
    (hin : (inbox 1).isSome → n ≠ s.C.E + 5 ∧ n ≠ s.C.E + 7) :
    evaluatorRound h A s l g 2 n inbox z = evaluatorRound h' A s l g 2 n inbox z := by
  have e1 : s.S.E₁ ≠ s.party 2 := hd.2.2
  have p1 : s.party 1 = s.S.E₁ := rfl
  have c2 : across 2 = 1 := rfl
  have n21 : ((2 : Place) = 1) = False := by decide
  have k1 : (KeyName.seed s.S.E₁).HeldBy (s.party 2) := e1
  have kp : (KeyName.pair s(s.S.E₁, s.S.E₂)).HeldBy (s.party 2) := Sym2.mem_mk_right _ _
  have d1 (V) := a.draw (.salt (.pair s(s.S.E₁, s.S.E₂)) V) kp
  have d2 (V) := a.draw (.salt (.seed s.S.E₁) V) k1
  have d3 (V) := a.draw (.etaKey (s.party (across 2)) V) k1
  unfold evaluatorRound
  rw [a.ro]
  simp only [p1, c2, n21, if_true, if_false, half₂_eq a e1, public_eq a (.inr rfl), a.unmask, a.settle, d1, d2, d3,
    prove_eq a k1 kp, verifyTwo_eq a k1, verifyTwo_eq a kp, a.six rfl, a.eight rfl, proverView_eq]
  rcases hi : inbox 1 with _ | m
  · simp only []
  · have := hin (by simp [hi])
    cases m <;> simp only [need, this.1, this.2, false_and, if_false, fail_bind]
end Stateless.Held
