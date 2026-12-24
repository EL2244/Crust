import GyreHelped.Links.Proof.Follow.KeygenSpot
/-! # The code of a step of key generation, case by case -/
noncomputable section
namespace GyreHelped.Links.Keygen
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} {s : State p L} {n : ℕ} {x : Proc p L 1} {j : Fin p.M}
  {sees : Role p → Prop} {E : Rho → Mat} {sl : Key.Slots L}

/-- The runs that count after a step. -/
def bornAfter {α} (st : Step p) (c : Plan 1 Fq α) (x : Proc p L 1) (born : List (Run p)) : List (Run p) :=
  if st = .send ∧ (∃ v c', c = .sealed v c') ∧ x.core.halted = false then
    (if x.core.run ∈ born then born else born ++ [x.core.run]) else born
theorem stepProc_last {k α} {m node echo sent} {c : Plan k Fq α} {st : Step p} {y : Proc p L k} (last last' : List (List Fq))
    (h : st = .echo → (∃ c', c = .echo c') → last = last') :
    stepProc (κ := κ) sees m j node echo sent last c st y = stepProc sees m j node echo sent last' c st y := by
  cases st
  case echo =>
    cases c
    case echo => rw [h rfl ⟨_, rfl⟩]
    all_goals rfl
  all_goals cases c <;> rfl
theorem code_plain (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) (st : Step p)
    (h : ∀ o, st = .echo → x.keyAt E sl x.core.view ≠ .echo (.pass o)) :
    procStep (κ := κ) sees E sl (.inr n) st s =
      (fun y => (y.1, { s with keys := s.keys.set n y.2, born := bornAfter st (x.keyAt E sl x.core.view) x s.born })) <$>
        stepProc sees (.inr n) j .keyNext (echoText x) (sentOf sl j x) [] (x.keyAt E sl x.core.view) st x := by
  simp only [procStep, hx, hp, bornAfter]
  generalize x.keyAt E sl x.core.view = c at h
  cases st
  case send =>
    cases c
    case sealed v k =>
      have e : ∃ v' c', Plan.sealed v k = .sealed v' c' := ⟨_, _, rfl⟩
      by_cases a : x.core.halted = true
      · simp only [a, true_or, if_true, Bool.true_eq_false, and_false, if_false]; rfl
      · by_cases b : x.core.run ∈ s.born
        · simp only [b, or_true, if_true, ite_self]; rfl
        · simp only [a, b, e, or_self, if_false, Bool.false_eq_true, and_self, if_true]; rfl
    all_goals (simp only [reduceCtorEq, exists_false, false_and, and_false, if_false]; rfl)
  case echo =>
    cases c
    case echo k =>
      cases k
      case pass o => exact (h o rfl rfl).elim
      all_goals (simp only [reduceCtorEq, false_and, if_false]; rfl)
    all_goals (simp only [reduceCtorEq, false_and, if_false]; rfl)
  all_goals (simp only [reduceCtorEq, false_and, if_false]; rfl)
/-- The MACs of the last echo, with those to the holders. -/
def lastTags (j : Fin p.M) (r : Run p) (kid : Digest) (pk : Rho × Vec 6 Fq) (y : Sent p) (b : Role p) : Code p L κ Key :=
  match b with
  | .inr i => if p.settingA then pure 0 else tag r (.inl j) b (.toHolder r kid pk (y.1.headD []) (y.1.getD (i.val + 1) []))
  | .inl _ => pure (y.2 b)
theorem code_last (hx : s.keys[n]? = some x) (hp : x.core.party = .inl j) {o} (h : x.keyAt E sl x.core.view = .echo (.pass o)) :
    procStep (κ := κ) sees E sl (.inr n) .echo s = if x.core.halted then pure (([], 0), s) else (do
      let kid ← hash (.kid x.core.run x.dg (o.rho, o.t))
      signal (.kid j x.core.run kid x.core.view)
      let y ← stepProc sees (.inr n) j .keyNext (.kid x.core.run kid) (sentOf sl j x)
        (if p.settingA then [] else x.core.toHolders sl x.table o) (.echo (.pass o)) .echo { x with kid := some kid }
      let τ' ← eachOf (lastTags j x.core.run kid (o.rho, o.t) y.1)
      pure ((y.1.1, τ'), { s with keys := s.keys.set n y.2 })) := by
  simp only [procStep, hx, hp, h]
  rfl
theorem code_holder (hx : s.keys[n]? = some x) {i} (hp : x.core.party = .inr i) (st : Step p) :
    procStep (κ := κ) sees E sl (.inr n) st s = if st = .deal ∧ x.core.dealNamed = [] ∧ x.core.halted = false then do
      let y ← prepare sees x true
      let v ← signal (.values (.inr n) .deal (y.core.dealNamed.getLastD 0) ((List.finRange p.M).map (formsSent sl y.table y.core)))
      pure ((v, 0), { s with keys := s.keys.set n y })
    else pure (([], 0), s) := by
  simp only [procStep, hx, hp]
  cases st <;> simp only [true_and, reduceCtorEq, false_and, if_false]
theorem code_none (hx : s.keys[n]? = none) (st : Step p) : procStep (κ := κ) sees E sl (.inr n) st s = pure (([], 0), s) := by
  simp only [procStep, hx]
end GyreHelped.Links.Keygen
