import Gyre.Async.Proof.Fallback.Twin
open Gyre.Async.Both.Move
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def quiet : Pay P A → Bool
  | .mulVec .. | .proof .. | .proofEcho .. => false
  | _ => true
def still : Fact P A → Bool
  | .joined .. | .pts .. | .proved .. | .proofEchoed .. | .proofHeld .. | .endsOn .. | .took .. => false
  | .made _ _ y | .sent _ _ y | .got _ _ y => quiet y
  | _ => true

theorem mapIdx_inj {α β : Type} {f : ℕ → α → β} {l l' : List α} (h : l.mapIdx f = l'.mapIdx f)
    (hf : ∀ n, Function.Injective (f n)) : l = l' := by
  have hl : l.length = l'.length := by simpa using congrArg List.length h
  refine List.ext_getElem hl fun n h1 h2 => hf n ?_
  have := congrArg (·[n]?) h
  simpa [List.getElem?_mapIdx, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

namespace Move₂
variable (μ : Move₂ K A P) (x : Proc P A) (posn : Sid P A → ℕ)

theorem vec_length (s : Sid P A) (st : Step) (j k : ℕ) (xs : List A) : (μ.vec s st j k xs).length = xs.length := by
  unfold vec; split_ifs <;> simp
theorem vec_inj (s : Sid P A) (st : Step) (j k : ℕ) : Function.Injective (μ.vec s st j k) := fun xs ys h => by
  unfold vec at h
  split_ifs at h
  · exact mapIdx_inj h fun n _ _ e => add_right_cancel e
  · exact h
theorem entry_inj (s : Sid P A) (st : Step) (j k : ℕ) : Function.Injective (μ.entry s st j k) := by
  rintro ⟨xs, a⟩ ⟨ys, b⟩ h
  simp only [entry, Prod.mk.injEq] at h
  obtain rfl := μ.vec_inj s st j k h.1
  have h2 := h.2
  split_ifs at h2
  · rw [(Equiv.injective _) h2]
  · rw [h2]
theorem hashes_inj (s : Sid P A) (st : Step) (j : ℕ) : Function.Injective (μ.hashes s st j) :=
  fun _ _ h => mapIdx_inj h fun n => μ.entry_inj s st j (n + 1)
theorem proof_inj (s : Sid P A) (st : Step) (j : ℕ) : Function.Injective (μ.proof s st j) := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  simp only [proof, Proof.mk.injEq] at h
  obtain ⟨rfl, h, rfl, rfl⟩ := h
  rw [μ.hashes_inj s st j h]
theorem hashes_length (s : Sid P A) (st : Step) (j : ℕ) (hs : List (List A × ℕ)) :
    (μ.hashes s st j hs).length = hs.length := by simp [hashes]
theorem hashes_get (s : Sid P A) (st : Step) (j k : ℕ) (hs : List (List A × ℕ)) :
    (μ.hashes s st j hs)[k]? = hs[k]?.map (μ.entry s st j (k + 1)) := by simp [hashes, List.getElem?_mapIdx]
theorem proof_nil {s : Sid P A} {st : Step} {j : ℕ} {pf : Proof P A} (h : pf.hashes = []) : μ.proof s st j pf = pf := by
  cases pf; subst h; rfl
theorem entry_corrupt {s : Sid P A} {j : ℕ} (h : μ.hon s j = false) (st : Step) (k : ℕ) (y : List A × ℕ) :
    μ.entry s st j k y = y := by simp [entry, vec, h]
theorem proof_corrupt {s : Sid P A} {j : ℕ} (h : μ.hon s j = false) (st : Step) (pf : Proof P A) :
    μ.proof s st j pf = pf := by
  cases pf
  simp only [proof, hashes, μ.entry_corrupt h, Proof.mk.injEq, true_and, and_true]
  exact List.ext_getElem (by simp) fun n _ _ => by simp
theorem pay_quiet {y : Pay P A} (h : quiet y = true) (s : Sid P A) (j k : ℕ) : μ.pay s j k y = y := by
  cases y <;> first | rfl | simp [quiet] at h
theorem name_pay (s : Sid P A) (j k : ℕ) (y : Pay P A) : (μ.pay s j k y).name = y.name := by cases y <;> rfl
theorem dealerHd_pay (s : Sid P A) (j k : ℕ) (y : Pay P A) : (μ.pay s j k y).dealerHd = y.dealerHd := by
  cases y <;> rfl
theorem pay_inj (s : Sid P A) (j k : ℕ) : Function.Injective (μ.pay s j k) := by
  intro y z h
  cases y <;> cases z <;> simp only [pay, reduceCtorEq] at h <;> try first | rfl | exact h
  · simp only [Pay.mulVec.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (μ.entry_inj s _ j k (Prod.ext h1 h2))
    rfl
  · simp only [Pay.proof.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [μ.proof_inj _ _ _ h]
  · simp only [Pay.proofEcho.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    rw [μ.proof_inj _ _ _ h]
theorem fact_inj : Function.Injective (μ.fact posn) := by
  intro y z h
  cases y <;> cases z <;> simp only [fact, reduceCtorEq] at h <;> try exact h
  · simp only [Fact.joined.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    unfold share at h
    rw [mapIdx_inj h fun n a b e => Prod.ext (add_right_cancel (Prod.mk.inj e).1) (add_right_cancel (Prod.mk.inj e).2)]
  iterate 3
    simp only [Fact.made.injEq, Fact.sent.injEq, Fact.got.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [μ.pay_inj _ _ _ h]
  · simp only [Fact.pts.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    unfold pts at h
    rw [mapIdx_inj h fun n a b e => add_right_cancel e]
  iterate 4
    simp only [Fact.proved.injEq, Fact.proofEchoed.injEq, Fact.proofHeld.injEq, Fact.endsOn.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
    rw [μ.proof_inj _ _ _ h]
  · simp only [Fact.took.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, h1, h2⟩ := h
    rw [μ.proof_inj _ _ _ h1, μ.vec_inj _ _ _ _ h2]

theorem fact_plain {y : Fact P A} (h : still y = true) : μ.fact posn y = y := by
  cases y <;> first | rfl | (simp only [fact, μ.pay_quiet h]) | simp [still] at h

theorem find_proc {β : Type} (φ : Fact P A → Option β) (h : ∀ y, φ (μ.fact (position x) y) = φ y) :
    (μ.proc x).mem.findSome? φ = x.mem.findSome? φ := by
  simp only [proc, List.findSome?_map]
  exact congrArg (List.findSome? · x.mem) (funext h)

theorem up_proc : (μ.proc x).up = x.up := rfl
theorem heldDec_proc : (μ.proc x).heldDec = x.heldDec := by
  funext s k; exact μ.find_proc x _ fun y => by cases y <;> rfl
theorem joinedAt_proc (s : Sid P A) :
    (μ.proc x).joinedAt s = (x.joinedAt s).map fun y => (y.1, μ.share s y.1 y.2) := by
  simp only [Proc.joinedAt, proc, List.findSome?_map, List.map_findSome?]
  congr 1
  funext y
  cases y with
  | joined s' j sh => by_cases h : s' = s <;> simp [fact, h]
  | _ => rfl
theorem ptsOn_proc (s : Sid P A) (i : ℕ) (H : Header P A) :
    (μ.proc x).ptsOn s i H = (x.ptsOn s i H).map (μ.pts s i (position x s) H) := by
  simp only [Proc.ptsOn, proc, List.findSome?_map, List.map_findSome?]
  congr 1
  funext y
  cases y with
  | pts s' i' H' xs =>
    by_cases h : s' = s ∧ i' = i ∧ H' = H
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp [fact]
    · simp only [Function.comp_apply, fact, if_neg h, Option.map_none]
  | _ => rfl
theorem position_proc : position (μ.proc x) = position x := by
  funext s; simp only [position, joinedAt_proc, Option.map_map]; rfl

end Move₂

end Gyre.Async.Both
