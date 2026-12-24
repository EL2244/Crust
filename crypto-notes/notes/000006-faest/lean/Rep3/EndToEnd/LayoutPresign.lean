import Rep3.Spec.Layouts
import Rep3.EndToEnd.Parse
import Potluck.Threshold.Lagrange
import Faest.Proof.GFIrred
/-! The printed order of the openings, and weighted key shares. -/
namespace Faest.Rep3.E2E.Relayout
open List (range)
set_option maxHeartbeats 50000
variable {C : Ctx}

theorem exchange_append {m n} {x y : Bits} (z) (hx : x.length = m) (hy : y.length = n) : exchange m n (x ++ (y ++ z)) = y ++ (x ++ z) := by
  rw [exchange, List.drop_left' hx, List.take_left' hx, List.drop_left' hy, List.take_left' hy]

theorem reorder (b : Batch) {x : Bits} (hx : x.length = 128 * b.size) (v : C.K) (z : Bits) :
    (printedLayout C b).write (x ++ (toBits v.val ++ if v ≠ 0 then [] else z)) = (toBits v.val ++ if v ≠ 0 then [] else x ++ z) ∧
    (printedLayout C b).read (toBits v.val ++ if v ≠ 0 then [] else x ++ z) =
      if v = 0 then some (x ++ (toBits v.val ++ if v ≠ 0 then [] else z)) else none := by
  have zero : v.val = 0 ↔ v = 0 := ⟨congrArg GF.mk, congrArg GF.val⟩
  simp only [printedLayout, slice, List.drop_left' hx, ofBits_toBits_append, zero, ne_eq, ite_not]
  by_cases e : v = 0
  · simp only [ite_eq_left e, exchange_append z hx (toBits_length _), exchange_append z (toBits_length _) hx, and_self]
  · simp only [ite_eq_right e, List.append_nil, and_self]

theorem printed (R : Presigning C) : (printedLayout C R.batch).write R.opened = printedOpened R ∧
    (printedLayout C R.batch).read (printedOpened R) = if R.keyCheck = 0 then some R.opened else none := by
  unfold Presigning.opened printedOpened
  exact reorder R.batch (Parse.each_length fun _ => toBits_length _) R.keyCheck _

theorem printed_back (R : Presigning C) (v) (h : (printedLayout C R.batch).read ((printedLayout C R.batch).write R.opened) = some v) :
    v = R.opened := by
  rw [(printed R).1, (printed R).2] at h
  exact (Option.some.inj (Option.ite_none_right_eq_some.1 h).2).symm

theorem weight_cancel (lam : C.P.lam = 128) (l i) (x : C.K) :
    (trio C).weight l i * (((trio C).weight l i).inverse * x) = x ∧ ((trio C).weight l i).inverse * ((trio C).weight l i * x) = x := by
  have : GF.IsField C.P.lam := lam ▸ isField128
  have pts : ∀ m, m = 128 → ∀ i j : Fin 3, (⟨.ofNat m (j.val + 1)⟩ : GF m) ≠ 0 ∧
      (j ≠ i → (⟨.ofNat m (j.val + 1)⟩ : GF m) + ⟨.ofNat m (i.val + 1)⟩ ≠ 0) := by rintro _ rfl; decide +kernel
  have step : ∀ a b c d : C.K, a ≠ 0 → b * c = 1 → d ≠ 0 → a * c * d ≠ 0 := by clear pts lam; grind
  have ne : (trio C).weight l i ≠ 0 := by
    unfold Group.weight GF.prodOver
    induction List.finRange (trio C).n with
    | nil => exact (pts _ lam 0 0).1
    | cons j js ih =>
      simp only [List.foldr_cons]; split
      next c => exact step _ _ _ _ (pts _ lam i j).1 (GF.mul_inverse ((pts _ lam i j).2 c.2)) ih
      next => rwa [GF.one_mul]
  rw [← GF.mul_assoc, ← GF.mul_assoc, GF.mul_comm (GF.inverse _), GF.mul_inverse ne, GF.one_mul]
  exact ⟨rfl, rfl⟩

theorem element_on (n f x c) : element C (ofBits (C.P.lam * n) (onElements C n f x)) c =
    if c < n then f (element C (ofBits (C.P.lam * n) x)) c else 0 := by
  rw [onElements, Parse.element_bitsK _ (by simp)]
  by_cases h : c < n <;> simp [h]

theorem element_ext (pos : 0 < C.P.lam) {n} {x y : BitVec (C.P.lam * n)} (h : ∀ c, c < n → element C x c = element C y c) : x = y :=
  bv_ext fun i hi => by
    have := congrArg (·.val.getLsbD (i % C.P.lam)) (h (i / C.P.lam) (Nat.div_lt_of_lt_mul hi))
    simpa only [element, BitVec.getLsbD_extractLsb', Nat.mod_lt i pos, decide_true, Bool.true_and, Nat.div_add_mod] using this

theorem first_inputs (H pk) {b : Batch} {i} (h : i ∈ b.first.toList) :
    (presignProgram C H pk b).inputs i = C.P.lam * (3 + sessionElements C b) := by
  have all : ∀ a : Option Party, ∀ i ∈ (Batch.mk a 0 false false false).first.toList, i ∈ (Batch.mk a 0 false false false).signers :=
    Option.forall.2 (by decide)
  simp only [presignProgram, show i ∈ b.signers from all b.absent i h, Batch.inputAt, h, ite_true, sessionElements]

theorem element_get (H pk) (b : Batch) (i x) : element C (ofBits ((presignProgram C H pk b).inputs i) ((weightedLayout C b).get i x)) =
    if i ∈ b.first.toList then unweigh C b i (element C (ofBits ((presignProgram C H pk b).inputs i) x))
    else element C (ofBits ((presignProgram C H pk b).inputs i) x) := by
  simp only [weightedLayout]; split
  next h =>
    rw [first_inputs H pk h]; funext c
    rw [element_on]; split
    · rfl
    · rw [unweigh, ite_eq_right (by omega), ite_eq_right ‹_›]
  next => rfl

end Relayout
open Relayout
attribute [local irreducible] Presigning.opened printedOpened

theorem printedOrder : PrintedOrder := fun C =>
  ⟨fun H pk b => ⟨rfl, fun _ _ => rfl, fun _ coins => (congrArg _ (BitVec.setWidth_eq coins)).trans
      (congrArg (Output.mk · fun _ => []) (Relayout.printed ⟨H, pk, b, _, _⟩).1.symm), fun _ _ => printed_back (C := C) ⟨H, pk, b, _, _⟩⟩,
    fun R => (Relayout.printed R).2⟩

theorem weightedShares : WeightedShares := by
  intro C H pk b lam
  refine ⟨⟨rfl, fun i x => ?_, fun x coins => (congrArg _ (BitVec.setWidth_eq coins)).trans ?_, fun _ _ _ e => (Option.some.inj e).symm⟩,
    fun input coin => ?_⟩
  · by_cases h : i ∈ b.first.toList <;> simp only [weightedLayout, h, ite_true, ite_false]
    rw [first_inputs H pk h]
    refine element_ext (by omega) fun c hc => ?_
    rw [element_on, ite_eq_left hc, unweigh, ite_eq_left hc]
    split
    · rw [element_on, ite_eq_left (by omega), weigh, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact (weight_cancel lam _ _ _).2
    · rw [element_on, ite_eq_left (by omega), weigh, ite_eq_left (by omega), Nat.sub_add_cancel (by omega)]
  · exact congrArg (fun y => Output.mk (Presigning.opened ⟨H, pk, b, y, element C coins⟩) fun _ => [])
      (funext fun i => (element_get H pk b i (x i)).symm)
  · refine congrArg Vector.ofFn (funext fun c => congrArg GF.sumOver (funext fun p => ?_))
    have h : b.first[p.val] ∈ b.first.toList := by simp
    simp only [weightedRun, Fin.getElem_fin, Vector.getElem_ofFn, h, ite_true, unweigh, c.isLt]
    exact (weight_cancel lam _ _ _).1

end Faest.Rep3.E2E
