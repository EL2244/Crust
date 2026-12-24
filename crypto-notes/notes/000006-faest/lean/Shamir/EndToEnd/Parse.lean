import Shamir.EndToEnd.Defs
import Rep3.EndToEnd.Batch
/-! Reading what presigning opens, and what it reads from a signer's input. -/
namespace Faest.Shamir.E2E.Parse
open Rep3 (withHash element commitmentBits voleHashBits)
open Rep3.E2E (readPub slice)
open Rep3.E2E.Parse (At Shaped shaped comLength each_length length_flatMap voleHash_length readPub_of Fits)
open List (range)
variable {G : Group} (R : Presigning G)

theorem presig_shaped (j) : Shaped R.H R.pk (R.ivpre j) (R.presig j).pub := shaped ..

theorem at_check : At R.opened (128 * R.batch.size) (toBits R.keyCheck.val) :=
  ((At.right (At.refl R.opened) (each_length fun _ => toBits_length _)).cast (Nat.zero_add _)).left

theorem at_stages (h : R.keyCheck = 0) :
    At R.opened (128 * R.batch.size + G.C.P.lam) ((range R.batch.size).flatMap fun j => commitmentBits (R.presig j).pub) ∧
    At R.opened (128 * R.batch.size + G.C.P.lam + comLength G.C * R.batch.size)
      ((range R.batch.size).flatMap fun j => voleHashBits (R.presig j).pub) := by
  have a := ((At.right (At.refl R.opened) (each_length fun _ => toBits_length _)).cast (Nat.zero_add _)).right (toBits_length _)
  rw [ite_eq_right (not_not_intro h)] at a
  exact ⟨a.left, (a.right (each_length fun j => (presig_shaped R j).length)).left⟩

theorem readPub_opened {j} (hj : j < R.batch.size) :
    readPub G.C R.H R.pk R.batch.size R.opened j = if R.keyCheck = 0 then some (R.presig j).pub else none := by
  split
  next h =>
    have ⟨a, b⟩ := at_stages R h
    exact readPub_of (presig_shaped R j) ((at_check R).slice.trans (congrArg GF.val h))
      ((At.each (f := fun j => toBits (R.ivpre j)) (At.refl R.opened).left (fun _ => toBits_length _) hj).cast (Nat.zero_add _))
      (a.each (fun j => (presig_shaped R j).length) hj) (b.each (fun _ => voleHash_length _) hj)
  next h => exact ite_eq_left fun e => h (GF.ext ((at_check R).slice.symm.trans e))

/-! ## The inputs -/

theorem standard {D : Scenario} (h : D.Standard) : D.G.C.P.lam = 128 ∧ Fits D.G.C := by
  obtain ⟨⟨s, T, b, e, h⟩, -⟩ := h
  rw [e]
  exact ⟨h, (fun s => by cases s <;> decide +kernel : ∀ s : ParamSet, Static.Sketch.width s.params ≤ 2 * s.params.L - 2) s⟩

theorem fits_le (h : Fits G.C) (b : Batch G) : b.treeWidth ≤ 2 * G.C.P.L - 2 := by
  unfold Batch.treeWidth; split; exact h; exact Nat.le_refl _

theorem entries_length (b : Batch G) : (ticketEntries b).length = 7 + 3 * b.signers.length := by
  rw [ticketEntries, List.length_append, length_flatMap (k := 3) fun _ => rfl]; rfl
theorem ticketPart_length (b : Batch G) (s : G.Ticket) : (ticketPart b s).length = 7 + 3 * b.signers.length := by
  rw [ticketPart, List.length_map, entries_length]
theorem treePart_length (h : Fits G.C) (b : Batch G) (v : G.Nodes) : (treePart b v).length = b.treeWidth := by
  rw [treePart, List.length_take, Vector.length_toList]; exact Nat.min_eq_left (fits_le h b)
theorem parts_length (h : Fits G.C) (b : Batch G) (s : G.Ticket) (v) : (ticketPart b s ++ treePart b v).length = b.width := by
  rw [List.length_append, ticketPart_length, treePart_length h]; rfl

theorem element_bitsK {C : Ctx} {n} (l : List C.K) (hn : C.P.lam * l.length ≤ n) (j) : element C (ofBits n (bitsK l)) j = l.getD j 0 := by
  rw [← Rep3.E2E.Parse.element_bitsK l rfl j]
  have len : (bitsK l).length = C.P.lam * l.length := by rw [bitsK_length, Nat.mul_comm]
  refine congrArg GF.mk (bv_ext fun i hi => ?_)
  simp only [BitVec.getLsbD_extractLsb', getLsbD_ofBits, List.getD_eq_getElem?_getD]
  by_cases h : C.P.lam * j + i < C.P.lam * l.length
  · simp [h, show C.P.lam * j + i < n by omega]
  · rw [List.getElem?_eq_none (by omega)]; simp

theorem inputAt_lt (b : Batch G) {j c} (hj : j < b.size) (hc : c < 10 + b.width) : b.inputAt j + c < b.inputAt b.size := by
  have := Nat.mul_le_mul_left (10 + b.width) (show j + 1 ≤ b.size from hj)
  rw [Nat.mul_succ] at this
  unfold Batch.inputAt; omega

theorem block_le (b : Batch G) {i} (hi : i ∈ b.signers) : b.blockAt i + b.inputAt b.size ≤ b.signers.length * b.inputAt b.size := by
  have := Nat.mul_le_mul_right (b.inputAt b.size) (show b.signers.idxOf i + 1 ≤ b.signers.length from List.idxOf_lt_length_iff.2 hi)
  rwa [Nat.succ_mul] at this

/-- Within its block, the input of the program is that of the signer. -/
theorem block_read (H pk z) (b : Batch G) (X : G.Party → Input) {i} (hi : i ∈ b.signers) {c} (hc : c < b.inputAt b.size) :
    element G.C ((b.roles z).inputs (presignProgram H pk b) X 0) (b.blockAt i + c) =
      element G.C (ofBits ((presignProgram H pk b).inputs 0) (X i 0)) (b.blockAt i + c) := by
  refine congrArg GF.mk (bv_ext fun k hk => ?_)
  have e : (G.C.P.lam * (b.blockAt i + c) + k) / (G.C.P.lam * b.inputAt b.size) = b.signers.idxOf i := by
    have h1 := Nat.mul_le_mul_left G.C.P.lam (show c + 1 ≤ b.inputAt b.size from hc)
    rw [Nat.mul_succ] at h1
    rw [Batch.blockAt, Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc, Nat.mul_comm (b.signers.idxOf i), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  simp only [BitVec.getLsbD_extractLsb', getLsbD_ofBits, Roles.inputs, getLsbD_bvOfFn, Batch.roles, e]
  simp [List.idxOf_lt_length_iff.2 hi]

/-- In session j, signer i has input the parts of c that the batch uses. -/
structure Holds (j : Nat) (i : G.Party) (c : G.Coins) : Prop where
  δ : ∀ n (h : n < 9), R.δ j i n = c.δ[n]
  β : R.β j i = c.β
  pad : ∀ n, n < R.batch.width → R.pad j i n = (ticketPart R.batch c.s ++ treePart R.batch c.pad).getD n 0

theorem signerInput_read (hf : Fits G.C) {i share} {c : Nat → G.Coins} (hi : i ∈ R.batch.signers)
    (h : ∀ n, n < R.batch.inputAt R.batch.size → R.input i n = element G.C (ofBits ((presignProgram R.H R.pk R.batch).inputs 0)
      (signerInput R.batch i share ((range R.batch.size).map c) 0)) (R.batch.blockAt i + n)) :
    (i ∈ R.batch.first.toList → ∀ n (h : n < 3), R.input i n = share[n]) ∧ ∀ j, j < R.batch.size → Holds R j i (c j) := by
  have l1 : (if i ∈ R.batch.first.toList then share.toList else [0, 0, 0]).length = 3 := by split <;> simp
  have l2 (j) : ((c j).δ.toList ++ (c j).β :: (ticketPart R.batch (c j).s ++ treePart R.batch (c j).pad)).length = 10 + R.batch.width := by
    rw [List.length_append, List.length_cons, parts_length hf, Vector.length_toList]; omega
  rw [signerInput, ite_eq_right (by simp [hi]), List.flatMap_map] at h
  have len := (List.length_append.trans (congr (congrArg _ l1) (each_length (m := R.batch.size) l2)))
  replace h := fun n hn => ((h n hn).trans (element_bitsK _ (by
    rw [List.length_append, List.length_replicate, len]
    exact Nat.mul_le_mul_left _ (block_le R.batch hi)) _)).trans
      ((((At.refl _).right List.length_replicate).cast (Nat.zero_add _)).getD 0 (by rw [len]; exact hn))
  refine ⟨fun f n hn => ?_, fun j hj => ?_⟩
  · rw [h n (by unfold Batch.inputAt; omega), ite_eq_left f, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hn)]; simp [hn]
  have a : At _ (R.batch.inputAt j) _ := (((At.refl _).right l1).cast (Nat.zero_add _)).each l2 hj
  have b := a.right Vector.length_toList
  refine ⟨fun n hn => (h _ (inputAt_lt _ hj (by omega))).trans ((a.left.getD 0 (by simpa using hn)).trans (by simp [hn])),
    (h _ (inputAt_lt _ hj (by omega))).trans (b.getD (c := 0) 0 (Nat.succ_pos _)), fun n hn => (h _ (inputAt_lt _ hj (by omega))).trans ?_⟩
  rw [← Nat.add_assoc]
  exact (At.right (x := [_]) (k := 1) b rfl).getD 0 (Nat.lt_of_lt_of_eq hn (parts_length hf R.batch (c j).s (c j).pad).symm)

end Faest.Shamir.E2E.Parse
