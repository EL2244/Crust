import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.KeyShareMath
import Refine.MoulinMajorityFull.Stock.Proof.Consent
import Refine.MoulinMajorityFull.Stock.Witness.Control
/-! # A world in which a valid signature is no forgery

The world is written by hand. Both honest hosts of a committee of three hold a share of the zero key, approve the empty
message, start a batch and open a session on the message. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Excused
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority TopWitness

/-- The bytes of the committee of three. -/
def members3 : Bytes := committeeOf (keysOf seed0)
/-- A disk that holds a share of the zero key. -/
def stored (g : Tables) : Dig → Option Bytes := bad.disk g (members3, true)
/-- The parts of the task of a batch among the three parties. -/
def taskParts (g : Tables) : List Bytes := [[], [2], [], hashOf g members3, [3, 1, 2, 3], List.replicate 64 0]
/-- Both honest hosts approve the empty message and start the batch. -/
def before (g : Tables) (f d : Bytes) : List (Logged big) :=
  [⟨j2, 1, [], .start d, .started (some (1, 0)) (some []), stored g⟩, ⟨j1, 0, [], .start d, .started (some (0, 0)) (some []), stored g⟩,
   ⟨j2, 1, [], .approve f [] [], .word true, stored g⟩, ⟨j1, 0, [], .approve f [] [], .word true, stored g⟩]
/-- The opening of a session at the first honest host. -/
def firstOpening (g : Tables) (o : Bytes) : Logged big := ⟨j1, 0, [], .openSigning (0, 0) o, .started (some (0, 1)) (some []), stored g⟩
/-- The opening of a session at the second honest host. -/
def secondOpening (g : Tables) (o : Bytes) : Logged big := ⟨j2, 1, [], .openSigning (1, 0) o, .started (some (1, 1)) (some []), stored g⟩
/-- The world after these six calls. -/
def world (g : Tables) (f d o : Bytes) : World bad g :=
  { pk := keysOf seed0, seeds := seed0, committees := [(0, members3)], disk := fun _ => stored g, log := secondOpening g o :: firstOpening g o :: before g f d }
variable (g : Tables) (f d o : Bytes) (rep : Approvals.Report) (hf : fileReport f = some rep) (hn : rep.name = List.replicate 64 0)
  (hd : decodeParts d = some (taskParts g)) (ho : openingOf o = formatted [] [])
include hf hn hd in
theorem ledger_before : (ledgerOf g (before g f d)).runs = [(j2, 1, (1, 0), d), (j1, 0, (0, 0), d)] ∧
    (ledgerOf g (before g f d)).approved = [(j2, 1, List.replicate 64 0, formatted [] []), (j1, 0, List.replicate 64 0, formatted [] [])] := by
  simp [before, ledgerOf, Ledger.step, Ledger.files, hf, hd, hn, taskParts]
include hf hn hd in
theorem ledger_between : (ledgerOf g (firstOpening g o :: before g f d)).runs = [(j2, 1, (1, 0), d), (j1, 0, (0, 0), d)] ∧
    (ledgerOf g (firstOpening g o :: before g f d)).approved = [(j2, 1, List.replicate 64 0, formatted [] []), (j1, 0, List.replicate 64 0, formatted [] [])] := by
  obtain ⟨a, b⟩ := ledger_before g f d rep hf hn hd
  rw [ledgerOf_cons, ← a, ← b]
  generalize ledgerOf g (before g f d) = L
  simp only [Ledger.step, firstOpening]
  split
  · have k (c : Prop) (I : Decidable c) (A B : Ledger big) (h1 : A.runs = B.runs) (h2 : A.approved = B.approved) :
        (@ite _ c I A B).runs = B.runs ∧ (@ite _ c I A B).approved = B.approved := by split_ifs <;> simp [*]
    exact k _ _ _ (L.files _) rfl rfl
  · exact ⟨rfl, rfl⟩
theorem holds (h : Party big) : (world g f d o).HoldsShare kitB h (g.hashOf "cohort" [members3]) (rec0 members3).clear :=
  ⟨rfl, by rw [clear_committee]; rfl, (rec0 members3).bytes g, rfl, by rw [clear_called]; exact rec0_read g members3 (committee_form g seed0 seed0_ne)⟩
include hd in
theorem signs (i : Party big) : (world g f d o).SignsIn d i ↔ i ∈ (Finset.univ : Finset (Party big)) := by
  refine ⟨fun _ => Finset.mem_univ _, fun _ => ⟨taskParts g, hd, (0, members3), List.mem_cons_self .., rfl, rfl, ?_⟩⟩
  have : (taskParts g).getD 1 [] ≠ [4] := by simp [taskParts]
  rw [if_neg this]
  show (Fin.ofNat 256 (i.val + 1)) ∈ ([1, 2, 3] : List (Fin 256))
  have all : ∀ i : Fin 3, (Fin.ofNat 256 (i.val + 1)) ∈ ([1, 2, 3] : List (Fin 256)) := by decide
  exact all i
theorem apart : j1 ≠ j2 := by decide
include hf hn hd ho in
/-- Consented holds at this world. -/
theorem consented : Consented kitB (world g f d o) (rec0 members3).clear (formatted [] []) := by
  have all : big.members 0 = Finset.univ := by rw [big_on]; rfl
  have cl : (rec0 members3).clear.called = List.replicate 64 0 := by rw [clear_called]; rfl
  refine ⟨0, Finset.univ, by rw [all], ⟨j1, Finset.mem_univ _⟩, (Fintype.card_fin 3).ge, fun j hj => ⟨_, rfl, rfl, ?_⟩⟩
  have hj' : j = j1 ∨ j = j2 := by
    have : j ∉ big.corrupt := (Finset.mem_sdiff.1 hj).2
    revert this; revert j; intro j _
    have : ∀ j : Fin 3, j ∉ ({0} : Finset (Fin 3)) → j = 1 ∨ j = 2 := by decide
    exact this j
  obtain ⟨a1, b1⟩ := ledger_before g f d rep hf hn hd
  obtain ⟨a2, b2⟩ := ledger_between g f d o rep hf hn hd
  rcases hj' with rfl | rfl
  · refine ⟨[secondOpening g o], firstOpening g o, before g f d, (0, 0), o, d, _, rfl, rfl, rfl, ho, ⟨_, _, rfl⟩, ?_, signs g f d o hd, holds g f d o _,
      ⟨taskParts g, hd, rfl, cl⟩, ?_⟩
    · rw [a1]; simp [firstOpening, kitB, apart, apart.symm]
    · rw [b1, cl]; exact .tail _ (.head _)
  · refine ⟨[], secondOpening g o, firstOpening g o :: before g f d, (1, 0), o, d, _, rfl, rfl, rfl, ho, ⟨_, _, rfl⟩, ?_, signs g f d o hd, holds g f d o _,
      ⟨taskParts g, hd, rfl, cl⟩, ?_⟩
    · rw [a2]; simp [secondOpening, kitB]
    · rw [b2, cl]; exact .head _
/-- The zero signature is valid there, and the approvals are not too few. -/
theorem excused (hg : ∀ y ∈ read4, g.H y = fun _ => 0) :
    Valid kitB g ⟨j1, g.hashOf "cohort" [members3], [], [], zeroSignature⟩ (world g f d o) (rec0 members3).clear ∧
    ¬ Underapproved kitB (world g f d o) (rec0 members3).clear [] [] := by
  refine ⟨⟨holds g f d o _, zero_accepts g hg _ (by simp only [Saved.clear, rec0]) (by simp only [Saved.clear, rec0])⟩, fun hu => ?_⟩
  have all : big.members 0 = Finset.univ := by rw [big_on]; rfl
  have := hu 0 (by rw [all]; exact ⟨j1, Finset.mem_univ _⟩) ⟨j1, _, _, holds g f d o _, rfl, rfl, (0, members3), List.mem_cons_self .., rfl, rfl⟩
  have two : ({j1, j2} : Finset (Party big)) ⊆
      Finset.filter (fun i => Approved (world g f d o) (kitB.host i) [] []) (big.members 0 \ big.corrupt) := by
    intro i hi
    rw [all]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, j1_honest⟩,
        _, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), rfl, rfl, f, rfl⟩
    · obtain rfl := Finset.mem_singleton.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
        fun h => absurd (congrArg Fin.val (Finset.mem_singleton.1 h)) (by simp [j2])⟩,
        _, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), rfl, rfl, f, rfl⟩
  have c := Finset.card_le_card two
  rw [Finset.card_pair (by decide)] at c
  have one : 1 ≤ (big.members 0 ∩ big.corrupt).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_inter.2 ⟨by rw [all]; exact Finset.mem_univ _, Finset.mem_singleton_self _⟩⟩
  rw [show big.threshold 0 = 3 from rfl] at this
  exact absurd (lt_of_le_of_lt (Nat.add_le_add (by convert c <;> rfl) one) this) (by decide : ¬ 2 + 1 < 3)
theorem short (l : List Bytes) (h : ∀ p ∈ l, p.length ≤ 2 ^ 20) (n : l.length ≤ 8) : (encode l).length < 2 ^ 64 := by
  have h2 : (2 : ℕ) ^ 20 < 2 ^ 2037 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  have hs : (l.map fun p => 256 + p.length).sum ≤ (l.map fun p => 256 + p.length).length • (256 + 2 ^ 20) :=
    List.sum_le_card_nsmul _ _ fun x hx => by obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx; have := h p hp'; omega
  rw [List.length_map, smul_eq_mul] at hs
  have := (Byte.encode_length_le l fun p hp => lt_of_le_of_lt (h p hp) h2).trans hs
  have : l.length * (256 + 2 ^ 20) ≤ 8 * (256 + 2 ^ 20) := Nat.mul_le_mul_right _ n
  omega
/-- The premises on the bytes can be met. -/
theorem met : ∃ f d o rep, fileReport f = some rep ∧ rep.name = List.replicate 64 0 ∧ decodeParts d = some (taskParts g) ∧
    openingOf o = formatted [] [] := by
  have fits := rec0_fits members3 (committee_form g seed0 seed0_ne)
  have rd := Saved.report_reads (X := g) fits
  have len := report_length rd
  refine ⟨encode [[], ((rec0 members3).report g).write, []], encode (taskParts g), encode [[], [], formatted [] []], (rec0 members3).report g, ?_, rfl,
    _root_.Refine.MoulinMajorityFull.Code.decodeParts_encode (short _ (by simp [taskParts, hashOf, Tables.hashed]) (by simp [taskParts])), ?_⟩
  · rw [fileReport, fileParts, _root_.Refine.MoulinMajorityFull.Code.decodeParts_encode (short _ (by simp; omega) (by simp))]
    exact reportIn_eq_some.2 ⟨rd, rfl⟩
  · rw [openingOf, _root_.Refine.MoulinMajorityFull.Code.decodeParts_encode (short _ (by simp [formatted]) (by simp))]; rfl
/-- Tables whose H is zero at each input. -/
theorem some_tables : ∃ g : Tables, ∀ y, g.H y = fun _ => 0 :=
  ⟨⟨fun f => (Fun.law f).support_nonempty.some, fun | .h _ => fun _ => 0 | z => z.law.support_nonempty.some, kem2, fun _ => true,
    0, fun _ => Classical.arbitrary _, 0, 0, 0⟩, fun _ => rfl⟩
end Excused
theorem consent_met : ConsentMet :=
  let ⟨g, hg⟩ := Excused.some_tables
  let ⟨f, d, o, rep, hf, hn, hd, ho⟩ := Excused.met g
  let ⟨valid, enough⟩ := Excused.excused g f d o fun y _ => hg y
  ⟨_, g, _, _, _, valid, Excused.consented g f d o rep hf hn hd ho, enough⟩
end Refine.MoulinMajorityFull.Stock
