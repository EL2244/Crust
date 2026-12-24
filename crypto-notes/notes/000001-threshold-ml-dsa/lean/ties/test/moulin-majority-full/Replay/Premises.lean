import Refine.MoulinMajorityFull.Proof.AbsTables
import Refine.MoulinMajorityFull.Proof.ClaimCarried
import Refine.MoulinMajorityFull.Proof.ClaimGame
import Refine.MoulinMajorityFull.Proof.ClaimSpec
import Refine.MoulinMajorityFull.Witness.Top.Prem
import Refine.MoulinMajorityFull.Witness.Top.Spec
import Replay.Streams
import Rust.MoulinMajorityFull.Models.Ring
import Rust.MoulinMajorityFull.Models.Types
import Moulin.Model.Functions
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Model.Bytes.Game
import MoulinMajority.Model.Bytes.Wire
import MoulinMajority.Model.Task
/-! The premises of the claims on the Signer at the class and tables of the run: three parties of which none is corrupt, each its own
host, with the ML-KEM that runs. Two clauses of OnBytes.Caps speak of chances over this ML-KEM and are not proved. -/
noncomputable section
namespace Replay
open Classical Finset MoulinMajority Refine.MoulinMajorityFull Common Rust Moulin

/-- The setup of the witnesses of the claims, with no corrupt party. -/
def honest : Setup := { TopWitness.big with corrupt := ∅ }
def kit : Kit honest := ⟨mlkem, id, 2 ^ 20⟩
theorem honest_ok : honest.Ok :=
  ⟨TopWitness.big_ok.1, fun ρ => ⟨(TopWitness.big_ok.2 ρ).1, by rw [show honest.corrupt = ∅ from rfl, inter_empty, card_empty]; exact Nat.zero_le _, (TopWitness.big_ok.2 ρ).2.2⟩⟩
theorem kit_ok : kit.Ok := ⟨honest_ok, TopWitness.kitB_ok.2.1, fun _ => rfl, mlkem_enc_length⟩
theorem kit_takes : kit.Takes := ⟨fun _ => Iff.rfl, mlkem_gen_length⟩
theorem kit_reach : Reach kit 1000 := by
  simp only [Reach, sent, honest, TopWitness.big]
  norm_num
/-- The values of the standard tables at the points that the game draws, and the rest. -/
def drawn : Refine.MoulinMajorityFull.Drawn | .inl z => tables.ora z | .inr f => tables.fn f
def rest : Rest := ⟨tables.hx, tables.ux, tables.x128, tables.more, tables.align⟩
theorem tables_of : tables = Tables.of kit rest drawn := by
  have v : tables.valid = fun b => decide (kit.K.key b) := funext fun b => by
    show kemValid b = @decide (kemValid b = true) (propDecidable _)
    cases kemValid b <;> simp
  unfold Tables.of
  rw [← v]
  rfl
theorem ext_laws : moulin_majority_full.ring.HeldLaws ext := .of_center _ (fun _ _ => rfl) fun _ => rfl
theorem ext_tables : ext.toTables = tables := rfl
/-- The caps of OnBytes.Caps hold but for the two chances over ML-KEM, which stand as premises. -/
theorem kit_caps (fail : mlkem.fail ≤ 1 / 2 ^ 174) (clash : mlkem.clash ≤ 1 / 2 ^ 255) : OnBytes.Caps kit (sent 1000) := by
  refine ⟨by simp [honest, TopWitness.big], by simp [honest, TopWitness.big], by simp [honest, TopWitness.big], by simp [honest, TopWitness.big],
    by simp [sent], by simp [kit], ?_, fail, clash⟩
  calc #{h | kit.host h = h} ≤ #(univ : Finset (Party honest)) := card_le_card (filter_subset _ _)
    _ ≤ 2 ^ 20 := by rw [card_univ, Fintype.card_fin]; show (3 : ℕ) ≤ 2 ^ 20; norm_num

/-! ## Two rosters -/
/-- The parties of one roster, or of two: a parties on roster 0 and b on roster 1, none corrupt, with the caps of honest. -/
@[reducible] def setup (a b : ℕ) : Setup :=
  ⟨a + b, 2 ^ 64, 2 ^ 23, 2 ^ 64, 2 ^ 20, 2 ^ 60, ∅, fun j => if j.val < a then 0 else 1,
    fun j => if j.val < a then j.val + 1 else j.val - a + 1, fun _ => 3, fun _ => .c32⟩
def kitOf (a b : ℕ) : Kit (setup a b) := ⟨mlkem, id, 2 ^ 20⟩
theorem card_on (a b ρ : ℕ) : #((setup a b).members ρ) = if ρ = 0 then a else if ρ = 1 then b else 0 := by
  have e : #((setup a b).members ρ) = #((range (a + b)).filter fun j => (if j < a then 0 else 1) = ρ) := by
    refine card_bij (fun j _ => j.val) (fun j hj => ?_) (fun i _ j _ h => Fin.ext h) fun j hj => ?_
    · exact mem_filter.2 ⟨mem_range.2 j.isLt, (mem_filter.1 hj).2⟩
    · exact ⟨⟨j, mem_range.1 (mem_filter.1 hj).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩, rfl⟩
  rw [e]
  split_ifs with h0 h1
  · rw [show (range (a + b)).filter (fun j => (if j < a then 0 else 1) = ρ) = range a from by
      ext j; simp only [mem_filter, mem_range, h0]; split_ifs <;> simp <;> omega, card_range]
  · rw [show (range (a + b)).filter (fun j => (if j < a then 0 else 1) = ρ) = Ico a (a + b) from by
      ext j; simp only [mem_filter, mem_range, mem_Ico, h1]; split_ifs <;> simp <;> omega, Nat.card_Ico]; omega
  · rw [card_eq_zero, filter_eq_empty_iff]; intro j _; split_ifs <;> omega
theorem setup_ok {a b : ℕ} (ha : 3 ≤ a ∧ a ≤ 128) (hb : b = 0 ∨ 3 ≤ b ∧ b ≤ 128) : (setup a b).Ok := by
  refine ⟨fun j => ?_, fun ρ => ⟨fun i hi j hj lt => ?_, ?_, ?_⟩⟩
  · have : j.val < a + b := j.isLt
    simp only [setup]; split_ifs <;> omega
  · have x : (if i.val < a then 0 else 1) = ρ := (mem_filter.1 hi).2
    have y : (if j.val < a then 0 else 1) = ρ := (mem_filter.1 hj).2
    have : i.val < j.val := lt
    simp only [setup]; split_ifs at x y ⊢ <;> omega
  · rw [show (setup a b).corrupt = ∅ from rfl, inter_empty, card_empty]; exact Nat.zero_le _
  · rw [← card_eq_zero, card_on]
    show _ ∨ 3 ≤ 3 ∧ 3 ≤ _ ∧ _ = _
    split_ifs <;> simp [setup] <;> omega
theorem kitOf_ok {a b : ℕ} (ha : 3 ≤ a ∧ a ≤ 128) (hb : b = 0 ∨ 3 ≤ b ∧ b ≤ 128) : (kitOf a b).Ok := by
  refine ⟨setup_ok ha hb, fun j => ?_, fun _ => rfl, mlkem_enc_length⟩
  have : j.val < a + b := j.isLt
  rw [card_on]; simp only [setup]; by_cases k : j.val < a <;> simp [k] <;> omega
theorem kitOf_takes (a b : ℕ) : (kitOf a b).Takes := ⟨fun _ => Iff.rfl, mlkem_gen_length⟩
theorem kitOf_reach (a b : ℕ) : Reach (kitOf a b) 1000 := by
  simp only [Reach, sent, setup]
  norm_num
theorem tables_of' (a b : ℕ) : tables = Tables.of (kitOf a b) rest drawn := tables_of
end Replay
