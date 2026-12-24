import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.LinkKeepField
import MoulinMajority.Proof.Packed.FlowAll
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.PackedOnBytes.PassValProj
import MoulinMajority.Witness.PackedOnBytes.PassValStage
open MoulinMajority.Packed
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.Pass.Val
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open MoulinMajority.ByteMove.PkWit.R5 (Tri Sit kit at' sumOf listOf listed)
open MoulinMajority.Packed.Call (replyOf)

variable (key : KeyInfo) (T : Table Tri) (ν : Sit → Bytes) (f : Sit → ℕ) (rid : Dig)
abbrev γL : ℕ → Broadcast Tri := Wit.γOf (tP key) (rA (tP key)) T (dithP (tP key))

theorem build_fields (n e : ℕ) :
    ((Wit.build (tP key) (rA (tP key)) T (dithP (tP key)) n).1 e).audited = range (tP key).audits ∧
    ((Wit.build (tP key) (rA (tP key)) T (dithP (tP key)) n).1 e).rows = (fun _ _ => false) ∧
    (e ≠ 11 → ((Wit.build (tP key) (rA (tP key)) T (dithP (tP key)) n).1 e).word = 0) := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : e = n + 1
    · subst h; rw [Wit.build_fst_new]
      exact ⟨rfl, rfl, fun h => by simp only [Wit.replyOf, if_neg h]; rfl⟩
    · rw [Wit.build_fst_succ _ _ _ _ n e h]; exact ih
theorem γL_fields (e : ℕ) : (γL key T e).audited = range (tP key).audits ∧ (γL key T e).rows = (fun _ _ => false) ∧
    (e ≠ 11 → (γL key T e).word = 0) := build_fields key T 17 e
theorem clearOf_zero (F : List (Field Tri)) : clearOf F 0 = 0 := by
  unfold clearOf
  induction F with
  | nil => rfl
  | cons g F ih =>
    have z (n : ℕ) : cut (Form.span [(false, n)]) (0 : Vals) = 0 := by funext i; simp [cut]
    cases g <;> simp_all
theorem proj_got_zero (l : List (Broadcast Tri)) : proj (gotAt key T ν f rid 0 l) = proj (rA (tP key) 0) := rfl
theorem proj_γL_low {e : ℕ} (he : e ≤ 1) : proj (γL key T e) = proj (rA (tP key) 0) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
  · show proj ((Wit.build (tP key) (rA (tP key)) T (dithP (tP key)) 17).1 0) = _
    rw [Wit.build_fst_le _ _ _ _ (le_refl 0) (Nat.zero_le 17)]; rfl
  · show proj ((Wit.build (tP key) (rA (tP key)) T (dithP (tP key)) 17).1 1) = _
    rw [Wit.build_fst_le _ _ _ _ (le_refl 1) (by omega : 1 ≤ 17), Wit.build_fst_new _ _ _ _ 0]
    simp only [proj, Wit.replyOf, said, sentAt_one (le_refl 1)]
    rfl
theorem tP_eq : PkWit.packedOn (G := Tri) 0 key = tP key := by rw [PkWit.packedOn, R5.tri_on_zero]
theorem ok_tP (home : key.committee = 0) : Ok (tP key) :=
  ⟨R5.tri_ok, tP_eq key ▸ PkWit.Pass.packed_ok home, by show (2 : ℕ) ≠ 0; decide⟩
theorem nonces_late {n : ℕ} (h : 1 ≤ n) : Field.nonces ∉ at' (tP key) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show at' (tP key) (m + 1) = (tP key).rounds.tail.getD m [] by simp [at']]
  refine Linking.Keep.mem_getD (P := fun F => Field.nonces ∉ F) ?_ (by simp)
  simp [Task.rounds, tP]
variable {key}
theorem flyAt (ht : Ok (tP key)) (j : Sit) {l : List (Broadcast Tri)} (hl : l.length < 18)
    (hg : Goes (tP key) (replyOf l) l.length) :
    ∃ k, ((tP key).plan.party (tP key) j).after (heardOf l) = .send (sentAt (tP key) (replyOf l) j (l.length + 1)) k := by
  rcases Call.stage_cases stages ht (tP key).plan j l with ⟨-, -, k, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨k, e⟩
  · omega
  · exact (h (by rw [min_eq_left (by omega)]; exact hg)).elim
end MoulinMajority.ByteMove.PkWit.Pass.Val
