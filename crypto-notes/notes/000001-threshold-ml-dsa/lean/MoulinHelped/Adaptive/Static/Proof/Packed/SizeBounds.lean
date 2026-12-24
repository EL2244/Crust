-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SizeBounds`.
import Moulin.Proof.Majority.Alg.Sizes
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
import MoulinHelped.Adaptive.Static.Proof.Packed.SizeForms
open MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed
open Classical Finset
open MoulinMajority.Check (le_per_mul)
variable {G : Setup} {t : Task G}

theorem mul_per_le (n c : ℕ) : c * ceilDiv n c ≤ n + c - 1 := Nat.mul_div_le (n + c - 1) c
theorem per_le_self (n c : ℕ) (hc : 0 < c) : ceilDiv n c ≤ n := by
  have := le_per_mul n c hc
  have := mul_per_le n c
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold ceilDiv; exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · by_contra e
    have : c * (n + 1) ≤ c * ceilDiv n c := Nat.mul_le_mul_left c (by omega)
    have : c * (n + 1) = c * n + c := by ring
    have : n ≤ c * n := Nat.le_mul_of_pos_left n hc
    omega

theorem card_on_le (hG : G.Ok) (ρ : ℕ) : #(G.members ρ) ≤ 128 := by
  have := Finset.card_le_card_of_injOn G.point (t := Finset.Icc 1 128) (fun j _ => Finset.mem_Icc.2 (hG.1 j))
    (hG.2 ρ).1.injOn
  simpa using this

structure Facts (t : Task G) : Prop where
  f1 : 1 ≤ t.f
  k2 : 2 ≤ t.slots
  K4 : 4 ≤ t.attempts
  K32 : t.attempts ≤ 32
  Kdvd : 4 ∣ t.attempts
  old : 2 * deg t + 1 ≤ #t.parties
  old128 : #t.parties ≤ 128
  keep : 2 * t.f + 1 ≤ #t.holders
  keepOld : t.holders ⊆ t.parties
  dealers : t.dealers.toFinset ⊆ t.holders
  rounders : t.rounders ⊆ t.dealers.toFinset
  audits : t.audits = max 4 (t.attempts / 4)
  new : t.receivers = ∅
  keepers : #t.signers ≤ 128

theorem Ok.facts (h : Ok t) : Facts t := by
  have hn := Task.new_packed h.packed
  have old128 : #t.parties ≤ 128 := (Finset.card_le_card h.task.1).trans (card_on_le h.setup _)
  have f1 := (f_lt h.setup h.task).1
  have keep := holders_ge h.setup h.task hn
  have rs := rounders_subset h.setup h.task
  have ks := Task.keepers_le h.setup h.task
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed h.packed
  obtain ⟨-, -, -, h4, h5, h6, h7⟩ := h.task
  obtain ⟨hk, hd, -, -⟩ := h7.resolve_left fun e => Nat.succ_ne_zero _ e.1
  exact ⟨f1, hk, h4, h5, h6, hd, old128, keep, Task.holders_subset _, dealers_holders _, rs, if_neg (Nat.succ_ne_zero _), rfl, ks⟩

variable (F : Facts t)
include F
theorem Facts.k63 : t.slots ≤ 63 := by have := F.old; have := F.old128; have := F.f1; unfold deg at *; omega
theorem Facts.c_k : 256 ≤ polysPerUnit t * t.slots ∧ polysPerUnit t * t.slots < 256 + t.slots := by
  have h1 := le_per_mul 256 t.slots (by have := F.k2; omega)
  have h2 := mul_per_le 256 t.slots
  unfold polysPerUnit; rw [Nat.mul_comm]; omega
theorem Facts.c_le : polysPerUnit t ≤ 128 := by
  have := F.c_k; have := F.k2
  by_contra e
  have : 129 * t.slots ≤ polysPerUnit t * t.slots := Nat.mul_le_mul_right _ (by omega)
  omega
theorem Facts.c_pos : 5 ≤ polysPerUnit t := by
  have := F.c_k; have := F.k63
  by_contra e
  have : polysPerUnit t * t.slots ≤ 4 * 63 := Nat.mul_le_mul (by omega) this
  omega
theorem Facts.T_k : t.attempts ≤ t.slots * attemptGroups t ∧ t.slots * attemptGroups t < t.attempts + t.slots := by
  have := F.k2
  have h1 := le_per_mul t.attempts t.slots (by have := F.k2; omega)
  have h2 := mul_per_le t.attempts t.slots
  unfold attemptGroups; omega
theorem Facts.T_le : 1 ≤ attemptGroups t ∧ attemptGroups t ≤ 16 := by
  have h := F.T_k; have := F.k2; have := F.K4; have := F.K32
  constructor
  · refine Nat.pos_of_ne_zero fun e => ?_
    have := h.1; rw [e, Nat.mul_zero] at this; omega
  · by_contra e
    have : t.slots * 17 ≤ t.slots * attemptGroups t := Nat.mul_le_mul_left _ (by omega)
    omega
theorem Facts.width_le : 1 ≤ width t ∧ width t ≤ 128 ∧ t.f + 2 * t.slots - 1 ≤ width t := by
  have := F.old; have := F.old128; have := F.k2; unfold width deg at *; omega
theorem Facts.cands_le : t.candidates ≤ 40 ∧ 4 ≤ t.audits ∧ t.audits ≤ 8 := by
  have := F.audits; have := F.K32; unfold Task.candidates; rw [F.audits]; omega
theorem Facts.guards : t.macCount.1 = 4 + 1284 * t.attempts ∧ t.macCount.2 ≤ 1536 + 1032 * t.attempts :=
  ⟨rfl, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := F.keepers; omega)) _⟩
theorem Facts.B_le : polysPerVector t ≤ 11 * 128 * 32 := by
  unfold polysPerVector
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 11 F.c_le) F.K32
end MoulinHelped.Adaptive.Packed
