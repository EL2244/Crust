-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ProgSemFour`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgPlan
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchSem
open Moulin Moulin.Proof.Nonce
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G} {γ : ℕ → Broadcast G} {V : Dealt}

theorem tries_facts (h : Ok t) : 4 ≤ t.attempts ∧ t.attempts ≤ 32 ∧ 4 ∣ t.attempts := by
  obtain ⟨S, key, K, k, w, rfl⟩ := Task.packed h.packed
  exact ⟨h.task.2.2.2.1, h.task.2.2.2.2.1, h.task.2.2.2.2.2.1⟩
theorem c_pos (hz : Sized t) : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun e => by have := hz.units.1; rw [e] at this; omega
theorem B_eq (h : Ok t) : polysPerVector t = 44 * polysPerUnit t * (t.attempts / 4) := by
  obtain ⟨q, hq⟩ := (tries_facts h).2.2
  rw [polysPerVector, hq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]; ring
theorem sign_pm (hR : Rooted t V) {e s : ℕ} (he : e < roots t) (hs : s < t.slots) : signAt t V e s = 1 ∨ signAt t V e s = -1 := by
  obtain ⟨h1, h2⟩ := hR e he s hs
  rcases mul_eq_zero.1 h1 with h | h
  · left; rw [signAt, sub_eq_zero.1 h, mul_comm, h2]
  · right; rw [signAt, eq_neg_of_add_eq_zero_left h, neg_mul, mul_comm, h2]

theorem inBlock_lt (h : Ok t) (hz : Sized t) {n e p : ℕ} (he : e < n) (hp : p < polysPerVector t) : inBlock t n e p < n * polysPerVector t := by
  have hU : 0 < 44 * polysPerUnit t := by have := c_pos hz; omega
  have hq : p / (44 * polysPerUnit t) < t.attempts / 4 := by rw [B_eq h] at hp; exact (Nat.div_lt_iff_lt_mul hU).2 (by rwa [mul_comm] at hp)
  have hr := Nat.mod_lt p hU
  rw [inBlock, B_eq h]
  calc 44 * polysPerUnit t * (n * (p / (44 * polysPerUnit t)) + e) + p % (44 * polysPerUnit t) < 44 * polysPerUnit t * (n * (p / (44 * polysPerUnit t)) + e + 1) := by rw [mul_add _ _ 1]; omega
    _ ≤ 44 * polysPerUnit t * (n * (t.attempts / 4)) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring
theorem inBlock_div (hz : Sized t) (n e p : ℕ) : inBlock t n e p / (44 * polysPerUnit t) = n * (p / (44 * polysPerUnit t)) + e ∧
    inBlock t n e p % (44 * polysPerUnit t) = p % (44 * polysPerUnit t) := by
  have hU : 0 < 44 * polysPerUnit t := by have := c_pos hz; omega
  rw [inBlock]
  exact ⟨by rw [Nat.mul_add_div hU, Nat.div_eq_of_lt (Nat.mod_lt p hU), add_zero], by rw [Nat.mul_add_mod, Nat.mod_mod]⟩

theorem zeroed_four : zeroed t 4 = 3 * polysPerVector t + 764 * attemptGroups t := rfl
def fourth (t : Task G) (j : ℕ) : Relation Affine := let e := j / (44 * polysPerUnit t); let p := inBlock t 1 (e / 3) (j % (44 * polysPerUnit t))
  if 3 * polysPerVector t ≤ j then ⟨[sign t 2⁻¹ (19 * polysPerVector t + j)], (2⁻¹ : Fp) • 1, false⟩ else if e % 3 = 0 then ⟨signs t Nonce.V p, 0, false⟩
  else if e % 3 = 1 then ⟨(List.range' 14 7).map fun e => sign t 2⁻¹ (inBlock t 22 e p), (7 / 2 : Fp) • 1, false⟩
  else ⟨[sign t 1 (inBlock t 22 21 p)], 0, false⟩
theorem truth_four {j : ℕ} (hj : j < zeroed t 4) (s : ℕ) : truthAt t V 4 j s = (fourth t j).truth (atSlot t V s) := by
  have : claimsAt t 4 = (List.range (zeroed t 4)).map (fourth t) := rfl
  rw [truthAt, this, List.getElem?_map, List.getElem?_range hj]; rfl
theorem sign_read (w : Fp) (n s : ℕ) :
    read (atSlot t V s) (sign t w n).1 * read (atSlot t V s) (sign t w n).2 = w * signAt t V n s := by
  rw [signAt, ← mul_assoc]; rfl
theorem signs_read (w : Fin 14 → ℤ) (p s : ℕ) : ((signs t w p).map fun x => read (atSlot t V s) x.1 * read (atSlot t V s) x.2).sum =
    (2 : Fp)⁻¹ * ∑ e : Fin 14, (w e : Fp) * signAt t V (inBlock t 22 e p) s := by
  rw [signs, List.map_ofFn, List.sum_ofFn, mul_sum]
  exact sum_congr rfl fun e _ => (sign_read _ _ _).trans (by rw [div_eq_mul_inv]; ring)
variable (h : Ok t) (hz : Sized t) (hM : Masked t γ V) {p s : ℕ} (hp : p < polysPerVector t) (hs : s < t.slots)
include h hz hM hp hs
theorem four_at {e : ℕ} (he : e < 3) : out t 4 (inBlock t 3 e p) (atSlot t V s) =
    (if e = 0 then (⟨signs t Nonce.V p, 0, false⟩ : Relation Affine)
      else if e = 1 then ⟨(List.range' 14 7).map fun e => sign t 2⁻¹ (inBlock t 22 e p), (7 / 2 : Fp) • 1, false⟩
      else ⟨[sign t 1 (inBlock t 22 21 p)], 0, false⟩).truth (atSlot t V s) := by
  have lt := inBlock_lt h hz he hp
  have lt' : inBlock t 3 e p < zeroed t 4 := by rw [zeroed_four]; omega
  obtain ⟨d1, d2⟩ := inBlock_div hz 3 e p
  have hU : 0 < 44 * polysPerUnit t := by have := c_pos hz; omega
  have back : inBlock t 1 ((3 * (p / (44 * polysPerUnit t)) + e) / 3) (p % (44 * polysPerUnit t)) = p := by
    rw [inBlock, Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt p hU), show (3 * (p / (44 * polysPerUnit t)) + e) / 3 = p / (44 * polysPerUnit t) by omega]
    simpa using Nat.div_add_mod p (44 * polysPerUnit t)
  rw [← hM.masked 4 (by decide) _ lt' s hs, truth_four lt', fourth]
  simp only [d1, d2, back, if_neg (not_le.2 lt), show (3 * (p / (44 * polysPerUnit t)) + e) % 3 = e by omega]
theorem lb_at : out t 4 (inBlock t 3 0 p) (atSlot t V s) =
    (2 : Fp)⁻¹ * ∑ e : Fin 14, (Nonce.V e : Fp) * signAt t V (inBlock t 22 e p) s := by
  rw [four_at h hz hM hp hs (by decide), if_pos rfl, Relation.truth, onPoints, signs_read]; exact add_zero _
theorem lc_at : out t 4 (inBlock t 3 1 p) (atSlot t V s) =
    ∑ e ∈ Ico 14 21, (2 : Fp)⁻¹ * (1 + signAt t V (inBlock t 22 e p) s) := by
  rw [four_at h hz hM hp hs (by decide), if_neg (by decide), if_pos rfl, Relation.truth, onPoints]
  simp only [List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sign_read, Prog.readSmul, Prog.readOne]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, div_eq_mul_inv]
  ring
theorem sg_at : out t 4 (inBlock t 3 2 p) (atSlot t V s) = signAt t V (inBlock t 22 21 p) s := by
  rw [four_at h hz hM hp hs (by decide), if_neg (by decide), if_neg (by decide), Relation.truth, onPoints]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sign_read, Prog.readZero]
  ring
omit h hz hp in
theorem bit_at (hR : Rooted t V) {g j : ℕ} (hg : g < attemptGroups t) (hj : j < 764) :
    read (atSlot t V s) (out t 4 (3 * polysPerVector t + 764 * g + j)) = ((bitsAt t V s g j).toNat : Fp) := by
  have lt : 3 * polysPerVector t + 764 * g + j < zeroed t 4 := by rw [zeroed_four]; omega
  rw [read, ← hM.masked 4 (by decide) _ lt s hs, truth_four lt, fourth]
  simp only [if_pos (show 3 * polysPerVector t ≤ 3 * polysPerVector t + 764 * g + j by omega), Relation.truth, onPoints, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, sign_read, Prog.readSmul, Prog.readOne,
    show 19 * polysPerVector t + (3 * polysPerVector t + 764 * g + j) = 22 * polysPerVector t + 764 * g + j by omega]
  rw [bitsAt, ← Prog.bit_isOne (sign_pm hR (by rw [roots]; omega) hs)]
  ring
end MoulinMajority.Adaptive.Packed.Prog
