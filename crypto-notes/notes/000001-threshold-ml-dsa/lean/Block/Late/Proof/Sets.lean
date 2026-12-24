import Block.Late.Proof.Composed
import Block.Late.Proof.Tie
import Block.Signer.Proof.Figures
import Block.Proof.Composed
import MoulinUnaided.Proof.Joined.Counts
/-! # The bound at key sets 5 and 6, and the figures -/
noncomputable section
namespace Block.Late
open Common Common.Threshold Moulin
open MoulinTracked.Signer (Loss bound)
open Joined (Params kit)
open BlockSigner (Form Holds)
set_option exponentiation.threshold 6000

theorem caller_counts (d : Digit) [Params] {Q C A n M} (hn : ∀ i, Law.Calls Move.isOracle (A i) n) (hM : Sends Move.isOracle A M) :
    (∀ i, Law.Calls BlockSigner.Call.isOracle (caller d Q C A i) (n + 462 * M)) ∧ Sends BlockSigner.Call.isOracle (caller d Q C A) (48 * M) := by
  obtain ⟨c, s⟩ := counted Q C A n M hn hM
  exact ⟨fun i => MoulinUnaided.Joined.via_calls (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) (c i),
    fun i => MoulinUnaided.Joined.via_calls (c := fun x => !MoulinTracked.Signer.Call.isOracle x) (fun x => by cases x <;> exact ⟨le_rfl, fun _ => trivial⟩) (s i)⟩
theorem secure_of {d : Digit} {N : ℕ} {l : Loss} (H : Holds d.keySet N fun _ => l) : Secure d N l := by
  letI := d.params
  rintro Q C A α n M hb ha ⟨h1, a1, a2, calls, sends, cap⟩
  obtain ⟨c, s⟩ := caller_counts d (C := C) calls sends
  obtain ⟨f, k, m⟩ := (H .late unread (onSets Q.signer) α (by rwa [blocks_eq]) ha a1 a2).1 _ _ _ c s (by omega)
  have e : ((1 : ℕ) : ℝ) * ((n + 462 * M : ℕ) : ℝ) + ((64 * (48 * M + 2) : ℕ) : ℝ) = hashed n M := by
    unfold hashed; push_cast; ring
  simp only [Gains.counted, e, mul_one_div] at f m
  have o := (online_holds Q C A h1).trans_eq (congrArg (· + Q.checks) (tie d Q.signer .message _))
  have r (x y z : ℝ) : x + y + z = x + (y + z) := add_assoc ..
  exact ⟨o.trans ((add_le_add (m.trans (add_le_add k le_rfl)) le_rfl).trans_eq (r ..)),
    o.trans ((add_le_add (m.trans (add_le_add f le_rfl)) le_rfl).trans_eq (r ..))⟩
theorem lines : Lines := ⟨⟨secure_of (BlockSigner.maps.1 .five (by simp)).1, secure_of (BlockSigner.maps.1 .five (by simp)).2⟩,
  secure_of BlockSigner.maps.2.1, secure_of BlockSigner.maps.2.2⟩
theorem inNumbers {d : Digit} {N a E : ℕ} {c k k' p : ℝ} (H : Secure d N ⟨a, c, 1 / 2 ^ E⟩) (a1 : 1 ≤ a) (c1 : 1 ≤ c) (hE : E ≤ 131)
    (hk : 1.0175 * (1.0001 * c) ≤ k) (hk' : Form.late.factor d.keySet * k ≤ k') (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (hp : p ≤ ((a : ℝ) - 1) / a * (1 - 1 / 4096)) : InNumbers d N k' p E := by
  letI := d.params
  intro Q C A n M hr hb ha w le
  obtain ⟨x, y⟩ := H Q C A 4096 n M hb ha w
  obtain ⟨h0, h1⟩ := hashed_le le
  have e0 : 0 ≤ Q.extra n M := add_nonneg (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) zero_le_two) (by positivity))
    (by unfold Caps.checks; positivity)
  have one : forgery Q C A - Q.extra n M ≤ 1 :=
    (sub_le_self _ e0).trans (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
  have u : hashed n M / 2 ^ 512 ≤ 1 / 2 ^ 199 := (div_le_div_of_nonneg_right h1 (by positivity)).trans (by norm_num)
  have u0 : 0 ≤ hashed n M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  have t : (1 / 2 ^ 4000 : ℝ) ≤ 1 / 2 ^ 199 ∧ (1 / 2 ^ 198 : ℝ) = 1 / 2 ^ 199 + 1 / 2 ^ 199 ∧ (0 : ℝ) ≤ 1 / 2 ^ 4000 := by norm_num
  have fin {Y Y' : ℝ} (y0 : 0 ≤ Y' + 1 / 2 ^ 4000) (hZ : Y' + 1 / 2 ^ 199 ≤ Y + 1 / 2 ^ 198)
      (h : forgery Q C A ≤ bound ⟨a, c, 1 / 2 ^ E⟩ Q.resharings 4096 (Form.late.price d.keySet Y') + Q.extra n M) :
      0 ≤ Y + 1 / 2 ^ 198 ∧ forgery Q C A ≤ k' * (Y + 1 / 2 ^ 198) ^ p + 1.05 / 2 ^ E + Q.extra n M := by
    have z : 0 ≤ Y + 1 / 2 ^ 198 := (y0.trans (add_le_add le_rfl t.1)).trans hZ
    exact ⟨z, sub_le_iff_le_add.1 ((BlockSigner.priced hr a1 c1 hE hk p0 p1 hp one y0 (add_le_add hZ le_rfl) (sub_le_iff_le_add.2 h)).trans
      (add_le_add (mul_le_mul_of_nonneg_right hk' (Real.rpow_nonneg z _)) le_rfl))⟩
  have f0 : 0 ≤ forgers d Q C A := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fin (BlockSigner.positive ..) (add_le_add le_rfl (by norm_num)) x, fin (add_nonneg (add_nonneg f0 u0) t.2.2) ?_ y⟩
  rw [t.2.1, ← add_assoc]; exact add_le_add (add_le_add le_rfl u) le_rfl
theorem figure : Figure := by
  refine ⟨⟨inNumbers (k := 1.06) lines.1.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers (k := 1.24) lines.1.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    inNumbers (k := 1.09) lines.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, inNumbers (k := 1.37) lines.2.2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals norm_num [Form.factor, Digit.keySet, BlockSigner.KeySet.most]
end Block.Late
