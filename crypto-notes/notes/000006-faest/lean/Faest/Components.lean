import Faest.Spec.Components
import Faest.Proof.CSExact
import Faest.Proof.GFField
import Faest.Proof.Tables.OK
namespace Faest

theorem countP_odd (f : Nat → Bool) (n : Nat) : (List.range n).countP f % 2 = 1 ↔ parity n f = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, parity_succ]
    cases h : f n <;> cases e : parity n f <;> simp [h, e] at ih ⊢ <;> omega

theorem testBit_clmul (a b k : Nat) :
    (clmul a b).testBit k = parity (k + 1) fun i => a.testBit i && b.testBit (k - i) := by
  induction k generalizing b with
  | zero =>
    rw [clmul_rec, parity_succ]
    by_cases h : b % 2 = 1 <;> simp [h]
  | succ k ih =>
    rw [clmul_rec, parity_succ, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.add_sub_cancel, ih, Nat.sub_self,
      Bool.xor_comm]
    congr 1
    · rw [decide_eq_true (by omega), Bool.true_and]
      exact parity_congr fun i hi => by rw [show k + 1 - i = k - i + 1 by omega, Nat.testBit_succ b]
    · by_cases h : b % 2 = 1 <;> simp [h]

theorem polyProduct : PolyProduct := fun a b k => by rw [countP_odd, testBit_clmul]

theorem polyRemainder : PolyRemainder := fun a _ _ hm =>
  ⟨fun e => e ▸ ⟨pmod_lt hm a, pmod_spec hm a⟩, fun ⟨h, q, e⟩ => e ▸ pmod_clmul_xor hm q h⟩

theorem fieldProduct : FieldProduct := fun n => ⟨log2_modulus n, fun a b c => by
  have := polyRemainder (clmul a.val.toNat b.val.toNat) _ c.val.toNat (modulus_ne_zero n)
  rw [← GF.toNat_mul] at this
  exact ⟨fun e => (this.1 (e ▸ rfl)).2, fun h => GF.ext_toNat (this.2 ⟨c.toNat_lt, h⟩)⟩⟩

theorem fields : Fields := fun n hn => by
  have : GF.IsField n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> infer_instance
  exact ⟨fun a b c => ⟨GF.add_assoc .., GF.add_comm .., GF.add_zero _, GF.add_self _, GF.mul_assoc ..,
    GF.mul_comm .., GF.mul_one _, GF.mul_add ..⟩, GF.zero_ne_one_of_pos this.pos, fun _ => GF.exists_inv⟩

theorem rijndaelIsAES : RijndaelIsAES := fun _ _ _ => ⟨AESForm.keyExpansion_eq, fun w x => AESForm.encrypt_eq x w⟩

theorem constraintsExact : ConstraintsExact := fun s T b => by
  refine ⟨fun pk w => ?_, cs_prefix s⟩
  rw [show (faest s T b).consAt pk w 1 = _ from csAt_one s pk w]
  constructor
  · intro H
    obtain ⟨u, rfl, hk⟩ := (faest_CSOK s T b).sound pk w w H
    exact ⟨_, hk, congrArg _ (cs_unique s pk u H)⟩
  · rintro ⟨k, hk, rfl⟩
    exact (faest_CSOK s T b).complete pk (.replicate _ 0) k hk

theorem constraintsDegree : ConstraintsDegree := fun s T b pk => by
  refine ⟨fun Z A w => ?_, csAt_scale s pk, fun V w Δ => ?_⟩
  · refine (congrArg List.length (cs_shape s pk A w)).trans ?_
    rw [List.length_append, List.length_map, List.length_map]
    refine (cs_count s pk).trans ?_
    clear w A pk T; cases s <;> decide
  · have h := (faest_CSOK s T b).eval pk V w Δ
    have e1 : (Vector.zipWith (· + · * Δ) V w).map (·, 1) = Vector.ofFn fun i => (V[i] + w[i] * Δ, 1) := by
      ext1 i hi; simp
    have e2 : Vector.zipWith ([·, ·]) V w = Vector.ofFn fun i => [V[i], w[i]] := by ext1 i hi; simp
    have e3 : (faest s T b).consAt pk w 1 = _ := csAt_one s pk w
    rw [e3, e2, Ctx.consAt, e1, h]
    congr 1
    funext p f
    simp only [Ctx.low7, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil]
    grind

theorem regenTablesOK : RegenTablesOK := regenTables_ok

end Faest
