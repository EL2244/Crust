import Refine.Serac.Proof.Deposits.Lists
/-! # Sums of lists, products and weights -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof
open Refine.NunatakCores (deg keyBytes Ident)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]

/-- The values x and the flag good, after the strings l were added to y. -/
def Summed (y : Both) (n : ℕ × ℕ) (l : List Bytes) (x : deposits.Both) (good : Bool) : Prop :=
  Sized x n ∧ match y.sum n l with
    | some z => good = true ∧ both x = z
    | none => good = false
theorem Summed.start {x n} (h : Sized x n) : Summed (both x) n [] x true := ⟨h, rfl, rfl⟩
theorem Summed.step {y n l x good} (h : Summed y n l x good) {m : Bytes} {r : core.result.Result Unit Abort} {x' : deposits.Both}
    (hm : Sized x' n ∧ match Both.parse n m with
      | some z => r = .Ok () ∧ both x' = (both x).add z
      | none => r = .Err .Malformed ∧ x' = x) :
    core.result.Result.is_ok r ⦃ b => Summed y n (l ++ [m]) x' (good && b) ⦄ := by
  obtain ⟨-, h⟩ := h
  obtain ⟨hx, hm⟩ := hm
  unfold Summed Both.sum at *
  rw [List.mapM_append]
  cases e1 : l.mapM (Both.parse n) <;> cases e2 : Both.parse n m <;> simp only [e1, e2] at h hm <;>
    simp_all [core.result.Result.is_ok]

theorem low_bit (x y z : U64) (k : ℕ) (hy : y.val = x.val >>> k) (hz : z = y &&& 1#u64) : z.val = (x.val.testBit k).toNat := by
  rw [hz, UScalar.val_and, hy, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _
theorem masked_sum {r y row : Array U64 4#usize} {mask : U64} (b : Bool) (hm : mask.val = (2 ^ 64 - b.toNat) % 2 ^ 64)
    (h : ∀ j < 4, r.val[j]! = y.val[j]! ^^^ (row.val[j]! &&& mask)) : elK r = elK y + (b.toNat : K) * elK row := by
  have e : r.val = List.zipWith (· ^^^ ·) y.val (row.val.map (· &&& mask)) := List.ext_getElem (by simp) fun j h1 h2 => by
    have hj : j < 4 := by simpa using h1
    have := h j hj
    rw [getElem!_pos r.val j h1, getElem!_pos y.val j (by simpa using hj), getElem!_pos row.val j (by simpa using hj)] at this
    simpa using this
  rw [elK, elK, elK, e, wide_xor (by simp), digits_xor]
  congr 1
  cases b
  · obtain rfl : mask = 0#u64 := UScalar.eq_of_val_eq hm
    obtain ⟨_, _, _, _, e3⟩ := four row
    simp [e3, wide, nats, Nat.ofDigits]
  · have z : ∀ c : U64, c &&& mask = c := fun c => UScalar.eq_of_val_eq (by
      rw [UScalar.val_and, hm]; exact (Nat.and_two_pow_sub_one_eq_mod _ 64).trans (Nat.mod_eq_of_lt c.hBounds))
    simp [z]
theorem embed_spec {m x} (z : Array seed_engine.k.K 8#usize) (a : U8) (hm : Degree m) (hz : ArePowers m z) (ha : IsE m a x) :
    deposits.embed z a ⦃ r => elK r = x ⦄ := by
  have hm8 := hm.bounds
  unfold deposits.embed deposits.embed_loop0
  refine spec_bind (index_loop _ (fun t r => elK r = ∑ c ∈ Finset.range t, ((a.val.testBit c).toNat : K) * elK z.val[c]!) (fun r => elK r = x)
    _ _ _ (by simp) (by simp [elK, wide, nats, Nat.ofDigits]) ?_ ?_) fun r hr => (spec_ok _).2 hr
  · intro c it it' y hc en I
    have hc : c.val < 8 := hc
    simp only [deposits.embed_loop0.body, en, bind_tc_ok, lift]
    refine spec_bind (Residue.at_spec z c hc) fun row er => ?_
    step as ⟨u, hu⟩
    have hb := low_bit (UScalar.cast .U64 a) u _ c.val hu rfl
    rw [show (UScalar.cast .U64 a).val = a.val by simp] at hb
    step as ⟨mask, hm⟩
    simp only [core.hint.black_box, bind_tc_ok]
    unfold deposits.embed_loop0_loop0
    refine spec_bind (fill_loop _ (fun j v => v = y.val[j]! ^^^ (row.val[j]! &&& mask)) 0#usize 4#usize y (by simp) (by simp) ?_ ?_) fun r ⟨hr, _⟩ => ?_
    · intro w it it' x _ hw en _ h2
      simp only [deposits.embed_loop0_loop0.body, en, bind_tc_ok, lift]
      refine spec_bind (Residue.at_spec row w hw) fun p ep => spec_bind (Residue.at_spec x w hw) fun q eq => ?_
      step as ⟨x', ex⟩
      rw [ex, eq, ep, h2 _ (.inr le_rfl)]
    · intro it it' x en
      simp [deposits.embed_loop0_loop0.body, en]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Finset.sum_range_succ, ← I, ← er]
    exact masked_sum _ (hb ▸ hm) fun j hj => hr j (by simp) hj
  · intro it it' y en I
    simp only [deposits.embed_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [I, ← ha.2, inE, digits_eq _ (ha.1.trans_le (Nat.pow_le_pow_right (by norm_num) (show m ≤ 8 by omega)))]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [power_at hz (Finset.mem_range.1 hc)]
    split
    · rfl
    · rw [Nat.testBit_lt_two_pow (ha.1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
theorem failing_spec (W : Words64) {m : ℕ} (κ : items.Kit) (d : U64) (h : ∀ x ∈ κ.products.val, x.val < 2 ^ m) :
    deposits.failing κ d ⦃ r => IsE m r (failing m κ d.val) ⦄ := by
  unfold deposits.failing deposits.failing_loop
  refine spec_bind (verdict_spec W d) fun v hv => ?_
  simp only [lift, bind_tc_ok]
  have hc : (v ^^^ 1#u64).val = verdict d.val ^^^ 1 := by rw [UScalar.val_xor, hv]; rfl
  refine index_loop _ (fun t r => IsE m r (∑ a ∈ Finset.range t with (verdict d.val ^^^ 1).testBit a, inE m (nats κ.products.val)[a]!))
    _ _ _ _ (by simp) (by simpa using isE_zero) ?_ ?_
  · intro a it it' y ha en I
    have ha : a.val < 64 := ha
    simp only [deposits.failing_loop.body, en, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    have hb := low_bit _ u _ a.val hu rfl
    rw [hc] at hb
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    · rename_i one
      rw [if_pos (Bool.toNat_eq_one.1 (hb.symm.trans (congrArg UScalar.val one))), Finset.sum_insert (by simp), add_comm]
      refine spec_bind (Residue.at_spec κ.products a ha) fun p ep => (spec_ok _).2 ⟨_, rfl, I.xor ⟨?_, by rw [ep, Residue.nats_get]⟩⟩
      rw [ep, getElem!_pos κ.products.val _ (by simpa using ha)]
      exact h _ (List.getElem_mem _)
    · rename_i one
      rw [if_neg fun e => one (UScalar.eq_of_val_eq (by rw [hb, e]; rfl))]
      exact (spec_ok _).2 ⟨_, rfl, I⟩
  · intro it it' y en I
    simp only [deposits.failing_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
theorem weights_spec (sh : key.Share) (e : seed_engine.small.Small) (O : U32) (hp : Row sh.group.profile)
    (he : IsSmall e (deg sh.group.profile.cores)) (hj : sh.me.val < N sh.group.profile) (hO : O.val < 2 ^ N sh.group.profile) :
    deposits.weights e O sh.me ⦃ r => IsP r.1 (weights sh O.val).1 ∧ elK r.2 = (weights sh O.val).2 ⦄ := by
  have := hp.sizes
  have hn : N sh.group.profile < 2 ^ deg sh.group.profile.cores := by
    unfold deg degree; split_ifs <;> simp only [N, slots] at * <;> omega
  unfold deposits.weights
  refine spec_bind (lagrangeP_spec O sh.me (by omega)) fun a ha => ?_
  refine spec_bind (lagrangeE_spec _ e O sh.me he hn hO hj (by omega)) fun b hb => spec_bind (embedK_spec e b he hb) fun c hc => ?_
  exact (spec_ok _).2 ⟨ha, hc⟩
theorem gamma_val : deposits.GAMMA.val = 128 := by simp [deposits.GAMMA]
theorem sizes_spec (y : deposits.Places) (t : Usize) (h : t.val ≤ 32) :
    deposits.Places.sizes y t ⦃ r => (r.1.val, r.2.val) = (lotOf y).sizes t.val ⦄ := by
  cases y <;> simp only [deposits.Places.sizes, lotOf, Lot.sizes]
  · have := gamma_val
    step as ⟨i, hi⟩
    simp [hi, this]
  · step*
  · simp
theorem placeBytes_spec (W : Words64) (y : deposits.Places) (t : Usize) (h : t.val ≤ 32) :
    deposits.Places.bytes y t ⦃ r => r.val = bothBytes ((lotOf y).sizes t.val) ⦄ := by
  have := Put.usize_max W
  have b : ((lotOf y).sizes t.val).1 ≤ 256 ∧ ((lotOf y).sizes t.val).2 ≤ 256 := by
    cases y <;> simp only [lotOf, Lot.sizes] <;> omega
  unfold deposits.Places.bytes
  refine spec_bind (sizes_spec y t h) fun ⟨a, _⟩ ha => ?_
  have ha := congrArg Prod.fst ha
  dsimp only at ha ⊢
  step as ⟨i, hi⟩
  refine spec_bind (bytes49_spec W i (by omega)) fun j hj => spec_bind (sizes_spec y t h) fun ⟨_, c⟩ hc => ?_
  have hc := congrArg Prod.snd hc
  dsimp only at hc ⊢
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  rw [hr, hj, hi, hk, ha, hc, bothBytes]

end Refine.Serac.Proof
