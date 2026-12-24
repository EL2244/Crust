import Selection.Proof.Seeds.Meaning
import Selection.Proof.Seeds.Oracle
import Selection.Proof.Seeds.Crowded
/-! A guess of the seed through the oracle. -/
namespace Selection.Seeds
open Faest Faest.Enum Hashed
open Faest.Prog hiding pure bind
open Ratio.Toy
variable {n : Nat}

theorem avg_two_inputs {x y : Input n n 1} (h : x ≠ y) :
    avg (fun H : Table n n 1 1 => ind ((H x)[0] = (H y)[0])) = 1 / 2 ^ n := by
  rw [avg_upd x]
  simp only [upd_same, upd_ne _ _ (Ne.symm h)]
  refine (avg_congr fun H => ?_).trans (avg_const _)
  rw [← avg_vec_one (H y)[0]]
  refine avg_congr fun v => ind_congr ?_
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [a], _ => simp

theorem guessingBySeed : GuessingBySeed := by
  intro n lab B R
  refine ⟨fun H E k salt v => ?_, fun v b x => ?_, ⟨by simp, fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · refine congrArg Prog.pure (Vector.ext fun i hi => ?_)
    match i, hi with
    | 0, _ => exact (Vector.getElem_append_left (xs := H _) (by decide)).symm
    | 1, _ => simp [R, toyOracle, lab, Cipher.answer]
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    simp [lab, prob_eq, expect_bind, expect_bits, avg_eq_left]
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨Nat.le_refl _, by simp [names], fun salt => ⟨by simp [labelsOf, lab], fun x => List.countP_le_length⟩⟩
  · simp [OracleIn.cipherCalls, OracleIn.cipher, meanCalls, B, R, Adv.play, testing, prfWorld, Keyed.uniform, mapList, vec,
      CipherIn.logged, expect_bind, toyOracle, ask, icm_const]
  · simp [OracleIn.oracleCalls, OracleIn.mean, OracleIn.seen, B, R, Adv.play, testing, prfWorld, Keyed.uniform, mapList, vec,
      expect_bind, toyOracle, ask, List.eraseDups_cons, icm_const]
  · have (H : Table n n 1 1) (E : Cipher n n) : advPrf (R.fns H E) (toyLeaf n) B =
        (avg fun salt => avg fun k => ind ((H (salt, k, 0))[0] = (H (salt, 0, 0))[0])) - 1 / 2 ^ n := by
      simp [advPrf, adv_eq, B, R, toyLeaf, toyOracle, pr_testing, ex_prfWorld, ex_mapList_cons, fresh, Keyed.uniform,
        accept_eq, vec, ex_bits]
      exact congrArg (_ - ·) ((avg_congr fun salt => avg_eq_bits (H (salt, 0, 0))[0] ▸ avg_congr fun _ =>
        ind_congr eq_comm).trans (avg_const _))
    simp only [OracleIn.mean, this, icm_const, expect_sub, expect_const, expect_avg_comm]
    have (salt k : BitVec n) : (randomTable n n 1 1).expect (fun H => ind ((H (salt, k, 0))[0] = (H (salt, 0, 0))[0])) =
        1 / 2 ^ n + ind (k = 0) * (1 - 1 / 2 ^ n) := by
      by_cases h : k = 0
      · subst h; simp only [ind_true trivial, expect_const]; grind
      · rw [ind_false h, expect_table, avg_two_inputs (fun e => h (congrArg (·.2.1) e))]; grind
    simp only [this, avg_add, avg_const, avg_mul_right, avg_eq_left]; grind

theorem zkHashedFits : ZkHashedFits := by
  intro n hn X R sim labT labΛ
  have hne (x : BitVec n) : x ≠ ~~~x := fun e => by
    have := congrArg (·.getLsbD 0) e
    simp [hn] at this
  refine ⟨fun f pk w ch _ => ⟨fun g => ?_, fun g => ?_⟩, fun _ => ⟨Nat.le_refl 1, fun j => ?_, Nat.le_refl 1,
    (by decide : [1, 2].Nodup)⟩, fun _ => (by decide : (names 1 [2]).Nodup), fun H E k salt v => ?_, (guessingBySeed n).1,
    fun v b x => ?_, (guessingBySeed n).2.1, fun _ salt => ⟨?_, fun x => List.countP_le_length⟩,
    fun _ _ _ _ a => ⟨atMost_query.2 ⟨fun h => ?_, fun _ _ => trivial⟩, fun h => absurd h.1 (by decide)⟩⟩
  · simp [X, Scheme.realTriple, OneTree.session, toyTree, treeReal, walk, toyShown, expect_bind, Scheme.phi, coinsOnly]
    cases ch <;> rfl
  · simp [X, sim, OneTree.session, toyTree, treeIdeal, uniformOpening, Paths.cover, Paths.leaves, mapList, expect_bind,
      coinsOnly]
  · match j with
    | 0 => exact Nat.le_refl 1
    | j + 1 => simp [X, toyTree, Paths.level]
  · refine congrArg Prog.pure (Vector.ext fun i hi => ?_)
    match i, hi with
    | 0, _ | 1, _ => simp [R, OracleIn.cipher, toyOracle, labT, Cipher.answer]
  · match b with
    | 0 => simp [labT, prob_eq, expect_bind, expect_bits, avg_eq_left]
    | 1 => simp [labT, prob_eq, expect_bind, expect_bits, avg_eq_left, BitVec.not_eq_comm]
  · simp [X, toyTree, labelsOf, labT, labΛ, Paths.inner, Paths.leaves, hne]
  · simp [R, X, OracleIn.calls, toyOracle, toyTree, isOpen, names, Paths.leaves] at h

theorem namesApart : NamesApart := fun b nodes hn hb =>
  List.pairwise_map.2 (hn.imp_of_mem fun hx hy hne e => hne (by
    simpa [Nat.mod_eq_of_lt (hb _ hx), Nat.mod_eq_of_lt (hb _ hy)] using congrArg BitVec.toNat e))

theorem hashedFastLevel : HashedFastLevel := by
  intro qp c h hq hc hh
  have hx : (qp : Rat) ≤ 2 ^ 64 := by exact_mod_cast hq
  have h0 : (0 : Rat) ≤ qp := Rat.natCast_nonneg
  have h1 := Rat.mul_le_mul_of_nonneg_right hx hc
  have h2 := Rat.mul_le_mul_of_nonneg_right hx h0
  have h3 := Rat.mul_le_mul_of_nonneg_right (pow_mono h0 hx 3) h0
  have e : ((factorial (3 + 1) : Nat) : Rat) = 24 := rfl
  have e' : ((24 : Rat) * 2 ^ (128 * 3))⁻¹ = 24⁻¹ * ((2 : Rat) ^ 128)⁻¹ * ((2 : Rat) ^ 256)⁻¹ := by decide +kernel
  simp only [bound, added, e, e', Rat.div_def]
  push_cast
  grind

end Selection.Seeds
