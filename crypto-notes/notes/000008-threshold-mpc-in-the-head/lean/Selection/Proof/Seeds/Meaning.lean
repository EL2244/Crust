import Selection.Proof.Seeds.Hybrids
import Selection.Proof.Ratio.Toy
import Selection.Spec.Seeds.Meaning
/-! The tests of the games on trees. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
open Ratio.Toy
variable {O : Sig} {lam s m : Nat} {Q A : Type} {f : (q : O.Q) → O.R q}

theorem pr_testing (q : Q) (test : A → Prog O Bool) (w : Q → Prog O A) :
    pr f (testing q test) w = ex f (w q) fun a => ex f (test a) accept := by
  simp [pr, testing, stage, ex_mapList_cons]

theorem accept_eq (b : Bool) : accept b = ind (b = true) := ind_bool b

theorem avg_vec_eq (v : Blocks lam m) : avg (fun x => ind (x = v)) = 1 / 2 ^ (lam * m) := by
  rw [avg_ind_eq, card_vector, card_bitVec, ← Nat.pow_mul]; simp

theorem avg_vec_one (a : BitVec lam) : avg (fun x : Blocks lam 1 => ind (x.toArray = #[a])) = 1 / 2 ^ lam := by
  have := avg_vec_eq #v[a]
  simpa only [← Vector.toArray_inj, Nat.mul_one] using this

theorem append_z (a b : Opening lam m) : (a ++ b).z = a.z ++ b.z := rfl
theorem append_outs (a b : Opening lam m) : (a ++ b).outs = a.outs ++ b.outs := rfl

theorem prfPinned : PrfPinned := by
  intro O f lam s m
  refine ⟨?_, ?_, fun B => ?_⟩
  · simp [advPrf, adv_eq, pr_testing, ex_prfWorld, ex_mapList_cons, fresh, constant, Keyed.uniform, accept_eq,
      ind_true, ex_vec, avg_vec_eq]
  · simp [advPrf, adv_eq, pr_testing, ex_prfWorld, ex_mapList_cons, fresh, saltItself, Keyed.uniform, accept_eq,
      ind_true, ex_vec, avg_vec_one]
  · have : pr f B (prfWorld keyItself) = pr f B (prfWorld .uniform) :=
      ex_congr _ fun _ => ex_mapList_congr (fun l _ g => by
        simp only [ex_prfWorld]
        exact ex_congr _ fun salt => ex_mapList_congr (fun _ _ g => by
          simp [fresh, keyItself, Keyed.uniform, vec]) _) _
    rw [advPrf, adv_eq, this, Rat.sub_self]

theorem treePinned : TreePinned := by
  intro O f lam s m T Λ one two
  refine ⟨?_, ?_, ?_, fun B q D hB => ?_⟩
  · simp [adv_eq, pr_testing, one, treeReal, treeIdeal, uniformOpening, walk, constant, Paths.cover, Paths.leaves,
      ex_mapList_cons, accept_eq, append_z, ind_true, ex_bits, ind_and, avg_mul_left,
      avg_mul_right, avg_eq_left]
    simp only [Lean.Grind.Semiring.pow_add, Nat.mul_two, Rat.div_def, Rat.inv_mul_rev, Rat.one_mul]
  · simp [adv_eq, pr_testing, two, treeReal, treeIdeal, uniformOpening, walk, keyTwice, Paths.cover, Paths.leaves,
      ex_mapList_cons, accept_eq, append_z, ind_true, ex_bits, List.lookup, avg_eq_right]
  · simp [adv_eq, pr_testing, treeReal, treeIdeal, uniformOpening, walk, constant, Paths.cover, Paths.leaves,
      ex_mapList_cons, accept_eq, append_outs, ind_true, ex_vec, avg_vec_eq]
  · rw [treeHybrids _ _ _ _ f _ _ B q D hB]
    simp [advPrf, Adv.adv, Rat.sub_self, sumTo_eq, lsum_zero]

theorem budgetsPinned : BudgetsPinned := by
  intro n q B
  refine ⟨fun _ i => ⟨by simp, fun x hx => ?_⟩, fun h => ?_, fun h => ?_, ?_, fun h => ?_⟩
  · rw [List.eq_of_mem_replicate hx]; simp; omega
  · have := (h 0 0).1; simp at this; omega
  · simpa using (h 0 1).2 [0] (by simp)
  · exact ⟨by decide, fun _ _ _ _ _ => ⟨by decide, fun _ => trivial⟩⟩
  · have := h.2 0 0 (.replicate (q + 1) (0, [])) (by simp) fun x hx => by
      have := List.of_mem_zip hx
      simp only [PrfFits, List.eq_of_mem_replicate this.1, List.eq_of_mem_replicate this.2]; rfl
    exact absurd this.1 (by decide)

theorem ex_enc {n : Nat} (E : Cipher n n) (k x : BitVec n) (g : BitVec n → Rat) :
    ex ((HiddenToy.cipher n).fns E) (HiddenToy.enc k x) g = g (E.enc k x) := rfl

theorem guessingOneKey : GuessingOneKey := by
  intro n F lab B C
  refine ⟨fun E k salt v => by simp [F, lab, C, withFns_enc], fun v b x => ?_, ⟨by simp, fun x hx => ?_⟩, ?_, ?_⟩
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    simp [lab, prob_eq, expect_bind, expect_bits, avg_eq_left]
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨Nat.le_refl _, fun salt => ⟨by simp [labelsOf, lab], fun x => List.countP_le_length⟩⟩
  · simp [meanCalls, B, C, Adv.play, testing, prfWorld, Keyed.uniform, mapList, vec, CipherIn.logged, simulate_enc,
      expect_bind, HiddenToy.cipher, List.eraseDups_cons, icm_const]
  · have (E : Cipher n n) : advPrf (C.fns E) F B =
        (avg fun salt => avg fun k => ind (E.enc k salt = E.enc 0 salt)) - 1 / 2 ^ n := by
      simp [advPrf, adv_eq, B, C, F, pr_testing, ex_prfWorld, ex_mapList_cons, fresh, Keyed.uniform, accept_eq,
        ex_enc, ex_vec, ex_bits, avg_vec_one]
    simp only [this, icm, expect_sub, expect_const, expect_avg_comm]
    have (salt k : BitVec n) : (idealCipher n n).expect (fun E => ind (E.enc k salt = E.enc 0 salt)) =
        1 / 2 ^ n + ind (k = 0) * (1 - 1 / 2 ^ n) := by
      by_cases h : k = 0
      · subst h; simp only [ind_true trivial, expect_const]; grind
      · rw [ind_false h]; have := icm_two_keys (Ne.symm h) salt salt; rw [icm] at this; grind
    simp only [this, avg_add, avg_const, avg_mul_right, avg_eq_left]; grind

theorem withinMeans : WithinMeans := fun x b => by unfold Within; grind

theorem distinctCalls : DistinctCalls := by
  intro n hn dec calls
  have h01 : (0#n) ≠ 1#n := by simp; omega
  simp only [calls, dec, meanCalls, CipherIn.logged, bind_eq, simulate_bind, simulate_enc,
    simulate_ask (S := HiddenToy.O n)]
  refine ⟨?_, ?_, icm_valid fun E hE => ?_, ?_, ?_⟩
  case refine_3 => simp [HiddenToy.cipher, List.eraseDups_cons, CipherQ.call, Cipher.answer, (hE _ _).1]
  all_goals simp [HiddenToy.cipher, List.eraseDups_cons, icm_const, CipherQ.call, Cipher.answer, h01]

theorem mean_guess (n : Nat) : icm (fun E : Cipher n n =>
    (avg fun salt => avg fun k => ind (E.enc k salt = E.enc 0 salt)) - 1 / 2 ^ n) = (1 - 1 / 2 ^ n) / 2 ^ n := by
  simp only [icm, expect_sub, expect_const, expect_avg_comm]
  have (salt k : BitVec n) : (idealCipher n n).expect (fun E => ind (E.enc k salt = E.enc 0 salt)) =
      1 / 2 ^ n + ind (k = 0) * (1 - 1 / 2 ^ n) := by
    by_cases h : k = 0
    · subst h; simp only [ind_true trivial, expect_const]; grind
    · rw [ind_false h]; have := icm_two_keys (Ne.symm h) salt salt; rw [icm] at this; grind
  simp only [this, avg_add, avg_const, avg_mul_right, avg_eq_left]; grind

theorem guessingInTree : GuessingInTree := by
  intro n hn T Λ labT labΛ siblings guess ok C
  have hne (salt : BitVec n) : salt ≠ salt ^^^ 1#n := fun e => by
    have := congrArg (·.getLsbD 0) e
    simp [hn] at this
  refine ⟨fun E k salt v => by simp [T, labT, C, withFns_enc], fun E k salt v => by simp [Λ, labΛ, C, withFns_enc],
    fun v b x => ?_, fun v b x => ?_, ⟨by simp, fun x hx => ?_⟩, ⟨by simp, fun x hx => ?_⟩, ?_, ?_⟩
  · match b with
    | 0 => simp [labT, prob_eq, expect_bind, expect_bits, avg_eq_left]
    | 1 =>
      have (a : BitVec n) : a ^^^ 1#n = x ↔ a = x ^^^ 1#n := by grind
      simp [labT, prob_eq, expect_bind, expect_bits, avg_eq_left, this]
  · obtain rfl : b = 0 := Subsingleton.elim _ _
    simp [labΛ, prob_eq, expect_bind, expect_bits, avg_eq_left]
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨Nat.le_refl _, by decide, fun salt => ⟨by simp [labelsOf, labT, Paths.inner, Paths.leaves, hne],
      fun x => List.countP_le_length⟩⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨by decide, Nat.le_refl _, fun salt => ⟨by simp [labelsOf, labΛ, Paths.inner, Paths.leaves],
      fun x => List.countP_le_length⟩⟩
  · refine icm_valid fun E hE => ?_
    have (k salt : BitVec n) : ¬E.enc k salt = E.enc k (salt ^^^ 1#n) := fun e => hne salt (by
      have := congrArg (E.dec k) e
      rwa [(hE k _).1, (hE k _).1] at this)
    simp [adv_eq, pr_testing, siblings, C, T, treeReal, treeIdeal, uniformOpening, walk, Paths.cover, Paths.leaves,
      ex_mapList_cons, accept_eq, append_z, ex_bits, ex_enc, List.lookup, avg_eq_right, this, ind_false]
    grind
  · rw [← mean_guess]
    refine congrArg icm (funext fun E => ?_)
    simp [adv_eq, pr_testing, guess, C, Λ, treeReal, treeIdeal, uniformOpening, walk, Paths.cover, Paths.leaves,
      ex_mapList_cons, accept_eq, ex_bits, ex_enc, ex_vec, avg_vec_one]

theorem namesAreRead : NamesAreRead := by
  intro O f n F T
  constructor
  · simp [advPrf, adv_eq, pr_testing, ex_prfWorld, ex_mapList_cons, fresh, F, Keyed.uniform, accept_eq,
      ind_true, ex_vec, avg_vec_one]
  · simp [adv_eq, pr_testing, T, treeReal, treeIdeal, uniformOpening, walk, Paths.cover, Paths.leaves,
      ex_mapList_cons, accept_eq, append_z, ind_true, ex_bits, List.lookup, avg_eq_left]

end Selection.Seeds
