import Refine.GraupelKeygen.Proof.Rounds
import Refine.GraupelKeygen.Statement.Honest
import Graupel.Keygen.Checks.Main
import Refine.GraupelReshare.Proof.Values
/-! # What the steps of honest parties give together -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
omit X
open Finset Polynomial
open _root_.MoulinUnaided (Held group el)
namespace Honest

theorem deals : Deals := by
  intro U s f k ⟨T2, TN, N128, _⟩ hp
  let nodes := insert 0 (((range s.com.N).filter (s.com.Streamed s.ch.place)).image (· + 1))
  let val (n : ℕ) : ZQ := if n = 0 then (dealt f k : ZQ) else s.stream U false s.ch.place (n - 1) k
  have small : ∀ n ∈ nodes, n ≤ 128 := fun n hn => by
    rcases mem_insert.1 hn with rfl | hn
    · omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hn
      have := mem_range.1 (mem_filter.1 hj).1; omega
  have card : #nodes ≤ s.com.T := by
    have := (travels_count s.com ⟨by omega, TN⟩ hp).1
    exact (card_insert_le _ _).trans (by have := card_image_le (s := (range s.com.N).filter (s.com.Streamed s.ch.place)) (f := (· + 1)); omega)
  let p : ZQ[X] := ∑ n ∈ nodes, C (val n) * ∏ a ∈ nodes.erase n, (Polynomial.X - C (a : ZQ)) * C (Ring.inverse ((n : ZQ) - a))
  have ev (x : ℕ) : p.eval (x : ZQ) = ∑ n ∈ nodes, Graupel.Reshare.basis Nat.cast nodes x n * val n := by
    simp only [p, eval_finset_sum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, Graupel.Reshare.basis, mul_comm]
  have node {x : ℕ} (hx : x ∈ nodes) : ∑ n ∈ nodes, Graupel.Reshare.basis Nat.cast nodes x n * val n = val x := by
    rw [sum_eq_single_of_mem x hx fun n _ hn => ?_, Graupel.Reshare.basis, prod_eq_one fun a ha => ?_, one_mul]
    · exact Ring.mul_inverse_cancel _ (Refine.GraupelReshare.Values.unit_diff (small x hx) (small a (mem_of_mem_erase ha)) (ne_of_mem_erase ha).symm)
    · rw [Graupel.Reshare.basis, prod_eq_zero (mem_erase.2 ⟨hn.symm, hx⟩) (by simp), zero_mul]
  refine ⟨p, ?_, by simpa [val] using (ev 0).trans (node (mem_insert_self _ _)), fun j hj => ⟨ev _, fun h => ?_⟩⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe _)).2 fun n hn => ?_)
    refine (degree_le_natDegree).trans_lt (Nat.cast_lt.2 ?_)
    refine ((natDegree_C_mul_le _ _).trans (natDegree_prod_le _ _)).trans_lt ?_
    refine (sum_le_card_nsmul _ _ 1 fun a _ => (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)).trans_lt ?_
    rw [card_erase_of_mem hn, smul_eq_mul, mul_one]
    have := card_pos.2 ⟨n, hn⟩; omega
  · exact (node (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 hj, h⟩)))).trans (by simp [val])

theorem nodes_at {s : Late} (hv : s.com.Valid U) (hp : s.ch.place < s.com.N) (f k) {j} (hj : j < s.com.N) (h : s.com.Streamed s.ch.place j) :
    s.dealing U f (j + 1) k = s.stream U false s.ch.place j k := by
  obtain ⟨p, -, -, e⟩ := deals U s f k hv hp
  exact (e j hj).2 h
theorem of_limbs {x : ZQ} {r : ℕ → ℕ} (h : ∀ l : Fin 6, r l = x.val % primeQ l) : ofLimbs r = x :=
  Refine.GraupelFhe.eq_of_residues fun i hi => by
    have := ofLimbs_val (r := r) (fun l => h l ▸ Nat.mod_lt _ (primeQ_eq l ▸ Refine.GraupelFhe.prime_pos _)) ⟨i, hi⟩
    rwa [h, primeQ_eq] at this
theorem lands : Lands := by
  intro U a b f hv hc ha hb hne hk hs hd i j y
  have same (pad : Bool) : b.stream U pad i j = a.stream U pad i j := by
    unfold Late.stream; rw [if_neg hne, if_pos rfl, hk, hs, hd]
  have fine : List.Forall₂ (fun (f : Form) (v : List ℕ) => v.length = f.count ∧ ∀ x ∈ v, x < 2 ^ f.bits ∧ (f.modulus = 0 ∨ x < f.modulus))
      (formsQ 15420) (limbsQ 15420 (a.dealing U f (j + 1) + a.stream U true i j)) := by
    rw [formsQ, limbsQ, List.ofFn_eq_map, List.ofFn_eq_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    refine fun l _ => ⟨upTo_length _ _, fun w hw => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
    have := Nat.mod_lt ((a.dealing U f (j + 1) + a.stream U true i j) k).val (show 0 < primeQ l from primeQ_eq l ▸ Refine.GraupelFhe.prime_pos _)
    exact ⟨this.trans_le (Nat.le_pow_clog one_lt_two _), .inr this⟩
  have ey : y = write (formsQ 15420) _ := limbBytes_write 15420 rfl _
  refine ⟨ey ▸ (fits_write fine).1, fun k hk' => ?_⟩
  split_ifs with h
  · rw [same]; exact nodes_at hv ha f k hb h
  · rw [of_limbs (x := (a.dealing U f (j + 1) + a.stream U true i j) k) fun l => by
      rw [ey, (fits_write fine).2, limbsQ, List.getD_eq_getElem (List.ofFn _) _ (by simp), List.getElem_ofFn,
        List.getD_eq_getElem _ _ (by rw [upTo_length]; exact hk'), upTo_getElem], same, Pi.add_apply, add_sub_cancel_right]

theorem joins : Joins := fun f c hc => by
  have hp : 0 < (target c).p := (chain_fine _ (target_fine c (by omega)).1).1.pos
  have : NeZero (target c).p := ⟨hp.ne'⟩
  simp only [digitMask, if_neg (show ¬ 188 ≤ c by omega), mul_sub, sum_sub_distrib]
  rw [← Fin.sum_univ_eq_sum_range fun j => 3 ^ j * digit _ j, Target.digits,
    Graupel.Keygen.Checks.digits_sum _ _ (Graupel.Keygen.Checks.valMinAbs_small hp _), Int.cast_sub, ZMod.coe_valMinAbs, sub_self]

/-- A form is linear in the values and the share of 1. -/
theorem form_sum {N} (v : Public) (z : Fin N → ℕ → Fp) (one : Fin N → Fp) (f : ℕ) :
    ∑ j, v.form U (z j) (one j) f = v.form U (fun i => ∑ j, z j i) (∑ j, one j) f := by
  unfold Public.form
  rw [sum_sub_distrib, sum_comm]
  refine congrArg₂ (· - ·) (sum_congr rfl fun i _ => (mul_sum _ _ _).symm) ?_
  split_ifs <;> simp [sum_mul]
theorem form_add (v : Public) (x y : ℕ → Fp) (f : ℕ) :
    v.form U (fun i => x i + y i) 1 f = ∑ i ∈ range At.long, v.factor U f i * x i + v.form U y 1 f := by
  unfold Public.form
  simp only [mul_add, sum_add_distrib, add_sub_assoc]
theorem check_sum {N} {κ : Type} [Fintype κ] (r : Fin N → Held κ) (c : Moulin.Claim κ) {Δ m} (h : ∑ j, r j = Held.whole Δ m) :
    ∑ j, (r j).check c = Δ * (∑ k, c.a k * m k - c.target) := by
  have h1 : ∑ j, (r j).1 = Δ := (Prod.fst_sum).symm.trans (congrArg Prod.fst h)
  have h2 (k) : ∑ j, (r j).2.2 k = Δ * m k := by
    have := congrArg (·.2.2 k) h
    simpa [Prod.snd_sum, Finset.sum_apply, Held.whole] using this
  simp only [Held.check, Moulin.Claim.check, sum_sub_distrib, ← mul_sum, h1]
  rw [sum_comm]
  simp only [← mul_sum, h2]
  rw [mul_sub, mul_sum, mul_comm Δ c.target]
  exact congrArg₂ (· - ·) (sum_congr rfl fun k _ => by ring) rfl
theorem binds : Binds := by
  intro U N s v forms Δ Δ' m m' hs one long small z w
  have carried (i : ℕ) : ∑ j, (s j).carried i = m (.ofNat _ i) := by
    have := congrArg (·.2.1 (Fin.ofNat _ i)) long
    simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, RowsOf.held, Held.whole, ← map_sum] at this
    refine Eq.trans (sum_congr rfl fun j _ => ?_) ((algebraMap Fp F).injective this)
    unfold Late.carried Late.one
    split_ifs <;> simp
  refine ⟨fun f => ?_, ?_⟩
  · simp only [Late.share, (hs _).1]
    rw [form_sum, one]
    refine congrArg (v.form U · 1 f) (funext fun i => ?_)
    rw [sum_add_distrib, carried, ← sum_mul, one, one_mul]
  · simp only [Late.checkShare, (hs _).1, (hs _).2, sum_add_distrib]
    rw [check_sum _ _ long, sum_comm]
    refine congrArg₂ (· + ·) (congrArg (Δ * ·) ?_) (sum_congr rfl fun r _ => ?_)
    · have e (f : ℕ) : ∑ i : Fin At.long, el (v.factor U f i) * el (m i) = el (∑ i ∈ range At.long, v.factor U f i * m (.ofNat _ i)) := by
        rw [← Fin.sum_univ_eq_sum_range fun i => v.factor U f i * m (.ofNat _ i), el, map_sum]
        exact Fintype.sum_congr _ _ fun i => by rw [map_mul, show Fin.ofNat At.long i.val = i from Fin.ext (Nat.mod_eq_of_lt i.2)]
      simp only [sum_mul]
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun f _ => ?_
      simp only [mul_assoc, ← mul_sum, e]
      rw [← mul_sub, ← map_sub, form_add]
      exact congrArg (w f * el ·) (by ring)
    · rw [check_sum _ _ (small r)]
      refine congrArg (fun t => Δ' r * (t - _)) ?_
      simp only [coords, Module.Basis.equivFun_symm_apply, Algebra.smul_def, mul_comm]
end Honest
end Refine.GraupelKeygen
