import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.RowsParts
import Aggregate.Circuit.Proof.Fidelity.RowsSums
open Aggregate.Iop.Fidelity.Tree

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem prod_take_vals (l : List (Lc R)) (g : E → E) {j : ℕ} (hj : j ≤ l.length) :
    ((l.take j).map fun d => g (val φ σ d)).prod = ∏ y ∈ range j, g (vals φ σ l y) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.take_add_one, List.map_append, List.prod_append, ih (by omega), prod_range_succ,
      List.getElem?_eq_getElem (by omega)]
    simp [← V.vals_getElem φ (show j < l.length by omega)]

theorem spec_ranks (chi p : Lc R) (bits : List (Lc R)) :
    Spec X σ (eachFold X.O bits (p, []) fun x b => do
      let f ← mulAdd X.O b (add X.O chi (one X.O)) (one X.O)
      let q ← mul X.O x.1 f
      pure (q, add X.O x.1 q :: x.2)) fun r =>
      let P := fun l : List (Lc R) =>
        val φ σ p * (l.map fun d => 1 + val φ σ d * (val φ σ chi + 1)).prod
      val φ σ r.1 = P bits ∧ r.2.reverse.length = bits.length ∧
        ∀ j < bits.length, vals φ σ r.2.reverse j = P (bits.take j) + P (bits.take (j + 1)) := by
  set P := fun l : List (Lc R) => val φ σ p * (l.map fun d => 1 + val φ σ d * (val φ σ chi + 1)).prod
  refine (spec_eachFold _ (fun d x => val φ σ x.1 = P d ∧ x.2.reverse.length = d.length ∧
      ∀ j < d.length, vals φ σ x.2.reverse j = P (d.take j) + P (d.take (j + 1))) bits _
      fun d i rest x hl => ?_).mono fun r h1 h => h ⟨by simp [P], rfl, fun j hj => by simp at hj⟩
  refine (V.mulAdd φ i _ _).bind fun f => (V.mul φ x.1 f).bind fun q => .pure fun h1 hq hf hx => ?_
  rw [V.val_add, V.val_one φ h1] at hf
  refine ⟨?_, by simpa using hx.2.1, fun j hj => ?_⟩
  · rw [hq, hx.1, hf]; simp only [P, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  · simp only [List.reverse_cons, List.length_append, List.length_singleton] at hj ⊢
    rw [V.vals_append]
    split_ifs with c
    · rw [hx.2.2 j (by rwa [hx.2.1] at c), List.take_append_of_le_length (by rw [← hx.2.1]; omega),
        List.take_append_of_le_length (by rw [← hx.2.1]; omega)]
    · have e : j = d.length := by rw [hx.2.1] at c; omega
      subst e
      rw [hx.2.1, Nat.sub_self, V.vals_cons_zero, V.val_add, hq, hx.1, hf,
        List.take_append_of_le_length le_rfl, List.take_length,
        List.take_of_length_le (by simp)]
      simp only [P, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring

theorem spec_powers (chi : Lc R) (sb : List (Lc R)) :
    Spec X σ (eachFold X.O sb (chi, one X.O) fun x s => do
      let f ← mulAdd X.O s (add X.O x.1 (one X.O)) (one X.O)
      let chs ← mul X.O x.2 f
      let pw ← sq X.O x.1
      pure (pw, chs)) fun r =>
      σ (stmt 0) = 1 → val φ σ r.2 =
        ∏ i ∈ range sb.length, (vals φ σ sb i * (val φ σ chi ^ 2 ^ i + 1) + 1) := by
  refine (spec_eachFold _ (fun d x => σ (stmt 0) = 1 → val φ σ x.1 = val φ σ chi ^ 2 ^ d.length ∧
      val φ σ x.2 = ∏ i ∈ range d.length, (vals φ σ d i * (val φ σ chi ^ 2 ^ i + 1) + 1)) sb _
      fun d i rest x hl => ?_).mono fun r h1 h _ => (h (fun h1' => ⟨by simp, by simp [V.val_one φ h1']⟩) h1).2
  refine (V.mulAdd φ i _ _).bind fun f => (V.mul φ x.2 f).bind fun c => (V.sq φ x.1).bind fun w =>
    .pure fun h1 hw hc hf hx _ => ?_
  obtain ⟨hx1, hx2⟩ := hx h1
  rw [V.val_add, V.val_one φ h1, hx1] at hf
  simp only [List.length_append, List.length_singleton]
  refine ⟨by rw [hw, hx1, ← pow_mul, pow_succ], ?_⟩
  rw [hc, hx2, hf, prod_range_succ]
  congr 1
  · exact prod_congr rfl fun k hk => by
      rw [V.vals_append φ d [i] k, if_pos (mem_range.1 hk)]
  · rw [V.vals_append, if_neg (lt_irrefl _), Nat.sub_self, V.vals_cons_zero]

def Pairs (φ : R →ₐ[K] E) (σ : ℕ → K) (c : E) (d : List (Lc R)) (a : Lc R × List (Lc R × Lc R)) : Prop :=
  val φ σ a.1 = c ^ 2 ^ d.length ∧ a.2.length = d.length ∧ ∀ k < d.length,
    val φ σ (a.2.getD k ([], [])).1 = 1 + vals φ σ d k ∧
      val φ σ (a.2.getD k ([], [])).2 = vals φ σ d k * c ^ 2 ^ k

theorem pairs_step (c : E) (d : List (Lc R)) (x : Lc R) (a : Lc R × List (Lc R × Lc R)) :
    Spec X σ (powerPair X.O a x) fun r => Pairs φ σ c d a → Pairs φ σ c (d ++ [x]) r := by
  refine (V.mul φ x a.1).bind fun y => (V.sq φ a.1).bind fun w => .pure fun h1 hw hy ha => ?_
  refine ⟨by rw [hw, ha.1, List.length_append, List.length_singleton, ← pow_mul, pow_succ],
    by simp [ha.2.1], fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  rw [V.vals_append]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (ha.2.1 ▸ h)]; exact ha.2.2 k h
  · obtain rfl : k = d.length := by omega
    rw [List.getD_append_right _ _ _ _ ha.2.1.le, ha.2.1, Nat.sub_self, List.getD_cons_zero,
      V.vals_cons_zero, V.val_compl φ h1, hy, ha.1]
    exact ⟨rfl, rfl⟩

theorem pairs_nil (c : Lc R) : Pairs φ σ (val φ σ c) [] (c, []) := ⟨by simp, rfl, fun k hk => by simp at hk⟩

theorem spec_products (f : List (Lc R × Lc R)) :
    Spec X σ (eachFold X.O f [one X.O] fun pre x => do
      let t ← mul X.O (pre.getLastD []) (add X.O x.1 x.2)
      pure (pre ++ [t])) fun pre => ∀ j ≤ f.length, vals φ σ pre j =
        ∏ k ∈ range j, (val φ σ (f.getD k ([], [])).1 + val φ σ (f.getD k ([], [])).2) := by
  refine (spec_eachFold _ (fun d pre => pre.length = d.length + 1 ∧ ∀ j ≤ d.length, vals φ σ pre j =
      ∏ k ∈ range j, (val φ σ (f.getD k ([], [])).1 + val φ σ (f.getD k ([], [])).2)) f _
      fun d x rest pre hl => ?_).mono fun r h1 h => (h ⟨rfl, fun j hj => ?_⟩).2
  · refine (V.mul φ _ _).bind fun t => .pure fun _ ht hp => ⟨by simp [hp.1], fun j hj => ?_⟩
    rw [List.length_append, List.length_singleton] at hj
    rw [V.vals_append]
    split_ifs with h
    · exact hp.2 j (by omega)
    · obtain rfl : j = d.length + 1 := by omega
      have e : val φ σ (pre.getLastD []) = vals φ σ pre d.length := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hp.1]; simp
      have ex : f.getD d.length ([], []) = x := by simp [hl]
      rw [hp.1, Nat.sub_self, V.vals_cons_zero, ht, e, hp.2 _ le_rfl, prod_range_succ, ex, V.val_add]
  · obtain rfl : j = 0 := by simpa using hj
    simp [V.val_one φ h1]

theorem spec_below (n : ℕ) (f : List (Lc R × Lc R)) (pre sb : List (Lc R)) :
    Spec X σ (eachFold X.O (List.range n).reverse (([], one X.O) : Lc R × Lc R) fun a j => do
      let x := f.getD j ([], [])
      let t ← mul X.O a.2 x.1
      let t ← mul X.O t (ofList pre j)
      let acc ← mulAdd X.O (ofList sb j) t a.1
      let fs ← mulAdd X.O (ofList sb j) (add X.O x.1 x.2) x.1
      let hi ← mul X.O a.2 fs
      pure (acc, hi)) fun r => val φ σ r.1 = ∑ k ∈ range n, vals φ σ sb k *
        ((∏ i ∈ Ico (k + 1) n, (vals φ σ sb i * (val φ σ (f.getD i ([], [])).1 +
          val φ σ (f.getD i ([], [])).2) + val φ σ (f.getD i ([], [])).1)) *
          val φ σ (f.getD k ([], [])).1 * vals φ σ pre k) := by
  set sel : ℕ → E := fun i => vals φ σ sb i * (val φ σ (f.getD i ([], [])).1 +
    val φ σ (f.getD i ([], [])).2) + val φ σ (f.getD i ([], [])).1
  refine (spec_eachFold _ (fun d (a : Lc R × Lc R) => val φ σ a.2 = ∏ i ∈ Ico (n - d.length) n, sel i ∧
      val φ σ a.1 = ∑ k ∈ Ico (n - d.length) n, vals φ σ sb k *
        ((∏ i ∈ Ico (k + 1) n, sel i) * val φ σ (f.getD k ([], [])).1 * vals φ σ pre k)) _ _
      fun d j rest a hl => ?_).mono fun r h1 h => ?_
  · have hd : d.length < n := by
      have := congrArg List.length hl
      simp at this
      omega
    have hj : j = n - (d.length + 1) := by
      have := congrArg (·[d.length]?) hl
      simp [hd] at this
      omega
    refine (V.mul φ _ _).bind fun t => (V.mul φ _ _).bind fun u => (V.mulAdd φ _ _ _).bind fun acc =>
      (V.mulAdd φ _ _ _).bind fun fs => (V.mul φ _ _).bind fun hi => .pure fun _ h5 h4 h3 h2 h1 ha => ?_
    rw [List.length_append, List.length_singleton, ← hj, prod_eq_prod_Ico_succ_bot (by omega),
      sum_eq_sum_Ico_succ_bot (by omega), show j + 1 = n - d.length by omega, ← ha.1, ← ha.2, h5, h4, h3,
      h2, h1, V.val_add]
    exact ⟨mul_comm _ _, rfl⟩
  · have := (h ⟨by simp [V.val_one φ h1], by simp⟩).2
    rwa [List.length_reverse, List.length_range, Nat.sub_self, ← range_eq_Ico] at this

theorem spec_prefixSum (n s : ℕ) (pt : Pt R) (chi : Lc R) (sb : List (Lc R)) (hn : 4 ≤ n)
    (hs : s < 2 ^ (n + 1)) :
    Spec X σ (prefixSum X.O (Tree.toList n pt) chi sb) fun c =>
      (∀ i ≤ n, vals φ σ sb i = Iop.bitsOf s i) →
      (∀ i < n, (Iop.bitsOf s n : E) * Iop.bitsOf s i = 0) →
      val φ σ c = ∑ x ∈ range s, eqv n (pv φ σ pt) x * val φ σ chi ^ x +
        (∏ i ∈ range 4, (1 + pv φ σ pt i * (1 + val φ σ chi ^ 2 ^ i))) *
          ∏ i ∈ Ico 4 n, (1 + pv φ σ pt i) := by
  unfold prefixSum
  refine (spec_eachFold _ (Pairs φ σ (val φ σ chi)) _ _ fun d x _ a _ => pairs_step _ d x a).bind fun f =>
    (spec_products (φ := φ) f.2).bind fun pre => (spec_below (φ := φ) _ f.2 pre sb).bind fun r =>
    (V.mulAdd φ _ _ _).bind fun all => (V.prod φ _).bind fun above => (V.mulAdd φ _ _ _).mono
    fun c _ hc ha hall hr hpre hf hb hz => ?_
  obtain ⟨-, hl, hf⟩ := hf (pairs_nil chi)
  rw [V.length_toList] at hl hf hr hall
  set q := pv φ σ pt
  set χ := val φ σ chi
  have f0 : ∀ k < n, val φ σ (f.2.getD k ([], [])).1 = 1 + q k := fun k hk => by
    rw [(hf k hk).1, V.vals_toList φ pt hk]
  have f1 : ∀ k < n, val φ σ (f.2.getD k ([], [])).2 = q k * χ ^ 2 ^ k := fun k hk => by
    rw [(hf k hk).2, V.vals_toList φ pt hk]
  have hp : ∀ j ≤ n, vals φ σ pre j = ∏ k ∈ range j, (1 + q k + q k * χ ^ 2 ^ k) := fun j hj => by
    rw [hpre j (hl ▸ hj)]
    exact prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      rw [f0 k (by omega), f1 k (by omega)]
  have hlow : val φ σ r.1 = ∑ x ∈ range (s % 2 ^ n), eqv n q x * χ ^ x := by
    rw [hr, sum_below (V.two φ X)]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    rw [hb k hk.le, f0 k hk, hp k hk.le, prod_congr rfl fun i hi => by
      rw [hb i (mem_Ico.1 hi).2.le, f0 i (mem_Ico.1 hi).2, f1 i (mem_Ico.1 hi).2]]
  have htop : val φ σ all = ∑ x ∈ range s, eqv n q x * χ ^ x := by
    rw [hall, hlow]
    change vals φ σ sb n * vals φ σ pre n + _ = _
    rw [hb n le_rfl, hp n le_rfl]
    by_cases b : s.testBit n
    · obtain rfl : s = 2 ^ n := Nat.eq_of_testBit_eq fun i => by
        rcases lt_trichotomy i n with h | rfl | h
        · have := hz i h
          simp only [Iop.bitsOf, b, if_true, one_mul, ite_eq_right_iff, one_ne_zero, imp_false,
            Bool.not_eq_true] at this
          rw [this, Nat.testBit_two_pow_of_ne h.ne']
        · rw [b, Nat.testBit_two_pow_self]
        · rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right two_pos h)),
            Nat.testBit_two_pow_of_ne h.ne]
      simp [Iop.bitsOf, sum_all]
    · have : s < 2 ^ n := Nat.lt_pow_two_of_testBit s fun i hi => by
        rcases hi.eq_or_lt with rfl | h
        · simpa using b
        · exact Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right two_pos h))
      simp [Iop.bitsOf, b, Nat.mod_eq_of_lt this]
  rw [hc, htop, ha, add_comm]
  change _ + vals φ σ pre 4 * _ = _
  rw [hp 4 hn, prod_Ico_eq_prod_range, List.length_drop, List.length_map, hl]
  congr 2
  · exact prod_congr rfl fun k _ => by ring
  · refine prod_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [V.vals_drop, V.vals_map φ _ _ _ (by omega), ← List.getD_eq_getElem _ ([], []), f0 _ (by omega)]

theorem spec_rankLeft (n : ℕ) (pt : Pt R) (chi chip : Lc R) (step bits : List (Lc R)) :
    Spec X σ (rankLeft X.O chi chip step bits (Tree.toList n pt)) fun c => bits.length = 2 ^ n →
      val φ σ chi ≠ 1 → val φ σ c =
        (val φ σ chi + 1)⁻¹ * ∑ x ∈ range (2 ^ n), eqv n (pv φ σ pt) x * vals φ σ step x +
        val φ σ chip * ∑ x ∈ range (2 ^ n),
          eqv n (pv φ σ pt) x * val φ σ chip ^ x * (1 + vals φ σ bits x) := by
  unfold rankLeft
  refine (eqTabs_fours (φ := φ) _).bind fun t => (fold_fours (φ := φ) step t).bind fun set =>
    spec_hintE.bind fun y => (V.assertMul φ _ _ _).bind fun _ =>
    (spec_turns _ (Pairs φ σ (val φ σ chip)) _ (fun d x _ a _ => pairs_step _ d x a) _ [] _ rfl).bind fun f =>
    (tensor_fours (φ := φ) f.2).bind fun u => (fold_fours (φ := φ) _ u).bind fun unset =>
    (V.mulAdd φ _ _ _).mono fun c h1 hc hun hu hf hy _ hset ht hb hχ => ?_
  obtain ⟨-, hl, hf⟩ := hf (pairs_nil chip)
  rw [List.nil_append] at hl hf
  rw [V.length_toList] at hl hf ht
  have ne : val φ σ chi + 1 ≠ 0 := fun h => hχ (by linear_combination h - V.two φ X)
  rw [V.val_add, V.val_one φ h1, hset _ _ ht] at hy
  rw [hc, hun _ _ hu, hl, add_comm, eq_comm, ← (eq_inv_mul_iff_mul_eq₀ ne).2 ?_]
  · congr 2
    refine sum_congr rfl fun x hx => ?_
    have hx := mem_range.1 hx
    rw [← overBits_power _ _ n x hx, nots, V.vals_map_val φ _ (1 + ·) (V.val_compl φ h1) _ _ (hb ▸ hx)]
    congr 1
    refine prod_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    cases x.testBit k
    · simpa [V.vals_toList φ pt hk] using (hf k hk).1.symm
    · simpa [V.vals_toList φ pt hk] using (hf k hk).2.symm
  · rw [mul_comm, hy]
    exact sum_congr rfl fun x _ => congrArg (· * _) (V.eqv_congr (fun k hk => V.vals_toList φ pt hk) x)

variable [Algebra (ZMod 2) K] {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

theorem rankEnd_ok (hn : 4 ≤ M.n) (hs : M.s < 2 ^ (M.n + 1)) : RankEndOk X φ σ M := by
  intro chi chip claim step bits sb pt v
  unfold rankEnd
  refine (spec_rankLeft (φ := φ) _ pt chi chip step bits).bind fun a =>
    (spec_scope (spec_prefixSum (φ := φ) _ M.s pt chi sb hn hs)).bind fun b => (V.mul φ _ _).bind fun d =>
    (V.mul φ _ _).bind fun x => (V.mulAdd φ _ _ _).bind fun y => (V.assertEq φ _ _).mono
    fun _ h1 he hy hx hd hb ha D hB hbl _ hD hχ hz => ?_
  dsimp only
  have e1 : ∀ x ∈ range (2 ^ M.n), vals φ σ step x = D x := fun x hx => hD.2 x (mem_range.1 hx)
  have e2 : ∀ x ∈ range (2 ^ M.n), vals φ σ bits x = if x ∈ M.bm then 1 else 0 :=
    fun x hx => hB.1 x (mem_range.1 hx)
  rw [← he, hy, hx, hd, hb hB.2 hz, ha hbl hχ, V.val_one φ h1, one_mul, add_comm,
    sum_congr rfl fun x hx => congrArg (eqv M.n (pv φ σ pt) x * ·) (e1 x hx),
    sum_congr rfl fun x hx => congrArg
      (fun z => eqv M.n (pv φ σ pt) x * val φ σ chip ^ x * (1 + z)) (e2 x hx)]

theorem rankStart_ok : RankStartOk X φ σ M kw0 kw1 := by
  intro chi bits sb
  unfold rankStart
  refine (spec_need _).bind fun _ => ?_
  refine (V.seqAt _ (fun x (_ : Unit) => val φ σ (Tree.ofList sb M.n) * val φ σ x = 0) (sb.take M.n)
    fun x _ => (V.mul φ _ x).bind fun z => (V.assertZero φ z).mono fun _ _ h hz => by
      simp only [shapeOf] at hz; rw [← hz]; exact h).bind
    fun _ => ?_
  refine (spec_turns (fun x _ => sq X.O x) (fun d x => val φ σ x = val φ σ chi ^ 2 ^ d.length)
    (List.range 4) (fun d i rest b _ => (V.sq φ b).mono fun c _ h hb => by
      rw [h, hb, List.length_append, List.length_singleton, ← pow_mul, pow_succ])
    (List.range 4) [] chi rfl).bind fun p => ?_
  refine (spec_ranks (φ := φ) chi p bits).bind fun r => (spec_powers (φ := φ) chi sb).bind fun c =>
    (V.assertEq φ r.1 c.2).bind fun _ => .pure fun h1 he hc hr hp hz hn hB => ?_
  simp only [shapeOf, Bool.and_eq_true, beq_iff_eq] at hn
  obtain ⟨hbl, hsl⟩ := hn
  have hp' : val φ σ p = val φ σ chi ^ 16 := by rw [hp (by simp)]; simp
  have hb : ∀ y < 2 ^ M.n, vals φ σ bits y = if y ∈ M.bm then 1 else 0 := hB.1
  have hs : ∀ i ≤ M.n, vals φ σ sb i = Iop.bitsOf M.s i := hB.2
  have hP : ∀ j ≤ 2 ^ M.n, val φ σ p * ((bits.take j).map fun d => 1 + val φ σ d * (val φ σ chi + 1)).prod =
      val φ σ chi ^ 16 * ∏ y ∈ range j, (1 + (if y ∈ M.bm then 1 else 0) * (val φ σ chi + 1)) := by
    intro j hj
    rw [prod_take_vals bits (fun v => 1 + v * (val φ σ chi + 1)) (by omega), hp']
    exact congrArg _ (prod_congr rfl fun y hy => by rw [hb y (by have := mem_range.1 hy; omega)])
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have key : val φ σ r.1 =
      val φ σ chi ^ 16 * ∏ y ∈ range (2 ^ M.n), (1 + (if y ∈ M.bm then 1 else 0) * (val φ σ chi + 1)) := by
    rw [hr1, ← hP _ le_rfl, ← hbl, List.take_length]
  dsimp only
  refine ⟨hbl, hsl, fun i hi => ?_, ?_, ⟨by rw [hr2, hbl], fun x hx => ?_⟩⟩
  · have := (hz.2 i (by simp [hsl]; omega) (by rw [hz.1]; simp [hsl]; omega))
    rw [List.getElem_take] at this
    rw [← hs M.n le_rfl, ← hs i hi.le, V.vals_getElem φ (i := i) (show i < sb.length by omega)]
    exact this
  · rw [← key, he, hc h1, hsl]
    exact prod_congr rfl fun i hi => by rw [hs i (by have := mem_range.1 hi; omega)]; ring
  · show vals φ σ r.2.reverse x = _
    rw [hr3 x (by rw [hbl]; exact hx)]
    beta_reduce
    rw [hP x hx.le, hP (x + 1) hx]

end Aggregate.Iop.Fidelity.Rows
