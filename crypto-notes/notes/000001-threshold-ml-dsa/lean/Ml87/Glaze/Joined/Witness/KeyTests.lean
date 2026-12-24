import Ml87.Glaze.Joined.Statement.Met
import Ml87.Glaze.Joined.Proof.Check.Main
import Ml87.Glaze.Joined.Proof.Runs.Driven
/-! # A deal that passes all tests, with a key of which neither part is zero -/
noncomputable section
namespace Glaze.Game.Joined.Check
open Common hiding Vec
open Common.KeyOnly JointTest Classical Row
open Finset hiding image
variable {ρ : Row}

/-- At `T < N`: the estimates of `Proof/Check/Met`, with `u₀` of one entry in each part on a recentred class, and else one piece of one entry in each part. -/
def centre (ρ : Row) : Pair := if ρ.α₀ = none then 0 else spike 2000 500
def extra (ρ : Row) : ℤ := if ρ.α₀ = none then 1 else 0
def keyed (U : PieceSet ρ) : Deal ρ := ⟨Pi.single U (spike (extra ρ) (extra ρ)), fun G => if G = ∅ then centre ρ else (witness ρ).estimate G⟩
theorem keyed_numbers : ∀ L ∈ lines, L.T ≠ L.N → (∀ k ∈ List.range 26, let e := extra L.toRow * (L.D / k : ℕ); let a := left L (sizes L.toRow).1 + e; let b := left L (sizes L.toRow).2 + e; let g := level L a b
      0 ≤ 2 * L.follow.half - 2 ^ 72 / 10 ^ 6 - 2 ^ 12 - 60 * g ∧ (0 ≤ aim L g ∧ aim L g ≤ 2 ^ 46) ∧ 60 * (aim L g / 2 ^ 32 + 2) ^ 2 ≤ L.follow.b ^ 2 ∧
      (let v : ℤ := (List.lookup (L.T, L.N, L.T') [((7, 10, 7), 1856), ((13, 19, 13), 2246), ((13, 19, 19), 389), ((17, 25, 17), 2402), ((17, 25, 25), 353)]).getD 1000;
        256 * 7 * (⌊1000 * L.width.1⌋ * L.D) ^ 2 * v / 10 ^ 9 / 2 ≤ a ^ 2 ∧ 256 * 8 * (⌊1000 * L.width.2⌋ * L.D) ^ 2 * v / 10 ^ 9 / 2 ≤ b ^ 2)) ∧
    L.N ≤ 25 ∧ L.D ≤ 2520 ∧ L.groups ≠ [] ∧ (∀ x ∈ [L.width.1, L.width.2], 0 < L.piece x ∧ (∀ a ∈ L.groups, 0 < L.variance x a) ∧ ∀ a ∈ L.α₀, 0 < L.m * L.variance x (a / L.m)) ∧
    256 * 7 * ⌊1000 * L.width.1⌋ ^ 2 / 20000 ≤ 2000 ^ 2 ∧ 256 * 8 * ⌊1000 * L.width.2⌋ ^ 2 / 20000 ≤ 500 ^ 2 ∧ 1 < L.m := by decide +kernel
theorem keyed_mem (no : ρ.T ≠ ρ.N) (U : PieceSet ρ) (ne : ρ.groups ≠ []) (v : ∀ x ∈ [ρ.width.1, ρ.width.2], 0 < ρ.piece x ∧ (∀ a ∈ ρ.groups, 0 < ρ.variance x a) ∧ ∀ a ∈ ρ.α₀, 0 < ρ.m * ρ.variance x (a / ρ.m)) :
    keyed U ∈ (deal ρ).support := by
  refine (PMF.mem_support_bind_iff ..).2 ⟨(keyed U).piece, ?_, (PMF.mem_support_bind_iff ..).2 ⟨(keyed U).estimate, ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  all_goals rw [PMF.mem_support_iff, indep_apply]
  · exact prod_ne_zero_iff.2 fun _ _ => wide_pos' (v _ (by simp)).1 (v _ (by simp)).1 _
  refine prod_ne_zero_iff.2 fun G _ => ?_
  cases n : ρ.noise G with
  | none =>
    refine (PMF.mem_support_pure_iff ..).2 ?_
    by_cases z : G = ∅
    · subst z
      rw [Row.noise, if_pos rfl] at n
      simp [keyed, centre, n]
    · have e : #G ≠ 1 := fun e => by
        rw [Row.noise, if_neg z, e] at n
        exact ne (List.length_eq_zero_iff.1 (Nat.le_zero.1 (List.getElem?_eq_none_iff.1 n)))
      simp [keyed, witness, z, e, no]
  | some a =>
    have pos (x) (m : x ∈ [ρ.width.1, ρ.width.2]) : 0 < ρ.var G x := by
      simp only [Row.var, n, Option.getD_some]
      rw [Row.noise] at n
      split_ifs at n ⊢
      exacts [(v x m).2.2 a n, (v x m).2.1 a (List.mem_of_getElem? n)]
    exact (PMF.mem_support_map_iff ..).2 ⟨(keyed U).estimate G - _, wide_pos' (pos _ (by simp)) (pos _ (by simp)) _, add_sub_cancel ..⟩
theorem keyed_share (U : PieceSet ρ) (S i) (N : ρ.N ≤ 25) : ∃ k ∈ List.range 26, (keyed U).share S i = spike (extra ρ * (ρ.D / k : ℕ)) (extra ρ * (ρ.D / k : ℕ)) ∧
    ((keyed U).heldBy i).share S i = (keyed U).share S i := by
  have held : ((keyed U).heldBy i).share S i = (keyed U).share S i := sum_congr rfl fun V m => by simp only [Deal.heldBy, if_neg (mem_filter.1 m).2]
  have off {V} (e : V ≠ U) : (keyed U).piece V = 0 := Pi.single_eq_of_ne e _
  by_cases c : i ∈ U.1
  · refine ⟨0, by simp, ?_, held⟩
    rw [Deal.share, sum_eq_zero fun V m => by rw [off fun e => (mem_filter.1 m).2 (by rwa [e]), smul_zero]]
    simp [spike]; rfl
  · refine ⟨#(S \ U.1), List.mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans (by simpa using N))), ?_, held⟩
    rw [Deal.share, sum_eq_single_of_mem U (by simpa using c) fun V _ e => by rw [off e, smul_zero]]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;> simp [keyed, spike, e, mul_comm]
theorem cut_same (U : PieceSet ρ) (S : Finset (Party ρ)) (i) : madeCut ρ S i ((keyed U).heldBy i).estimate = madeCut ρ S i ((witness ρ).heldBy i).estimate := by
  have acc : ∑ G with i ∈ G ∧ #G < ρ.m, beta ρ #S #G (#(G ∩ S) - 1) • ((keyed U).heldBy i).estimate G =
      ∑ G with i ∈ G ∧ #G < ρ.m, beta ρ #S #G (#(G ∩ S) - 1) • ((witness ρ).heldBy i).estimate G := sum_congr rfl fun G hG => by
    have m := (mem_filter.1 hG).2.1
    simp [Deal.heldBy, keyed, ne_empty_of_mem m]
  simp only [madeCut, acc]
theorem spike_ne {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : (spike a b).1 ≠ 0 ∧ (spike a b).2 ≠ 0 :=
  ⟨fun z => ha (by simpa [spike] using congrFun z 0), fun z => hb (by simpa [spike] using congrFun z 0)⟩
theorem keyed_passes (row : ρ ∈ keys) {l : Listing ρ} (ok : l.Checks) (no : ρ.T ≠ ρ.N) (U : PieceSet ρ) :
    keyed U ∈ (deal ρ).support ∧ (l.dealer (madeCut ρ) l.allTests).pass (keyed U) ∧ (keyed U).secret.1 ≠ 0 ∧ (keyed U).secret.2 ≠ 0 := by
  have n (r) := keyed_numbers _ (lineAt_mem row ok r) no
  obtain ⟨-, N, D, g, v, w₁, w₂, m⟩ := n 0
  have key : (keyed U).secret = if ρ.α₀ = none then spike 1 1 else spike (-2000) (-500) := by
    rw [show (keyed U).secret = spike (extra ρ) (extra ρ) - centre ρ by simp [Deal.secret, keyed], extra, centre]
    split_ifs
    · simp
    · refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;> simp [spike, e]
  have rest (S r) (s : #S = (lineAt ρ r).T') (i) (h : i ∈ S) : ∃ k ∈ List.range 26, ((keyed U).heldBy i).share S i - madeCut ρ S i ((keyed U).heldBy i).estimate =
      spike (left (lineAt ρ r) (sizes ρ).1 + extra ρ * (ρ.D / k : ℕ)) (left (lineAt ρ r) (sizes ρ).2 + extra ρ * (ρ.D / k : ℕ)) := by
    obtain ⟨k, hk, e, held⟩ := keyed_share U S i N
    have w := rest_witness (ρ := ρ) no m S r s h
    rw [show ((witness ρ).heldBy i).share S i = 0 by simp [Deal.share, Deal.heldBy, witness, no], zero_sub] at w
    refine ⟨k, hk, ?_⟩
    rw [held, e, sub_eq_add_neg, cut_same, w]
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> by_cases e : k = 0 <;> simp [spike, e, add_comm]
  refine ⟨keyed_mem no U g v, ⟨fun S r s _ i h => ?_, ⟨fun S r s _ i h => ?_, fun S r _ _ i _ => ?_, ?_, ?_⟩, fun z => ?_⟩, ?_⟩
  · obtain ⟨k, hk, e⟩ := rest S r s i h
    rw [e]; exact spike_passes ((n r).1 k hk).1 ((n r).1 k hk).2.1 ((n r).1 k hk).2.2.1
  · obtain ⟨k, hk, e⟩ := rest S r s i h
    have a := ((n r).1 k hk).2.2.2
    rw [e]
    simp only [Line.Long, spike, Pi.single_apply, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, if_true]
    exact a
  · obtain ⟨k, -, e, -⟩ := keyed_share U S i N
    have : ρ.D / k ≤ 2520 := (Nat.div_le_self ..).trans D
    rw [e, extra]
    generalize ρ.D / k = w at this
    split_ifs <;> exact spike_below (by norm_num) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · rw [key]; split_ifs <;> exact spike_below (by norm_num) (by norm_num) (by norm_num)
  · rw [show (keyed U).estimate ∅ = centre ρ by simp [keyed], centre]
    split_ifs
    · simp
    · exact spike_below (by norm_num) (by norm_num) (by norm_num)
  · rw [key, if_neg z]
    simp only [spike, Pi.single_apply, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, if_true, neg_sq]
    exact ⟨w₁, w₂⟩
  · rw [key]; split_ifs <;> exact spike_ne (by norm_num) (by norm_num)
/-- At `T = N` the deal of `Proof/Check/Met` serves. -/
theorem full_passes (row : ρ ∈ keys) {l : Listing ρ} (ok : l.Checks) (e : ρ.T = ρ.N) :
    witness ρ ∈ (deal ρ).support ∧ (l.dealer (madeCut ρ) l.allTests).pass (witness ρ) ∧ (witness ρ).secret.1 ≠ 0 ∧ (witness ρ).secret.2 ≠ 0 := by
  have n (r) := numbers _ (lineAt_mem row ok r)
  have long {r x} (e : x = spike (left (lineAt ρ r) (sizes ρ).1) (left (lineAt ρ r) (sizes ρ).2)) : ((lineAt ρ r).keyCheck x).isSome ∧ (lineAt ρ r).Long x := by
    subst e
    exact ⟨spike_passes (n r).1 (n r).2.1 (n r).2.2.1, by
      have := (n r).2.2.2.1
      rw [show sizes (lineAt ρ r).toRow = sizes ρ from rfl] at this
      simpa [Line.Long, spike, Pi.single_apply] using this⟩
  have f (r) : (lineAt ρ r).T' = ρ.N ∧ 0 < ρ.N ∧ ρ.N ≤ 17 ∧ ρ.D = 1 ∧ ρ.α₀ = none ∧ ρ.groups = [] ∧ 0 < ρ.piece ρ.width.1 ∧ 0 < ρ.piece ρ.width.2 :=
    (if_pos (show (lineAt ρ r).T = (lineAt ρ r).N from e)).mp (n r).2.2.2.2
  obtain ⟨-, n0, n1, D, a, g, v1, v2⟩ := f 0
  have all {S : Finset (Party ρ)} {r} (s : #S = (lineAt ρ r).T') : S = univ := eq_univ_of_card _ (by rw [s, (f r).1, Fintype.card_fin])
  have rest (S r) (s : #S = (lineAt ρ r).T') (i) : ((witness ρ).heldBy i).share S i - madeCut ρ S i ((witness ρ).heldBy i).estimate =
      spike (left (lineAt ρ r) (sizes ρ).1) (left (lineAt ρ r) (sizes ρ).2) := by
    have e' : (lineAt ρ r).T = (lineAt ρ r).N := e
    rw [all s, share_full e D (spike 30 22) _ i fun U hU => by simp [Deal.heldBy, witness, e, hU],
      show ((witness ρ).heldBy i).estimate = 0 from funext fun G => by simp [Deal.heldBy, witness, e], left, left, if_pos e', if_pos e', sizes, if_pos e]
    exact sub_eq_self.2 (Prod.ext (funext fun k => by simp [madeCut]) (funext fun k => by simp [madeCut]))
  have c : Fintype.card (PieceSet ρ) = ρ.N := by
    rw [Fintype.card_finset_len, Fintype.card_fin, e, ← Nat.choose_symm (Nat.sub_le ..), Nat.sub_sub_self n0, Nat.choose_one_right]
  have key : (witness ρ).secret = spike (ρ.N * 30) (ρ.N * 22) := by
    rw [Deal.secret, witness, if_pos e, sum_const, card_univ, c]
    exact Prod.ext (funext fun k => by by_cases z : k = 0 <;> simp [spike, z]) (funext fun k => by by_cases z : k = 0 <;> simp [spike, z])
  refine ⟨witness_full e a g v1 v2, ⟨fun S r s _ i _ => (long (rest S r s i)).1, ⟨fun S r s _ i _ => (long (rest S r s i)).2, fun S r s _ i _ => ?_, ?_, by simp [witness, e]⟩, fun z => absurd a z⟩, ?_⟩
  · rw [all s, share_full e D (spike 30 22) _ i fun U _ => by simp [witness, e]]
    exact spike_below (by norm_num) (by norm_num) (by norm_num)
  · rw [key]; exact spike_below (by norm_num) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · rw [key]; exact spike_ne (by omega) (by omega)
theorem passing (row : ρ ∈ keys) {l : Listing ρ} (ok : l.Checks) : ∃ x ∈ (deal ρ).support, (l.dealer (madeCut ρ) l.allTests).pass x ∧ x.secret.1 ≠ 0 ∧ x.secret.2 ≠ 0 := by
  by_cases e : ρ.T = ρ.N
  · exact ⟨_, full_passes row ok e⟩
  have t : ∀ ρ ∈ keys, ρ.T - 1 ≤ ρ.N := by decide +kernel
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := ρ.T - 1) (by simpa using t ρ row)
  exact ⟨_, keyed_passes row ok e ⟨U, hU⟩⟩
theorem recentred : ∀ ρ ∈ keys, 10 < ρ.T → ρ.T < ρ.N → ρ.α₀ ≠ none ∧ 0 < 256 * 7 * ⌊1000 * ρ.width.1⌋ ^ 2 / 20000 := by decide +kernel
theorem keyTestsMet : KeyTestsMet := by
  refine ⟨fun ρ h L c heavy => ?_, fun ρ h a b d long z => ?_⟩
  · obtain ⟨x, m, p, -⟩ := passing h c
    exact ⟨_, sound_of h c (mul_inv_cancel₀ (ENNReal.toReal_pos (fun e => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 e) m p)
      (ne_top_of_le_ne_top ENNReal.one_ne_top (((deal ρ).toOuterMeasure.mono (Set.subset_univ _)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))))).ne')⟩
  · have := (recentred ρ h a b).2.trans_le (long (recentred ρ h a b).1).1
    simp [z] at this
theorem keyMet : KeyMet := ⟨Game.Path.exists_even, fun _ row _ ok => passing row ok⟩

end Glaze.Game.Joined.Check
