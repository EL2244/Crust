import Refine.RimeWider.Proof.Sets
import Refine.RimeWider.Statement.Sums
/-! # Sums over held pieces -/
noncomputable section
namespace Refine.RimeWider.Sums
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range Icc)

/-- A sum over the places that hold G, as a sum over a range. -/
theorem holding_sum {M : Type} [AddCommMonoid M] (l : List Parties) (G : Parties) (f : ℕ → M) :
    ((holding l G).map f).sum = ∑ m ∈ (range l.length).filter (G ⊆ l[·]!), f m := by
  have nd : (holding l G).Nodup := (holding_sorted l G).imp (fun h => Nat.ne_of_lt h)
  rw [← List.sum_toFinset f nd]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [List.mem_toFinset, mem_holding, Finset.mem_filter, Finset.mem_range]
theorem share_eq (φ : Fns) (ρ : Row) (p : ℕ → Pair) (i : ℕ) (S : Parties) : share φ ρ p i S =
    ∑ m ∈ range (ρ.holders φ).length, if i ∈ (ρ.holders φ)[m]! then portion φ ρ S m • p m else 0 := by
  rw [share, Row.held, holding_sum, Finset.sum_filter]
  simp only [Finset.singleton_subset_iff]
/-- The shares of the parties of A count each piece once for each of its holders in A. -/
theorem shares_sum (φ : Fns) (ρ : Row) (p : ℕ → Pair) (A S : Parties) : ∑ i ∈ A, share φ ρ p i S =
    ∑ m ∈ range (ρ.holders φ).length, (((ρ.holders φ)[m]! ∩ A).card * portion φ ρ S m) • p m := by
  simp only [share_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.inter_comm, mul_smul, natCast_zsmul]
theorem get_mem {l : List Parties} {m : ℕ} (h : m < l.length) : l[m]! ∈ l := by
  rw [getElem!_pos l m h]; exact List.getElem_mem h
theorem portion_mul {φ : Fns} {ρ : Row} (hF : Fills φ ρ) (hρ : ρ ∈ rows) {S : Parties} (hS : ρ.Quorum S) {m : ℕ}
    (hm : m < (ρ.holders φ).length) : (((ρ.holders φ)[m]! ∩ S).card : ℤ) * portion φ ρ S m = ρ.L := by
  obtain ⟨h1, h2⟩ := meets hF hρ (get_mem hm) hS
  rw [portion, ← Nat.cast_mul, Nat.mul_div_cancel' ((tame hρ).L.2.2 _ h1 h2)]

theorem adds_of : Adds := by
  intro φ ρ hρ hF S hS p
  rw [shares_sum, Row.total, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m hm => by rw [portion_mul hF hρ hS (Finset.mem_range.1 hm)]

/-- The cut reads the estimates of the party's own groups alone. -/
theorem cut_congr (φ : Fns) (ρ : Row) (i : ℕ) (S : Parties) {e e' : ℕ → Pair} (h : ∀ n ∈ ρ.own φ i, e n = e' n) :
    cut φ ρ i S e = cut φ ρ i S e' := by
  have hm : mean φ ρ i e = mean φ ρ i e' := funext fun m => by
    rw [mean, mean, List.map_congr_left fun n hn => by rw [h n hn]]
  unfold cut
  split
  · rw [List.map_congr_left fun n hn => by rw [h n hn]]
  · rw [hm]
theorem local_of : Local := by
  intro φ a p ζ S hp hz
  have e : a.share φ S = share φ a.g.ρ p a.i S := by
    rw [Signer.share, share, share, List.map_congr_left fun m hm => by rw [hp m hm]]
  refine ⟨e, ?_⟩
  rw [Signer.rest, rest, rest, ← e, Signer.share]
  refine congrArg _ (cut_congr φ _ _ _ fun n hn => ?_)
  rw [estimate, estimate, hz n hn, List.map_congr_left fun m hm => hp m ?_]
  rw [Row.own, mem_holding] at hn
  rw [mem_holding] at hm
  rw [Row.held, mem_holding]
  exact ⟨hm.1, hn.2.trans hm.2⟩

theorem rests_of : Rests := by
  intro φ ρ hρ hF S hS C p p' ζ ζ' missed hp he
  have key (f : ℕ → Pair) : ∑ i ∈ S \ C, share φ ρ f i S - (ρ.L : ℤ) • ∑ m ∈ missed, f m =
      ∑ m ∈ range (ρ.holders φ).length, if Disjoint (ρ.holders φ)[m]! C then 0 else
        (((ρ.holders φ)[m]! ∩ (S \ C)).card * portion φ ρ S m) • f m := by
    rw [shares_sum, Finset.smul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    split_ifs with c
    · have : (ρ.holders φ)[m]! ∩ (S \ C) = (ρ.holders φ)[m]! ∩ S := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Finset.disjoint_left.1 c h.1⟩⟩
      rw [this, portion_mul hF hρ hS (Finset.mem_range.1 hm), sub_self]
    · rw [sub_zero]
  simp only [rest, Finset.sum_sub_distrib, he]
  rw [sub_right_comm, key, sub_right_comm, key]
  refine congrArg (· - _) (Finset.sum_congr rfl fun m _ => ?_)
  split_ifs with c
  · rfl
  · rw [hp m fun hm => c (Finset.mem_filter.1 hm).2]
end Refine.RimeWider.Sums
