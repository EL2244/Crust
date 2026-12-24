import Refine.RimeWider.Proof.Share.Rest
import Refine.RimeWider.Proof.Share.Values
/-! # A share and a rest from the sums of the classes -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range Icc)
open AllLive.Tie (exact64)

theorem co_exact {v : List Long} {p : ℕ} {z : ℤ} (h : co v p ≡ z [ZMOD 2 ^ 64]) (hz : |z| < 2 ^ 63) : co v p = z :=
  exact64 h (by have := abs_lt.1 hz; omega)
variable {φ : Fns} {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow x ρ) {i : U16} (hi : i.val ∈ ρ.parties)
  {held : Slice U64} {pieces : List I32} {p ζ : ℕ → Pair} {s : U64} (hq : ρ.Quorum (setOf s.val) ∧ i.val ∈ setOf s.val)
  {c : Slice I64} (hc : Classes (min ρ.g ρ.T) held.val pieces s c.val)
include hF h hq hc
theorem share_of (hp : Pieces φ ρ i.val held.val pieces p) : share.scaled_share x c ⦃ y =>
    IsVec y.val (share φ ρ p i.val (setOf s.val)) ∧ Small (2 ^ 44) (share φ ρ p i.val (setOf s.val)) ⦄ := by
  have hρ := h.listed
  have eq (k : ℕ) (hk : k < 2816) : coef (share φ ρ p i.val (setOf s.val)) k =
      ∑ m ∈ range held.val.length, (ρ.L / meet held.val s m : ℕ) * wd pieces (2816 * m + k) := by
    rw [held_sum hF hρ hp s (fun k => (ρ.L / k : ℕ)) hk, share, coef_list]
    simp only [coef_times, portion]
  have small (k : ℕ) (hk : k < 2816) : |coef (share φ ρ p i.val (setOf s.val)) k| ≤ 2 ^ 44 := by
    rw [eq k hk]
    refine (held_bound hρ hp s (W := fun k => (ρ.L / k : ℕ)) (B := 2520) (by norm_num) (fun m _ => ?_) hk).trans (by norm_num)
    rw [Nat.abs_cast]; exact_mod_cast (Nat.div_le_self _ _).trans (tame hρ).L.2.1
  refine spec_mono (scaled_share_spec h c hc.1.ge) fun y ⟨y1, y2⟩ => ⟨⟨y1, fun k hk => ?_⟩, small_of (by norm_num) small⟩
  refine co_exact ?_ ((small k hk).trans_lt (by norm_num))
  rw [eq k hk]
  exact (y2 k hk).trans (weighed_classes hc (meet_range hF hρ hp hq.1) _ hk)
theorem less_means_of (hp : Pieces φ ρ i.val held.val pieces p) {count : ℕ} (he : ρ.estimates = .family count) (fixed : U32)
    (hf : fixed.val = 24) (residuals : Slice I64)
    (hr : Stacked residuals.val ((ρ.held φ i.val).map (mean φ ρ i.val (estimate φ ρ p ζ)))) :
    share.less_means x fixed s held c residuals ⦃ y => IsVec y.1.val (share φ ρ p i.val (setOf s.val)) ∧
      IsVec y.2.val (rest φ ρ p i.val (setOf s.val) ζ) ∧ Small (2 ^ 44) (share φ ρ p i.val (setOf s.val)) ∧
      Small (2 ^ 60) (rest φ ρ p i.val (setOf s.val) ζ) ⦄ := by
  have hρ := h.listed
  have fi := fine hρ
  rw [Fine, he] at fi
  have lh := (held_words hp).1
  unfold share.less_means
  refine spec_bind (share_of hF h hq hc hp) fun y ⟨y1, y2⟩ => spec_bind SIZE_spec fun n hn => ?_
  refine spec_bind (zeros_spec _ (fun _ => rfl) _ rfl n) fun v hv => spec_bind (wiped_new_spec _ _) fun acc ea => ?_
  subst ea
  refine spec_bind (portions_loop h s held residuals (by rw [hr.1, List.length_map, lh])
    ((Nat.mul_le_mul_left _ (lh ▸ held_length hρ _)).trans fi.2) (fun m hm => (meet_range hF hρ hp hq.1 m hm).1) acc
    (hv.1.trans hn) fun k hk => hv.2 k (by omega)) fun a ⟨a1, a2⟩ => ?_
  refine spec_bind zero_long_spec fun z hz => spec_bind eleven fun m hm => ?_
  have eq (k : ℕ) (hk : k < 2816) : coef (rest φ ρ p i.val (setOf s.val) ζ) k =
      coef (share φ ρ p i.val (setOf s.val)) k - (wd a.val k + 2 ^ 23) / 2 ^ 24 := by
    rw [rest, coef_minus, cut, he]
    dsimp only
    rw [coef_each _ _ hk, coef_list, sum_places, (a2 k hk).2, lh]
    congr 3
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    rw [coef_times, portion, held_meet hF hρ hp s hm, wd, hr.2 m (by simpa using hm) k hk, map_get _ _ hm]
  refine spec_mono (means_loop fixed hf y z a m hm y1.1 a1 hz.1 (fun k hk => y1.2 k hk ▸ y2 k) fun k hk => (a2 k hk).1) ?_
  rintro ⟨_, r⟩ ⟨rfl, r1, r2⟩
  refine ⟨y1, ⟨r1, fun k hk => by rw [r2 k hk, eq k hk, y1.2 k hk]⟩, y2, small_of (by norm_num) fun k hk => ?_⟩
  have b1 := abs_le.1 (y2 k)
  have b2 := abs_le.1 (a2 k hk).1
  rw [eq k hk, abs_le]
  clear * - b1 b2
  omega
include hi
theorem finish_of (hp : Pieces φ ρ i.val held.val pieces p) {β₀ β₁ β₂ : ℕ} (he : ρ.estimates = .weighed β₀ β₁ β₂)
    (noises : Slice (U64 × alloc.vec.Vec SignedPoly)) (hn : Noises φ ρ i.val noises.val ζ) :
    share.finish x i s c noises ⦃ y => IsVec y.1.val (share φ ρ p i.val (setOf s.val)) ∧
      IsVec y.2.val (rest φ ρ p i.val (setOf s.val) ζ) ∧ Small (2 ^ 44) (share φ ρ p i.val (setOf s.val)) ∧
      Small (2 ^ 60) (rest φ ρ p i.val (setOf s.val) ζ) ⦄ := by
  have big := @usize_big
  have hρ := h.listed
  have T := tame hρ
  have fi := fine hρ
  rw [Fine, he] at fi
  obtain ⟨f1, f2, f3, f4⟩ := fi
  obtain ⟨-, -, t3, -, -, t9⟩ := T.sizes
  obtain ⟨ln, nw⟩ := own_words hF hρ hn s hq.2
  have mr := meet_range hF hρ hp hq.1
  set β := [β₀, β₁, β₂] with hβ
  let A (k : ℕ) : ℤ := ∑ m ∈ range held.val.length, (weightOf ρ.g ρ.s β (meet held.val s m) : ℕ) * wd pieces (2816 * m + k) +
    ∑ m ∈ range noises.val.length, (β[further noises.val s i.val m]! : ℕ) * co (noises.val[m]!).2.val k
  have bA (k : ℕ) (hk : k < 2816) : |ρ.L * A k| < 2 ^ 62 := by
    have b1 := held_bound hρ hp s (W := fun a => ρ.L * (weightOf ρ.g ρ.s β a : ℕ)) (B := 2 ^ 30) (by norm_num) (fun m hm => by
      rw [← Nat.cast_mul, Nat.abs_cast]; exact_mod_cast f4 _ (by have := mr m hm; omega) (mr m hm).1) hk
    have b2 := abs_sum_le noises.val.length (W := fun m => ρ.L * (β[further noises.val s i.val m]! : ℕ))
      (x := fun m => co (noises.val[m]!).2.val k) (B := 2520 * 2 ^ 18) (R := 2 ^ 19) (fun m hm => by
        rw [← Nat.cast_mul, Nat.abs_cast]
        exact_mod_cast Nat.mul_le_mul T.L.2.1 (f2 _ (by have := (nw m (ln ▸ hm)).2.1; omega)).le) fun m hm => by
        obtain ⟨-, -, v1, v2⟩ := nw m (ln ▸ hm)
        rw [v1.2 k hk]; exact (v2 k).trans T.reach.2.1.le
    have b3 : (noises.val.length : ℤ) ≤ 276 := by exact_mod_cast ln ▸ (own_length hρ _).trans f3
    simp only [mul_assoc, ← Finset.mul_sum] at b1 b2
    rw [mul_add]
    refine (abs_add_le _ _).trans_lt ?_
    clear * - b1 b2 b3
    omega
  have eq (k : ℕ) (hk : k < 2816) : coef (rest φ ρ p i.val (setOf s.val) ζ) k =
      coef (share φ ρ p i.val (setOf s.val)) k - (ρ.L * A k + 2 ^ 19) / 2 ^ 20 := by
    rw [rest, coef_minus, cut, he]
    dsimp only
    rw [coef_each _ _ hk, weighed_estimates hF hρ (by rw [Row.groups, he]) hq.2, coef_plus, coef_list, coef_list]
    congr 4
    simp only [coef_nat]
    rw [← held_sum hF hρ hp s (fun a => (weightOf ρ.g ρ.s β a : ℕ)) hk, sum_places, ← ln]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun m hm => ?_)
    obtain ⟨v0, -, v1, -⟩ := nw m (ln ▸ Finset.mem_range.1 hm)
    rw [v0, v1.2 k hk]
  unfold share.finish
  refine spec_bind (lcm_spec h) fun l hl => spec_bind (share_of hF h hq hc hp) fun y ⟨y1, y2⟩ => ?_
  refine spec_bind zero_long_spec fun z hz => spec_bind (kinds_spec h) fun n hn => ?_
  step as ⟨b, hb⟩
  refine spec_bind (pieces_loop h he f1 f2 c hc.1.ge b (by omega) z hz) fun a ⟨a1, a2⟩ => ?_
  refine spec_bind (noises_loop h he i (by have := mem_parties.1 hi; omega) s noises (fun m hm => ?_) a a1) fun a' ⟨a3, a4⟩ => ?_
  · obtain ⟨-, v0, v1, -⟩ := nw m (ln ▸ hm)
    exact ⟨v1.1, by omega⟩
  have eA (k : ℕ) (hk : k < 2816) : co a'.val k = A k := by
    refine co_exact ((a4 k hk).trans (((a2 k hk).trans (weighed_classes hc mr _ hk)).add_right _)) ?_
    have := bA k hk
    have l1 : (1 : ℤ) ≤ ρ.L := by exact_mod_cast T.L.1
    rw [abs_mul, Nat.abs_cast] at this
    exact ((le_mul_of_one_le_left (abs_nonneg _) l1).trans_lt this).trans (by norm_num)
  refine spec_bind zero_long_spec fun z' hz' => spec_bind eleven fun m hm => ?_
  refine spec_mono (rounding_loop l y a' z' m hm y1.1 a3 hz'.1 (fun k hk => y1.2 k hk ▸ y2 k) fun k hk => by
    rw [hl, eA k hk]; exact bA k hk) ?_
  rintro ⟨_, r⟩ ⟨rfl, r1, r2⟩
  refine ⟨y1, ⟨r1, fun k hk => by rw [r2 k hk, eq k hk, y1.2 k hk, hl, eA k hk]⟩, y2, small_of (by norm_num) fun k hk => ?_⟩
  have b1 := abs_le.1 (y2 k)
  have b2 := abs_lt.1 (bA k hk)
  rw [eq k hk, abs_le]
  clear * - b1 b2
  omega
theorem from_classes_of (noises : Slice (U64 × alloc.vec.Vec SignedPoly)) (residuals : Slice I64)
    (hh : Holds φ ρ i.val held.val pieces noises.val residuals.val p ζ) :
    share.from_classes x i s held c noises residuals ⦃ y => IsVec y.1.val (share φ ρ p i.val (setOf s.val)) ∧
      IsVec y.2.val (rest φ ρ p i.val (setOf s.val) ζ) ∧ Small (2 ^ 44) (share φ ρ p i.val (setOf s.val)) ∧
      Small (2 ^ 60) (rest φ ρ p i.val (setOf s.val) ζ) ⦄ := by
  have hr := hh.residuals
  have fi := fine h.listed
  have hx := h.estimates
  unfold share.from_classes
  step as ⟨b, hb⟩
  rcases he : ρ.estimates with ⟨β₀, β₁, β₂⟩ | count <;> rw [he] at hr hx
  · rw [if_pos (by simpa [hb] using hr)]
    exact finish_of hF h hi hq hc hh.toPieces he noises hh.noises
  · rw [Fine, he] at fi
    have pos := held_pos (φ := φ) h.listed fi.1 hi
    have : residuals.val.length ≠ 0 := by rw [hr.1, List.length_map]; omega
    rw [if_neg (by simpa [hb] using this)]
    unfold share.finish_family
    rcases e : x.estimates with _ | ⟨l, fixed⟩ <;> rw [e] at hx
    exacts [hx.elim, less_means_of hF h hq hc hh.toPieces he fixed hx.1 residuals hr]
end Refine.RimeWider.Share
