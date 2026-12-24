import Refine.RimeWider.Proof.Share.Words
import Refine.RimeWider.Proof.Share.Weights
/-! # A share and a rest on a ramp, on words -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)
open AllLive.Tie (get_set slice_index vec_index add64 mul64 exact64)

theorem co_zero {v : List Long} (h : IsVec v 0) {p : ℕ} (hp : p < 2816) : co v p = 0 := by
  rw [h.2 p hp]; unfold coef; split_ifs <;> rfl
theorem deref_mut_eq {T : Type} (v : alloc.vec.Vec T) :
    ∃ s back, alloc.vec.Vec.deref_mut v = (s, back) ∧ s.val = v.val ∧ ∀ y : Slice T, (back y).val = y.val :=
  ⟨_, _, rfl, rfl, fun _ => rfl⟩
theorem small_long {k : Usize} (h : k.val < 2 ^ 31) : (UScalar.hcast .I64 k).val = k.val := by
  rw [UScalar.hcast_val_eq]; exact AllLive.Tie.bmod64 (by omega)
/-- The sum over the first n classes, with the weight W k on class k. -/
def weighed (W : ℕ → ℤ) (c : List I64) (n p : ℕ) : ℤ := ∑ k ∈ range n, W (k + 1) * wd c (k * 2816 + p)
/-- A loop on 1..n + 1 that adds W k times class k. -/
theorem class_loop (body : Span × alloc.vec.Vec Long → Result (ControlFlow (Span × alloc.vec.Vec Long) (alloc.vec.Vec Long)))
    (W : ℕ → ℤ) (c : List I64) (b : Usize) (n : ℕ) (hb : b.val = n + 1) (x : alloc.vec.Vec Long) (hx : IsVec x.val 0)
    (hs : ∀ (k : Usize) it it' (y : alloc.vec.Vec Long), 1 ≤ k.val → k.val ≤ n → nextOf it = ok (some k, it') → y.val.length = 11 →
      body (it, y) ⦃ r => ∃ z, r = cont (it', z) ∧ z.val.length = 11 ∧
        ∀ p < 2816, co z.val p ≡ co y.val p + W k.val * wd c ((k.val - 1) * 2816 + p) [ZMOD 2 ^ 64] ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = done y ⦄) :
    loop body (⟨1#usize, b⟩, x) ⦃ y => y.val.length = 11 ∧ ∀ p < 2816, co y.val p ≡ weighed W c n p [ZMOD 2 ^ 64] ⦄ := by
  refine index_loop body (fun k y => 1 ≤ k ∧ y.val.length = 11 ∧ ∀ p < 2816, co y.val p ≡ weighed W c (k - 1) p [ZMOD 2 ^ 64]) _ _ _ x
    (by simp; omega) ⟨by simp, hx.1, fun p hp => by simp [weighed, co_zero hx hp]⟩ ?_ ?_
  · rintro k it it' y hk e ⟨h1, h2, h3⟩
    refine spec_mono (hs k it it' y h1 (by omega) e h2) ?_
    rintro _ ⟨z, rfl, h4, h5⟩
    refine ⟨_, rfl, by omega, h4, fun p hp => (h5 p hp).trans ?_⟩
    rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega, weighed, Finset.sum_range_succ, show k.val - 1 + 1 = k.val by omega]
    exact (h3 p hp).add_right _
  · rintro it it' y e ⟨-, h2, h3⟩
    exact spec_mono (hd it it' y e) fun _ h => ⟨y, h, h2, by rwa [hb] at h3⟩

variable {x : params.Row} {ρ : Row} (h : IsRow x ρ)
include h
theorem scaled_share_spec (c : Slice I64) (hc : min ρ.g ρ.T * 2816 ≤ c.val.length) : share.scaled_share x c ⦃ y =>
    y.val.length = 11 ∧ ∀ p < 2816, co y.val p ≡ weighed (fun k => (ρ.L / k : ℕ)) c.val (min ρ.g ρ.T) p [ZMOD 2 ^ 64] ⦄ := by
  have big := @usize_big
  obtain ⟨-, -, -, -, -, t9⟩ := (tame h.listed).sizes
  unfold share.scaled_share share.scaled_share_loop
  refine spec_bind zero_long_spec fun z hz => spec_bind (kinds_spec h) fun n hn => ?_
  step as ⟨b, hb⟩
  refine class_loop _ _ _ b _ (by omega) z hz ?_ ?_
  · intro k it it' y h1 h2 e hy
    obtain ⟨s, back, es, e1, e2⟩ := deref_mut_eq y
    simp only [share.scaled_share_loop.body, e, bind_tc_ok, lift, es]
    refine spec_bind (lcm_spec h) fun l hl => ?_
    have ek := small_long (k := k) (by omega)
    obtain ⟨u, eu, hu⟩ := IScalar.div_spec (x := l) (y := UScalar.hcast .I64 k) (by omega) (by omega)
    rw [eu, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind SIZE_spec fun w hw => ?_
    step as ⟨a, ha⟩
    have le : a.val + 2816 ≤ c.val.length := by
      refine le_trans ?_ ((Nat.mul_le_mul_right 2816 h2).trans hc)
      rw [ha, hj, hw]; clear * - h1; omega
    refine spec_bind (add_class_spec s u c a (by rw [e1, hy]) le) fun r ⟨r1, r2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [e2, r1], fun p hp => ?_⟩
    have := r2 p hp
    rwa [e1, ha, hj, hw, hu, hl, ek, Int.tdiv_eq_ediv_of_nonneg (by positivity), ← Int.natCast_div, ← e2 r] at this
  · intro it it' y e
    simp [share.scaled_share_loop.body, e]

/-- The number of further signers in the m-th group of a list. -/
def further (noises : List (U64 × alloc.vec.Vec SignedPoly)) (s : U64) (i m : ℕ) : ℕ :=
  ((setOf (noises[m]!).1.val ∩ setOf s.val).erase i).card
variable {β₀ β₁ β₂ : ℕ} (he : ρ.estimates = .weighed β₀ β₁ β₂) (hs : ρ.s ≤ 3) (hβ : ∀ a < 3, [β₀, β₁, β₂][a]! < 2 ^ 18)
include he
theorem every_eq : ∃ size beta, x.estimates = .Every size beta ∧ size.val = ρ.s ∧ ints beta.val = [β₀, β₁, β₂].map (↑) := by
  have := h.estimates
  rw [he] at this
  rcases e : x.estimates with ⟨size, beta⟩ | _ <;> rw [e] at this
  exacts [⟨size, beta, rfl, this⟩, this.elim]
theorem group_weight_spec (a : Usize) (ha : a.val < 3) : share.group_weight x a ⦃ w => w.val = ([β₀, β₁, β₂][a.val]! : ℕ) ⦄ := by
  obtain ⟨size, beta, e, -, e2⟩ := every_eq h he
  unfold share.group_weight
  rw [e]
  refine spec_mono (Refine.Mldsa.read_spec beta a (by simpa using ha)) fun w hw => ?_
  have := congrArg (·[a.val]?) e2
  simp only [ints, List.getElem?_map, List.getElem?_eq_getElem (show a.val < beta.val.length by simpa using ha),
    List.getElem?_eq_getElem (show a.val < [β₀, β₁, β₂].length from ha), Option.map_some, Option.some.injEq] at this
  rw [hw, getElem!_pos beta.val a.val (by simpa using ha), getElem!_pos [β₀, β₁, β₂] a.val ha, this]
include hs hβ
theorem piece_weight_spec (k : I64) (K : ℕ) (hk : k.val = K) (hK : 1 ≤ K ∧ K ≤ ρ.g) :
    share.piece_weight x k ⦃ w => w.val = weightOf ρ.g ρ.s [β₀, β₁, β₂] K ⦄ := by
  obtain ⟨size, beta, e, e1, e2⟩ := every_eq h he
  obtain ⟨t1, t2, t3, -⟩ := (tame h.listed).sizes
  have c (y : U16) : (UScalar.hcast .I64 y).val = y.val := by
    rw [UScalar.hcast_val_eq]; exact AllLive.Tie.bmod64 (by scalar_tac)
  unfold share.piece_weight
  rw [e]
  refine spec_bind (g_spec h) fun g hg => ?_
  simp only [lift, bind_tc_ok]
  exact weight_spec _ _ k beta _ _ K _ (by rw [c, hg]) (by rw [c, e1]) hk e2 hβ (by unfold Row.g; omega) hs hK
theorem pieces_loop (c : Slice I64) (hc : min ρ.g ρ.T * 2816 ≤ c.val.length) (b : Usize) (hb : b.val = min ρ.g ρ.T + 1)
    (z : alloc.vec.Vec Long) (hz : IsVec z.val 0) : share.finish_loop0 ⟨1#usize, b⟩ x c z ⦃ y => y.val.length = 11 ∧
      ∀ p < 2816, co y.val p ≡ weighed (weightOf ρ.g ρ.s [β₀, β₁, β₂] ·) c.val (min ρ.g ρ.T) p [ZMOD 2 ^ 64] ⦄ := by
  have big := @usize_big
  obtain ⟨-, -, -, -, -, t9⟩ := (tame h.listed).sizes
  unfold share.finish_loop0
  refine class_loop _ _ _ b _ hb z hz ?_ ?_
  · intro k it it' y h1 h2 e hy
    obtain ⟨s, back, es, e1, e2⟩ := deref_mut_eq y
    simp only [share.finish_loop0.body, e, bind_tc_ok, lift, es]
    refine spec_bind (piece_weight_spec h he hs hβ _ k.val (small_long (by omega)) ⟨h1, by omega⟩) fun u hu => ?_
    step as ⟨j, hj⟩
    refine spec_bind SIZE_spec fun w hw => ?_
    step as ⟨a, ha⟩
    have le : a.val + 2816 ≤ c.val.length := by
      refine le_trans ?_ ((Nat.mul_le_mul_right 2816 h2).trans hc)
      rw [ha, hj, hw]; clear * - h1; omega
    refine spec_bind (add_class_spec s u c a (by rw [e1, hy]) le) fun r ⟨r1, r2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [e2, r1], fun p hp => ?_⟩
    have := r2 p hp
    rwa [e1, ha, hj, hw, hu, ← e2 r] at this
  · intro it it' y e
    simp [share.finish_loop0.body, e]
omit hs hβ in
theorem noises_loop (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ 64) (s : U64) (noises : Slice (U64 × alloc.vec.Vec SignedPoly))
    (hn : ∀ m < noises.val.length, (noises.val[m]!).2.val.length = 11 ∧ further noises.val s i.val m < 3)
    (z : alloc.vec.Vec Long) (hz : z.val.length = 11) : share.finish_loop1 ⟨0#usize, noises.len⟩ x i s noises z ⦃ y =>
      y.val.length = 11 ∧ ∀ p < 2816, co y.val p ≡ co z.val p + ∑ m ∈ range noises.val.length,
        ([β₀, β₁, β₂][further noises.val s i.val m]! : ℕ) * co (noises.val[m]!).2.val p [ZMOD 2 ^ 64] ⦄ := by
  unfold share.finish_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec Long) => y.val.length = 11 ∧ ∀ p < 2816, co y.val p ≡ co z.val p + ∑ m ∈ range k,
    ([β₀, β₁, β₂][further noises.val s i.val m]! : ℕ) * co (noises.val[m]!).2.val p [ZMOD 2 ^ 64]) _ _ _ z (by simp)
    ⟨hz, fun p _ => by simp⟩ ?_ ?_
  · rintro m it it' y hm e ⟨hy, h3⟩
    have hm : m.val < noises.val.length := by simpa using hm
    obtain ⟨t, back, es, e1, e2⟩ := deref_mut_eq y
    obtain ⟨n1, n2⟩ := hn m.val hm
    simp only [share.finish_loop1.body, e, bind_tc_ok, lift, es]
    refine spec_bind (slice_index noises m hm) ?_
    rintro ⟨G, n⟩ hu
    refine spec_bind (one_spec i hi) fun o ho => spec_bind (size_spec _) fun a ha => ?_
    have ea : a.val = further noises.val s i.val m.val := by
      rw [ha, setOf_and, setOf_and, setOf_not, ho, further, ← hu]
      refine congrArg _ (Finset.ext fun j => ?_)
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, setOf_sub _ h.2.1, h.1⟩⟩
    refine spec_bind (group_weight_spec h he a (by omega)) fun w hw => ?_
    refine spec_bind (slice_index noises m hm) ?_
    rintro ⟨G', y'⟩ hu'
    have ey : y' = (noises.val[m.val]!).2 := congrArg (·.2) hu'
    refine spec_bind (add_noise_spec t w y'.deref (by rw [e1, hy]) (by rw [deref_val, ey, n1])) fun r ⟨r1, r2⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [e2, r1], fun p hp => ?_⟩
    have := r2 p hp
    rw [e1, hw, ea, deref_val, ey] at this
    rw [e2, Finset.sum_range_succ, ← add_assoc]
    exact this.trans ((h3 p hp).add_right _)
  · rintro it it' y e hy
    simp only [share.finish_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hy⟩
end Refine.RimeWider.Share
