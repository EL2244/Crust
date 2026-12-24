import Refine.Frazil.Statement.Commit
import MoulinCores.Proof.Sampled.Rows
import Refine.MoulinCore.Proof.Gauss.DrawLaw
import Refine.Frazil.Proof.Profile.Served
/-! # The chains of the noise follow the rule of the model -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
open _root_.Moulin.Sampler (w weights)
open _root_.MoulinCores (Picked)

theorem squares_succ (i : ℕ) : squares (i + 1) = squares i + w (i + 1) ^ 2 := by
  simp [squares, weights, List.range'_concat, add_comm]
theorem squares_mono : Monotone squares := monotone_nat_of_le_succ fun i => by rw [squares_succ]; omega
/-- The chain, from the place of n among the sums of squares. -/
theorem chainTo_eq {n i : ℕ} (hi : i ≤ 19) (h1 : squares i < n) (h2 : n ≤ squares (i + 1)) :
    chainTo n = (i, Nat.sqrt (n - squares i - 1) + 1) := by
  have e : Nat.findGreatest (squares · < n) 19 = i :=
    (Nat.findGreatest_eq_iff).2 ⟨hi, fun _ => h1, fun m hm _ => not_lt.2 (h2.trans (squares_mono hm))⟩
  simp only [chainTo, e]
  refine congrArg (i, ·) (IsLeast.csInf_eq ⟨?_, fun b hb => ?_⟩)
  · have := Nat.lt_succ_sqrt' (n - squares i - 1)
    show n ≤ _
    rw [Nat.succ_eq_add_one] at this; omega
  · have hb : n ≤ squares i + b ^ 2 := hb
    exact Nat.succ_le_of_lt (Nat.sqrt_lt'.2 (by omega))
theorem place_of {n m : ℕ} (h1 : 1 < n) (h2 : n ≤ squares (m + 1)) : ∃ i, 1 ≤ i ∧ i ≤ m ∧ squares i < n ∧ n ≤ squares (i + 1) := by
  have ex : ∃ i, n ≤ squares (i + 1) := ⟨m, h2⟩
  have one : squares 1 = 1 := by decide
  have zero : Nat.find ex ≠ 0 := fun e => by have := Nat.find_spec ex; rw [e, zero_add, one] at this; omega
  refine ⟨Nat.find ex, by omega, Nat.find_min' ex h2, ?_, Nat.find_spec ex⟩
  have := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  omega
theorem ceilDiv_le {a b s : ℕ} (hb : 0 < b) : ceilDiv a b ≤ s ↔ a ≤ b * s := by
  rw [ceilDiv, Nat.div_le_iff_le_mul_add_pred hb]; omega

/-- The rule on whole numbers is the rule on widths. -/
theorem picked {a h i : ℕ} {V W : ℝ} (hh : 0 < h) (hW : W = √V) (hV : V * (100 * h) = a) (hi : i ≤ 19)
    (h1 : squares i < ceilDiv a (17424 * h)) (h2 : ceilDiv a (17424 * h) ≤ squares (i + 1)) : Picked W (chainTo (ceilDiv a (17424 * h))) := by
  have key (s : ℕ) : V ≤ 13.2 ^ 2 * (s : ℝ) ↔ ceilDiv a (17424 * h) ≤ s := by
    have p : (0 : ℝ) < 100 * h := by positivity
    rw [ceilDiv_le (by omega), ← Nat.cast_le (α := ℝ), ← hV, ← mul_le_mul_iff_left₀ p]
    push_cast
    constructor <;> intro x <;> linarith
  rw [chainTo_eq hi h1 h2]
  set n := ceilDiv a (17424 * h)
  have l := Nat.lt_succ_sqrt' (n - squares i - 1)
  have l' := Nat.sqrt_le' (n - squares i - 1)
  refine MoulinCores.ChainRows.picked_of hW i _ (not_le.1 fun x => ?_) ((key _).2 h2) ?_ (not_le.1 fun x => ?_)
  · exact h1.not_ge ((key _).1 x)
  · have := (key (squares i + (Nat.sqrt (n - squares i - 1) + 1) ^ 2)).2 (by rw [Nat.succ_eq_add_one] at l; omega)
    push_cast at this; exact this
  · have := (key (squares i + Nat.sqrt (n - squares i - 1) ^ 2)).1 (by push_cast; exact x)
    omega

theorem panel_facts {p : Profile} (hp : Tabled p) : p.cheaters.val < panelSize p 0 ∧ p.cheaters.val < panelSize p 1 ∧ panelSize p 0 ≤ p.n.val ∧
    panelSize p 1 ≤ p.n.val ∧ p.n.val ≤ 25 := by
  have := hp.sizes; have := hp.late_eq; have := hp.panels_le 0 (by omega); have := hp.panels_le 1 (by omega); omega
theorem spread_bounds (p : Profile) : 17424 * 25 < spreadOf p 0 ∧ spreadOf p 0 ≤ 17424 * (if p.row = .Two then 3 else 1) * squares 12 ∧
    17424 * 25 < spreadOf p 1 ∧ spreadOf p 1 ≤ 17424 * 1 * squares 11 := by
  have : squares 11 = 40743991791337111 ∧ squares 12 = 1914100327957715672 := by decide +kernel
  rw [this.1, this.2]
  by_cases c : Pulls p 1 <;> cases h : p.row <;> simp [half, c, spreadOf, scaleOf, ringBits, rowOf, h, MoulinTables.Row.k₁, MoulinTables.Row.k₂, MoulinTables.Row.n, q]
theorem panel_two {p : Profile} (hp : Tabled p) : (if p.row = .Two then 3 else 1) ≤ panelSize p 0 - p.cheaters.val := by
  have := panel_facts hp
  split
  · have n : 17 < p.n.val := by
      by_cases e : Three p
      · simp_all [(hp.three e).1]
      · rcases hp.two e with x | x <;> simp_all
    have := (by decide : ∀ x ∈ everyRow, 17 < x.2.2.1 → (seedsOf x.2.1 x.2.2.1 x.2.2.2.1).2 + 3 ≤ x.2.2.2.2.2[0]!) _ hp.mem n
    rw [const_eq, ← hp.cheaters_eq] at this
    exact Nat.le_sub_of_add_le' this
  · omega
/-- The place of each chain. -/
theorem chain_place {p : Profile} (hp : Tabled p) {a : ℕ} (ha : a < 2) : let n := ceilDiv (spreadOf p a) (17424 * (panelSize p a - p.cheaters.val))
    ∃ i, 1 ≤ i ∧ i ≤ 11 - a ∧ squares i < n ∧ n ≤ squares (i + 1) := by
  obtain ⟨f0, f1, n0, n1, n25⟩ := panel_facts hp
  obtain ⟨b1, b2, b3, b4⟩ := spread_bounds p
  have go (x h m c : ℕ) (h0 : 1 ≤ h) (h1 : c ≤ h) (h2 : h ≤ 25) (lo : 17424 * 25 < x) (hi : x ≤ 17424 * c * squares (m + 1)) :
      ∃ i, 1 ≤ i ∧ i ≤ m ∧ squares i < ceilDiv x (17424 * h) ∧ ceilDiv x (17424 * h) ≤ squares (i + 1) :=
    place_of (not_le.1 fun c => by rw [ceilDiv_le (by omega)] at c; omega)
      ((ceilDiv_le (by omega)).2 (hi.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))))
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact go _ _ 11 _ (by omega) (panel_two hp) (by omega) b1 b2
  · exact go _ _ 10 _ (by omega) (by omega) (by omega) b3 b4

/-- The chains meet the premises of the sampler. -/
theorem chain_small {p : Profile} (hp : Tabled p) {a : ℕ} (ha : a < 2) : (noiseChain p a).1 ≤ 11 ∧
    (weights (noiseChain p a).1 (noiseChain p a).2).sum * 155 < 2 ^ 45 := by
  obtain ⟨i, -, i2, i3, i4⟩ := chain_place hp ha
  rw [noiseChain, chainTo_eq (by omega) i3 i4]
  refine ⟨by omega, ?_⟩
  generalize ceilDiv _ _ = n at *
  have top : Nat.sqrt (n - squares i - 1) + 1 ≤ w (i + 1) := by
    rw [squares_succ] at i4
    exact Nat.succ_le_of_lt (Nat.sqrt_lt'.2 (by omega))
  have all : ∀ i ≤ 11, (((List.range' 1 i).map w).sum + w (i + 1)) * 155 < 2 ^ 45 := by decide +kernel
  have := all i (by omega)
  simp only [weights, Nat.succ_ne_zero, if_false, List.sum_append, List.sum_cons, List.sum_nil]
  omega

@[step] theorem square_spec (i : Usize) (h : i.val < 13) : commit.square i ⦃ r => r.val = w (i.val + 1) ^ 2 ⦄ := by
  unfold commit.square
  obtain ⟨a, e, ha⟩ := spec_imp_exists Refine.Moulin.Draw.chain_spec
  have at' (hi : i.val < a.val.length) : a.val[i.val].val = w (i.val + 1) := by
    have := congrArg (·[i.val]?) ha
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_range' (show i.val < 20 by omega), Option.map_some,
      Option.some.injEq, Nat.one_mul] at this
    rw [this, Nat.add_comm]
  have small : ∀ i < 13, w (i + 1) * w (i + 1) < 2 ^ 100 := by decide +kernel
  have := small _ h
  rw [e]
  simp only [bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨x', hx'⟩
  step as ⟨y', hy'⟩
  have ey : y.val = w (i.val + 1) := by rw [hy, UScalar.cast_val_eq, hx, at', Nat.mod_eq_of_lt]; nlinarith [show 2 ^ 100 < 2 ^ UScalarTy.U128.numBits by decide]
  have ey' : y'.val = w (i.val + 1) := by rw [← ey, hy, hy', hx, hx']
  step as ⟨r, hr⟩
  rw [hr, ey, ey', sq]
theorem chain_spec (n : U128) {i : ℕ} (hi : i ≤ 11) (h1 : squares i < n.val) (h2 : n.val ≤ squares (i + 1)) :
    commit.chain n ⦃ g => (g.draws.val, g.extra.val) = chainTo n.val ⦄ := by
  have big : squares 13 < 2 ^ 70 ∧ ∀ i ≤ 11, w (i + 1) < 2 ^ 40 := by decide +kernel
  have key : commit.chain_loop n 0#usize 0#u128 ⦃ d s => d.val = i ∧ s.val = squares i ⦄ := by
    unfold commit.chain_loop
    refine loop.spec_decr_nat (fun x => i - x.1.val) (fun x => x.1.val ≤ i ∧ x.2.val = squares x.1.val) _ _ _ ?_ ⟨by simp, rfl⟩
    rintro ⟨d, s⟩ ⟨hd, hs⟩
    dsimp only at hd hs
    have m := squares_mono (show d.val + 1 ≤ 13 by omega)
    have e := squares_succ d.val
    simp only [commit.chain_loop.body]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    split
    · have lt : d.val < i := by
        by_contra c
        have := squares_mono (show i + 1 ≤ d.val + 1 by omega)
        scalar_tac
      step as ⟨x', hx'⟩
      step as ⟨y', hy'⟩
      step as ⟨d', hd'⟩
      exact ⟨by omega, by rw [hd', e]; omega, by omega⟩
    · have : d.val = i := by
        by_contra c
        have := squares_mono (show d.val + 1 ≤ i by omega)
        scalar_tac
      exact (spec_ok _).2 ⟨this, this ▸ hs⟩
  unfold commit.chain
  step with key as ⟨d, s, hd, hs⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have top : Nat.sqrt y.val < 2 ^ 40 := by
    rw [squares_succ] at h2
    exact (Nat.sqrt_lt'.2 (by omega)).trans (big.2 i hi)
  simp only [core.num.U128.isqrt, bind_tc_ok]
  step as ⟨z, hz⟩
  have ez : z.val = Nat.sqrt y.val := by
    rw [hz, UScalar.cast_val_eq]
    show (BitVec.ofNat 128 _).toNat % 2 ^ 64 = _
    rw [BitVec.toNat_ofNat]; omega
  step as ⟨u, hu⟩
  simp only [moulin_core.gauss.Gaussian.plus, spec_ok]
  rw [chainTo_eq (by omega) h1 h2, hd, hu, ez, hy, hx, hs]

theorem ceil_spec (x y : U128) (hy : 0 < y.val) : core.num.U128.div_ceil x y ⦃ r => r.val = ceilDiv x.val y.val ⦄ := by
  exact Rust.roundUp_spec x y hy
set_option maxHeartbeats 1600000 in
theorem noise_spec (p : Profile) (a h : Usize) (hp : Tabled p) (ha : a.val < 2) (hh : h.val = panelSize p a.val - p.cheaters.val) :
    commit.noise p a h ⦃ g => (g.draws.val, g.extra.val) = noiseChain p a.val ⦄ := by
  obtain ⟨i, -, i2, i3, i4⟩ := chain_place hp ha
  have f := panel_facts hp
  have hr := ringBits_le p
  have hs := scale_le p
  have key : ∀ n d : U128, n.val = spreadOf p a.val → d.val = 17424 * h.val → (do
      let i17 ← core.num.U128.div_ceil n d
      commit.chain i17) ⦃ g => (g.draws.val, g.extra.val) = noiseChain p a.val ⦄ := fun n d hn hd => by
    have : 0 < h.val := by obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
                           all_goals rw [hh, e]; omega
    refine spec_bind (ceil_spec n d (by omega)) fun c hc => ?_
    rw [hn, hd, hh] at hc
    rw [noiseChain, ← hc]
    rw [← hc] at i3 i4
    exact chain_spec c (by omega) i3 i4
  have h25 : h.val ≤ 25 := by obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
                              all_goals rw [hh, e]; omega
  unfold commit.noise
  have one : (UScalar.cast_fromBool .Usize true).val < 128 ∧ (UScalar.cast_fromBool .Usize false).val < 128 := by simp
  obtain ⟨_, _⟩ := one
  rw [row_eq, pulls_half]
  obtain rfl | rfl : a = 0#usize ∨ a = 1#usize := by
    obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
    exacts [.inl (by scalar_tac), .inr (by scalar_tac)]
  all_goals
    have Q : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
    by_cases c : Pulls p 1 <;> cases hrow : p.row
    all_goals
      simp only [c, reduceCtorEq, decide_false, decide_true, bind_tc_ok, Bool.false_eq_true, if_false, if_true, lift]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨k, hk⟩
      simp [scaleOf, rowOf, hrow, MoulinTables.Row.k₁, MoulinTables.Row.k₂] at hk
      step as ⟨s0, hs0⟩
      simp [hk, Q] at hs0
      step as ⟨s, hs, _⟩
      simp [hs0, Nat.shiftLeft_eq, U128.size, U128.numBits] at hs
      step as ⟨u, hu⟩
      simp [Array.make] at hu
      step as ⟨v, hv⟩
      simp [hu, hs] at hv
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      simp [Array.make] at hz
      step as ⟨n, hn⟩
      simp [ringBits, half, c, rowOf, hrow, MoulinTables.Row.n] at hn
      step as ⟨m, hm⟩
      step as ⟨c', hc⟩
      simp [hz, hm, hn, hi, hi1, hi2, hi3, Nat.shiftLeft_eq, U128.size, U128.numBits] at hc
      step as ⟨d, hd⟩
      step as ⟨e, he⟩
      refine key d e ?_ (by scalar_tac)
      simp [hd, hy, hv, hs, hc, half, c, spreadOf, scaleOf, ringBits, rowOf, hrow, MoulinTables.Row.k₁, MoulinTables.Row.k₂,
        MoulinTables.Row.n, q]

theorem chainsJoined_holds : ChainsJoined := by
  refine ⟨fun _ _ _ => rfl, fun p hp _ c => ?_⟩
  obtain ⟨f0, f1, -⟩ := panel_facts hp
  obtain ⟨i, i1, i2, i3, i4⟩ := chain_place hp (a := 0) (by omega)
  obtain ⟨j, j1, j2, j3, j4⟩ := chain_place hp (a := 1) (by omega)
  have root (n : ℕ) (V : ℝ) : 2 ^ n * √V = √((2 ^ n) ^ 2 * V) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have p0 : Picked (2 ^ (rowOf p).n * √(((rowOf p).smooth₁ + 32 * 1183 ^ 2) / (panelSize p 0 - p.cheaters.val : ℕ))) (noiseChain p 0) := by
    refine picked (by omega) (root _ _) ?_ (by omega) i3 i4
    have : ((panelSize p 0 - p.cheaters.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    cases h : p.row <;> simp [half, c, spreadOf, scaleOf, ringBits, rowOf, h, MoulinTables.Row.k₁, MoulinTables.Row.k₂, MoulinTables.Row.n,
      MoulinTables.Row.smooth₁, MoulinTables.Row.step₁, q] <;> norm_num
  have p1 : Picked (2 ^ ((rowOf p).n - 1) * √(((rowOf p).smooth₂ + 1200 ^ 2) / (panelSize p 1 - p.cheaters.val : ℕ))) (noiseChain p 1) := by
    refine picked (by omega) (root _ _) ?_ (by omega) j3 j4
    have : ((panelSize p 1 - p.cheaters.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    cases h : p.row <;> simp [half, c, spreadOf, scaleOf, ringBits, rowOf, h, MoulinTables.Row.k₁, MoulinTables.Row.k₂, MoulinTables.Row.n,
      MoulinTables.Row.smooth₂, MoulinTables.Row.step₂, q] <;> norm_num
  have e0 : (noiseChain p 0).1 = i := by rw [noiseChain, chainTo_eq (by omega) i3 i4]
  have e1 : (noiseChain p 1).1 = j := by rw [noiseChain, chainTo_eq (by omega) j3 j4]
  exact ⟨⟨⟨e0 ▸ i1, e0 ▸ i2, (MoulinCores.ChainRows.Picked.le p0).1⟩, e1 ▸ j1, e1 ▸ j2, (MoulinCores.ChainRows.Picked.le p1).1⟩, p0, p1⟩

end Refine.Frazil.Proof
