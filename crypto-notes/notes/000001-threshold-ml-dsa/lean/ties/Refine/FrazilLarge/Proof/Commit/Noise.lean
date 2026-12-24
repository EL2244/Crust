import Refine.FrazilLarge.Statement.Commit
import Refine.Frazil.Proof.Commit.Chains
import Refine.LargeEngine.Proof.Calls
import Refine.LargeEngine.Proof.Pointed
import Refine.SeedEngine.Proof.Gr
/-! # Chains, rows and digits -/
noncomputable section
namespace Refine.FrazilLarge.Commit
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share)
open frazil_large.items (Order Nonces)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Refine.LargeEngine.Proof
open Refine.Frazil (squares chainTo)
open Refine.Frazil.Proof (chainTo_eq place_of ceilDiv_le squares_succ ceil_spec)
open _root_.Moulin.Sampler (w weights)
open Finset

theorem chain_eq : commit.chain = frazil.commit.chain := rfl
/-- The place of each chain. -/
theorem chain_place {a h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 100) : ∃ i ≤ 11, squares i < upTo (spreadOf a) (17424 * h) ∧
    upTo (spreadOf a) (17424 * h) ≤ squares (i + 1) := by
  have : squares 12 = 1914100327957715672 := by decide +kernel
  have b : 17424 * 100 < spreadOf a ∧ spreadOf a ≤ 17424 * squares 12 := by
    rw [this]; unfold spreadOf; split <;> simp [q]
  obtain ⟨i, -, i2, i3⟩ := place_of (n := Frazil.ceilDiv (spreadOf a) (17424 * h)) (m := 11)
    (not_le.1 fun c => by rw [ceilDiv_le (by omega)] at c; omega)
    ((ceilDiv_le (by omega)).2 (b.2.trans (Nat.mul_le_mul_right _ (by omega))))
  exact ⟨i, i2, i3⟩
/-- The chains meet the premises of the sampler. -/
theorem chain_small {a h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ 100) : (noiseChain a h).1 ≤ 11 ∧
    (weights (noiseChain a h).1 (noiseChain a h).2).sum * 155 < 2 ^ 45 := by
  obtain ⟨i, i2, i3, i4⟩ := chain_place (a := a) h1 h2
  rw [noiseChain, chainTo_eq (by omega) i3 i4]
  refine ⟨by omega, ?_⟩
  generalize upTo _ _ = n at *
  have top : Nat.sqrt (n - squares i - 1) + 1 ≤ w (i + 1) := by
    rw [squares_succ] at i4
    exact Nat.succ_le_of_lt (Nat.sqrt_lt'.2 (by omega))
  have all : ∀ i ≤ 11, (((List.range' 1 i).map w).sum + w (i + 1)) * 155 < 2 ^ 45 := by decide +kernel
  have := all i (by omega)
  simp only [weights, Nat.succ_ne_zero, if_false, List.sum_append, List.sum_cons, List.sum_nil]
  omega

theorem noise_spec (a h : Usize) (ha : a.val < 2) (h1 : 1 ≤ h.val) (h2 : h.val ≤ 100) :
    commit.noise a h ⦃ g => (g.draws.val, g.extra.val) = noiseChain a.val h.val ⦄ := by
  obtain ⟨i, i2, i3, i4⟩ := chain_place (a := a.val) h1 h2
  have key : ∀ n d : U128, n.val = spreadOf a.val → d.val = 17424 * h.val → (do
      let c ← core.num.U128.div_ceil n d
      commit.chain c) ⦃ g => (g.draws.val, g.extra.val) = noiseChain a.val h.val ⦄ := fun n d hn hd => by
    refine spec_bind (ceil_spec n d (by omega)) fun c hc => ?_
    replace hc : c.val = upTo (spreadOf a.val) (17424 * h.val) := by rw [hc, hn, hd]; rfl
    rw [noiseChain, ← hc, chain_eq]
    rw [← hc] at i3 i4
    exact Frazil.Proof.chain_spec c i2 i3 i4
  have Q : (UScalar.cast .U128 mldsa.ring.Q).val = 8380417 := by have := Refine.Mldsa.Q_val; scalar_tac
  have eh : (UScalar.cast .U128 h).val = h.val := by scalar_tac
  have at0 {T : Type} (x y : T) : Array.index_usize (Array.make 2#usize [x, y]) 0#usize = ok x := rfl
  have at1 {T : Type} (x y : T) : Array.index_usize (Array.make 2#usize [x, y]) 1#usize = ok y := rfl
  unfold commit.noise
  obtain rfl | rfl : a = 0#usize ∨ a = 1#usize := by
    obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
    exacts [.inl (by scalar_tac), .inr (by scalar_tac)]
  all_goals
    simp only [at0, at1, bind_tc_ok, lift]
    step as ⟨s, hs⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    simp [Q] at hs hi2 hi4
    simp [hi2, hi4] at hi3 hi5
    step as ⟨u, hu⟩
    simp [hs] at hu
    have : u.val * s.val < 2 ^ 100 := by rw [hu, hs]; norm_num
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    simp [hi3, hi5, Nat.shiftLeft_eq, U128.size, U128.numBits] at hc
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    refine key d e ?_ (by rw [he, eh])
    simp [hd, hv, hu, hs, hc, spreadOf, q]

theorem low_congr {x y : ℤ} {bits : ℕ} (e : (x : ZMod (size .Small)) = y) : low .Small bits x = low .Small bits y := by
  rw [low, low, (ZMod.intCast_eq_intCast_iff' ..).1 e]
theorem row_spec [Fact Words64] (b : Usize) (c : Element) (y : Pt .Small) (hb : b.val < 4) (hc : IsElem .Small c y) :
    commit.reader_loop0_loop0 ⟨0#usize, 8#usize⟩ b c 0#u64 ⦃ r => IsScalar .Small r (outAt .Small b.val y) ⦄ := by
  unfold commit.reader_loop0_loop0
  refine index_loop _ (fun k (s : U64) => IsScalar .Small s (∑ c ∈ range k, laneOut .Small b.val c * coord .Small y c)) _ _ _ _ (by simp)
    (scalar_zero _) ?_ ?_
  · intro i it it' s hi nx hs
    simp only [commit.reader_loop0_loop0.body, nx, bind_tc_ok, uncurry_apply_pair]
    rw [Gr.aget _ b (by simpa using hb), bind_tc_ok, Gr.aget _ i hi, bind_tc_ok, Gr.aget _ i hi, bind_tc_ok]
    refine spec_bind (lawsSmall.mul nofun _ _ (laneOut .Small b.val i.val) _ ⟨trivial, by simp only [laneOut, nats_getD!]; rfl⟩
      (elem_at hc hi)) fun m hm => ?_
    refine spec_bind (lawsSmall.add nofun _ _ _ _ hs hm) fun r hr => (spec_ok _).2 ⟨r, rfl, ?_⟩
    rwa [sum_range_succ]
  · intro it it' s nx hs
    simp only [commit.reader_loop0_loop0.body, nx, bind_tc_ok, spec_ok]
    exact ⟨s, rfl, hs⟩
theorem reader_spec [Fact Words64] (c : Element) (L : Pt .Small) (b : Usize) (k : U64) (hc : IsElem .Small c L) (hb : b.val < 4) :
    commit.reader c b k ⦃ r => ∀ f : ℕ → ℤ, low .Small 17 (∑ d ∈ range 8, ((nats r.val).getD d 0 : ℤ) * f d) =
      centre L b.val k.val (elem .Small f) ⦄ := by
  let P (n : ℕ) (o : Array U32 8#usize) : Prop := ∀ d < n, ((o.val[d]!).val : ZMod (size .Small)) = (outAt .Small b.val (L * zed .Small ^ d) * k.val : ℤ)
  unfold commit.reader commit.reader_loop0
  refine spec_mono (index_loop _ (fun n (s : Array U32 8#usize × Element) => P n s.1 ∧ IsElem .Small s.2 (L * zed .Small ^ n)) (P 8) _ _ _ (by simp)
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simpa using hc⟩ ?_ ?_) fun r hr f => low_congr ?_
  · rintro d it it' ⟨o, x⟩ hd nx ⟨ho, hx⟩
    simp only [commit.reader_loop0.body, nx, bind_tc_ok, lift, uncurry_apply_pair]
    refine spec_bind (row_spec b x _ hb hx) fun s hs => ?_
    refine spec_bind (lawsSmall.mul nofun _ k _ k.val hs ⟨trivial, rfl⟩) fun m hm => ?_
    refine spec_bind (Calls.points.double_spec _ (ρ := .Small) nofun x fun _ _ => trivial) fun x' ⟨_, hx'⟩ => ?_
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, fun e he => ?_, by rw [pow_succ', mul_left_comm]; exact hx' _ nofun hx⟩
    by_cases c : e = d.val
    · have : o'.val[e]! = UScalar.cast .U32 m := by rw [ho', c]; simp_lists
      rw [this, c, ← hm.down, UScalar.cast_val_eq]
      exact (ZMod.natCast_mod m.val (2 ^ 32)).trans (Int.cast_natCast _).symm
    · have : o'.val[e]! = o.val[e]! := by rw [ho']; simp_lists
      rw [this]; exact ho e (by omega)
  · rintro it it' ⟨o, x⟩ nx ⟨ho, -⟩
    simp only [commit.reader_loop0.body, nx, bind_tc_ok, spec_ok]
    exact ⟨o, rfl, ho⟩
  · simp only [outAt, show coords .Small = 8 from rfl, P] at hr ⊢
    push_cast at hr ⊢
    simp only [coord_mul_elem, show coords .Small = 8 from rfl, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [nats_getD!, hr d (mem_range.1 hd), sum_mul, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [show L * (k.val : Pt .Small) * zed .Small ^ d = k.val * (L * zed .Small ^ d) by ring, coord_scale_nat]
    ring

theorem over_spec : commit.OVER ⦃ o => o.val = 2201172575746 ⦄ := by
  have Q := Refine.Mldsa.Q_val
  unfold commit.OVER
  step as ⟨a, ha⟩
  simp [U128.size, U128.numBits] at ha
  simp only [lift, bind_tc_ok]
  have : (UScalar.cast .U128 mldsa.ring.Q).val = 8380417 := by scalar_tac
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [hc, hb, ha, this]
theorem over_top {r d : ℕ} (hr : r ≤ 13) (hd : d < q) : d * 2 ^ r * 2201172575746 / 2 ^ 64 = top r d := by
  have b := Nat.mul_le_mul (show d ≤ 8380417 from hd.le) (Nat.pow_le_pow_right (show 0 < 2 by omega) hr)
  rw [top, Nat.mul_comm (2 ^ r)]
  show _ = _ / 8380417
  generalize d * 2 ^ r = s at *
  have top : s / 8380417 ≤ 8192 := by omega
  have e := Nat.div_add_mod s 8380417
  have l := Nat.mod_lt s (show 0 < 8380417 by norm_num)
  generalize s / 8380417 = m, s % 8380417 = ρ at *
  rw [Nat.div_eq_of_lt_le (k := m) (by omega) (by omega)]

theorem noise : Noise := fun W => by
  have : Fact Words64 := ⟨W⟩
  refine ⟨fun a h ha h1 h2 => spec_mono (noise_spec a h ha h1 h2) fun r hr => ⟨hr, ?_⟩, reader_spec,
    spec_mono over_spec fun c hc => ⟨by omega, fun r hr d hd => by rw [hc, over_top hr hd]⟩⟩
  exact (congrArg Prod.fst hr).trans_le (chain_small h1 h2).1

end Refine.FrazilLarge.Commit
