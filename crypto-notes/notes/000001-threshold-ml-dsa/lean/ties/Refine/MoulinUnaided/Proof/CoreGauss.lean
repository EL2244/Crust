import Refine.MoulinUnaided.Statement.Prep
import Refine.MoulinUnaided.Proof.CoreScan
import Refine.MoulinCore.Proof.Gauss.DrawWord
/-! # Wide Gaussians in moulin-core, in the readings of the wire -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
open Refine.Moulin in
theorem gauss_table (f : ℕ → Stream) (j n : ℕ) : Draw.gaussOf f j n = tableDraw (f j) n := by
  have tab (k) (hk : 1 ≤ k) : MoulinMajority.Run.gaTab k = Moulin.Sampler.c 13.2 155 16 k := by
    rw [← Tables.wide_eq k hk, show Tables.wide = MoulinMajority.Run.gaList by
      unfold Tables.wide moulin_core.gauss.tables.WIDE; decide +kernel]; rfl
  have a := (biased_draw le_rfl tab f j n).1
  have b := Draw.biased_cast f j n
  change (Scan.biased _ : ℤ) = tableDraw (f j) n + 256 at a
  omega
open Refine.Moulin in
theorem ga_wide (f : ℕ → Stream) (d : ℕ × ℕ) (i : ℕ) : Draw.gaOf f (Sampler.weights d.1 d.2) i = wideDraw d f i := by
  rw [Draw.gaOf, Draw.zip_sum _ fun k => Draw.gaussOf f (i % 4) (_ * _ + k), wideDraw, Finset.sum_range]
  exact Finset.sum_congr rfl fun t _ => by rw [gauss_table, getElem!_pos _ t.val t.isLt, Nat.mul_comm (i / 4)]; rfl
variable [X : Ext]
open Refine.Moulin in
theorem sample_wide {s : Array moulin_core.hash.Stream 4#usize} {f : ℕ → Stream}
    (hs : s.val = (List.range 4).map fun j => moulin_core.hash.opened 136#usize (f j)) {g d} (few : g.draws.val ≤ 20)
    (hg : Draw.weightsOf g = Sampler.weights d.1 d.2) (fit : (Sampler.weights d.1 d.2).sum * 155 < 2 ^ 62) {c : Usize} {n} (hc : c.val = n) :
    moulin_core.gauss.sample s g c ⦃ v => IntsAre v.val (fun i : Fin n => wideDraw d f i) ∧ size (fun i : Fin n => wideDraw d f i) ≤ 2 ^ 62 ⦄ := by
  refine spec_mono (Draw.sample_spec s g c (t := f) (fun j hj => by simp [hs, moulin_core.hash.opened]) few (hg ▸ fit)) fun v hv =>
    ⟨?_, Finset.sup_le fun i _ => ?_⟩
  · rw [IntsAre, hv, hg, hc, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun i _ => ga_wide f d i
  · have := Draw.gaOf_le f (Sampler.weights d.1 d.2) i
    rw [ga_wide, Int.abs_eq_natAbs] at this
    show (wideDraw d f i).natAbs ≤ _
    omega
omit X in
open Refine.Moulin in
theorem dithers_are {p k} (hp : ParamsAre p k) : ∃ a b, p.dithers.val = [a, b] ∧ Draw.chainOf a = k.row.d₁ ∧ Draw.chainOf b = k.row.d₂ := by
  have one : ∀ {x : Result moulin_core.params.Params} {P}, x ⦃ P ⦄ → x = ok p → P p := fun h e => (spec_ok _).1 (e ▸ h)
  cases k
  · refine one (P := fun p => ∃ a b, p.dithers.val = [a, b] ∧ Draw.chainOf a = Size.small.row.d₁ ∧ Draw.chainOf b = Size.small.row.d₂) ?_ hp
    unfold moulin_core.params.FIPS_SMALL moulin_core.gauss.Gaussian.plus
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    exact ⟨_, _, rfl, by simp [Draw.chainOf, hi, Size.row, Row.small, U64.size_eq], by simp [Draw.chainOf, hj, Size.row, Row.small, U64.size_eq]⟩
  · refine one (P := fun p => ∃ a b, p.dithers.val = [a, b] ∧ Draw.chainOf a = Size.large.row.d₁ ∧ Draw.chainOf b = Size.large.row.d₂) ?_ hp
    unfold moulin_core.params.FIPS_LARGE moulin_core.gauss.Gaussian.plus
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    exact ⟨_, _, rfl, by simp [Draw.chainOf, hi, Size.row, Row.large, U64.size_eq], by simp [Draw.chainOf, hj, Size.row, Row.large, U64.size_eq]⟩
/-- The two dithers of a parameter set, from four unread streams. -/
theorem dither_sample {p k} (hp : ParamsAre p k) {s : Array moulin_core.hash.Stream 4#usize} {f : ℕ → Stream}
    (hs : s.val = (List.range 4).map fun j => moulin_core.hash.opened 136#usize (f j)) :
    (∃ g, p.dithers.index_usize 0#usize = ok g ∧ moulin_core.gauss.sample s g 1280#usize ⦃ v =>
      IntsAre v.val (fun i : Fin (5 * 256) => wideDraw k.row.d₁ f i) ∧ size (fun i : Fin (5 * 256) => wideDraw k.row.d₁ f i) ≤ 2 ^ 62 ⦄) ∧
    ∃ g, p.dithers.index_usize 1#usize = ok g ∧ moulin_core.gauss.sample s g 1536#usize ⦃ v =>
      IntsAre v.val (fun i : Fin (6 * 256) => wideDraw k.row.d₂ f i) ∧ size (fun i : Fin (6 * 256) => wideDraw k.row.d₂ f i) ≤ 2 ^ 62 ⦄ := by
  obtain ⟨a, b, e, ha, hb⟩ := dithers_are hp
  have fine {g d} (hg : Refine.Moulin.Draw.chainOf g = d) (hd : d ∈ [Row.small.d₁, Row.small.d₂, Row.large.d₁, Row.large.d₂]) :
      g.draws.val ≤ 20 ∧ Refine.Moulin.Draw.weightsOf g = Sampler.weights d.1 d.2 ∧ (Sampler.weights d.1 d.2).sum * 155 < 2 ^ 62 := by
    rw [Refine.Moulin.Draw.weightsOf, show g.draws.val = d.1 from congrArg Prod.fst hg, show g.extra.val = d.2 from congrArg Prod.snd hg]
    revert d
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ - (rfl | rfl | rfl | rfl) <;> decide +kernel
  obtain ⟨a1, a2, a3⟩ := fine ha (by cases k <;> simp [Size.row])
  obtain ⟨b1, b2, b3⟩ := fine hb (by cases k <;> simp [Size.row])
  exact ⟨⟨a, by simp [Array.index_usize, e], sample_wide hs a1 a2 a3 rfl⟩, b, by simp [Array.index_usize, e], sample_wide hs b1 b2 b3 rfl⟩
end Refine.MoulinUnaided.Wire
