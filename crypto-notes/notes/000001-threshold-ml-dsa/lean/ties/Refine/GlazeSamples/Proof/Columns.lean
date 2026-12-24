import Refine.GlazeSamples.Statement.Inner
import Refine.GlazeSamples.Proof.Tags.Base
import Refine.GlazeSamples.Proof.Params
/-! # Dithers, tags, keys and the joined digit over K -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Dither
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Finset
open Glaze (F)
open GlazeLasting (DrawsIs Spells)
open MoulinUnaided.Ring
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Tags (All All.slice Smalls cell_div_mod columns_eq joinK room sec_deref sec_mut step_eq)
set_option exponentiation.threshold 400

theorem add_to_spec {n} {f g : ℕ → ℤ} (a b : Slice I192) (ha : All a.val n fun i y => big y = f i) (hb : All b.val n fun i y => big y = g i)
    (h : ∀ i < n, |f i + g i| < 2 ^ 191) : samples.add_to a b ⦃ r => All r.val n fun i y => big y = f i + g i ⦄ := by
  unfold samples.add_to samples.add_to_loop
  have la := ha.1; have lb := hb.1
  refine index_loop _ (fun j (s : Slice I192) => All s.val n fun i y => big y = if i < j then f i + g i else f i) _ _ _ _ (by simp)
    (ha.mono fun _ _ _ e => by simpa using e) ?_ ?_
  · intro v it it' s hv en hs
    have hv : v.val < n := by scalar_tac
    have ls := hs.1
    simp only [samples.add_to_loop.body, en, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec s v (by show _ < s.val.length; omega)) fun x ex =>
      spec_bind (Slice.index_usize_spec b v (by show _ < b.val.length; omega)) fun y ey => spec_bind (big_add _ _) fun z ez => ?_
    have hx := hs.2 v.val (by omega); have hy := hb.2 v.val (by omega)
    rw [← ex, if_neg (lt_irrefl _)] at hx
    rw [← ey] at hy
    rw [hx, hy, wrap_eq (h _ hv)] at ez
    refine spec_bind (Slice.update_spec s v z (by show _ < s.val.length; omega)) fun t et => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [et, Slice.set_val_eq]
    exact hs.set (by simpa using ez) fun i _ ne y hy => by simpa only [show i < v.val + 1 ↔ i < v.val by omega] using hy
  · intro it it' s en hs
    simp only [samples.add_to_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs.mono fun i hi y e => by rwa [if_pos (by simpa [la] using hi)] at e⟩
theorem table_range (V rank parts x i) : 0 ≤ table V rank parts x i ∧ table V rank parts x i < 2 ^ 176 := by
  have q : (0 : ℤ) < Q2 ∧ (Q2 : ℤ) < 2 ^ 176 := by norm_num [Q2, GlazeLasting.Q, Moulin.P]
  exact ⟨Int.emod_nonneg _ q.1.ne', (Int.emod_lt_of_pos _ q.1).trans q.2⟩

theorem dithered_spec [Ext] [S : GlazeLasting.Streams.Wide] {v rank held V x d draws s title} (long : Slice I32) (parts : Slice inner.Part) (h : Usize) (hv : IsPublic v rank held V)
    (hp : Within held (spans parts.val)) (hx : Short long.val rank 20 x) (hd : DrawsIs d draws) (hs : Spells s title) (hh : h.val ≤ 2 ^ 20) :
    let n := (places (spans parts.val)).length
    samples.dithered long v parts d s h ⦃ r => Tags.Bigs r.val (20 * n) (dithered V rank (spans parts.val) x draws title h.val) ∧
      ∀ i < 20 * n, |dithered V rank (spans parts.val) x draws title h.val i| < 2 ^ 177 ⦄ := by
  intro n
  have hn : n ≤ 2 ^ 20 := hp.1.2.1
  have := room
  let y := dithered V rank (spans parts.val) x draws title h.val
  let t := table V rank (spans parts.val) x
  unfold samples.dithered
  refine spec_bind (hv.2 parts long 20 x hp hx) fun r hr => ?_
  have lr : (show alloc.vec.Vec I192 from r).val.length = 20 * n := hr.1
  simp only [sec_deref, bind_tc_ok, columns_eq]
  refine spec_bind (Usize.div_spec _ (by simp)) fun c ec => ?_
  have ec : c.val = n := by rw [ec]; show (show alloc.vec.Vec I192 from r).val.length / 20 = n; omega
  unfold samples.dithered_loop
  refine index_loop _ (fun j (a : alloc.vec.Vec I192) => All a.val (20 * n) (fun i z => big z = if i < j * n then y i else t i) ∧ ∀ i < j * n, |y i| < 2 ^ 177) _ _ _ _
    (by simp) ⟨⟨hr.1, fun i hi => by simpa using hr.2 i hi⟩, by simp⟩ ?_ ?_
  · rintro j it it' a hj en ⟨e1, e2⟩
    have hj : j.val < 20 := hj
    have top : j.val * n + n ≤ 20 * n := by nlinarith
    have la : a.val.length = 20 * n := e1.1
    unfold samples.dithered_loop.body
    simp only [en, bind_tc_ok, sec_deref, sec_mut, columns_eq]
    step as ⟨p, ep⟩
    step as ⟨q, eq⟩
    refine spec_bind Params.Own.numbers.2.2.2.2.2.2.2.2.2.2 fun ch ⟨c1, c2⟩ => ?_
    refine spec_bind (S.chain q c hd hs (n := 11) (last := 305 * 10 ^ 6) ⟨c1, by rw [c2]; norm_num, by norm_num, by norm_num⟩ (by omega)) fun w ⟨w1, w2⟩ => ?_
    have sum : ((Moulin.Sampler.weights 11 (305 * 10 ^ 6)).sum : ℕ) < 2 ^ 40 := by decide +kernel
    have lw : (show alloc.vec.Vec I192 from w).val.length = n := by simpa [GlazeLasting.Draws.chain, ec] using congrArg List.length w1
    let g (i : ℕ) : ℤ := (GlazeLasting.Draws.chain draws title (20 * h.val + j.val) 11 (305 * 10 ^ 6) n)[i]!
    have hw : All (show alloc.vec.Vec I192 from w).val n fun i z => big z = g i := ⟨lw, fun i hi => by
      simp only [g]; rw [← ep, ← eq, ← ec, ← w1, getElem!_pos _ _ (by simpa using hi), List.getElem_map]⟩
    have gb : ∀ i < n, |g i| < 2 ^ 48 := fun i hi => by
      have a := w2 _ (List.getElem_mem (lw ▸ hi)); rw [hw.2 i _] at a
      have b : ((Moulin.Sampler.weights 11 (305 * 10 ^ 6)).sum : ℤ) < 2 ^ 40 := by exact_mod_cast sum
      push_cast at a b; omega
    have ey : ∀ i < n, y (j.val * n + i) = t (j.val * n + i) + g i := fun i hi => by
      simp only [y, t, g, dithered]; rw [(cell_div_mod hi).1, (cell_div_mod hi).2]
    have yb : ∀ i < n, |t (j.val * n + i) + g i| < 2 ^ 177 := fun i hi => by
      have := table_range V rank (spans parts.val) x (j.val * n + i); have := abs_lt.1 (gb i hi); rw [abs_lt]; simp only [t]; omega
    refine spec_bind (Usize.mul_spec (by rw [ec]; omega)) fun lo elo => spec_bind (Usize.add_spec (by show j.val + 1 ≤ _; omega)) fun j1 ej => ?_
    have ej : j1.val = j.val + 1 := ej
    refine spec_bind (Usize.mul_spec (by rw [ec, ej, Nat.succ_mul]; omega)) fun hi ehi => ?_
    rw [ec] at elo ehi
    rw [ej, Nat.succ_mul] at ehi
    step as ⟨u, back, eu, _, eb⟩
    have u1 := All.slice e1 (a := lo.val) (b := hi.val) (by omega)
    rw [← eu, show hi.val - lo.val = n by omega] at u1
    refine spec_bind (add_to_spec (f := fun i => t (j.val * n + i)) (g := g) u _ (u1.mono fun i _ z e => by rwa [if_neg (by omega), elo] at e) (by simpa [alloc.vec.Vec.deref] using hw)
      fun i hi => (yb i hi).trans (by norm_num)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_, fun i hi => ?_⟩
    · show All (back z).val _ _
      rw [eb, show (a.setSlice! lo.val z.val).val = a.val.setSlice! lo.val z.val from Slice.setSlice!_val ..]
      exact e1.write (m := n) (hz.mono fun i hi z e => by rw [if_pos (by nlinarith), elo, ey i hi]; exact e) (by omega)
        fun i _ o z e => by simpa only [show i < (j.val + 1) * n ↔ i < j.val * n by rw [Nat.succ_mul]; omega] using e
    · by_cases c : i < j.val * n
      · exact e2 i c
      · rw [Nat.succ_mul] at hi
        rw [show i = j.val * n + (i - j.val * n) by omega, ey _ (by omega)]; exact yb _ (by omega)
  · rintro it it' a en ⟨e1, e2⟩
    unfold samples.dithered_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ⟨e1.1, fun i hi => (e1.2 i hi).trans (if_pos (by have := e1.1; show i < 20 * n; omega))⟩, e2⟩
theorem digit_k_spec [L : Wide.Laws] {dg} (g : Slice I32) (hg : Smalls g.val dg (2 ^ 31)) : samples.digit_k g ⦃ r => IsK r (joinK fun c => dg c) ⦄ := by
  have lg : g.val.length = 20 := hg.1.1
  unfold samples.digit_k samples.digit_k_loop
  rw [columns_eq]
  refine spec_bind (index_loop _ (fun m (a : Std.Array moulin_core.field.Fp 5#usize) => ∀ i < 5, IsP a.val[i]!
    (∑ j ∈ range 4, if 4 * i + j < m then (dg (4 * i + j) : F) * 2 ^ (11 * j) else 0)) (fun a => IsK a (joinK fun c => dg c)) _ _ _ (by simp) (fun i hi => ?_) ?_ ?_)
    fun r h => (spec_ok _).2 h
  · rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate]; simpa using MoulinUnaided.fp_zero
  · intro c it it' a hc en ha
    have hc : c.val < 20 := hc
    unfold samples.digit_k_loop.body
    simp only [en, bind_tc_ok, lift, step_eq]
    step as ⟨i, ei⟩
    step as ⟨f, ef⟩
    refine spec_bind (Slice.index_usize_spec g c (by show _ < g.val.length; omega)) fun y ey => ?_
    have hy : y.val = dg c.val := by rw [ey]; exact hg.1.2 _ _
    have cy : (IScalar.cast .I64 y).val = dg c.val := by rw [← hy]; scalar_tac
    refine spec_bind (L.onP.small _ (by rw [cy]; exact (hg.2 _ hc).trans_lt (by norm_num))) fun u hu => ?_
    step as ⟨m, em⟩
    have cm : (UScalar.cast .U32 m).val = c.val % 4 := by rw [UScalar.cast_val_eq, em]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨k, ek⟩
    step as ⟨p, ep⟩
    have ep : p.val = 2 ^ (11 * (c.val % 4)) ∧ |p.val| < 2 ^ 43 := by
      rw [ep, ek, cm]
      have : c.val % 4 < 4 := by omega
      generalize c.val % 4 = r at this
      rw [I64.size_eq]; interval_cases r <;> decide
    refine spec_bind (L.onP.small _ ep.2) fun w hw => spec_bind (L.onP.mul hu hw) fun z hz => ?_
    have hf := ha i.val (by omega)
    rw [getElem!_pos _ _ (by simp; omega), ← ef] at hf
    refine spec_bind (L.onP.add hf hz) fun o ho => ?_
    step as ⟨i', ei'⟩
    step as ⟨t, et⟩
    refine ⟨_, rfl, fun l hl => ?_⟩
    rw [et, Array.set_val_eq]
    by_cases e : l = c.val / 4
    · rw [getElem!_pos _ _ (by simpa using hl), List.getElem_set, if_pos (by omega)]
      rw [cy, ep.1, ei, ← e] at ho
      convert ho using 1
      obtain ⟨r, hr, er⟩ : ∃ r < 4, c.val = 4 * l + r := ⟨c.val % 4, by omega, by omega⟩
      rw [er, show (4 * l + r) % 4 = r by omega]
      interval_cases r <;> simp [sum_range_succ]
    · rw [getElem!_pos _ _ (by simpa using hl), List.getElem_set, if_neg (by omega), ← getElem!_pos a.val l (by simpa using hl)]
      convert ha l hl using 1
      exact sum_congr rfl fun j hj => if_congr (by have := mem_range.1 hj; omega) rfl rfl
  · intro it it' a en ha
    unfold samples.digit_k_loop.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun i => ?_⟩
    convert ha i.val i.2 using 1
    exact sum_congr rfl fun j hj => (if_pos (by have := mem_range.1 hj; have := i.2; show _ < 20; omega)).symm

end Refine.GlazeSamples.Inner.Dither
namespace Refine.GlazeSamples.Inner
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open _root_.Refine.GlazeSamples.Tags (sec_deref sec_mut)

theorem Columns.claim : Columns.Claim := fun _ _ _ => {
  dithered := Dither.dithered_spec
  tags := fun I k Is T v rank held V x d draws s title rs long parts rests h hv hp hx hd hs hh hr lr => by
    unfold samples.tags
    refine spec_bind (Dither.dithered_spec long parts h hv hp hx hd hs hh) fun y ⟨a, b⟩ => ?_
    simp only [sec_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    exact spec_bind (T.rounded _ rests hp.1.2.1 a hr (fun i hi => (b i hi).trans (by norm_num)) lr) fun ⟨p, _⟩ ⟨c, e, _⟩ => (spec_ok _).2 ⟨c, e⟩
  keys := fun I k Is T v rank held V x dg sm digits long parts sent t hv hp hx hg hs ls lt => by
    unfold samples.keys
    refine spec_bind (hv.2 parts long 20 x hp hx) fun y a => ?_
    simp only [sec_deref, bind_tc_ok]
    refine T.keyed digits _ sent t hp.1.2.1 hg (by simpa [alloc.vec.Vec.deref] using a) hs (fun i _ => ?_) ls lt
    have := Dither.table_range V rank (spans parts.val) x i
    rw [abs_lt]; omega
  digit_k := Dither.digit_k_spec }

end Refine.GlazeSamples.Inner
