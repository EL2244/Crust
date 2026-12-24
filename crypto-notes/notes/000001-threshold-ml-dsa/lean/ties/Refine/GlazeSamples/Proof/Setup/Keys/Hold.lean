import Refine.GlazeSamples.Proof.Setup.Keys.HoldSums
import Refine.GlazeSamples.Proof.Bytes.Numbers
import Refine.GlazeSamples.Proof.Bytes.Counters
import Refine.GlazeLasting.Proof.Setup.Party.Toward
/-! # Step 6 at a verifier -/
noncomputable section
namespace Refine.GlazeSamples.Keys.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Glaze (Runs)
open GlazeLasting (Alike IsZ)
open GlazeLasting.Setup (Ask branch_err branch_ok from_same need_no need_ok run_throw)
open GlazeLasting.Trees (Grown sec_deref sec_new)
open GlazeLasting.Setup.Turns (filled)
open _root_.Refine.GlazeSamples.Tags (Holds)
open Holding

variable [X : Ext] [GlazeLasting.Trees.Laws] {G : Grown} [GlazeLasting.Trees.Grows G] [W : Wide.Laws] [B : Packed.Laws] [Tags.Laws modQ onQ IsZ] [Leaves.Laws]
  [Inner.Laws] [N : Inner.Columns]
theorem hold_runs {s a} (sid : Std.Array U8 64#usize) (ends : Std.Array Usize 2#usize) (c z m listed : Slice U8) (hs : ShapeIs s a) (lc : c.length = 220)
    (lz : z.length = 32 * 220) (lm : Shape.keys ≤ m.length) (top : m.length < 2 ^ 40) : Runs (setup.keys.hold s sid ends c z m listed)
      (hold G (bytes sid.val) ends.val[0]!.val ends.val[1]!.val (bytes c.val) (bytes z.val) (bytes m.val) (bytes listed.val)).run (Alike HeldIs) := by
  have := c20; have := Tie.Weighing.lanes4; have := Tags.room
  have k : Shape.keys = 721600 := rfl
  have := W.onQ
  have step {α β γ : Type} {x : Result α} {f : α → Result γ} {t : Option β} {R : γ → β → Prop} {Q : α → Prop} (h : x ⦃ Q ⦄) (g : ∀ a, Q a → Runs (f a) t R) :
    Runs (x >>= f) t R := Glaze.Runs.step (spec_mono h g)
  have at' (i : Usize) (hi : i.val < 2) : ends.index_usize i ⦃ x => x = ends.val[i.val]! ⦄ := by
    step as ⟨x, e⟩; rw [e, getElem!_pos _ _ (by simpa using hi)]
  have two : 2#usize * params.COLUMNS ⦃ r => r.val = 40 ⦄ := by step*
  have cut' : setup.shape.Shape.keys s >>= (fun i => core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) m ⟨i⟩) ⦃ u =>
      u.val = m.val.drop Shape.keys ⦄ := spec_bind (Shape.Own.keys_spec hs) fun i hi => by step as ⟨u, e, _⟩; rw [e, hi]
  unfold setup.keys.hold hold
  refine step (at' 0#usize (by simp)) fun j ej => step (at' 1#usize (by simp)) fun h eh => ?_
  rw [← show j = ends.val[0]! from ej, ← show h = ends.val[1]! from eh, hs.1]
  refine step Shape.Own.long_spec fun n hn => step depths_spec fun ds hd => step (Shape.Own.trees_spec hs) fun sz ⟨z0, z1, z2⟩ => step (Shape.Own.differences_spec hs) fun cut hc =>
    step Shape.Own.four_wide fun i hi => Glaze.Runs.step ?_
  step as ⟨each, he⟩; refine Glaze.Runs.step ?_; step as ⟨i1, e1⟩; refine Glaze.Runs.step ?_; step as ⟨i2, e2⟩
  replace e1 : i1.val = 10240 := by rw [← z0, e1, getElem!_pos _ 0 (by simp)]
  replace e2 : i2.val = 8960 := by rw [← z1, e2, getElem!_pos _ 1 (by simp)]
  refine Glaze.Runs.step ?_; step as ⟨start, es⟩
  rw [← bind_assoc]
  refine step cut' fun _ _ => ?_
  simp only [ct.open_slice, bind_tc_ok]
  rw [← bind_assoc]
  refine step cut' fun u eu => step (Shape.Own.places_spec hs) fun p hp => step (B.read u p (by simp [eu] at top ⊢; omega) (by omega)) fun o ho => ?_
  rw [eu, bytes_drop, hp] at ho
  rw [← show _ = Packed.readCounters (20 * 294) _ from ho]
  rcases o with _ | cs
  · simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, from_same, Option.map_none, run_throw]; exact Glaze.Runs.ok rfl
  have lcs : cs.val.length = 20 * 294 := by simpa using (Packed.Unary.read_some ho.symm).1
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some]
  refine step (Shape.Own.places_spec hs) fun p hp => step (B.unpack modQ onQ IsZ listed p (by omega)) fun o ho => ?_
  rw [hp, show onQ.bits = 148 from rfl] at ho
  generalize er : Packed.readSamples 148 8207 (bytes listed.val) = y at ho ⊢
  cases ho with
  | none => simp only [bind_tc_ok, branch_err, from_same, run_throw]; exact Glaze.Runs.ok rfl
  | @some sm v hv =>
  obtain ⟨-, lv, bv⟩ := Packed.Own.packed_read _ _ _ _ er
  simp only [bind_tc_ok, branch_ok]
  refine step two fun i7 e7 => Glaze.Runs.step ?_
  step as ⟨i8, e8⟩
  refine step (filled _ _ rfl i8) fun v0 h0 => ?_
  simp only [sec_new, sec_deref, bind_tc_ok]
  have l0 : v0.val.length = 160 := by rw [h0, List.length_replicate, e8, e7, Tie.Weighing.lanes4]
  refine step (moves_spec m cut each start _ v0 (by omega) hc (by omega) (by omega) (by simpa using l0) l0) ?_
  rintro ⟨mv, off⟩ ⟨m1, m2, m3⟩
  dsimp only at m1 m2 m3
  simp only [uncurry_apply_pair, core.hint.black_box, bind_tc_ok, GlazeLasting.check_eq, decide_eq_true_eq]
  by_cases fit : off = 0#u64
  swap
  · rw [if_neg fit, need_no (by exact fun q => fit (m3.2 q))]; simp only [branch_err, bind_tc_ok, from_same]; exact Glaze.Runs.ok rfl
  rw [if_pos fit, need_ok (by exact m3.1 fit), fit]
  simp only [branch_ok, bind_tc_ok]
  refine step (punctures_spec (G := G) sid c z m j h ds sz _ rfl hd z2 lc lz (by omega)) ?_
  rintro ⟨off, held⟩ ⟨p1, p2, p3⟩
  dsimp only at p1 p2 p3
  simp only [uncurry_apply_pair]
  by_cases pass : off = 0#u64
  swap
  · rw [if_neg pass, need_no (by exact fun q => pass (p3.2 q))]; simp only [branch_err, bind_tc_ok, from_same]; exact Glaze.Runs.ok rfl
  rw [if_pos pass, need_ok (by exact p3.1 pass)]
  simp only [branch_ok, bind_tc_ok]
  refine step two fun i11 e11 => Glaze.Runs.step ?_
  have : i11.val * n.val ≤ 40 * 9984 := by rw [e11, hn]
  step as ⟨i12, e12⟩
  refine step two fun i13 e13 => step (filled _ _ rfl i13) fun v3 h3 => step two fun i15 e15 => step (sums_spec (G := G) rfl sid m j h cut each start i15 mv held
    (D := fun t => G.digits (depth t) (C (bytes c.val) t))
    (P := fun t => G.paths (names (bytes sid.val) j.val h.val t) (depth t) (M (bytes m.val) t) (C (bytes c.val) t) (S (bytes z.val) t))
    (by omega) hc (by omega) (by omega) e15 m1 m2 p1 p2 _ v3 _ rfl (by rw [h3, List.length_replicate, e13]) rfl) ?_
  generalize eD : (fun t => G.digits (depth t) (C (bytes c.val) t)) = D
  generalize eP : (fun t => G.paths (names (bytes sid.val) j.val h.val t) (depth t) (M (bytes m.val) t) (C (bytes c.val) t) (S (bytes z.val) t)) = P
  rintro ⟨tr, ms, mk⟩ ⟨q1, q2, q3⟩
  dsimp only at q1 q2 q3
  have low (τ) (hτ : τ < 40) : gone D τ < 2 ^ depth (τ / 20) := eD ▸ ((p2 (τ / 20) (by omega)).at (Nat.mod_lt _ (by norm_num))).2
  have small (x) (hx : x < 40 * 9984) := keyed_le (G := G) (sid := bytes sid.val) (j := j.val) (h := h.val) (P := P) (m := bytes m.val) (low (x / 9984) (by omega))
  have nb (τ) (hτ : τ < 40) := num_le (low τ hτ)
  simp only [uncurry_apply_pair]
  refine step (by_column_spec hs.1 _ (n := 9984) (by rw [deref_val]; exact q1) fun x hx => (small x hx).trans (by norm_num)) fun long hl =>
    step (by_column_spec hs.1 _ (n := 1) (by rw [deref_val]; exact q2) fun x hx => by have := nb x hx; rw [abs_le]; omega) fun dg hg => ?_
  have wide (x) (hx : x < 20 * 9984) : |byColumn 9984 (keyed G (bytes sid.val) j.val h.val D P (bytes m.val)) x| ≤ 2 ^ 30 := by
    have := abs_le.1 (small x (by omega)); have := abs_le.1 (small (20 * 9984 + x) (by omega)); rw [byColumn, abs_le]; omega
  refine step (passing_spec _ _ (by simp [params.LONG_BITS]) (by rw [deref_val]; exact hl) wide) fun ov ho => ?_
  rw [show params.LONG_BITS.val = 24 by simp [params.LONG_BITS]] at ho
  subst eD eP
  by_cases ok24 : ov = 0#u32
  swap
  · rw [if_neg ok24, need_no (by exact fun q => ok24 (UScalar.eq_of_val_eq (ho.2 q)))]; simp only [branch_err, bind_tc_ok, from_same]; exact Glaze.Runs.ok rfl
  have range := ho.1 (congrArg _ ok24)
  rw [if_pos ok24, need_ok (by exact range)]
  simp only [branch_ok, bind_tc_ok]
  refine GlazeLasting.Setup.Runs.drawn (vectors_runs hs sid j) fun pub V _ hV => step (all_spec hV) fun p0 e0 => ?_
  simp only [lift, bind_tc_ok]
  have digit {D} (nb : ∀ τ < 40, -32 ≤ num D τ ∧ num D τ < 32 ∧ (20 ≤ τ → 0 ≤ num D τ)) : Fit 11 20 (byColumn 1 (num D)) := fun x hx => by
    have := nb x (by omega); have := nb (20 * 1 + x) (by omega); rw [byColumn]; omega
  have K := N.keys modQ onQ IsZ (sm := fun i => (v[i]! : ℕ)) dg.deref long.deref (Array.make 1#usize [p0]).to_slice sm.deref cs hV (by rw [e0]; exact within)
    ⟨by rw [deref_val]; exact hl, by norm_num, fun i hi => by have := range i hi; rw [abs_le]; omega⟩
    ⟨by rw [deref_val]; exact hg, fun x hx => by have := digit nb x hx; rw [abs_le]; omega⟩
  rw [e0] at K
  simp only [places_all] at K
  have lsm : sm.val.length = 8207 := by simpa [lv] using congrArg List.length (show sm.val.map _ = _ from hv)
  refine step (K ⟨by rw [deref_val]; exact lsm, fun i hi => ?_⟩ (fun i hi => ⟨Int.natCast_nonneg _, ?_⟩) lcs) fun tb ht => Glaze.Runs.ok ?_
  · have hi' : i < sm.val.length := by simpa using hi
    have := List.getElem_of_eq (show sm.val.map _ = _ from hv) (i := i) (by simpa using hi')
    rw [List.getElem_map, List.getElem_map] at this
    simp only [deref_val]; rw [this, getElem!_pos v i (by omega)]
  · rw [getElem!_pos v i (by omega)]; exact_mod_cast bv _ (List.getElem_mem _)
  · exact ⟨⟨⟨⟨q1, small⟩, ⟨q3, fun x _ => ⟨Int.emod_nonneg _ q2_pos.1.ne', Int.emod_lt_of_pos _ q2_pos.1⟩⟩, hl.1, ht⟩, hl, range⟩,
      ⟨q2, fun τ hτ => abs_le.2 ⟨le_trans (by norm_num) (nb τ hτ).1, (nb τ hτ).2.1.le.trans (by norm_num)⟩⟩, hg, digit nb⟩

end Refine.GlazeSamples.Keys.Own
