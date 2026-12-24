import Refine.GlazeLasting.Proof.Lanes.Model
import Refine.GlazeLasting.Proof.Lanes.Words
import Refine.GlazeLasting.Proof.Coin.Formulas
/-! # The lanes of a call -/
noncomputable section
namespace Refine.GlazeLasting.Lanes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical
open Glaze (F Four Runs Flow cshake stream firstKept draws)
open Glaze.Argument (sample)
open Mldsa (Gives)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Coin (Has word_zero word_one)

theorem mapM_eq {α : Type} (g : ℕ → Option α) (n : ℕ) : (List.range n).mapM g = (List.range' 0 n).foldlM (fun acc l => (g l).map fun x => acc ++ [x]) [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.mapM_append, List.range'_concat, List.foldlM_append, ← ih]
    cases (List.range n).mapM g with
    | none => rfl
    | some p => cases h : g n <;> simp [h]
/-- The lengths and places of a lane. -/
def Sized (L : Layout) (x : Lane) : Prop :=
  x.scale.length = L.squares ∧ x.place.length = L.squares ∧ x.linear.length = L.squares + 1 ∧ ∀ i ∈ x.place, i < L.squares
theorem from_at {v : alloc.vec.Vec U64} {x : List F} (h : Holding v.val x) (i : Usize) (hi : i.val ≤ x.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U64) v ⟨i⟩ ⦃ s => Has s.val (x.length - i.val) fun j => x[i.val + j]! ⦄ := by
  have := Coin.holding_length h
  step as ⟨s, hs, _⟩
  rw [hs]; exact (Has.of h).drop _
theorem new_runs' [Ext] {l L r ρ} (far : U64) (k group : Usize) (view : Std.Array U8 64#usize) (h : LayoutIs l L) (hf : far.val < 2 ^ 63) (hr : RecordIs r L ρ)
    (hk : k.val < L.coins) (hg : group.val < L.groups) :
    Runs (claims.Lanes.new l far r k group view) (Lanes.of cshake L far.val ρ k.val group.val (bytes view.val)) fun x y =>
      LanesIs x L y ∧ y.coin = k.val ∧ y.group = group.val := by
  have := h.fits.squares_le; have := h.fits.used_le; have := h.fits.coins_le'; have := h.fits.sources_le; have := h.fits.masks_le
  have big := usize_big
  have n7 := h.fits.2.2.2.2.2.2.2.2
  have b1 := Nat.mul_le_mul_right L.sources (Nat.succ_le_of_lt hk)
  have b2 := Nat.mul_le_mul_right (L.masks + 1) (Nat.succ_le_of_lt hk)
  have b3 : L.coins * L.sources ≤ 16384 * 30 := Nat.mul_le_mul (by omega) (by omega)
  have b4 : L.coins * (L.masks + 1) ≤ 16384 * 62 := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.succ_mul] at b1 b2
  obtain ⟨r1, r2, -, f1, f2, -⟩ := id hr
  unfold claims.Lanes.new Lanes.of
  refine Glaze.Runs.step (spec_mono (Coin.formulas_spec h far hf hr k hk) fun forms hforms => Glaze.Runs.step ?_)
  step with Coin.sources_spec h as ⟨i, hi⟩
  refine Glaze.Runs.step (spec_mono (Usize.mul_spec (by rw [hi]; omega)) fun i1 hi1 => ?_)
  rw [hi] at hi1
  refine Glaze.Runs.step (spec_mono (from_at r1 i1 (by omega)) fun squares hq => Glaze.Runs.step ?_)
  step with Coin.masks_spec h as ⟨i2, hi2⟩
  refine Glaze.Runs.step (spec_mono (Usize.add_spec (by simp; omega)) fun i3 hi3 => ?_)
  have e3 : i3.val = L.masks + 1 := by rw [hi3, hi2]; rfl
  refine Glaze.Runs.step (spec_mono (Usize.mul_spec (by rw [e3]; omega)) fun i4 hi4 => ?_)
  rw [e3] at hi4
  refine Glaze.Runs.step (spec_mono (from_at r2 i4 (by omega)) fun opened ht => ?_)
  rw [hi1] at hq
  rw [hi4] at ht
  generalize L.formulas far.val (ρ.q L k.val) (ρ.t L k.val) = f at hforms
  rw [mapM_eq]
  refine Glaze.Runs.map (Q := fun p t => t.length = 5 ∧ List.Forall₂ LaneIs p.1.val t ∧ (∀ x ∈ t, Sized L x) ∧
    ∀ j < 5, p.2.val[j]!.val = L.spare group.val j 0) ?_ ?_
  · unfold claims.Lanes.new_loop
    rw [show List.range' 0 5 = List.range' (0#usize).val (claims.LANES.val - (0#usize).val) by simp]
    refine Glaze.Runs.index_loop _ _ (fun j (p : alloc.vec.Vec claims.Lane × Std.Array Usize 5#usize) (t : List Lane) => t.length = j ∧
      List.Forall₂ LaneIs p.1.val t ∧ (∀ x ∈ t, Sized L x) ∧ ∀ i < j, p.2.val[i]!.val = L.spare group.val i 0) _ _ _ _ _ (by simp) ⟨rfl, .nil, nofun, nofun⟩ ?_ ?_
    · rintro j it it' ⟨v, sp⟩ t - hj e ⟨h1, h2, h3, h4⟩
      have hj : j.val < 5 := by simpa using hj
      have lv := h2.length_eq
      dsimp only at h2 h4 lv
      simp only [claims.Lanes.new_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Option.map_map]
      refine Glaze.Runs.map (words_runs h view j hj) ?_
      rintro ⟨psi, omega⟩ w - ⟨w1, w2⟩
      dsimp only at w1 w2
      simp only [Std.uncurry_apply_pair]
      step with lane_spec (φ := flat f L) (ψ := psiOf w) (ω := omegaOf w) (q := ρ.q L k.val) (t := ρ.t L k.val) (forms := forms.deref) (psi := psi.deref)
        (omega := omega.deref) h (by rw [deref_val]; exact hforms) hq (by omega) ht (by omega) (by rw [deref_val]; exact w1) (by rw [deref_val]; exact w2)
        as ⟨u, u1, u2, u3, u4, u5⟩
      step as ⟨v1, hv1⟩
      have b := Layout.spare_lt hg hj (Nat.zero_le L.squares)
      step with Coin.spare_spec h group j 0#usize (by simp; omega) as ⟨s, hs⟩
      step as ⟨a, ha⟩
      refine ⟨_, rfl, by simp [h1], ?_, ?_, fun x hx => ?_⟩
      · rw [hv1]
        refine List.rel_append h2 (.cons ?_ .nil)
        dsimp only [Function.comp]
        rw [lane_eq f w n7]
        refine ⟨u1.holding_map, List.ext_getElem (by simp [u2]) fun i g1 g2 => ?_, u4.holding_map, u5⟩
        have g : i < L.squares := by simpa using g2
        have := u3 i g
        rw [getElem!_pos _ i (by omega)] at this
        simpa [nats] using this
      · intro x hx
        rcases List.mem_append.1 hx with c | c
        · exact h3 x c
        · rw [List.mem_singleton.1 c]
          dsimp only [Function.comp]
          rw [lane_eq f w n7]
          exact ⟨by simp, by simp, by simp, placeAt_lt f w n7⟩
      · rw [ha]
        by_cases c : x = j.val
        · subst c; simpa [hj] using hs
        · rw [← h4 x (by omega)]; simp [Ne.symm c]
    · rintro it it' ⟨v, sp⟩ t e hv
      simp only [claims.Lanes.new_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
  rintro ⟨v, sp⟩ t - ⟨h1, h2, h3, h4⟩
  have b := Layout.source_lt_used hk (Nat.zero_le L.squares)
  simp only [Std.uncurry_apply_pair]
  step with Coin.source_spec h k 0#usize (by simp; omega) as ⟨s, hs⟩
  refine ⟨⟨rfl, rfl, hs⟩, List.ext_getElem (by simp) fun i g1 g2 => ?_, h2, hk, hg, h1, h3⟩
  have g : i < 5 := by simpa using g2
  have := h4 i g
  rw [getElem!_pos _ i (by simpa using g)] at this
  simpa [nats] using this

end Refine.GlazeLasting.Lanes
