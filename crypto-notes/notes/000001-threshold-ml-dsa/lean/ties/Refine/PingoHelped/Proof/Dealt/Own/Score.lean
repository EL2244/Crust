import Refine.Pingo.Proof.Score
import Refine.PingoHelped.Proof.Dealt.Own.ScoreLines
import Refine.PingoHelped.Proof.Dealt.Own.Rows
/-! # The rounding of the score, on the rows for dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Far.Base
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar Glaze.Fx
open Refine.Glaze (Runs firstKept ip)
open _root_.Pingo.Relation (spin)

open Refine.Pingo.Sc

theorem rounded_runs {d r} (h : OnRow d r) {s f i} (hs : Gives s f i) (k c : Std.Array I64 256#usize) (l : glaze.latent.Latent) (κ y γ)
    (hk : IntsAre k.val (Relation.whole κ)) (bk : ∀ t, |κ t| < 2 ^ 31) (hc : IntsAre c.val y) (bc : ∀ t, |y t| ≤ 1) (hg : IntsAre l.g.val γ)
    (bg : ∀ t : Fin 257, |γ t| < 2 ^ 96) : if ∑ t, spin y (Relation.whole κ) t ^ 2 ≤ (r.Bt : ℤ) ^ 2 then
    Runs (score.rounded s d k c l) (dither f i) fun x u =>
      x.1.map (·.val) = some (Squares.scored (Scores.unitsOf r κ y γ) u.1.1 u.1.2.1 u.1.2.2) ∧ Gives x.2 f u.2 ∧ ∀ v ∈ x.1, |v.val| < 2 ^ 40
    else score.rounded s d k c l = .ok (none, s) := by
  have hB := h.bounds.Bt; have vb := h.1.Bt
  have sm (a : Std.Array I64 256#usize) (x : Fin 256 → ℤ) (e : ℕ) (ha : IntsAre a.val x) (b : ∀ t, |x t| < 2 ^ e) : Glaze.Small e (ip a) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem hv
    rw [Glaze.ip_get, ints_get_sc ha ⟨j, hj⟩]; exact b _
  obtain ⟨o, eo, o1, o2⟩ := spec_imp_exists (Glaze.pad_spec k c d.b (sm c y 1 hc fun t => (bc t).trans_lt (by norm_num))
    (sm k _ 31 hk fun t => by unfold Relation.whole; split_ifs <;> first | exact bk _ | (rw [abs_neg]; exact bk _) | norm_num) (by rw [vb, abs_lt]; omega))
  have sq : ((Mldsa.intProduct (ip k) (ip c)).toList.map (· ^ 2)).sum = ∑ t, spin y (Relation.whole κ) t ^ 2 := by
    rw [← Finset.sum_congr rfl fun t _ => congrArg (· ^ 2) (spin_comm k c hk hc t), ← List.sum_ofFn]
    generalize Mldsa.intProduct (ip k) (ip c) = v
    refine congrArg List.sum (List.ext_getElem (by rw [List.length_map, List.length_ofFn, Vector.length_toList]) fun j _ _ => ?_)
    rw [List.getElem_map, List.getElem_ofFn, Vector.getElem_toList]; rfl
  rw [sq, vb] at o1
  unfold score.rounded
  rw [eo, bind_tc_ok]
  split_ifs with room
  · obtain ⟨⟨kc, p⟩, rfl⟩ := Option.isSome_iff_exists.1 (o1.2 room)
    have e : IntsAre kc.val (spin y (Relation.whole κ)) := by
      have := o2 _ rfl
      refine List.ext_getElem (by rw [ints_length, List.length_ofFn]; exact kc.property) fun j h1 h2 => ?_
      have hj : j < 256 := by rwa [List.length_ofFn] at h2
      rw [List.getElem_ofFn, ← spin_comm k c hk hc, ← this, Fin.getElem_fin, Glaze.ip_get, getElem!_pos kc.val _ (by simpa using hj)]
      simp [ints]
    simp only [branch_some, bind_tc_ok]
    obtain ⟨x, ex, x1, x2⟩ := spec_imp_exists (plain_spec h kc l.g.deref κ y γ e (by simpa using hg) room bg)
    obtain ⟨z, ez⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) kc
    show Runs (score.plain d.b kc l.g.deref >>= _) _ _
    rw [ex, bind_tc_ok, ez, bind_tc_ok, ← Option.map_id_apply (x := dither f i)]
    refine Runs.map (dither_runs s hs) ?_
    rintro ⟨s', a, b, u⟩ w - ⟨w1, w2, w3, w4, w5⟩
    dsimp only at w1 w2 w3 w4 w5
    show (score.round_at x a b u >>= _) ⦃ _ ⦄
    step with round_at_spec x a b u (x2.trans (by norm_num)) w2 w3 w4 as ⟨n, hn⟩
    refine ⟨by simp [hn, x1, ← w1], w5, ?_⟩
    rintro v ⟨⟩
    rw [hn]; exact scored_small x2 (by omega) (by omega)
  · cases o with
    | some _ => exact absurd (o1.1 rfl) room
    | none => simp

theorem rounds : Dealt.Rounds := fun _ _ hl h _ _ _ hs k c l κ y γ hk bk hc bc hg bg => by
  have := rounded_runs (on_base hl h) hs k c l κ y γ hk bk hc bc hg bg
  split_ifs at this ⊢
  exacts [this.mono fun _ _ _ e => ⟨e.1, e.2.1⟩, this]

end Refine.PingoHelped.Far.Base
