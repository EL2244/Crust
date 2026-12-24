import Refine.Freshet.Proof.Bridge.Layout
import Refine.Freshet.Proof.Game.Dealt.Rows
import Refine.Nilas.Proof.Game.Laws
/-! # Draws, and the form of a prepared holding -/
noncomputable section
namespace Refine.Freshet.Prepare
open Common Rust Classical Spec Polynomial _root_.Freshet
open Refine.Nilas (label first used drawnVec)
open Refine.Nilas.Code (coef stream)
open Refine.RangeKeys.Spec (Vals cut)

/-! ## Draws -/

/-- The weights in use are those of the list. -/
def Uses (w : Fin 6 → ℤ) (ws : List ℕ) : Prop :=
  used w = ws.length ∧ ws.length ≤ 6 ∧ ∀ m : Fin ws.length, w ⟨m.val % 6, Nat.mod_lt _ (by norm_num)⟩ = (ws.get m : ℤ)
theorem Uses.drawnVec {w : Fin 6 → ℤ} {ws : List ℕ} (h : Uses w ws) (s : ℕ → Fin 256) {n a N : ℕ} (hN : a + 4096 * ws.length * n ≤ N) :
    drawnVec n w (first s N) a = fun i => coef ws fun m b => s (Refine.Nilas.Code.place a ws.length i.val m b) := by
  funext i
  rw [Refine.Nilas.drawnVec, Refine.Nilas.drawn, h.1, Finset.sum_range, coef]
  refine Finset.sum_congr rfl fun m _ => ?_
  have := Refine.Nilas.Code.place_lt (a := a) i.isLt m.isLt (show 15 < 16 by norm_num)
  rw [h.2.2, Refine.Nilas.Code.base_eq, Refine.Nilas.Code.word_first s (by unfold Refine.Nilas.Code.place at this; omega)]
  rfl
theorem draw_law {O : (Fin 270336 → Fin 256) → Oracles} {sid seed : Bytes} {i b : ℕ} {w₁ w₂ : Fin 6 → ℤ} {ws ws' : List ℕ}
    (h₁ : Uses w₁ ws) (h₂ : Uses w₂ ws')
    (hO : ∀ D k, (O D).g (label "freshet/draw") (sid ++ lotName i b ++ seed) k = (List.ofFn D)[k]!) :
    (unif _).map (fun D => (draw (O D) sid i b seed w₁ w₂).x) = ShortLived.Draw.pair ws ws' := by
  have l1 := h₁.2.1
  have l2 := h₂.2.1
  have e := congrArg (PMF.map Prod.fst) (Refine.Nilas.Code.blocks_law (N := 270336) (a := 0) 5 6 ws ws' l1 l2 (by omega))
  rw [PMF.map_comp] at e
  refine Eq.trans (congrArg (PMF.map · _) (funext fun D => ?_)) (e.trans ?_)
  · have s : (O D).g (label "freshet/draw") (sid ++ lotName i b ++ seed) = Refine.Nilas.Code.stream D := funext fun k => by
      rw [hO, Refine.Nilas.Code.stream, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
    simp only [draw, bytesG, s, h₁.1, h₂.1]
    rw [h₁.drawnVec _ (by omega), h₂.drawnVec _ (by omega)]
    simp only [Function.comp_def, zero_add]
  · rw [← PMF.bind_pure (ShortLived.Draw.pair ws ws'), Refine.Nilas.Code.pair_bind]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg _ (funext fun s => congrArg _ (funext fun s' => PMF.map_const ..))
theorem uses_last (s : Spec.Setting) : Uses ![1, 7, 49, s.last, 0, 0] [1, 7, 49, s.last] := by
  unfold Setting.last
  split_ifs <;> unfold Uses <;> decide

theorem draws : Draws := fun O g sh sid i b seed w h1 h2 h3 h4 hO => by
  unfold form
  split
  · exact (draw_law (ws := [1, 7]) (ws' := [1, 3]) (by unfold Uses; decide) (by unfold Uses; decide) hO).trans (by rw [← h1, ← h2]; rfl)
  · exact (draw_law (ws := [1, 7, 49, 346, 519]) (by unfold Uses; decide) (uses_last g.s) hO).trans (by rw [← h3, ← h4]; rfl)

/-! ## The holding -/

theorem prepared [Lock] (O : Oracles) : Prepared O := by
  intro Y l a x req columns seed lasting z rows m i o g sh ok me terms h hrows seeded lr ld ls lb small keyed nonced locked
  obtain ⟨keys, rows', own, k, t, -, lo, r, e⟩ := Laying.vouch_ok h
  obtain ⟨e1, e2, e3, e4, -⟩ := Terms.mk.inj terms
  have fits : Shape.Fits { sh with spareNonces := 0, spareKeys := 0 } g := by
    refine ⟨⟨Y.count, ?_⟩, ?_, ?_, by simp, by simp⟩ <;> simp only [e1, e2, e3, e4]
    · exact ok.2.2.2.2
    · exact List.length_pos_iff.1 ok.2.2.1
    · exact ok.2.2.2.1
  obtain ⟨-, -, t3, t4, -⟩ := Laying.table_read (g := g) ok.1 fits ld (ls ▸ Laying.keys_length k) lb small t
  have eo : cut z.holding 65 32 = own := by
    rw [e, holdingHead, List.append_assoc, List.append_assoc]; exact cut_at _ _ _ (by simp [t4]) lo
  rw [eo] at hrows seeded
  rw [me, Nat.add_sub_cancel, hrows] at r
  cases r
  rw [e, Code.dealt, me, seeded, keyed, show x.session.shape.views = Y.views from e3]
  refine congrArg _ (List.flatMap_congr fun p hp => ?_)
  have hp := List.mem_range.1 hp
  obtain ⟨Φ, hΦ, hk⟩ := locked p hp
  have four {α : Type} (f : ℕ → List α) : (List.range 4).flatMap f = (List.finRange 4).flatMap fun k : Fin 4 => f k.val := rfl
  rw [Opened.record, Code.record, nonced p hp, show m.locks p = some Φ from hΦ, Option.getD_some, t3, four, four]
  refine congrArg₂ (fun u v => encs u ++ encs v ++ _) (List.flatMap_congr fun k _ => ?_) (List.flatMap_congr fun k _ => ?_)
  · rw [← (hk k).2, Dealt.coeffs_row ok.1]
    exact List.ext_getElem (by simp [lr]) fun j hj _ => by
      rw [List.getElem_map, List.getElem_ofFn, getElem!_pos rows j (by simpa using hj)]
  · rw [rowsAt, List.map_map]
    exact List.map_congr_left (hk k).1

end Refine.Freshet.Prepare
