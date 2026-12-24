import Refine.Freshet.Proof.Carry.Model.Fit
import Refine.Freshet.Proof.Carry.Model.Count
import Freshet.Dealing.Joint
/-! # The reduction plays the model's game, with its counts of calls -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

namespace Model
omit [Lock] in
/-- Draws leave the state of a host as it is. -/
theorem serve_draws {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (n : ℕ) (l : PMF α) (s : σ) :
    (each n fun _ => (sample l : Prog Q R α)).serve h s = (·, s) <$> each n fun _ => sample l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each_succ, serve_seq, serve_sample, bind_map_left, ih, _root_.map_bind, serve_pure, map_pure]
theorem game_eq (E) (A : Adversary Y) : played E A >>= judged = Dealing.Ending.Forged <$> Dealing.game (toModel E A) := by
  have keys : (each Y.G.N fun _ => Y.G.Γ.keygen.via fun x => Dealing.read (G := Y.G) (.h x)) = pure fun _ => ((), ()) := each_pure _
  simp only [played, Dealing.game, Dealing.play, keys, toModel, judged, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_seq, serve_draws,
    bind_map_left, Common.via_bind, Common.via_map, via_each, Common.via_sample, serve_map, _root_.map_bind, bind_pure_comp, Functor.map_map]
  congr 1; funext a; congr 1; funext k
  rw [serve_via, via_serve]
  congr 2; funext c m
  rcases c with y | ⟨i, b⟩
  · rw [serve_call]; rfl
  · rfl
omit [Lock] in
theorem lazy_zero {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : Leaves Not p) (T) : lazy ν p T True = 0 := by
  rw [lazy_eq_lawWith, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨r, hr, e⟩
  exact lawWith_leaves h T r hr (e ▸ trivial)
/-- A token in the card was asked for. -/
theorem asked (E) (A : Adversary Y) (i : Party Y) (a : Rho × Mat) (pub sk k) :
    Leaves (fun r => ∀ x, r.1.1.vouches (r.1.1.slot i) = some x → Y.G.str r.1.1.pk r.1.1.terms ∈ r.2.map Prod.fst)
      (((toModel E A (a, pub)).serve (Dealing.host a) .empty).serve (Dealing.logged i sk k) []) := by
  rw [toModel, serve_seq, serve_seq]
  refine RangeKeys.leaves_any _ fun u => ?_
  obtain ⟨tail, e, ht⟩ := Last.finish_eq a (fun j => (u.1.1 j).1) E A
  simp only [e, Common.via_bind, _root_.map_bind, serve_seq]
  refine RangeKeys.leaves_any _ fun v => ?_
  rcases ht v.1.1 with ⟨F, t', e, hF, -⟩ | ⟨j, pk, τ, who, M, s, σ, t', h0, -, e⟩ <;> rw [e]
  · intro x hx
    simp [hF] at hx
  · simp only [move, Common.via_bind, Common.via_call, Common.via_pure, _root_.map_bind, map_pure, serve_seq, serve_call, serve_pure, Dealing.host]
    split
    · simp only [serve_map, serve_call, Dealing.logged, bind_map_left]
      split
      · exact fun _ _ => List.mem_cons_self
      · rename_i ne
        intro x hx
        dsimp only at hx
        split at hx
        · rename_i w
          unfold Dealing.Forgery.slot at w
          split at w
          · rename_i c; exact absurd (w.symm.trans c.choose_spec) ne
          · exact absurd w h0
        · cases hx
    · intro x hx
      simp at hx
end Model

theorem model_eq (E) (A : Adversary Y) : whole (played E A >>= judged) = .ofReal (Dealing.chance (toModel E A) Dealing.Ending.Forged) := by
  rw [whole_eq_lazy, Model.game_eq, Dealing.chance, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
/-- The reduction hands in only tokens that it has asked for. -/
theorem tokens_hold (E) (A : Adversary Y) : Dealing.forged (toModel E A) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Dealing.euf_eq, Model.lazy_zero, ENNReal.toReal_zero]
  refine RangeKeys.leaves_any _ fun k₀ => RangeKeys.leaves_any _ fun a => RangeKeys.leaves_any _ fun k =>
    RangeKeys.leaves_bind (Model.asked E A i a _ _ k) fun r hr => ?_
  exact fun h => h.2 (hr _ h.1)

end Refine.Freshet.Whole
