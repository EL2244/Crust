import Rime.Witness.InnerControls.KeyBase
import Rime.Witness.InnerControls.KeyTri
noncomputable section
namespace Rime.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
variable {z : Tri} {T : Signer z.y.G} {sess : (x : T.P) → T.A x} (hs : ∀ x, sess x ∈ (T.law x).support) (hy : z.y.Fit)
include hs hy
theorem goes_third (E : ThirdEntry z.y.G) (h₁ : E.tags = [0, 0]) (h₂ : Listed (G := z.y.G) 0 E.pairIds E.sessionKey)
    (h₃ : E.images.map (·.2.length) = some 2) : Goes (toyTable T sess fun _ => 0) answer (st0 T)
      (play3 T ++ [⟨.step 0 (.three (update (e3 z.y) 0 E) fun _ => (0, [1])), some (.four (some 1))⟩])
      (st T [(1, some (.four 0 0 0 0 0 0 (update (e3 z.y) 0 E) (fun _ => 0) (fun j => if j = 0 then [0] else []) (some 1))),
        (2, some (in3 z.y 2))] []) := by
  refine (stage3 z _ ▸ goes3 hy).append (goes_step (k := 0) rfl ?_)
  simp [in3, Run.step, val_test, val_all, val_view, below3, toyTable, toyH, zeroAns, above3, hide_one, e3, sent3, led3, listed3,
    Fin.forall_fin_succ, funext_iff, FirstEntry.deal, e1, h₁, h₂, h₃]
theorem holds_deals : Holds T .deals := by
  let e := update (e3 z.y) 0 { e3 z.y 0 with tags := [B.take 64 (-1 : Key), 0] }
  refine holds_step (fips := fun _ => 0) hs .deals (stage3 z _ ▸ goes3 hy) (k := 0) rfl
    (r := .three e fun _ => (0, [0])) (m := .four (some 1))
    (x' := some (.four 0 0 0 0 0 0 e (fun _ => 0) (fun j => if j = 0 then [1] else []) (some 1))) ?_ ?_
    ⟨1, 0, 0, 0, 0, _, 0, 0, _, _, 0, _, _, _, _, 0, [0], p0 z.y, rfl, rfl, rfl, by simp, ?_⟩
  · simp [in3, Run.step, val_test, val_all, below3, toyTable, toyH, zeroAns, e, above3, hide_one, FirstEntry.deal, e1, take_one, eq_comm (a := (0 : Dig))]
  · simp [in3, stepOff, val_test, val_all, val_view, below3, toyTable, toyH, zeroAns, e, above3, hide_one, e3, sent3, led3, listed3,
      Fin.forall_fin_succ, funext_iff]
  · simp [toyTable, toyH, FirstEntry.deal, e1, above3, take_one]
theorem holds_tag : Holds T .tag := by
  let q : Fin 3 → Parcel z.y.G := fun j => (if j = 1 then 1 else 0, [1])
  refine holds_step (fips := fun _ => 0) hs .tag (stage3 z _ ▸ goes3 hy) (k := 1) rfl
    (r := .three (e3 z.y) q) (m := .four none)
    (x' := some (.four 0 0 0 0 0 0 (e3 z.y) (fun j => if j = 1 then B.take 64 (1 : Key) else 0)
      (fun j => if j = 2 then [] else [0]) none)) ?_ ?_
    ⟨fun _ => add_left_injective _, 2, 0, 0, 0, 0, 0, 0, _, _, _, _, 1, 0, 0, 0, _, _, _, rfl, .head _, rfl, by simp, ?_⟩
  · simp [in3, Run.step, val_test, val_all, below3, toyTable, toyH, zeroAns, q, above3, e3, take_one, eq_comm (a := (0 : Dig))]
  · simp [in3, stepOff, val_test, val_all, val_view, below3, toyTable, toyH, zeroAns, q, above3, hide_one, e3, sent3, led3, listed3,
      Fin.forall_fin_succ, funext_iff, FirstEntry.deal, e1]
  · simp [take_one]
end Rime.Control
