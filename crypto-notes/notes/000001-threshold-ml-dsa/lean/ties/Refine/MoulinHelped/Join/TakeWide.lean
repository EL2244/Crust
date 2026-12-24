import Refine.MoulinHelped.Join.TakeMidJoin
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {δ : Type} (X : Tables)

def keyL (h : Host) : Bytes := (h.source X).read 0 64
def wideL (h : Host) : MoulinMajority.Vals := wideOf fun j => X.call (.g (label "draw") (encode [keyL X h, text "wide", le 2 j]))
def lineW (L : Line) (h : Host) : Line := { L with host := h.later }

/-- The 23rd reply of key generation reads one seed and draws the wide masks from it. -/
theorem mid_wide_local (H : Here G) (x : Cut G) (r : Broadcast G) (κL : Here G → Run G δ) (H₀ : Here G) (L : Line) (h : Host)
    (hL : L.past = [] ∧ L.host = h ∧ L.stopped = false) (hmk : isMake H.l.task = true) :
    next X (Run.prog (takeMid 22 x r H κL) H₀) L =
      next X (Run.prog (κL (midHere 22 x r H [] [] (wideL X h))) (midHere 22 x r H [] [] (wideL X h))) (lineW L h) := by
  obtain ⟨-, rfl, -⟩ := hL
  unfold takeMid
  dsimp only
  simp only [Nat.reduceEqDiff, ↓reduceIte, true_and]
  rw [next_run_bind_ok X (endsR_lift (endsP_pure [] L)), next_run_bind_ok X (endsR_lift (endsP_pure [] L))]
  rw [next_run_bind_ok X (endsR_lift (hCpos X (L' := lineW L L.host) _ _ _ (.ok (wideL X L.host)) ?hc ?hp))]
  case hc => exact hmk
  case hp =>
    refine endsP_bind_ok (endsP_query (ends_fresh L)) ?_
    exact endsP_map (endsP_each (X := X) 4 (fun j : Fin 4 => gAt "draw" [keyL X L.host, text "wide", le 2 j])
      (fun j => X.call (.g (label "draw") (encode [keyL X L.host, text "wide", le 2 j]))) _ fun i l => endsP_query (ends_fn _ l)) _
  rw [next_run_bind_ok X (endsR_set _ _ _)]; rfl

set_option maxRecDepth 100000 in
theorem label_draw_ne : label "draw" ≠ label "tie" := by decide
set_option maxRecDepth 100000 in
theorem label_source_ne : label "source" ≠ label "tie" := by decide
theorem wide_eq (h : Host) (s : Safe G) (v : Sixty') (hv : v = h.tape 0) (hh : s.hedge = ([], h.calls)) :
    wideL X h = wideW X s v := by
  unfold wideL wideW keyL srcW Host.source Tables.gOf
  rw [hv, hh, Msg.call_g X _ label_source_ne]
  congr 1
end Refine.Helped
