import Refine.MoulinMajorityFull.Proof.JoinTakeHost
import Refine.MoulinMajorityFull.Proof.JoinTakeMidJoin
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {δ : Type} (X : Tables)

def keyL (h : Host) : Bytes := (X.source (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls])).read 0 64
def zeroL (h : Host) : Bool := decide ((keyL X h).take 32 = List.replicate 32 0 ∨ (keyL X h).drop 32 = List.replicate 32 0)
def wideL (h : Host) : Vals := wideOf fun j => X.call (.g (label "draw") (encode [keyL X h, text "wide", le 2 j]))
def lineW (L : Line) (h : Host) : Line :=
  let L₁ : Line := { L with host := some (h.aim 3).fresh.2, made := L.made ++ [.fresh (h.aim 3).fresh.1] }
  { L₁ with made := L₁.made ++ [.sound true] }

theorem mid_wide_local (H : Here G) (x : Cut G) (r : Broadcast G) (κL : Here G → Run G δ) (H₀ : Here G) (L : Line) (h : Host)
    (hL : L.past = [] ∧ L.host = some h ∧ L.stopped = false) (hmk : isMake H.l.task = true) :
    (h.Gives → zeroL X h = false → next X (Run.prog (takeMid 22 x r H κL) H₀) L =
      next X (Run.prog (κL (midHere 22 x r H [] [] (wideL X h))) (midHere 22 x r H [] [] (wideL X h))) (lineW L h)) ∧
    (¬ (h.Gives ∧ zeroL X h = false) → ∃ L', next X (Run.prog (takeMid 22 x r H κL) H₀) L = .done (.error .source) L') := by
  unfold takeMid
  dsimp only
  simp only [Nat.reduceEqDiff, ↓reduceIte, true_and]
  rw [next_run_bind_ok X (endsR_lift (endsP_pure [] L)), next_run_bind_ok X (endsR_lift (endsP_pure [] L))]
  have hL1 : ({ L with host := some (h.aim 3).fresh.2, made := L.made ++ [.fresh (h.aim 3).fresh.1] } : Line).past = [] ∧
      ({ L with host := some (h.aim 3).fresh.2, made := L.made ++ [.fresh (h.aim 3).fresh.1] } : Line).host = some (h.aim 3).fresh.2 ∧
      ({ L with host := some (h.aim 3).fresh.2, made := L.made ++ [.fresh (h.aim 3).fresh.1] } : Line).stopped = false := ⟨hL.1, rfl, hL.2.2⟩
  constructor
  · intro hG hz
    have hG' : (h.aim 3).Gives := hG
    have hf1 : (h.aim 3).fresh.1 = some (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls]) := by
      unfold Host.fresh; simp only [if_pos hG']; rfl
    have hs : (h.aim 3).fresh.2.sound = true := by
      unfold Host.fresh; simp only [if_pos hG']; exact hG.1
    unfold zeroL keyL at hz
    rw [next_run_bind_ok X (endsR_lift (hCpos X (L' := lineW L h) _ _ _ (.ok (wideL X h)) ?hc ?hp))]
    case hc => exact hmk
    case hp =>
      unfold lineW
      dsimp only
      refine endsP_bind_ok (endsP_query (ends_fresh (fresh_line L h hL))) ?_
      rw [hf1]
      simp only [Option.map_some]
      rw [hz]
      refine endsP_bind_ok (endsP_query (ends_filled (filled_line _ (h.aim 3).fresh.2 false hL1))) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, hs]
      exact endsP_map (endsP_each (X := X) 4 (fun j : Fin 4 => gAt "draw" [keyL X h, text "wide", le 2 j])
        (fun j => X.call (.g (label "draw") (encode [keyL X h, text "wide", le 2 j]))) _ fun i l => endsP_query (ends_fn _ l)) _
    rw [next_run_bind_ok X (endsR_set _ _ _)]; rfl
  · intro hn
    by_cases hG : h.Gives
    · have hG' : (h.aim 3).Gives := hG
      have hz : zeroL X h = true := by
        cases hz' : zeroL X h
        · exact absurd ⟨hG, hz'⟩ hn
        · rfl
      have hf1 : (h.aim 3).fresh.1 = some (encode [List.ofFn (h.tape 0), h.hedge, le 8 (h.aim 3).calls]) := by
        unfold Host.fresh; simp only [if_pos hG']; rfl
      unfold zeroL keyL at hz
      refine ⟨{ ({ L with host := some (h.aim 3).fresh.2, made := L.made ++ [.fresh (h.aim 3).fresh.1] } : Line) with
        host := some (h.aim 3).fresh.2.fail, made := L.made ++ [.fresh (h.aim 3).fresh.1] ++ [.sound (h.aim 3).fresh.2.fail.sound] }, ?_⟩
      rw [next_run_bind_err X (endsR_lift_err (hCpos X _ _ _ (.error .source) ?hc ?hp))]
      case hc => exact hmk
      case hp =>
        refine endsP_bind_ok (endsP_query (ends_fresh (fresh_line L h hL))) ?_
        rw [hf1]
        simp only [Option.map_some]
        rw [hz]
        refine endsP_bind_ok (endsP_query (ends_filled (filled_line _ (h.aim 3).fresh.2 true hL1))) ?_
        simp only [↓reduceIte, Host.fail, Bool.false_eq_true]
        exact endsP_halt _ _
    · have hf1 : (h.aim 3).fresh.1 = none := by
        unfold Host.fresh; simp only [if_neg (show ¬ (h.aim 3).Gives from hG)]
      refine ⟨{ L with host := some (h.aim 3).fresh.2, made := L.made ++ [.fresh (h.aim 3).fresh.1] }, ?_⟩
      rw [next_run_bind_err X (endsR_lift_err (hCpos X _ _ _ (.error .source) ?hc ?hp))]
      case hc => exact hmk
      case hp =>
        refine endsP_bind_ok (endsP_query (ends_fresh (fresh_line L h hL))) ?_
        rw [hf1]
        exact endsP_halt _ _

set_option maxRecDepth 100000 in
theorem label_source_ne : label "source" ≠ label "tie" := by decide
theorem wide_eq (h : Host) (s : Safe G) (v : Sixty') (hv : v = h.tape 0)
    (hh : s.hedge.1 = h.hedge ∧ s.hedge.2 = upTo 3 h.calls) : wideL X h = wideW X s v := by
  unfold wideL wideW keyL srcW Tables.source
  rw [hv, hh.1, hh.2, h.le_aim, Msg.call_g X _ label_source_ne]
  congr 1
end Refine.MoulinMajorityFull
