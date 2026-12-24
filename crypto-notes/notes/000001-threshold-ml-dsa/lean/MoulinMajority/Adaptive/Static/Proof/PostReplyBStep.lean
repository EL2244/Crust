-- Counterpart under static corruption: `MoulinMajority.Proof.PostReplyBStep`.
import MoulinMajority.Adaptive.Static.Proof.PostReplyBRun
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {k : ℕ} {w : World G}

theorem reply_law (hw : w.Tidy ρ) (f : First U) (ω : Draw G) {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
    {fl : PreCommit G (PrepResult G)} (hc : w.runs[c]? = some a) (h : w.hears c r p = some (.inr fl)) {I : SessionId G}
    (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) {L : Prop}
    (hL : (w.drawnAt I 0).index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k ↔ L) (s : U.σ) :
    answer ρ ((withFirst ρ f).given k ω) (.reply c r p) (w.put k ω) s =
      (unif (Table G)).bind fun T => (nuOf a.transcript.task).bind fun δ =>
        ((w.drawnAt I T).put k ω).settle ((withFirst ρ f).given k ω) c (heard a r p (w.dithFor k a L ω δ)) fl s := by
  have hc' : (w.put k ω).runs[c]? = some (w.putRun k ω a) := by rw [post_put_get, hc]; rfl
  have hh : (w.put k ω).hears c r p = some (.inr fl) := by rwa [hears_put]
  have hd : (⟨(w.putRun k ω a).transcript.task, r :: (w.putRun k ω a).transcript.past⟩ : Transcript G) = ⟨a.transcript.task, r :: a.transcript.past⟩ := by
    rw [putRun_dg]
  rw [answer_reply ρ _ (w.put k ω) hc' hh, hd, drawn_eq f ω hI, pick_bind', PMF.bind_map]
  refine congrArg _ (funext fun T => ?_)
  have hL' : ((w.put k ω).drawnAt I (w.tableFor k I ω T)).index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k ↔ L := by
    rw [index_keys (drawnAt_put_keys ω I _ 0)]; exact hL
  simp only [Function.comp_def]
  rw [dith_eq f ω r hL', pick_bind', PMF.bind_map, ← drawnAt_put hw I ω T]
  refine congrArg _ (funext fun δ => ?_)
  simp only [Function.comp_def, heard_putRun]
theorem putRun_fix (hG : G.Ok) (hw : w.Tidy ρ) {c : ℕ} {r : Broadcast G} {a : PrepRun G} (hc : w.runs[c]? = some a) {I : SessionId G}
    (hI : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I) {L : Prop}
    (hL : (w.drawnAt I 0).index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k ↔ L)
    {X : PrepRun G} (hXd : X.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (hXs : X.party = a.party) (T : Table G) (δ : ℕ → Pair)
    (ω : Draw G) (h2 : X.own.2 = w.dithFor k a L ω δ) : (w.drawnAt I T).putRun k ω X = X := by
  unfold World.putRun
  split_ifs with hd
  · have e : ω.dith X.party = X.own.2 := by rw [h2, dith_drew hG hw hc hI hL hXd hXs T δ ω hd, hXs]
    show { X with own := (X.own.1, ω.dith X.party) } = X
    rw [e]
  · rfl
end MoulinMajority.Adaptive
