import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Majority.Link.FirmScribeSideJudge
import Moulin.Proof.Majority.Link.FirmScribeTurn
import Moulin.Proof.Majority.String.AfterLift
import MoulinUnaided.Proof.Box.BaseRows
open MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Taken.Firm.Scribe
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open MoulinUnaided.Join
open Moulin.Engine (M Top draws)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.SeedLayer (pulled)
open Moulin.Proof.FirmUp (Book Plea verdict noting)
open MoulinUnaided.Whole.CheckLayer (Low Reading up)
open Moulin.Proof.Real.Firm (adds)
open Moulin.Proof.Real.Firm.Scribe hiding Tied View
open Common (Nothing)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {α ι : Type} {s : State G} {n : Real.Firm.Scribe.Notes G} {c : ℕ}

def viewAt (β : ℕ → Reading G) (s : State G) : Real.Firm.Scribe.View G := (fun r j => (s.look.1 r j).map (up (-β r)),
  s.look.2.1.map fun a => (a.1, a.2.1, a.2.2.map (up (-β a.2.1))), s.look.2.2.map (MoulinUnaided.Whole.CheckKeys.upTag (-β)))
variable (β : ℕ → Reading G)
theorem view_at : (viewAt β s).2.1[c]? = s.requests[c]?.map fun a => (a.party, a.run, a.seen.map (up (-β a.run))) := by
  simp only [viewAt, State.look, List.getElem?_map, Option.map_map]; rfl
theorem senders_at (tags : List (Tag G)) (r L) : senders (tags.map (MoulinUnaided.Whole.CheckKeys.upTag β)) r (L.map (up (β r))) = senders tags r L := by
  have (i : Party G) (L : Seen G) : (i, r, L.map (up (β r)), none) ∈ tags.map (MoulinUnaided.Whole.CheckKeys.upTag β) ↔ (i, r, L, none) ∈ tags :=
    List.mem_map_of_injective (a := (i, r, L, none)) (MoulinUnaided.Whole.CheckKeys.upTag_inj β)
  simp only [senders, ← List.map_tail, this]
theorem turned_at (c y) : n.turned c (viewAt β s) y = n.turned c (viewOf 0 s) y := by
  cases y with
  | two y =>
    have : (∃ b ∈ (viewAt β s).2.1[c]?, AtWave b.2.2) ↔ ∃ a ∈ s.requests[c]?, AtWave a.seen := by
      rw [view_at]; cases s.requests[c]? <;> simp [atWave_up]
    rw [turned_two]; simp only [Notes.turned, this]
  | four y =>
    simp only [Notes.turned, view_at, view_wave]
    cases s.requests[c]? with
    | none => rfl
    | some a =>
      have e : senders (viewAt β s).2.2 a.run (a.seen.map (up (-β a.run))) = senders s.tags a.run a.seen := senders_at (-β) ..
      have e' : senders (viewOf 0 s).2.2 a.run (a.seen.map (up (-0))) = senders s.tags a.run a.seen := senders_up (-0) ..
      simp only [Option.map_some, Option.elim, atThree_up, e, e']
  | _ => rfl
theorem layer_calm (K) {x : Ask G} (hx : Calm x) (log) : Only CalmLow (MoulinUnaided.Whole.CheckKeys.layer β K x log) := by
  unfold MoulinUnaided.Whole.CheckKeys.layer
  split
  · next r j y _ => exact Real.Firm.Scribe.layer_calm (β r) (K r) (x := net r j y) trivial log
  · exact .map (.call trivial)
  · exact .map (.call trivial)
  · exact .map (.call hx)
theorem naming_cases {Q τ : Type} {R : Q → Type} (h : Rings G ι → (x : Ask G) → τ → Prog Q R (Reply x × τ)) (keep)
    (x : Ask G × Option ι) (z) : (∃ rid a u out, x = (.gate rid a u out, none)) ∨
    ∃ φ : Reply x.1 → Rings G ι, naming h keep x z = (fun r => (r.1, φ r.1, r.2)) <$> h z.1 x.1 z.2 := by
  rcases x with ⟨_ | _ | ⟨rid, a, u, out⟩, _ | i⟩
  iterate 4 exact .inr ⟨fun _ => z.1, rfl⟩
  · exact .inl ⟨_, _, _, _, rfl⟩
  · exact .inr ⟨fun r => if r.1.isSome then z.1 ++ [(a.t.old, keep a.t.old i)] else z.1, rfl⟩
abbrev looks : Ask G × Option ι := (look, none)
def noted (x : Ask G × Option ι) : Reply (look (G := G)) → Reply x.1 → Real.Firm.Scribe.Notes G → Real.Firm.Scribe.Notes G := note x.1
theorem judged_unlisted {b} : Unlisted (judged (G := G) b) := fun β o s => by
  refine judged_map (fun a => upWave (β a.run) a) ?_ ?_ ?_ (fun a => ⟨rfl, rfl, fun _ _ _ _ => ?_⟩) o
  exacts [rfl, rfl, rfl, by simp only [sheet, took_up]; rfl]
theorem scribed_calls {Q I N : Type} {R : Q → Type} {lk : Q} {note} {c : Q → Bool} (hc : c lk = false) (n : N) {A : I → Prog Q R α} {i}
    (h : Law.Calls c (A i) 0) : Law.Calls c (scribed lk note n A i) 0 := by
  unfold scribed
  generalize A i = p at h
  induction p generalizing n with
  | ret _ => trivial
  | draw q k ih => exact fun b m => ih b n (h b m)
  | ask x k ih =>
    refine ⟨by rw [hc]; rfl, fun v => ⟨by rw [zero_tsub]; exact h.1, fun r => ?_⟩⟩
    have := h.2 r
    simp only [zero_tsub] at this ⊢
    exact ih r _ this
end Moulin.Proof.Taken.Firm.Scribe
