import MoulinMajority.Adaptive.Proof.Plan
import MoulinMajority.Adaptive.Static.Proof.Simulation.Settle
/-! # The game with a buffer meets the premise on the layer above the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_map)
open scoped ENNReal
variable {G : Setup}

theorem trim_kin (e : Entry G) (o : OutputShares) (h : Kin e.transcript.task e.party e.out o) :
    e.trim = Entry.trim { e with out := o } := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ =>
    obtain rfl : out = o := by simpa [Kin, Task.receivers] using h
    rfl
  | batch S key K =>
    obtain rfl : out = o := by simpa [Kin, Task.receivers] using h
    rfl
  | reshare S key ρ =>
    simp only [Kin] at h
    simp only [Entry.trim, Entry.mk.injEq, true_and]
    funext x
    split_ifs at h with h1 h2
    · rw [h]
    · have h2 : j ∈ S := h2
      cases x <;> simp [fill, h2, h]
    · have h2 : j ∉ S := h2
      by_cases hx : x = .keyMask <;> simp [fill, h2, h, hx]
@[simp] theorem trim_party (e : Entry G) : e.trim.party = e.party := rfl
@[simp] theorem trim_transcript (e : Entry G) : e.trim.transcript = e.transcript := rfl
@[simp] theorem trim_runNo (e : Entry G) : e.trim.runNo = e.runNo := rfl
@[simp] theorem trim_keyNo (e : Entry G) : e.trim.keyNo = e.keyNo := rfl
@[simp] theorem trim_revealed (e : Entry G) : e.trim.revealed = e.revealed := rfl
theorem rehead_trim (e : Entry G) (r : Broadcast G) : e.trim.rehead r = (e.rehead r).trim := rfl
/-- Only the entry of a resharing is trimmed. -/
theorem trim_plain {e : Entry G} (h : e.transcript.task.cap.1 ≠ 2) : e.trim = e := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | reshare => exact (h rfl).elim
  | _ => rfl

variable [Bad]
section
variable {m : Type → Type 1} [Monad m] (η : Hooks G m) (add : Entry G → m (Entry G))
/-- A party reads nothing that the trimming drops, whatever is added to its outputs. -/
theorem enter_trim_add (e : Entry G) (v : OutputShares) :
    State.enter η { e.trim with out := e.trim.out + v } = State.enter η { e with out := e.out + v } := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ => rfl
  | batch S key K => rfl
  | reshare S key ρ =>
    funext s
    simp only [State.enter, Entry.trim]
    congr 1
    congr 2
    funext x
    by_cases hj : j ∈ S
    · cases x <;> simp [fill, hj]
      abel
    · by_cases hx : x = .keyMask <;> simp [fill, hj, hx]
theorem enter_trim (e : Entry G) : State.enter η e.trim = State.enter η e := by
  simpa only [add_zero] using enter_trim_add η e 0
variable [LawfulMonad m]
/-- A move keeps the buffer and the mark for a loss. -/
theorem held_keeps (x : OnlineMove G) (h : Held G) :
    Held.answer η add x h = (fun r => (r.1, { r.2 with buf := h.buf, lost := h.lost })) <$> Held.answer η add x h := by
  cases x with
  | ora z => simp only [Held.answer, Functor.map_map]
  | look => simp only [Held.answer, Functor.map_map]
  | next c r p =>
    simp only [Held.answer, Held.shadow]
    split_ifs
    · simp only [Functor.map_map]
    · simp only [Option.elim, map_pure]
    · rcases h.buf[c / 4]? with _ | e <;> simp only [Option.elim, map_pure, _root_.map_bind]
    · rcases h.buf[(c / 4).unpair.1]? with _ | e
      · simp only [Option.elim, map_pure]
      · dsimp only [Option.elim]
        split <;> simp only [map_pure, Functor.map_map]
    · rcases h.ghosts[c / 4]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
  | sign c ts msg =>
    simp only [Held.answer, Held.shadow]
    split_ifs
    · simp only [Functor.map_map]
    · rcases h.ghosts[c / 2]? with _ | e <;> simp only [Option.elim, map_pure, Functor.map_map]
end

variable (g : Oracles)
theorem held_after (wide : Bool → X Vals) (x : OnlineMove G) (h : Held G) :
    ∀ r ∈ ((heldOn G g wide).after x h).support, r.2.buf = h.buf ∧ r.2.lost = h.lost := fun r hr => by
  simp only [heldOn] at hr
  rw [held_keeps, fixed_map] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨rfl, rfl⟩
theorem free_after (x : OnlineMove G) (z : (freeOn G g).σ) :
    ∀ r ∈ ((freeOn G g).after x z).support, r.2.1.buf = z.1.buf ∧ r.2.1.lost = z.1.lost := fun r hr => by
  simp only [freeOn] at hr
  rw [held_keeps, StateT.run_map, onBox_map, PMF.map_comp] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨rfl, rfl⟩

theorem heldOk : HeldOk := by
  intro G g
  refine ⟨fun wide => ⟨fun a s => ?_, ⟨fun s => rfl, fun a s hs => ?_, fun e s hs r hr => ?_, fun x s hs r hr => ?_⟩, fun e o s hk => ?_⟩,
    ⟨fun a s => ?_, ⟨fun s => rfl, fun a s hs => ?_, fun e s hs r hr => ?_, fun x s hs r hr => ?_⟩, fun e o s hk => ?_⟩⟩
  · unfold heldPay lined
    split
    · exact zero_le_one
    · exact PMF.coe_le_one _ _
  · exact if_pos (.inl hs)
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs
  · exact (held_after g wide x s r hr).2.trans hs
  · simp only [heldOn, trim_kin e o hk]
  · unfold freePay simPay
    split
    · exact zero_le_one
    · exact (Up.mean_mono _ fun r _ => PMF.coe_le_one _ _).trans_eq (Up.mean_const _ 1)
  · exact if_pos hs
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs
  · exact (free_after g x s r hr).2.trans hs
  · simp only [freeOn, trim_kin e o hk]
end MoulinMajority.Adaptive
