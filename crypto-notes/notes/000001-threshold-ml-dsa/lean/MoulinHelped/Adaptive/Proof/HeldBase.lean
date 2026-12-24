import MoulinHelped.Adaptive.Proof.Plan
import MoulinHelped.Adaptive.Static.Proof.Simulation.Settle
/-! # The game with a buffer meets the premise on the layer above the commit point -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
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
      cases x <;> simp [h2, h]
    · have h2 : j ∉ S := h2
      cases x <;> simp [h2, h]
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
    · cases x <;> simp [hj]
      congr 1; abel
    · cases x <;> simp [hj]
theorem enter_trim (e : Entry G) : State.enter η e.trim = State.enter η e := by
  simpa only [add_zero] using enter_trim_add η e 0
variable [LawfulMonad m]
/-- A move keeps the buffer and the mark for a loss. -/
theorem held_keeps (x : OnlineMove G) (h : Held G) :
    Held.answer η add x h = (fun r => (r.1, { r.2 with buf := h.buf, lost := h.lost })) <$> Held.answer η add x h := by
  cases x with
  | ora z => simp only [Held.answer, Functor.map_map]
  | look => simp only [Held.answer, Functor.map_map]
  | fastSign => simp only [Held.answer, Functor.map_map]
  | fastNext => simp only [Held.answer, Functor.map_map]
  | peek => simp only [Held.answer, Functor.map_map]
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
theorem held_after (wide : Bool → X Vals) (pad : Pad G) (x : OnlineMove G) (h : Held G) :
    ∀ r ∈ ((heldOn G g wide pad).after x h).support, r.2.buf = h.buf ∧ r.2.lost = h.lost := fun r hr => by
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

/-- The run lies in a key generation or a resharing. -/
def OnlineRun.tests (a : OnlineRun G) : Bool := match a.transcript.task with | .batch .. => false | _ => true
/-- The event reads the stored shares and the runs of key generations and resharings alone. -/
theorem State.Guessed.congr {s s' : State G} (h : s.Guessed) (e : s'.runs.filter (·.tests) = s.runs.filter (·.tests))
    (e' : s'.stored = s.stored) : s'.Guessed := by
  have t : s'.tested = s.tested := by
    funext no j
    have f (s : State G) : s.tested no j = ((s.runs.filter (·.tests)).find? fun b => b.party = j ∧ b.own.1 = no).elim 0 (·.own.2) := by
      rw [List.find?_filter, State.tested]
      congr 2; funext b
      unfold OnlineRun.tests
      cases b.transcript.task <;> simp
    rw [f, f, e]
  have m {a : OnlineRun G} (ha : a ∈ s.runs) (k : a.tests = true) : a ∈ s'.runs := List.mem_of_mem_filter (e ▸ List.mem_filter.2 ⟨ha, k⟩)
  have p {a : OnlineRun G} (h : s.Present a) : s'.Present a := fun j hj => let ⟨b, hb, k, r⟩ := h j hj
    ⟨b, m hb (by revert k; unfold OnlineRun.tests; cases b.transcript.task <;> simp), k, r⟩
  obtain ⟨a, ha, hc, ht, pa, y, hy, of, x, u, st, H⟩ := h
  refine ⟨a, m ha (by revert ht; unfold OnlineRun.tests; cases a.transcript.task <;> simp), hc, ht, p pa, y, hy, of, x, u, st, ?_⟩
  rw [t, e']
  exact H.imp_right fun ⟨b, hb, h1, h2, h3, h4⟩ =>
    ⟨b, m hb (by revert h2; unfold OnlineRun.tests; cases b.transcript.task <;> simp), h1, h2, p h3, h4⟩
theorem State.guessed_runs {s s' : State G} (e : s'.runs = s.runs) (e' : s'.stored = s.stored) : s'.Guessed ↔ s.Guessed :=
  ⟨(·.congr (by rw [e]) e'.symm), (·.congr (by rw [e]) e')⟩
theorem heldPay_le {wide : Bool → X Vals} {pad : Pad G} (a : Win) (s : Held G) :
    heldPay (wide := wide) (pad := pad) g a s ≤ lined g a (s.s, s.lost) := by
  unfold heldPay
  split
  · exact zero_le
  · exact le_rfl
theorem heldPay_ok (wide : Bool → X Vals) (pad : Pad G) : (heldOn G g wide pad).Ok (heldPay g) := by
  refine ⟨fun a s => ?_, ⟨fun s => rfl, fun a s hs => ?_, fun e s hs r hr => ?_, fun x s hs r hr => ?_⟩, fun e o s hk => ?_⟩
  · refine (heldPay_le g a s).trans ?_
    unfold lined
    split
    · exact zero_le_one
    · exact PMF.coe_le_one _ _
  · exact le_antisymm ((heldPay_le g a s).trans_eq (if_pos (.inl hs))) zero_le
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs
  · exact (held_after g wide pad x s r hr).2.trans hs
  · simp only [heldOn, trim_kin e o hk]
theorem truePay_le (a : Win) (s : Held G) : truePay g a s ≤ heldPay (wide := fun _ => drawWideMask) (pad := State.padded) g a s := by
  unfold truePay
  split
  · exact zero_le
  · exact le_rfl
theorem heldOk : HeldOk := by
  intro G g
  refine ⟨heldPay_ok g, ?_, ⟨fun a s => ?_, ⟨fun s => rfl, fun a s hs => ?_, fun e s hs r hr => ?_, fun x s hs r hr => ?_⟩, fun e o s hk => ?_⟩⟩
  · have ok := heldPay_ok (G := G) g (fun _ => drawWideMask) State.padded
    exact ⟨fun a s => (truePay_le g a s).trans (ok.most a s),
      ⟨ok.lost.1, fun a s hs => le_antisymm ((truePay_le g a s).trans_eq (ok.lost.2.1 a s hs)) zero_le, ok.lost.2.2⟩, ok.kin⟩
  · unfold freePay simPay
    split
    · exact zero_le_one
    · exact (Up.mean_mono _ fun r _ => PMF.coe_le_one _ _).trans_eq (Up.mean_const _ 1)
  · exact if_pos hs
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hs
  · exact (free_after g x s r hr).2.trans hs
  · simp only [freeOn, trim_kin e o hk]
end MoulinHelped.Adaptive
