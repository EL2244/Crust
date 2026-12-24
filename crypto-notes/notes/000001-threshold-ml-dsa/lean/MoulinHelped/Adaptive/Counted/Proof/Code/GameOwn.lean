-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameOwn`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameWOwn
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem own_made : Made (2 ^ 16) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a wz wa,
    world β n z wz → earlyRun β a wa → Ev E (pair wz wa) (z.own a) (own a.transcript.task) c (2 ^ 32 + 344 * π) :=
  ⟨_, fun E β π _ _ n z a wz wa h h' => ((ownAll_made k).spec E β π n z a wz wa h h').mono (fun _ u => u.1) (by omega),
    Sized.out.trans (by decide)⟩
theorem mateOwn_made : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a (j : Party G) wz wa,
    world β n z wz → earlyRun β a wa →
    Ev E (tuple [wz, wa, code j]) ((z.peerRun a.transcript j).map z.own) (maybe (own a.transcript.task)) c (2 ^ 34 + 352 * π) :=
  ⟨_, fun E β π _ _ n z a j wz wa h h' => by
    have : Has _ z wz := ⟨h⟩; have : Has _ a wa := ⟨h'⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    rw [tuple3]
    have g := use3 (E := E) (v := pair wz (pair wa (pair (code j) (num 0)))) (ev z) (ev a.transcript) (ev j) fun _ _ _ p p' p'' =>
      p''.1 ▸ (mate_made k).spec E β π n z a.transcript j _ _ p p'
    exact (Ev.caseOption (·.map z.own) g evNone fun b => (use2 (ev z) (ev_snd b.ok.1) fun _ _ p p' =>
      ((own_made k).spec E β π n z b.a _ _ p p').as fun _ u => (congrArg (fun t => own t _ _) b.ok.2).mp u).some).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem passedBy.played {β} {a : PrepRun G} {κ w} (h : passedBy β a κ w) :
    ∃ l : List (Event G Empty), events β never l w.snd ∧ (play (fun x _ => x.elim) l (a.transcript.task.plan.party a.transcript.task a.party)).1 = .done κ :=
  let ⟨_, l, _, _, e₀, e₁, e₂, _⟩ := h; ⟨l, e₁, by rw [← show _ = _ from e₀]; exact congrArg Prod.fst e₂⟩
theorem init_held (β) : stand (G := G) β 0 Stand.init (num 0) := by
  have t : tagged β ([] : List (Tag G)) (num 0) := ⟨keyedBy.zero fun _ _ =>
    ⟨fun _ => (get_zero _).symm ▸ ⟨by simp [tagParts, code], by decide⟩, keyedBy.zero fun _ _ => ⟨by simp [tagParts, code], by decide⟩⟩, rfl, nofun⟩
  have f : flags (@Setup.corrupt (Bad.of (Stand.init (G := G)).fallen) G) (num 0) := fun _ => (get_zero _).symm ▸
    ⟨by simp [mem_fallen, Stand.fallen, Stand.init, code], by decide⟩
  have n {α κ : Type} [Data κ] {r : _root_.Cost.Rep α} : table (many r 0) (fun _ : κ => []) (num 0) := fun _ => (get_zero _).symm ▸ many_nil.2 rfl
  exact ⟨⟨⟨fun c a e => by simp [Stand.init, GameState.init] at e, le_rfl, le_rfl⟩, ⟨rfl, fun _ => get_zero _, n⟩,
    t, ⟨keyedBy.zero fun _ _ => rfl, n⟩, ⟨rfl, rfl, keyedBy.zero fun _ _ => rfl, n, fun _ => get_zero _⟩, f⟩, ⟨⟨le_rfl, le_rfl⟩,
    ⟨0, rfl, fun _ => get_zero _, n, fun _ => (get_zero _).symm ▸ fun _ => (get_zero _).symm ▸ keep_zero,
      fun _ => (get_zero _).symm ▸ ⟨by decide, rfl⟩, n, fun _ => get_zero _⟩, t, ⟨rfl, fun _ => get_zero _, fun _ => get_zero _, ⟨rfl, Nat.le_add_left 1 _⟩, n⟩,
    many_nil.2 rfl, many_nil.2 rfl, f, ⟨nofun, fun _ => get_zero _⟩, keyedBy.zero fun _ _ _ => get_zero _, n⟩,
    fun _ => (get_zero _).symm ▸ ⟨by simp [Stand.fallen, Stand.init], by simp [Stand.fallen, Stand.init]⟩, many_nil.2 rfl, keyedBy.zero fun _ _ => rfl, n⟩
end MoulinHelped.Adaptive.Code
