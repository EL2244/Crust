import MoulinHelped.Adaptive.Counted.Proof.Code.SimPure
import MoulinHelped.Adaptive.Counted.Proof.TablesBase
/-! # The polynomial before a fall, and its drop at the fall -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup}

theorem Scope.readMore {β : ℕ} {D : Finset (Party G)} {j : Party G} {S d w} [Fair G] (h : Scope β D j S d w) (E : Library) :
    Ev E w (insert j D) flags (ap .put (placeCode 0) (.pair (placeCode 1) (.num 1))) 523 :=
  (table.put (f := (· ∈ D)) (f' := (· ∈ insert j D)) ((h.readFallen.out E).as fun _ => id) (h.readParty.out E) (ev_true trivial) (by simp)
    fun _ e => by simp [e]).as fun _ => id
theorem ev_zeroOn {E v k β π c c' c'' m m' m''} [Lends E G k β π] {F : Finset (Party G)} {ρ : ℕ} {i : Party G} (h : Ev E v ρ (sized 257) c m)
    (h' : Ev E v i seat c' m') (h'' : Ev E v F flags c'' m'') : Ev E v (zeroOn F ρ i) twin
      (.comp Simulator.zAt_made.code (.pair (.pair c (.comp (placeCode 1) (.comp (.box 7) c'))) c'')) (m + m' + m'' + 2 ^ 30 + 1025 * π + 8) :=
  letI := Bad.of F; (Simulator.ev_zAt h (evPoint (h := h')) (h''.as fun _ p => (mem_fallen (F := F)).symm ▸ p)).le (by omega)
theorem drop_made (k : Kit G) : Part k (2 ^ 14) (2 ^ 32) (2 ^ 12) (fun _ => seat) (fun _ => Cost.both twin twin) (fun _ _ _ _ => True)
    fun D j _ d i => (zeroOn D d.task.committee i, zeroOn D d.task.committee i - zeroOn (insert j D) d.task.committee i) :=
  ⟨_, fun E β π _ D j S d w i u g h _ => by
    have := g.readSaid
    have ρ : Ev E (pair w u) d.task.committee (sized 257) _ _ := inferInstance
    have := ev_zeroOn ρ (ev_snd h) (g.readFallen.out E).inRound
    have := ev_zeroOn ρ (ev_snd h) (g.readMore E).inRound
    exact Ev.want.le (Lin.le π (by decide +kernel)), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
