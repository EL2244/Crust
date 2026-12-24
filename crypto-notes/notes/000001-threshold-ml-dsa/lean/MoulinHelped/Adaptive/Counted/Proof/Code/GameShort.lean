import MoulinHelped.Adaptive.Counted.Proof.Code.GamePeek
import MoulinHelped.Adaptive.Counted.Proof.Code.GameWave
/-! # The state of a run in a phase of four rounds, after a message and after a reply -/
open Cost MoulinMajority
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
open MoulinHelped.Adaptive.Code.Game MoulinHelped.Adaptive.Code.Safe MoulinHelped.Safe
variable {G : Setup} {β : ℕ} (k : Kit G)

variable {k} in
def briefOn (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (g : Broadcast G → (Party G → Vals) → PostCommit G Unit) (y : Vals × State G) : Response G × State G :=
  (.sent { sum := y.1 }, { y.2 with runs := y.2.runs.set c { a with log := (f, { sum := y.1 }) :: a.log }, fast.waits := (c, g) :: y.2.fast.waits })
theorem briefOn_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] [Bad] n i (c : ℕ) (a : OnlineRun G) f j o (y : Vals × State G) wc wa wf wp wn wy,
    cnt c wc → lateRun β a wa → sent a.transcript.task o f wf → going β (shortKind β G) a.transcript a.party i (.send f j) wp → upto 44 a.log.length wn →
    _root_.Cost.both vals (state β n) y wy → Ready y.2 c a.transcript a.party a → a.log.length < a.transcript.past.length →
    Ev E (pair (tuple [wc, wa, wf]) (pair (pair wp wn) wy)) (briefOn c a f j y) (_root_.Cost.both said (state β n)) g (48 * 2 ^ 33 + π) :=
  ⟨_, fun E β π _ _ n i c a f j o ⟨y, s⟩ wc wa wf wp wn wy h₀ h₁ h₂ h₃ h₅ h₄ ⟨e, _, _, e₃, e₄, e₅⟩ e₆ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has (same wf) () wf := ⟨rfl⟩; have : Has (same wp) () wp := ⟨rfl⟩
    have : Has _ a.log.length wn := ⟨h₅⟩
    rw [tuple3]
    have g₀ : Ev E (pair (pair wc (pair wa (pair wf (num 0)))) (pair (pair wp wn) wy)) y vals (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, h₄.1, le_rfl⟩
    have g₁ : Ev E (pair (pair wc (pair wa (pair wf (num 0)))) (pair (pair wp wn) wy)) s (state β n) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, h₄.2, le_rfl⟩
    have g₂ := ev_summed (G := G) g₀ ev_vals0
    have g₃ : Ev E _ (f, ({ sum := y } : Message G)) (flown a.transcript.task) _ _ := (g₂.two ((Ev.want (e := ()) (r := same wf)).comp (c' := .snd) (m' := 1)
      (r' := same wf.snd) (e' := ()) fun _ q => ⟨_, _, rfl, by rw [q]; rfl, le_rfl⟩)).as (by
        rintro _ ⟨u, _, rfl, q, rfl⟩; obtain ⟨_, _, _, _, rfl, -, p⟩ := h₂; exact ⟨_, _, _, _, rfl, q, p⟩)
    let a' : OnlineRun G := { a with log := (f, { sum := y }) :: a.log }
    have g₄ := ev_pause (E := E) (v := pair (pair wc (pair wa (pair wf (num 0)))) (pair (pair wp wn) wy)) (a := a') (g := j) (ev s.fast.waits) (ev c)
      (((Ev.want (e := ()) (r := same wp)).two (Ev.wantCode (e := a.log.length + 1))).as fun _ ⟨_, _, e, q, q'⟩ => e ▸ ⟨⟨f, q ▸ h₃.fly⟩, q'.1, e₆⟩)
      (List.getElem?_eq_some_iff.1 e).1 e₃ e₄
    exact (ev_pair (Game.ev_sent g₂) (ev_state (s := { s with runs := s.runs.set c a', fast.waits := (c, j) :: s.fast.waits })
      (by simpa using h₄.2.1.1) h₄.2.1.2 (use3 (ev s.runs) (ev c) (ev_running (x := a') h₁.1.1 (by simp [a', e₃]) (ev a.party) (ev a.transcript) (ev a.own) g₃.some
        (evNone.as fun _ q => by simpa [waiting, a', e₃] using q) (ev a.result)) fun _ _ _ p₀ p₁ p₂ =>
        (lateSet_made k).spec E β π _ _ _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩) (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (state_flags g₁)
      (ev_sideHeld g₄ (ev s.fast.marks)))).le (by simp only [sizes, wd_eq, size_lit]; norm_num; omega), Sized.out.trans (by decide +kernel)⟩
variable {k} in
def resumed (s : State G) (c : ℕ) (a : OnlineRun G) (r : Broadcast G) : State G :=
  { s with runs := s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := s.fast.waits.filter (·.1 ≠ c) }
theorem resumed_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) c a r ws wc wa wr, state β n s ws → cnt c wc →
    lateRun β a wa → common β r wr → s.runs[c]? = some a → a.wait = none → a.result.join = none → a.transcript.past.length < 44 →
    Ev E (pair (pair ws wc) (pair wa wr)) (resumed s c a r) (state β n) g (10 * 2 ^ 38 + π) :=
  ⟨_, fun E β π _ _ n s c a r ws wc wa wr h₀ h₁ h₂ h₃ e e₁ e₂ e₃ => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ c wc := ⟨h₁⟩; have : Has _ a wa := ⟨h₂⟩; have : Has _ r wr := ⟨h₃⟩
    let a' : OnlineRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    exact (ev_state (s := resumed s c a r) (by simpa [resumed] using h₀.1.1) h₀.1.2 (use3 (ev s.runs) (ev c) (ev_running (x := a') h₂.1.1
      (by simp [a', e₁]) (ev a.party) (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ e₃) (ev a.own) (ev a.log.head?)
      (evNone.as fun _ q => by simpa [waiting, a', e₁] using q) ((ev a.result).as fun _ q => ⟨q.1, by simp [a', e₂]⟩)) fun _ _ _ p₀ p₁ p₂ =>
        (lateSet_made k).spec E β π _ _ _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩) (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (state_flags (ev s))
      (ev_sideHeld (ev_resume (ev s.fast.waits) (ev c) fun z q => by rw [resumed, List.getElem?_set_ne q.symm]) (ev s.fast.marks))).le (by omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
