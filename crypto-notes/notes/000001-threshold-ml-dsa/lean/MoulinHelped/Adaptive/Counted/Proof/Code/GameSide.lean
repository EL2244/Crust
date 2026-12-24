import MoulinHelped.Adaptive.Counted.Proof.Code.GameAside
import MoulinHelped.Adaptive.Counted.Proof.Code.GameRun
import MoulinHelped.Adaptive.Counted.Proof.Code.GameSteps
/-! # The steps of a signer in a round of four, read from its transcript -/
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
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β : ℕ} {E : Library} {v w : Val} {c : Code} {m n : ℕ} {d : Transcript G} {i : Party G}

abbrev shortFront (β : ℕ) (t : Task G) (o : OutputShares) : _root_.Cost.Rep (PostCommit G Unit) := fun p => front β t o (asked β o) answer any (p, [])
theorem shortAt_made (k : Kit G) : Made (2 ^ 19 + 2 ^ 8) fun c => ∀ E β π [Lends E G k β π] (d : Transcript G) (j : Party G) p n o wd wp wo, digest β d wd →
    j ∈ seats d.task → going β (shortKind β G) d j n p wp → keep o wo →
    Ev E (tuple [wd, code j, wp, wo]) p (shortFront β d.task o) c (6 * 2 ^ 38 + 2 ^ 8 + 140 * π) :=
  ⟨.comp (shortFlow_made k).code (.pair (.pair (.comp (placeCode 0) .fst) (three (placeCode 1) (placeCode 3) (.comp .fst (placeCode 2))))
      (.comp .snd (placeCode 2))),
    fun E β π _ d j p n o wd wp wo h e₀ ⟨_, l, _, _, ⟨pl, ts, y, _, _, _, e, e', p₀, p₁, p₂⟩, e₁, e₂, _⟩ ho => by
    have := ((shortFlow_made k).spec E β π d.task j o pl ts y _ _ _ _ _ h.1 e₀ ho p₀ p₁ p₂).out l _ e₁
    rw [← e, ← e', show play Answer.get l _ = _ from e₂] at this
    exact (Ev.comp (e := ()) (r := same (pair (tuple [place 0 wd, code j, wo, wp.fst]) wp.snd))
      ⟨_, _, rfl, rfl, le_rfl⟩ fun _ g => (g ▸ this).as (e' := p) (r' := shortFront β d.task o) fun _ => id).le (by simp only [sizes]; omega),
  Sized.out.trans (by decide +kernel)⟩
theorem shortSent_made (k : Kit G) : Made (2 ^ 19 + 2 ^ 9) fun c => ∀ E β π [Lends E G k β π] (d : Transcript G) (j : Party G) f g n o wd wp wo,
    digest β d wd → j ∈ seats d.task → going β (shortKind β G) d j n (.send f g) wp → keep o wo →
    Ev E (tuple [wd, code j, wp, wo]) f (sent d.task o) c (6 * 2 ^ 38 + 2 ^ 9 + 140 * π) :=
  ⟨_, fun E β π _ d j f g n o wd wp wo h e h' ho => (((shortAt_made k).spec E β π d j _ n o wd wp wo h e h' ho).comp (c' := .comp .snd .fst) (m' := 3)
    fun _ u => ⟨_, _, rfl, u.2.2, le_rfl⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
section
variable {O : Type} {t : Task G} {o : O} {f : Outgoing G O} (h : Ev E v f (sent t o) c m)
include h
theorem ev_sentGate : Ev E v () (fun _ => gated f.holds f.shown) (.comp (.comp (.comp .snd .snd) (.comp .snd (.comp .snd .snd))) c) (m + 10) :=
  h.comp fun _ ⟨_, _, _, g, e, u⟩ => ⟨g, _, e ▸ rfl, u.2.2.2.2, le_rfl⟩
theorem ev_sentSum : Ev E v (f.body o).sum vals (.comp (.comp .fst .fst) c) (m + 4) :=
  h.comp fun _ ⟨_, _, _, _, e, ⟨_, _, _, _, _, _, e', u⟩, _⟩ => ⟨_, _, rfl, by rw [e, e']; exact u.1, le_rfl⟩
theorem ev_sentStep : Ev E v f.step step (.comp (placeCode 4) c) (m + 10) := h.place 4 fun _ ⟨_, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
end
theorem formed_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) a (f : Outgoing G OutputShares) y ws wa wg wy,
    state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals y wy →
    Ev E (pair (pair ws wa) (pair wg wy)) (s.formed a f y) (_root_.Cost.both vals (state β n)) c (164 * 2 ^ 38 + 352 * π) :=
  ⟨_, fun E β π _ _ n s a f y ws wa wg wy h₀ h₁ h₂ h₃ => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has _ y wy := ⟨h₃⟩
    have g : Ev E (pair (pair ws wa) (pair wg wy)) (f.shown y) vals _ _ :=
      (ev_snd (r := same (pair wg wy)) (x := ()) rfl).comp fun _ e => e ▸ gateShown_made.spec E f.holds _ y _ _ h₂ h₃
    exact (ev_pair g (use2 (ev s) (ev_three (ev a.party) (ev a.transcript) (ev y)) fun _ _ p ⟨_, _, _, e, p₀, p₁, p₂⟩ =>
      e ▸ (marked_made k).spec E β π n s _ _ y _ _ _ _ p p₀ p₁ p₂)).le (by omega), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
