import MoulinHelped.Counted.Proof.Programs.GameGate
import MoulinHelped.Counted.Proof.Programs.GameKey
import MoulinHelped.Counted.Proof.Programs.GameSteps
import MoulinHelped.Counted.Proof.Programs.SafeBase
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
variable {G : Setup} {k : Kit G} {α γ : Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' c₀ c₁ c₂ : Code} {a b m m' m'' n m₀ m₁ m₂ : ℕ}
  {l : List (OnlineRun G)} {x x' : FastState G} {d : Transcript G}

theorem many_tail {r : _root_.Cost.Rep α} {l : List α} (h : many r n l w) : many r n l.tail w.snd := by
  cases l with
  | nil => rw [many_nil.1 h]; exact many_nil.2 rfl
  | cons y l => obtain ⟨u, t, rfl, -, g⟩ := h.split; exact g
theorem ev_older (h : Ev E v d (digest β) c m) : Ev E v (⟨d.task, d.past.tail⟩ : Transcript G) (digest β) (.comp (three (placeCode 0)
    (.comp .snd (placeCode 1)) (.pair (placeCode 0) (.comp (.comp .snd .snd) (placeCode 2)))) c) (m + 22) :=
  h.comp fun w u => ⟨tuple [place 0 w, (place 1 w).snd, pair (place 0 w) (place 2 w).snd.snd], _, rfl, ⟨u.1, many_tail u.2.1, by
    change pair (place 0 w) (place 2 w).snd.snd = _
    rw [u.2.2, u.1.1.1, dkey, dkey]; cases d.past <;> rfl⟩, le_rfl⟩
theorem ev_sideAt [Fair G] (h : Ev E v x (sideHeld β l) c m) (h' : Ev E v d (digest β) c' m') :
    Ev E v (sideAt x d) (sideCell d) (ap .get (.comp (placeCode 1) c) (.comp (placeCode 2) c')) (m + m' + 2 * keyBits β + 12) :=
  (keyedBy.get (f := sideAt x) (h.place 1 fun _ u => u.2.1) (ev_dkey h') (h'.fact fun _ => digest.fine)).le (by omega)
theorem ev_sidePut [Fair G] (h : Ev E v x (sideHeld β l) c m) (h' : Ev E v d (digest β) c' m') (h'' : Ev E v (sideAt x' d) (sideCell d) c'' m'')
    (e : ∀ z, z ≠ d → sideAt x' z = sideAt x z) : Ev E v (sideAt x') (keyedBy Fine dkey sideCell)
      (ap .put (.comp (placeCode 1) c) (.pair (.comp (placeCode 2) c') c'')) (m + m' + m'' + 2 * keyBits β + 13) :=
  (keyedBy.put (f := sideAt x) (h.place 1 fun _ u => u.2.1) (ev_dkey h') h'' (fun z hz => dkey_inj (h'.fact fun _ => digest.fine) hz) rfl
    fun z _ => e z).le (by omega)
theorem aside_made (G : Setup) : Made (2 ^ 8) fun c => ∀ E β n (s : State G) x ws wx, state β n s ws → sideHeld β s.runs x wx →
    Ev E (pair ws wx) { s with fast := x } (state β n) c (2 ^ 7) :=
  ⟨_, fun E β n s x ws wx h h' => by
    have : Has _ s ws := ⟨h⟩
    exact (ev_state (s := { s with fast := x }) h.1.1 h.1.2 (ev s.runs) (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (ev s.attemptsSpent)
      (ev_snd h')).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem lastMark_made (k : Kit G) : Made (2 ^ 9) fun c => ∀ E β π [Lends E G k β π] n (s : State G) a ws wa, state β n s ws → lateRun β a wa →
    Ev E (pair ws wa) (s.last a) vals c (82 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π L n s a ws wa h h' => by
    have : Has _ s ws := ⟨h⟩; have : Has _ a wa := ⟨h'⟩; have := L.large
    have g := ev_sideAt (E := E) (v := pair ws wa) (ev s.fast) (ev_older (ev a.transcript))
    have g' : Ev E (pair ws wa) (sideAt s.fast ⟨a.transcript.task, a.transcript.past.tail⟩).2.1 (table (maybe vals)) (.comp (.comp .fst .snd) _) _ :=
      g.comp (m' := 3) fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
    exact (Ev.caseOption (·.getD 0) (table.get g' (ev a.party)) ev_vals0 fun z => ev_snd z.ok).le (by rw [keyBits]; omega),
  Sized.out.trans (by decide +kernel)⟩
theorem lookup_other {_ : BEq α} [LawfulBEq α] {l : List (α × γ)} {y z : α} {u : γ} (e : z ≠ y) : ((y, u) :: l).lookup z = l.lookup z := by
  simp [List.lookup_cons, beq_false_of_ne e]
theorem formedAt_made (k : Kit G) : Made (2 ^ 12) fun c => ∀ E β π [Lends E G k β π] n (s : State G) P N a (f : Outgoing G OutputShares) y ws wa wg wy wc,
    state β n s ws → lateRun β a wa → gated f.holds f.shown wg → vals y wy → sideCell a.transcript (sideAt { s.fast with pads := P, notes := N } a.transcript) wc →
    (∀ z, z ≠ a.transcript → P.lookup z = s.fast.pads.lookup z ∧ N.lookup z = s.fast.notes.lookup z) →
    Ev E (pair (pair ws wa) (tuple [wg, wy, wc])) (State.formed { s with fast.pads := P, fast.notes := N } a f y) (_root_.Cost.both vals (state β n)) c
      (82 * 2 ^ 38 + 176 * π) :=
  ⟨_, fun E β π L n s P N a f y ws wa wg wy wc h₀ h₁ h₂ h₃ h₄ e => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has _ y wy := ⟨h₃⟩; have := L.large
    have : Has (_root_.Cost.both _ (_root_.Cost.both _ _)) _ wc := ⟨h₄⟩; have : Has (same wg) () wg := ⟨rfl⟩
    rw [tuple3]
    let x : FastState G := { s.fast with pads := P, notes := N, marks := ((a.party, a.transcript), y) :: s.fast.marks }
    have g₀ : Ev E (pair (pair ws wa) (pair wg (pair wy (pair wc (num 0))))) (sideAt { s.fast with pads := P, notes := N } a.transcript) (_root_.Cost.both _ (_root_.Cost.both _ _)) _ _ := ev _
    have g₁ : Ev E _ (sideAt { s.fast with pads := P, notes := N } a.transcript).2 _ _ _ := g₀.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩
    have g₂ : Ev E _ (sideAt x a.transcript) (sideCell a.transcript) _ _ := ev_pair (g₀.comp (c' := .fst) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩)
      (ev_pair (table.put (f' := (sideAt x a.transcript).2.1) (g₁.comp (c' := .fst) fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩) (ev a.party) (ev y).some
        (by simp [sideAt, x]) fun z q => lookup_other fun u => q (Prod.mk.inj u).1) (g₁.comp (c' := .snd) fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩))
    have g₃ : Ev E (pair (pair ws wa) (pair wg (pair wy (pair wc (num 0))))) (f.shown y) vals _ _ := use2 (Ev.want (e := ()) (r := same wg)) (ev y)
      fun _ _ p p' => gateShown_made.spec E f.holds _ y _ _ (by rw [show _ = wg from p]; exact h₂) p'
    have g₄ : Ev E (pair (pair ws wa) (pair wg (pair wy (pair wc (num 0))))) s.fast (sideHeld β s.runs) _ _ := ev _
    have g₅ := ev_sideHeld (x := x) (ev s.fast.waits) (ev_sidePut g₄ (ev a.transcript) g₂ fun z q => Prod.ext (e z q).1
      (Prod.ext (funext fun j => lookup_other fun u => q (Prod.mk.inj u).2) (e z q).2)) (ev_sideDrawn (x := s.fast) (h := g₄)) (ev s.fast.extra)
    exact (ev_pair g₃ (use2 (ev s) g₅ ((aside_made G).spec E β n s x))).le (by rw [keyBits]; omega), Sized.out.trans (by decide +kernel)⟩

abbrev shortFront (β : ℕ) (t : Task G) (o : OutputShares) : _root_.Cost.Rep (PostCommit G Unit) := fun p => front β t o (asked β o) answer any (p, [])
theorem shortAt_made (k : Kit G) : Made (2 ^ 19 + 2 ^ 8) fun c => ∀ E β π [Lends E G k β π] (a : OnlineRun G) p n o wa wp wo, lateRun β a wa →
    going β (shortKind β G) a.transcript a.party n p wp → keep o wo → Ev E (tuple [wa, wp, wo]) p (shortFront β a.transcript.task o) c (6 * 2 ^ 38 + 2 ^ 8 + 140 * π) :=
  ⟨.comp (shortFlow_made k).code (.pair (.pair (.comp (placeCode 0) (.comp (placeCode 1) .fst)) (three (.comp (placeCode 0) .fst)
      (placeCode 2) (.comp .fst (placeCode 1)))) (.comp .snd (placeCode 1))),
    fun E β π _ a p n o wa wp wo h ⟨_, l, _, _, ⟨pl, ts, y, _, _, _, e, e', p₀, p₁, p₂⟩, e₁, e₂, _⟩ ho => by
    have := ((shortFlow_made k).spec E β π a.transcript.task a.party o pl ts y _ _ _ _ _ h.2.2.1.1 h.1.1 ho p₀ p₁ p₂).out l _ e₁
    rw [← e, ← e', show play Answer.get l _ = _ from e₂, ← h.2.1.1] at this
    exact (Ev.comp (e := ()) (r := same (pair (tuple [place 0 (place 1 wa), place 0 wa, wo, wp.fst]) wp.snd))
      ⟨_, _, rfl, rfl, le_rfl⟩ fun _ g => (g ▸ this).as (e' := p) (r' := shortFront β a.transcript.task o) fun _ => id).le (by simp only [sizes]; omega),
  Sized.out.trans (by decide +kernel)⟩
theorem shortSent_made (k : Kit G) : Made (2 ^ 19 + 2 ^ 9) fun c => ∀ E β π [Lends E G k β π] (a : OnlineRun G) f g n o wa wp wo, lateRun β a wa →
    going β (shortKind β G) a.transcript a.party n (.send f g) wp → keep o wo → Ev E (tuple [wa, wp, wo]) f (sent a.transcript.task o) c (6 * 2 ^ 38 + 2 ^ 9 + 140 * π) :=
  ⟨_, fun E β π _ a f g n o wa wp wo h h' ho => (((shortAt_made k).spec E β π a _ n o wa wp wo h h' ho).comp (c' := .comp .snd .fst) (m' := 3)
    fun _ u => ⟨_, _, rfl, u.2.2, le_rfl⟩).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem ev_sentGate {O : Type} {t : Task G} {o : O} {f : Outgoing G O} (h : Ev E v f (sent t o) c m) : Ev E v () (fun _ => gated f.holds f.shown)
    (.comp (.comp (.comp .snd .snd) (.comp .snd (.comp .snd .snd))) c) (m + 10) :=
  h.comp fun _ ⟨_, _, _, g, e, u⟩ => ⟨g, _, e ▸ rfl, u.2.2.2.2, le_rfl⟩
theorem ev_sentSum {O : Type} {t : Task G} {o : O} {f : Outgoing G O} (h : Ev E v f (sent t o) c m) :
    Ev E v (f.body o).sum vals (.comp (.comp .fst .fst) c) (m + 4) :=
  h.comp fun _ ⟨_, _, _, _, e, ⟨_, _, _, _, _, _, e', u⟩, _⟩ => ⟨_, _, rfl, by rw [e, e']; exact u.1, le_rfl⟩
theorem barePad_made (k : Kit G) : Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ f,
    Padded β E δ (oraPort β f) (State.bare (G := G)) c (268 * 2 ^ 38 + 1070 * π) :=
  ⟨_, fun E β π L δ f n hn a y g i x s wa wf wx ws h₀ h₁ h₂ h₃ => by
    have : Has _ a wa := ⟨h₀⟩; have : Has _ (PartySteps.send y g) wf := ⟨h₁⟩; have : Has _ x wx := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large
    change _root_.Cost.Ex E δ _ (pair wa (pair wf (pair wx (pair ws (num 0))))) _ _ _ _
    have g₀ : Ev E (pair wa (pair wf (pair wx (pair ws (num 0))))) a.own (_root_.Cost.both cnt keep) _ _ := ev a.own
    refine' exPure (((use3 (ev a) (ev (PartySteps.send y g)) (use3 (ev a.transcript.task) (ev a.party) (ev a.own.2) fun _ _ _ p p' p'' =>
      p'.1 ▸ (sharesAt_made k).spec E β π _ a.party _ _ _ p h₀.1.1 p'') fun _ _ _ => (shortSent_made k).spec E β π a y g i _ _ _ _).keep
      fun wy hy => evIte (use2 (ev_sentGate (ev_snd hy)) (use2 (ev s) (ev a) ((lastMark_made k).spec E β π n s a)) fun _ _ => gateHolds_made.spec E _ _ _ _ _)
        (fun _ => ?a) fun _ => (ev_pair ev_vals0 (ev s)).as fun _ q => ⟨q, rfl, rfl⟩).le ?b)
    case a =>
      have := ev_sentSum (E := E) (ev_snd (v := pair wa (pair wf (pair wx (pair ws (num 0))))) hy)
      refine' (use2 ((ev s).two (ev a)) (ev_three (ev_sentGate (ev_snd hy)) (Ev.want (e := (y.body (additiveShares a.transcript.task a.party a.own.2)).sum + x) (r := vals))
        (ev_sideAt (ev s.fast) (ev a.transcript))) (s := _root_.Cost.both vals (state β n)) ?c).as fun _ q => ⟨q, rfl, rfl⟩
      rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
      exact (formedAt_made k).spec E β π n s _ _ a y _ _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ fun _ _ => ⟨rfl, rfl⟩
    case b => rw [keyBits]; exact billed β π 0 0 0 0 L.large.2.1 (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs
