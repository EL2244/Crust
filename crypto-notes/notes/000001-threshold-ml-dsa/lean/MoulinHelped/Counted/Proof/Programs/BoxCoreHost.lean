import MoulinHelped.Counted.Proof.Programs.BoxCoreMove
import MoulinHelped.Counted.Proof.Programs.Plan
open Cost Moulin.Proof Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Box
open Classical Finset Shared.Games Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}
variable {π s : ℕ} {C : Caps} {A : Mat} {ω : Omega} {o o' : Option KeyState} {φ : Fees}

abbrev Kept := Mat × Omega × Option KeyState
def keptParts (x : Kept) := ((rhoOf x.2.1, x.1), x.2)
abbrev kept : _root_.Cost.Rep Kept := via' keptParts (_root_.Cost.both (sized (2 ^ 19)) (_root_.Cost.both (table fp) (maybe hold)))
theorem ev_kept (h : Ev E v (A, ω, o) kept c m) (h' : Ev E v o' (maybe hold) c' m') : Ev E v (A, ω, o') kept
    (.comp (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) .snd)) (.pair c c')) (m + m' + 1 + 11 + 1) := by
  refine Ev.via (k := 11) h h' fun _ _ g g' => ?_; exact ⟨_, _, rfl, ⟨g.1, g.2.1, g'⟩, le_rfl⟩
theorem ev_holder (h : Ev E v (A, ω, o) kept c m) : Ev E v o (maybe hold) (.comp (.comp .snd .snd) c) (m + 3 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, g.2.2, le_rfl⟩
theorem ev_pair {x : α} {y : β} {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (_root_.Cost.both r r') (.pair c c') (m + m' + 1) := inferInstance
theorem ev_some {x : α} {r : _root_.Cost.Rep α} (h : Ev E v x r c m) : Ev E v (some x) (maybe r) (.pair (.num 1) c) (m + 3) := inferInstance
theorem exAsk {x : Q} (h : Ev E v () (fun _ w => J.call x (.inl w) ∧ w.size ≤ s) c m) (e : J.fee x ≤ f) :
    _root_.Cost.Ex E δ J v (call x) (J.reply x) (.comp .ask c) (m + s + f + 1) :=
  Ex.call (r := fun _ w => J.call x (.inl w) ∧ w.size ≤ s) (h := h.as fun _ => id) (a := ⟨fun w g => ⟨g.1, g.2, e⟩⟩)
abbrev corePort (b : ℕ) (φ : Fees) := asking (askPort b φ) (oraPort b φ.ora)
abbrev ended (x : MoulinMajority.IdealSigner.Step) : _root_.Cost.Rep (Option x.Value × Kept) := _root_.Cost.both (maybe (stepValue x)) kept
theorem unmoved {x : Kept} {r : _root_.Cost.Rep α} {t} (h : kept x t) : _root_.Cost.Ex E δ J (pair v t) (pure (none, x)) (_root_.Cost.both (maybe r) kept) (.pair (.num 0) .snd) 3 :=
  Chain.Ex.done (ev_pair evNone (ev_snd h))

def settle (A : Mat) (ω : Omega) (k : KeyState) (y : Option (α × KeyState)) : Option α × Kept :=
  y.elim (none, A, ω, some k) fun r => (some r.1, A, ω, some r.2)
theorem wrap_made (d : Code) (hd : d.size ≤ 2 ^ 12) : Made (2 ^ 13) fun c => ∀ (E : Library) δ (Q : Type) (R : Q → Type) (J : Port Q R)
    (α : Type) (r : _root_.Cost.Rep α) (p : KeyState → Prog Q R (Option (α × KeyState))) n A ω o u t, kept (A, ω, o) t →
    (∀ k w, hold k w → _root_.Cost.Ex E δ J (pair (pair u.snd.snd t.snd.fst) w) (p k) (maybe (_root_.Cost.both r hold)) d n) →
    _root_.Cost.Ex E δ J (pair u t) (o.elim (pure (none, A, ω, none)) fun k => settle A ω k <$> p k) (_root_.Cost.both (maybe r) kept) c (n + 2 ^ 7) := by
  have : Sized d (2 ^ 12) := ⟨hd⟩
  apply Exists.intro
  refine ⟨fun E δ Q R J α r p n A ω o u t ht H => ?_, ?_⟩
  · have K : Ev E (pair u t) (A, ω, o) kept .snd 1 := ev_snd ht
    have h := Chain.Ex.some (δ := δ) (J := J) (p := o.elim (pure (none, A, ω, none)) fun k => settle A ω k <$> p k)
      (r' := _root_.Cost.both (maybe r) kept) (ev_holder K) (fun e => by subst e; exact unmoved ht) fun k w e g => by
        subst e
        exact Chain.Ex.next (k := fun y => pure (settle A ω k y)) ((H k w g).after (v := pair (pair u t) w)
          (c' := .pair (.pair (.comp .snd (.comp .snd (.comp .fst .fst))) (.comp .fst (.comp .snd (.comp .snd .fst)))) .snd) rfl)
          fun y z g' => Chain.Ex.done (Ev.caseOption (settle A ω k) (ev_snd g') (ev_pair evNone K.inRound.inRound) fun a =>
            ev_pair (ev_some (show Ev E _ a.a.1 r (.comp .fst .snd) 3 from ⟨_, _, rfl, a.ok.1, le_rfl⟩))
              (ev_kept K.inRound.inRound.inRound (ev_some (show Ev E _ a.a.2 hold (.comp .snd .snd) 3 from ⟨_, _, rfl, a.ok.2, le_rfl⟩))))
    exact h.mono (fun _ _ => id) (by clear h; norm_num only; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem host_move (x : MoulinMajority.IdealSigner.Step) (hx : match x with | .publish | .use _ => False | _ => True) :
    (keyFree C).host (.under 0 x) (A, ω, o) = o.elim (pure (none, A, ω, none)) fun k => settle A ω k <$> keygenFree C (some ω) x k := by
  cases x <;> first | exact hx.elim | skip
  all_goals
    cases o
    · rfl
    · exact congrArg (· <$> _) (funext fun y => by cases y <;> rfl)

theorem raised_made : Made (2 ^ 9) fun c => ∀ E (x : Vec 6 Fq × Moulin.Proof.Quotient) w, _root_.Cost.both (table fq) (table (sized (wd (2 ^ 20)))) x w →
    Ev E w (Chain.raised x.1 x.2) (table fp) c (2 ^ 23) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by unfold Chain.raised; infer_instance)
      (fun _ t i => ⟨(t i).1, (t i).1 ▸ (Small.out _).trans (by decide +kernel)⟩) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
def opening (A : Mat) (ω : Omega) (k : KeyState) : Prog (MoulinMajority.Reduction.Ask ⊕ Ora) (Two Ask.Reply Ora.Ans)
    (Option (((Bool × Bool) × Vec 6 Moulin.Fp) × KeyState)) := do
  let y ← call (R := Two Ask.Reply Ora.Ans) (.inl (.publish k.cls (rhoOf ω)))
  Option.elim y (pure none) fun T => do
    let U ← sample (unif Moulin.Proof.Quotient)
    pure (some (((true, true), Chain.raised T U), { k with shown := some (U, Chain.raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) }))
def opens (A : Mat) (ω : Omega) (k : KeyState) :=
  if (∃ x ∈ k.runs.lookup 0, ¬ x.ω = none) ∧ k.shown = none then opening A ω k else pure none
theorem host_opens : (keyFree C).host (.under 0 .publish) (A, ω, o) =
    o.elim (pure (none, A, ω, none)) fun k => settle A ω k <$> opens A ω k := by
  obtain _ | k := o
  · rfl
  change (match k.runs.lookup 0, k.shown with | some { ω := some _, .. }, none => _ | _, _ => _) = _ <$> opens A ω k
  unfold opens
  rcases e : k.runs.lookup 0 with _ | ⟨_, _, _ | _, _⟩ <;> rcases e' : k.shown with _ | _ <;>
    simp only [Option.mem_def, reduceCtorEq, Option.some.injEq, exists_eq_left', not_true, not_false_iff, false_and, and_false,
      exists_false, and_self, and_true, if_true, if_false] <;> try rfl
  exact congrArg (Prog.ask _) (funext fun y => by cases y <;> rfl)
theorem ev_shown {k : KeyState} {x y} (h : Ev E v k hold c m) : Ev E v ({ k with shown := some x, live := y } : KeyState) hold
    (.comp (.pair .fst (.pair (.comp .fst .snd) (.pair (.num 1) (.num 0)))) c) (m + 10 + 1) :=
  h.comp fun _ g => ⟨_, _, rfl, ⟨g.1, g.2.1, rfl, trivial⟩, le_rfl⟩
theorem opens_made : Made (2 ^ 12) fun c => ∀ (E : Library) [Dice E] δ b φ A ω k r u w, table fp ω u → hold k w →
    _root_.Cost.Ex E δ (corePort b φ) (pair (pair r u) w) (opens A ω k) (maybe (_root_.Cost.both (stepValue .publish) hold)) c (2 ^ 24 + φ.move) := by
  apply Exists.intro
  refine ⟨fun E _ δ b φ A ω k r u w p p' => ?_, ?_⟩
  · have : Has _ ω u := ⟨p⟩
    have K : Ev E (pair (pair r u) w) k hold .snd 1 := ev_snd p'
    have L := ev_runs K
    have S : Ev E (pair (pair r u) w) k.shown (maybe any) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, p'.2.2, le_rfl⟩
    have T : Ev E (pair (pair r u) w) ((∃ x ∈ k.runs.lookup 0, ¬ x.ω = none) ∧ k.shown = none) (sized 2) _ _ := inferInstance
    have P : Ev E (pair (pair r u) w) (rhoOf ω) bytes32 _ _ := inferInstance
    have c₀ : Ev E (pair (pair r u) w) k.cls (sized 2) (.comp .fst .snd) 3 := ⟨_, _, rfl, p'.1, le_rfl⟩
    have M : Ev E (pair (pair r u) w) () (fun _ z => (corePort b φ).call (.inl (.publish k.cls (rhoOf ω))) (.inl z) ∧ z.size ≤ 300) _ _ :=
      (((c₀.two P).tag (y := ()) (r' := fun _ z => z = code (1, k.cls, rhoOf ω) ∧ z.size ≤ 290) 1 (by
        rintro _ ⟨_, _, rfl, g, g'⟩
        have := g.2; have := g'.2
        exact ⟨by rw [g.1, g'.1]; rfl, by simp only [Val.size, Nat.size_one]; omega⟩)).tag 0) (by
        rintro _ ⟨rfl, g⟩
        exact ⟨⟨_, rfl, _, rfl, rfl, by simp [code, Val.fst, Ask.isOra]⟩, by simp only [Val.size, Nat.size_zero] at *; omega⟩)
    have h := Chain.Ex.if (δ := δ) (d := inferInstance) (p := opening A ω k) (r' := maybe (_root_.Cost.both (stepValue .publish) hold)) T
      (fun _ => Chain.Ex.next (exAsk (f := φ.move) M le_rfl) fun y z g =>
        Chain.Ex.some (ev_snd (r := maybe vecQ) g) (fun e => by subst e; exact refused) fun T t e g' => by
          subst e
          exact Chain.Ex.next exQuotient fun U t' g'' => Chain.Ex.done (ev_both
            (ev_pair (ev_pair inferInstance inferInstance) ((ev_pair (ev_snd g'.1).inRound (ev_snd g'')).comp (raised_made.spec E (T, U))))
            (ev_shown K.inRound.inRound.inRound))) fun _ => refused
    refine exAs' (by unfold opens; congr) (h.mono (n' := 2 ^ 24 + φ.move) (fun _ _ => id) ?_)
    simp only [sz]; norm_num only; omega
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Box
