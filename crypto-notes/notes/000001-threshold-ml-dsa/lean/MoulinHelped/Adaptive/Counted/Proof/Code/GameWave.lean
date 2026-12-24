-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameWave`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameEnter
import MoulinHelped.Adaptive.Static.Proof.TopCallsAnswer
import MoulinHelped.Adaptive.Static.Proof.TopClashLog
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
open MoulinHelped.Adaptive.Code.Game MoulinHelped.Adaptive.Code.Safe MoulinHelped.Safe
variable {G : Setup} {Q : Type} {R : Q → Type} {β : ℕ} (k : Kit G) (C : Codes)

theorem opening_made (G : Setup) (b : Bool) : Made (2 ^ 10) fun c => ∀ E β ts msg u w, 2 ≤ β → tries ts u → sized β msg w →
    Ev E (pair u w) ({ request := (ts, msg), fast := b } : Broadcast G) (common β) c (2 ^ 10) :=
  ⟨.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (six (quote (code (0 : Dig))) (.num 0) (.num 0) .id (.num 1) (.num b.toNat))))),
    fun E β ts msg u w e h h' => by
    obtain ⟨_, _, _, _, _, _, _, _, _, g, p₀, p₁, p₂, p₃, p₄, p₅, p₆, -, p₇⟩ := common_blank (G := G) e
    simp only [blankCommon, tuple, List.foldr, Val.pair.injEq, and_true] at g
    obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, -, rfl, -⟩ := g
    have q := code_of_many h.1
    refine ⟨tuple [num 0, num 0, num 0, num 0, code (0 : Dig), num 0, num 0, pair u w, num 1, num b.toNat], 9 + (code (0 : Dig)).size + 12 + b.toNat.size, ?_,
      ⟨_, _, _, _, _, _, _, _, _, rfl, p₀, p₁, p₂, p₃, rfl, p₅, p₆, ⟨⟨by rw [q.1, h'.1]; rfl, ?_⟩, h.1.1, h.2, h'.1 ▸ h'.2⟩, p₇⟩,
      by cases b <;> decide +kernel⟩
    · simp only [run, run_quote]; exact congrArg Prog.ret (Prod.ext rfl (by simp only [sizes]; omega))
    · have := h.1.1; have := h'.2; have := q.2; simp only [Val.size]; omega,
  by simp only [Code.size, size_quote]; cases b <;> decide +kernel⟩
def Opens (p : ReadyBatch) (ts : List ℕ) : Prop := ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, p.image τ ≠ none
theorem few_tries {ts : List ℕ} (h : ts.Pairwise (· < ·)) (e : ∀ τ ∈ ts, τ < 32) : ts.length ≤ 32 := by
  rw [← List.toFinset_card_of_nodup (h.imp ne_of_lt)]
  exact (card_le_card (t := range 32) fun x g => by simpa using e x (by simpa using g)).trans (by simp)
theorem image_lt {p : ReadyBatch} {w τ} (h : pool p w) (e : p.image τ ≠ none) : τ < 32 :=
  let ⟨_, _, _, _, _, _, _, _, _, g⟩ := h; not_le.1 fun u => e (g τ u)
theorem ev_image {E v c m} {p : ReadyBatch} (h : Ev E v p pool c m) : Ev E v p.image (table (maybe vecQ)) (.comp (placeCode 3) c) (m + 8) :=
  h.place 3 fun _ ⟨_, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
theorem opens_made : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] p ts wp wt,
    pool p wp → many (sized 9) β ts wt → Ev E (pair wp wt) (Opens p ts) (sized 2) c (2 ^ 20 + 286 * π) :=
  ⟨_, fun E β π L p ts wp wt h₂ h₃ => by
    have : Has _ p wp := ⟨h₂⟩; have := L.large
    have g : Ev E (pair wp wt) ts (many (sized 9) β) .snd 1 := ev_snd h₃
    have g₀ : Ev E (pair wp wt) (ts.drop 32 = []) (sized 2) _ _ := ev _
    clear g
    refine' ((g₀.andThen (p' := Opens p ts) fun e => ?x₁).test ?x₂).le ?x₃
    case x₁ =>
      have : Has (many (sized 9) 32) ts wt := ⟨h₃.le (by simpa using e)⟩
      have : ∀ w, Ev E (pair (pair wp wt) w) p.image (table (maybe vecQ)) _ _ := fun w => ev_image (ev p)
      unfold Opens
      exact Ev.want (r := sized 2)
    case x₂ => exact and_iff_right_of_imp fun u => by simpa using few_tries u.2.1 fun τ e => image_lt h₂ (u.2.2 τ e)
    case x₃ =>
      have := Nat.size_le.2 L.large.2.2
      have : β * (β.size + 28) ≤ β * 285 := Nat.mul_le_mul_left _ (by omega)
      simp only [sizes, sizes', wd_eq]; omega, Sized.out.trans (by decide +kernel)⟩
def leftOf (p : ReadyBatch) (ts : List ℕ) : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
theorem leftOf_made : Made (2 ^ 10) fun c => ∀ E p ts wp wt, pool p wp → tries ts wt → Ev E (pair wp wt) (leftOf p ts) pool c (2 ^ 19) :=
  ⟨_, fun E p ts wp wt h h' => by
    have : Has _ ts wt := ⟨h'.1⟩
    obtain ⟨a, b, c, d, rfl, p₀, p₁, p₂, p₃, p₄⟩ := id h
    have g : Ev E (pair (tuple [a, b, c, d]) wt) () (same (tuple [a, b, c, d])) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₃ : Ev E (pair (tuple [a, b, c, d]) wt) (leftOf p ts).image (table (maybe vecQ)) _ _ :=
      ev_table (n := 32) (ev_up (by omega)) (fun i _ => have := (part 3 p₃ g).inRound (s := i.w)
        Ev.want (e := if i.a ∈ ts then none else p.image i.a)) fun i e => by simp [leftOf, p₄ i e, maybe]
    refine (((part 0 p₀ g).two (ev_three (part 1 p₁ g) (part 2 p₂ g) g₃)).as ?_).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, q₀, _, _, _, rfl, q₁, q₂, q₃⟩
    exact ⟨_, _, _, _, rfl, q₀, q₁, q₂, q₃, fun τ e => by simp [leftOf, p₄ τ e]⟩, Sized.out.trans (by decide +kernel)⟩
variable {k} in
def opened (s : State G) (c : ℕ) (a : OnlineRun G) (p : ReadyBatch) (ts : List ℕ) : State G :=
  { s with runs := s.runs.set c { a with result := some (some (leftOf p ts)) } }
theorem waveOpened_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) c a p ts ws wc wa wp wt, state β n s ws → cnt c wc →
    lateRun β a wa → pool p wp → tries ts wt → s.runs[c]? = some a → a.result.join = some p →
    Ev E (pair (pair ws wc) (tuple [wa, wp, wt])) (opened s c a p ts) (state β n) g (48 * 2 ^ 33 + π) :=
  ⟨_, fun E β π L _ n s c a p ts ws wc wa wp wt h₀ h₁ ha hp ht e e' => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ c wc := ⟨h₁⟩; have : Has _ a wa := ⟨ha⟩; have : Has _ p wp := ⟨hp⟩; have : Has _ ts wt := ⟨ht.1⟩
    rw [tuple3]
    exact (use3 (s := state β n) (ev s) (ev c)
      (ev_running (K := lateKind β G) (rH := fun _ => _root_.Cost.both cnt keep) (rK := ready) (x := { a with result := some (some (leftOf p ts)) }) ha.1.1
      (fun q => by have := (ha.1.2 q).2; rw [show a.result.join = none from this] at e'; cases e') (ev a.party) (ev a.transcript) (ev a.own) (ev a.log.head?)
      (ev (waiting a)) ((use2 (ev p) ((ev ts).as fun _ q => (⟨q, ht.2⟩ : tries ts _)) (leftOf_made.spec E p ts)).some.some.as
        fun _ q => ⟨q, fun _ => ha.2.2.2.2.2.2.2 (by simp [e'])⟩))
      fun _ _ _ p₀ p₁ p₂ => (setLate_made k).spec E β π n s c _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩ (h₀.2.2.2.2.2.2.2.busy e (.inr (by simp [e'])))).le (by omega),
  Sized.out.trans (by decide +kernel)⟩
variable {k} in
theorem open_eq (η : Hooks G (Prog Q R)) (c ts msg) (s : State G) : State.open η c ts msg s =
    s.runs[c]?.elim (pure ((.quiet, []), s)) fun a => a.result.join.elim (pure ((.quiet, []), s)) fun p => if Opens p ts then
      (fun y => ((y.1, [(a.party, a.transcript.task, ts.length)]), y.2)) <$>
      State.settle η (opened s c a p ts).runs.length ((Start.signing p ts msg).flow a.transcript.task a.party) { opened s c a p ts with
        runs := (opened s c a p ts).runs ++ [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩] }
      else pure ((.quiet, []), s) := by
  rw [State.open]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some]
    rcases a.result with _ | _ | p <;> try rfl
    simp only [opened, List.length_set]; exact if_congr Iff.rfl rfl rfl
/-- The opening of a signing session, with the entry for the log of openings. -/
theorem open_made : Made (3 * 2 ^ 26 + 3 * C.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N,
    Hooked β E δ J Y C N → ∀ n c ts msg (s : State G) wc wt wm ws, n + 4 < 2 ^ 299 →
    cnt c wc → many (sized 9) β ts wt → sized β msg wm → state β n s ws →
    _root_.Cost.Ex E δ J (pair (tuple [wc, wt, wm]) ws) (State.open Y.η c ts msg s)
      (_root_.Cost.both (_root_.Cost.both said (many opener 1)) (state β (n + 4))) g (4960 * 2 ^ 38 + 2 ^ 14 * π + 2 ^ 10 * N.f + N.B) :=
  ⟨_, fun E β π L δ Q R J _ Y N hk n c ts msg s wc wt wm ws hn h₀ h₁ h₂ h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ msg wm := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large
    have quiet : ∀ v c m, Ev E v s (state β n) c m → _root_.Cost.Ex E δ J v (pure (((Response.quiet : Response G), []), s))
        (_root_.Cost.both (_root_.Cost.both said (many (opener (G := G)) 1)) (state β (n + 4))) _ _ := fun v c m h =>
      exPure (ev_pair (ev_pair ev_quiet (evEnd.as fun _ q => many_nil.2 q)) (h.as fun _ q => state.mono (n := n) q (by omega)))
    rw [tuple3, open_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ (ev s)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (Ev.caseOption (r := maybe pool) Option.join ((ev a.result).as fun _ q => q.1) evNone fun z => ev_snd z.ok)
        (quiet _ _ _ (ev s)) fun p wp e' hp => ?x₃
      case x₃ =>
        have : Has _ p wp := ⟨hp⟩
        have gt : Ev E (pair (pair (pair (pair wc (pair wt (pair wm (num 0)))) ws) wa) wp) ts (many (sized 9) β)
          (.comp (placeCode 1) (.comp .fst (.comp .fst .fst))) 9 := ⟨_, _, rfl, h₁, le_rfl⟩
        refine' exIte (use2 (ev p) gt ((opens_made k).spec E β π p ts)) (fun o => ?x₅) fun _ => quiet _ _ _ (ev s)
        case x₅ =>
          have lt : ∀ τ ∈ ts, τ < 32 := fun τ e => image_lt hp (o.2.2 τ e)
          have few := few_tries o.2.1 lt
          have short := ha.2.2.2.2.2.2.2 (by simp [e'])
          have gt' := gt.as (e' := ts) (r' := tries) fun _ q => ⟨q.le few, lt⟩
          have gt'' := gt'.as (e' := ts) (r' := many (sized 9) 32) fun _ q => q.1
          have g₀ := use2 ((ev s).two (ev c)) (ev_three (ev a) (ev p) gt') (s := state β n) (by
            rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
            exact (waveOpened_made k).spec E β π n s c a p ts _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ e e')
          have g₁ := ev_pair (ev a.party) (ev_pair (ev a.transcript.task) ((Ev.wantCode (E := E)
            (v := pair (pair (pair (pair wc (pair wt (pair wm (num 0)))) ws) wa) wp) (e := ts.length)).upto (N := 32) few))
          refine' exMap (exUse2 (g₀.two (ev a.party)) (ev_three (use2 (ev a.transcript) (use2 gt' (ev msg) fun _ _ =>
            (opening_made G false).spec E β ts msg _ _ (by omega)) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ (by omega)) (ev a.own)
            (((evTag 2).two (ev_three (ev p) gt' (ev msg))).as (e' := Start.signing p ts msg) (r' := start β a.transcript.task) ?x₆)) ?x₇
            (s := _root_.Cost.both said (state β (n + 4)))) fun z => ev_pair (ev_pair (ev z.a.1) ((g₁.inRound.two evEnd).as ?x₈)) (ev z.a.2)
          case x₆ => rintro _ ⟨_, _, rfl, rfl, _, _, _, rfl, q⟩; exact ⟨_, _, _, rfl, q⟩
          case x₇ =>
            rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
            exact exLe ((begin_made k C).spec E β π δ Q R J Y N hk n (opened s c a p ts) _ _ _ _ _ _ _ _ _ hn p₀ p₁ p₂ p₃ p₄ ha.1.1
              (by simp [Start.span]; omega) nofun) (by rw [Start.opens, one_mul])
          case x₈ => rintro _ ⟨_, _, rfl, q, rfl⟩; exact many.cons (k := 0) q (many_nil.2 rfl)
    case x₂ => exact billed β π N.f N.B 0 0 L.large.2.1 (by decide +kernel),
  Sized.out.trans (by simp only [sizes, sizes', Codes.size]; omega)⟩
end MoulinHelped.Adaptive.Code
