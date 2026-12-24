import MoulinHelped.Counted.Proof.Programs.GameEnter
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
open MoulinHelped.Counted.Programs.Game MoulinHelped.Counted.Programs.Safe MoulinHelped.Safe
variable {G : Setup} {Q : Type} {R : Q → Type} {β : ℕ} (k : Kit G) (H W B F : Code)

theorem opening_made (G : Setup) (b : Bool) : Made (2 ^ 10) fun c => ∀ E β ts msg u w, 2 ≤ β → tries ts u → sized β msg w →
    Ev E (pair u w) ({ request := (ts, msg), fast := b } : Broadcast G) (common β) c (2 ^ 10) :=
  ⟨.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (.pair (.num 0) (six (quote (code (0 : Dig))) (.num 0) (.num 0) .id (.pair (.num 1) (.num 0)) (.num b.toNat))))),
    fun E β ts msg u w e h h' => by
    obtain ⟨_, _, _, _, _, _, _, _, _, g, p₀, p₁, p₂, p₃, p₄, p₅, p₆, -, p₇⟩ := common_blank (G := G) e
    simp only [blankCommon, tuple, List.foldr, Val.pair.injEq, and_true] at g
    obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, -, rfl, -⟩ := g
    have q := code_of_many h.1
    refine ⟨tuple [num 0, num 0, num 0, num 0, code (0 : Dig), num 0, num 0, pair u w, pair (num 1) (num 0), num b.toNat], 9 + (code (0 : Dig)).size + 14 + b.toNat.size, ?_,
      ⟨_, _, _, _, _, _, _, _, _, rfl, p₀, p₁, p₂, p₃, rfl, p₅, p₆, ⟨⟨by rw [q.1, h'.1]; rfl, ?_⟩, h.1.1, h.2, h'.1 ▸ h'.2⟩, p₇⟩,
      by cases b <;> decide +kernel⟩
    · simp only [run, run_quote]; exact congrArg Prog.ret (Prod.ext rfl (by simp only [sizes]; omega))
    · have := h.1.1; have := h'.2; have := q.2; simp only [Val.size]; omega,
  by simp only [Code.size, size_quote]; cases b <;> decide +kernel⟩
def Opens (s : State G) (a : OnlineRun G) (p : ReadyBatch) (ts : List ℕ) : Prop :=
  ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, p.image τ ≠ none) ∧ s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts
theorem few_tries {ts : List ℕ} (h : ts.Pairwise (· < ·)) (e : ∀ τ ∈ ts, τ < 32) : ts.length ≤ 32 := by
  rw [← List.toFinset_card_of_nodup (h.imp ne_of_lt)]
  exact (card_le_card (t := range 32) fun x g => by simpa using e x (by simpa using g)).trans (by simp)
theorem image_lt {p : ReadyBatch} {w τ} (h : pool p w) (e : p.image τ ≠ none) : τ < 32 :=
  let ⟨_, _, _, _, _, _, _, _, _, g⟩ := h; not_le.1 fun u => e (g τ u)
theorem ev_image {E v c m} {p : ReadyBatch} (h : Ev E v p pool c m) : Ev E v p.image (table (maybe vecQ)) (.comp (placeCode 3) c) (m + 8) :=
  h.place 3 fun _ ⟨_, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
theorem opens_made : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] n (s : State G) a p ts ws wa wp wt, state β n s ws → lateRun β a wa →
    pool p wp → many (sized 9) β ts wt → Ev E (pair (pair ws wa) (pair wp wt)) (Opens s a p ts) (sized 2) c (2 ^ 24 + 672 * π) :=
  ⟨_, fun E β π L n s a p ts ws wa wp wt h₀ h₁ h₂ h₃ => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has _ p wp := ⟨h₂⟩; have := L.large
    have g : Ev E (pair (pair ws wa) (pair wp wt)) ts (many (sized 9) β) (.comp .snd .snd) 3 := ⟨_, _, rfl, h₃, le_rfl⟩
    have g₀ : Ev E (pair (pair ws wa) (pair wp wt)) (ts.drop 32 = []) (sized 2) _ _ := ev _
    clear g
    refine' ((g₀.andThen (p' := Opens s a p ts) fun e => ?x₁).test ?x₂).le ?x₃
    case x₁ =>
      have : Has (many (sized 9) 32) ts wt := ⟨h₃.le (by simpa using e)⟩
      have : ∀ w, Ev E (pair (pair (pair ws wa) (pair wp wt)) w) p.image (table (maybe vecQ)) _ _ := fun w => ev_image (ev p)
      unfold Opens
      exact Ev.want (r := sized 2)
    case x₂ => exact and_iff_right_of_imp fun u => by simpa using few_tries u.2.1 fun τ e => image_lt h₂ (u.2.2.1 τ e)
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
  { s with attemptsSpent := s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0), runs := s.runs.set c { a with result := some (some (leftOf p ts)) } }
theorem waveOpened_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] n (s : State G) c a p ts ws wc wa wp wt, state β n s ws → cnt c wc →
    lateRun β a wa → pool p wp → tries ts wt → s.runs[c]? = some a → a.result.join = some p → Opens s a p ts →
    Ev E (pair (pair ws wc) (tuple [wa, wp, wt])) (opened s c a p ts) (state β n) g (48 * 2 ^ 33 + 387 * π) :=
  ⟨_, fun E β π L n s c a p ts ws wc wa wp wt h₀ h₁ ha hp ht e e' o => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ c wc := ⟨h₁⟩; have : Has _ a wa := ⟨ha⟩; have : Has _ p wp := ⟨hp⟩; have : Has _ ts wt := ⟨ht.1⟩
    have := L.large; have := L.caps
    rw [tuple3]
    have g₀ := use3 (E := E) (v := pair (pair ws wc) (pair wa (pair wp (pair wt (num 0))))) (s := state β n) (ev s) (ev c)
      (ev_running (K := lateKind β G) (rH := fun _ => _root_.Cost.both cnt keep) (rK := ready) (x := { a with result := some (some (leftOf p ts)) }) ha.1.1
      (fun q => by have := (ha.1.2 q).2; rw [show a.result.join = none from this] at e'; cases e') (ev a.party) (ev a.transcript) (ev a.own) (ev a.log.head?)
      (ev (waiting a)) ((use2 (ev p) ((ev ts).as fun _ q => (⟨q, ht.2⟩ : tries ts _)) (leftOf_made.spec E p ts)).some.some.as
        fun _ q => ⟨q, fun _ => ha.2.2.2.2.2.2.2 (by simp [e'])⟩))
      fun _ _ _ p₀ p₁ p₂ => (setLate_made k).spec E β π n s c _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩ (h₀.2.2.2.2.2.2.2.busy e (.inr (by simp [e'])))
    have g₁ := (Ev.wantCode (E := E) (v := pair (pair ws wc) (pair wa (pair wp (pair wt (num 0)))))
      (e := s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0))).upto (N := 2 ^ 256) (o.2.2.2.trans (by omega))
    exact (g₀.keep fun wz hz => ev_state (s := opened s c a p ts) hz.1.1 hz.1.2 ((ev_snd hz).place 0 fun _ u => u.2.1) (ev s.tags) (ev s.stored)
      (ev s.reports) (ev s.sessions) g₁.inRound ((ev_snd hz).place 6 fun _ u => u.2.2.2.2.2.2.2)).le (by simp only [sizes, sizes', wd_eq]; omega),
  Sized.out.trans (by decide +kernel)⟩
variable {k} in
theorem wave_eq (η : Hooks G (Prog Q R)) (c ts msg) (s : State G) : State.answer η (.sign c ts msg) s =
    s.runs[c]?.elim (pure (.quiet, s)) fun a => a.result.join.elim (pure (.quiet, s)) fun p => if Opens s a p ts then
      State.settle η (opened s c a p ts).runs.length ((Start.signing p ts msg).flow a.transcript.task a.party) { opened s c a p ts with
        runs := (opened s c a p ts).runs ++ [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩] }
      else pure (.quiet, s) := by
  rw [State.answer]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some]
    rcases a.result with _ | _ | p <;> try rfl
    simp only [opened, List.length_set]; exact if_congr Iff.rfl rfl rfl
theorem wave_made : Made (3 * 2 ^ 26 + 3 * H.size + 3 * B.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n c ts msg (s : State G) wc wt wm ws, n + 4 < 2 ^ 299 →
    cnt c wc → many (sized 9) β ts wt → sized β msg wm → state β n s ws →
    _root_.Cost.Ex E δ J (pair (tuple [wc, wt, wm]) ws) (State.answer η (.sign c ts msg) s) (_root_.Cost.both (waved ts) (state β (n + 4))) g
                  (4949 * 2 ^ 38 + 10477 * π + 2 ^ 10 * f + nB) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk n c ts msg s wc wt wm ws hn h₀ h₁ h₂ h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ msg wm := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large; have := L.caps
    have quiet : ∀ v c m, Ev E v s (state β n) c m → _root_.Cost.Ex E δ J v (pure ((Response.quiet : Response G), s)) (_root_.Cost.both (waved ts) (state β (n + 4))) _ _ :=
      fun v c m h => exPure (ev_pair (ev_quiet.as fun _ q => ⟨q, nofun⟩) (h.as fun _ q => state.mono (n := n) q (by omega)))
    rw [tuple3, wave_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ (ev s)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (Ev.caseOption (r := maybe pool) Option.join ((ev a.result).as fun _ q => q.1) evNone fun z => ev_snd z.ok)
        (quiet _ _ _ (ev s)) fun p wp e' hp => ?x₃
      case x₃ =>
        have : Has _ p wp := ⟨hp⟩
        have gt : Ev E (pair (pair (pair (pair wc (pair wt (pair wm (num 0)))) ws) wa) wp) () (same wt)
          (.comp (placeCode 1) (.comp .fst (.comp .fst .fst))) 9 := ⟨_, _, rfl, rfl, le_rfl⟩
        refine' exIte (use2 ((ev s).two (ev a)) ((ev p).two gt) ?x₄) (fun o => ?x₅) fun _ => quiet _ _ _ (ev s)
        case x₄ =>
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, rfl⟩
          exact (opens_made k).spec E β π n s a p ts _ _ _ _ p₀ p₁ p₂ h₁
        case x₅ =>
          have lt : ∀ τ ∈ ts, τ < 32 := fun τ e => image_lt hp (o.2.2.1 τ e)
          have few := few_tries o.2.1 lt
          have short := ha.2.2.2.2.2.2.2 (by simp [e'])
          have gt' := gt.as (e' := ts) (r' := tries) fun _ q => q ▸ ⟨h₁.le few, lt⟩
          have g₂ := use2 ((ev s).two (ev c)) (ev_three (ev a) (ev p) gt') (s := state β n) (by
            rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
            exact (waveOpened_made k).spec E β π n s c a p ts _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ e e' o)
          refine' (exUse2 (g₂.two (ev a.party)) (ev_three (use2 (ev a.transcript) (use2 gt' (ev msg) fun _ _ =>
            (opening_made G false).spec E β ts msg _ _ (by omega)) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ (by omega)) (ev a.own)
            (((evTag 2).two (ev_three (ev p) gt' (ev msg))).as (e' := Start.signing p ts msg) (r' := start β a.transcript.task) ?x₆)) ?x₇ (s := _root_.Cost.both said (state β (n + 4)))).mono
            (fun _ _ q => ⟨⟨q.1, fun _ _ => ⟨few, lt⟩⟩, q.2⟩) le_rfl
          case x₆ => rintro _ ⟨_, _, rfl, rfl, _, _, _, rfl, q⟩; exact ⟨_, _, _, rfl, q⟩
          case x₇ =>
            rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
            exact exLe ((begin_made k H W B F).spec E β π δ Q R J ideal η first u f nW nB nF hk n _ _ _ _ _ _ _ _ _ _ hn p₀ p₁ p₂ p₃ p₄ ha.1.1
              (by simp [Start.span]; omega) nofun) (by rw [Start.opens, one_mul])
    case x₂ => exact billed β π f nB nW G.n L.large.2.1 (by decide +kernel),
  Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
theorem look_made (G : Setup) : Made (2 ^ 10) fun g => ∀ E β n (s : State G) w, n < 2 ^ 299 → state β n s w →
    Ev E w (s.runs.map (·.log.head?.elim Step.other (·.1.step)), s.stored.map fun y => (y.1, y.2.1)) looked g (2 ^ 12 + 2 ^ 8) :=
  ⟨_, fun E β n s w hn h => by
    have : Has _ s w := ⟨h⟩
    obtain ⟨adds, tests, p₀, -, -, -, p₄, -⟩ := h.2.1; have := h.1.1; have := h.1.2
    have g : Ev E w () (same (place 0 w)) (placeCode 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g' : Ev E w () (same (place 2 w)) (placeCode 2) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₃ : Ev E w (s.stored.map fun y => (y.1, y.2.1)).head? (maybe (_root_.Cost.both cnt record)) _ _ :=
      (Ev.caseOption (·.map fun y : Party G × KeyInfo × MoulinMajority.Vals => (y.1, y.2.1)) (use2 (ev s.stored) (ev (0 : ℕ)) fun _ _ q q' =>
        (recAt_made G).spec E 1 s.stored 0 _ _ q q' (by omega)) evNone fun z => (ev (z.a.1, z.a.2.1)).some).as fun _ q => by
          rwa [List.head?_map, List.head?_eq_getElem?]
    refine (ev_five (part (x := ()) (r := same _) 0 rfl g) (part (x := ()) (r := same _) 4 rfl g) (part (x := ()) (r := same _) 0 rfl g') g₃ (part (x := ()) (r := same _) 1 rfl g') ?_).le
      (by decide +kernel)
    rintro _ _ _ _ _ rfl rfl rfl q rfl
    refine ⟨_, _, _, _, _, rfl, by rw [p₀, List.length_map]; exact cnt_of (by omega), fun i x e => ?_,
      by rw [h.2.2.2.1.1, List.length_map]; exact cnt_of (by omega), q, fun i y e => ?_⟩
    · have := p₄ i
      rw [Option.mem_def, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨a, e, rfl⟩ := e; simp only [e] at this; exact this
    · have := h.2.2.2.1.2.1 i
      rw [Option.mem_def, ← List.map_reverse, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨a, e, rfl⟩ := e; simp only [e] at this; exact ⟨this.2.1, this.2.2.1⟩, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs
