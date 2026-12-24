import MoulinHelped.Counted.Proof.Programs.GameSide
import MoulinHelped.Counted.Proof.Programs.GameWave
open Cost MoulinMajority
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
variable {G : Setup} {Q : Type} {R : Q → Type} {β : ℕ} (k : Kit G) (H W B F P : Code)

variable {k} in
def briefOn (c : ℕ) (a : OnlineRun G) (f : Outgoing G OutputShares) (g : Broadcast G → (Party G → Vals) → PostCommit G Unit) (y : Vals × State G) : Response G × State G :=
  (.sent { sum := y.1 }, { y.2 with runs := y.2.runs.set c { a with log := (f, { sum := y.1 }) :: a.log }, fast.waits := (c, g) :: y.2.fast.waits })
theorem briefOn_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] n i (c : ℕ) (a : OnlineRun G) f j o (y : Vals × State G) wc wa wf wp wy,
    cnt c wc → lateRun β a wa → sent a.transcript.task o f wf → going β (shortKind β G) a.transcript a.party i (.send f j) wp → _root_.Cost.both vals (state β n) y wy →
    Ready y.2 c a.transcript a.party a → Ev E (pair (tuple [wc, wa, wf]) (pair wp wy)) (briefOn c a f j y) (_root_.Cost.both said (state β n)) g (48 * 2 ^ 33 + π) :=
  ⟨_, fun E β π _ n i c a f j o ⟨y, s⟩ wc wa wf wp wy h₀ h₁ h₂ h₃ h₄ ⟨e, _, _, e₃, e₄, e₅⟩ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ a wa := ⟨h₁⟩; have : Has (same wf) () wf := ⟨rfl⟩; have : Has (same wp) () wp := ⟨rfl⟩
    rw [tuple3]
    have g₀ : Ev E (pair (pair wc (pair wa (pair wf (num 0)))) (pair wp wy)) y vals (.comp .fst (.comp .snd .snd)) 5 := ⟨_, _, rfl, h₄.1, le_rfl⟩
    have g₁ : Ev E (pair (pair wc (pair wa (pair wf (num 0)))) (pair wp wy)) s (state β n) (.comp .snd (.comp .snd .snd)) 5 := ⟨_, _, rfl, h₄.2, le_rfl⟩
    have g₂ := ev_summed (G := G) g₀ ev_vals0
    have g₃ : Ev E _ (f, ({ sum := y } : Message G)) (flown a.transcript.task) _ _ := (g₂.two ((Ev.want (e := ()) (r := same wf)).comp (c' := .snd) (m' := 1)
      (r' := same wf.snd) (e' := ()) fun _ q => ⟨_, _, rfl, by rw [q]; rfl, le_rfl⟩)).as (by
        rintro _ ⟨u, _, rfl, q, rfl⟩; obtain ⟨_, _, _, _, rfl, -, p⟩ := h₂; exact ⟨_, _, _, _, rfl, q, p⟩)
    let a' : OnlineRun G := { a with log := (f, { sum := y }) :: a.log }
    have lt := (List.getElem?_eq_some_iff.1 e).1
    have g₄ : Ev E (pair (pair wc (pair wa (pair wf (num 0)))) (pair wp wy)) ((c, j) :: s.fast.waits) (pauses β (s.runs.set c a')) _ _ := (table.put (f' := paused (s.runs.set c a') ((c, j) :: s.fast.waits))
      (f := paused s.runs s.fast.waits) ((ev s.fast.waits (r := pauses β s.runs)).as fun _ q => q.2) (ev c) ((Ev.want (e := ()) (r := same wp)).as (e' := (a.transcript, a.party, j)) fun _ q => ⟨f, q ▸ h₃.fly⟩).some
      (by simp [paused, lt, a']) fun z q => by simp only [paused, lookup_other q, List.getElem?_set_ne q.symm]).as fun _ q => ⟨fun z u => by
        by_cases g : z = c
        · subst g; exact ⟨a', List.getElem?_set_self lt, e₃, e₄⟩
        · rw [lookup_other g] at u; rw [List.getElem?_set_ne (Ne.symm g)]; exact h₄.2.2.2.2.2.2.2.2.1.1 z u, q⟩
    exact (ev_pair (Game.ev_sent g₂) (ev_state (s := { s with runs := s.runs.set c a', fast.waits := (c, j) :: s.fast.waits })
      (by simpa using h₄.2.1.1) h₄.2.1.2 (use3 (ev s.runs) (ev c) (ev_running (x := a') h₁.1.1 (by simp [a', e₃]) (ev a.party) (ev a.transcript) (ev a.own) g₃.some
        (evNone.as fun _ q => by simpa [waiting, a', e₃] using q) (ev a.result)) fun _ _ _ p₀ p₁ p₂ =>
        (lateSet_made k).spec E β π _ _ _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩) (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (ev s.attemptsSpent)
      (ev_sideHeld g₄ (ev (sideAt s.fast)) (ev_sideDrawn (x := s.fast) (h := ev s.fast)) (ev s.fast.extra)))).le (by omega), Sized.out.trans (by decide +kernel)⟩
def Briefs (i : ℕ) (c : Code) : Prop := ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
  Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ nP, Padded β E δ J η.pad P nP → ∀ n (s : State G) (x : ℕ) y p a wx wy wp ws, n + i < 2 ^ 299 →
  cnt x wx → vals y wy → going β (shortKind β G) a.transcript a.party i p wp → state β n s ws → Ready s x a.transcript a.party a →
  _root_.Cost.Ex E δ J (pair (pair wx wy) (pair wp ws)) (State.fastSettle η x y p s) (_root_.Cost.both said (state β (n + i))) c
                (9 * 2 ^ 38 + 142 * π + nP + i * (520 * 2 ^ 38 + 269 * π + 2 ^ 10 * f))
theorem brief_step (next : Code) : Made (2 ^ 21 + H.size + P.size + next.size) fun c =>
    ∀ i, (∀ j, i = j + 1 → Briefs k H W B F P j next) → Briefs k H W B F P i c :=
  ⟨_, fun i ih E β π _ δ Q R J ideal η first u f nW nB nF hk nP hP n s x y p a wx wy wp ws hn h₀ hy h₁ h₂ h₃ => by
    obtain ⟨e, -, -, e₃, e₄, e₅⟩ := id h₃
    have : Has _ x wx := ⟨h₀⟩; have : Has _ y wy := ⟨hy⟩; have : Has _ p wp := ⟨h₁⟩; have : Has _ s ws := ⟨h₂⟩
    refine' exLe (exKeep (ev_late (ev s.runs) (ev x) e) fun wa ha => ?a) ?b
    case a =>
      have : Has _ a wa := ⟨ha⟩
      have go : Ev E (pair (pair (pair wx wy) (pair wp ws)) wa) a.own (_root_.Cost.both cnt keep) _ _ := ev a.own
      refine' exFront (use3 (ev a) (ev p) (ev a.own.2) ((shortAt_made k).spec E β π a _ i _)) (fun b wb g hb => ?c) (fun _ g => ?d)
        (fun z g wz q hz => ?e) (n₃ := 2 ^ 20 + 48 * 2 ^ 33 + π + nP + i * (520 * 2 ^ 38 + 269 * π + 2 ^ 10 * f)) fun z g wz q hz => ?f
      case c => subst g; exact exPure (ev_pair ev_quiet ((ev s).as fun _ q => state.mono q (by omega)))
      case d => subst g; exact exPure (ev_pair ev_quiet ((ev s).as fun _ q => state.mono q (by omega)))
      case e =>
        subst q
        rw [State.fastSettle, e, Option.elim_some]
        refine' exMap (g := briefOn x a z g) (exUse2 (ev a) (ev_three (ev (PartySteps.send z g)) (ev y) (ev s))
          (s := fun y w => _root_.Cost.both vals (state β n) y w ∧ y.2.runs = s.runs ∧ y.2.fast.waits = s.fast.waits) ?g) fun t =>
          (use2 (ev_three (ev x) (ev a) (Ev.soFar (s := same wz) (e := ()) rfl)) ((ev (PartySteps.send z g)).two (ev_snd t.ok.1)) (s := _root_.Cost.both said (state β n)) ?h).as
            fun _ q => ⟨q.1, q.2.mono (by omega)⟩
        case g =>
          rintro _ _ p₀ ⟨_, _, _, rfl, p₁, p₂, p₃⟩
          exact hP n (by omega) a z g i y s _ _ _ _ p₀ p₁ p₂ p₃
        case h =>
          rintro _ _ ⟨_, _, _, rfl, p₀, p₁, rfl⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (briefOn_made k).spec E β π n i x a z g a.own.2 t.a _ _ _ _ _ p₀ p₁ hz p₂ p₃ ⟨by rw [t.ok.2.1, e], rfl, rfl, e₃, e₄, by rw [t.ok.2.2, e₅]⟩
      case f =>
        subst q
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := let ⟨_, _, _, _, _, _, _, _, _, _, _, _, q⟩ := h₁; ⟨i - 1, by have := q.1; omega⟩
        have ok : (lateKind β G).ok z := let ⟨_, _, _, _, _, _, _, _, _, _, _, q, _⟩ := h₁; q.1
        rw [State.fastSettle, e, Option.elim_some]
        refine' exLe (exBind (hk.lift _ _ _ _ _ (exUse3 (ev s) (ev a) (ev_snd hz) fun _ _ _ p₀ p₁ p₂ =>
          (serve_made k).spec E β π δ f n s a z _ _ _ (by omega) p₀ p₁ p₂ ok)) fun t => ?h) ?i
        case h =>
          obtain ⟨⟨y', s'⟩, wt, ht⟩ := t
          obtain ⟨⟨o, q, q₀⟩, q₁, q₂⟩ := id ht
          obtain rfl : Answer.get z o = y' := q
          have g₀ : Ev E (pair (pair (pair (pair (pair wx wy) (pair wp ws)) wa) wz) wt) o answer (.comp .fst .snd) 3 := ⟨_, _, rfl, q₀, le_rfl⟩
          have g₁ : Ev E (pair (pair (pair (pair (pair wx wy) (pair wp ws)) wa) wz) wt) s' (state β (n + 1)) (.comp .snd .snd) 3 := ⟨_, _, rfl, q₁, le_rfl⟩
          exact (exUse2 ((ev x).two (ev y)) ((going.answer (K := shortKind β G) (ev (PartySteps.ask z g)) g₀).two g₁)
            fun _ _ ⟨_, _, e₀, p₀, p₃⟩ ⟨_, _, e', p₁, p₂⟩ => e₀ ▸ e' ▸ ih j rfl E β π δ Q R J ideal η first u f nW nB nF hk nP hP (n + 1) s' x y _ a
              _ _ _ _ (by omega) p₀ p₃ p₁ p₂ ⟨q₂.1 ▸ e, rfl, rfl, e₃, e₄, q₂.2 ▸ e₅⟩).mono (fun _ _ q => ⟨q.1, q.2.mono (by omega)⟩) le_rfl
        case i => rw [Nat.add_mul j 1, one_mul]; omega
    case b => omega, by
      have : Sized H H.size := ⟨le_rfl⟩; have : Sized P P.size := ⟨le_rfl⟩; have : Sized next next.size := ⟨le_rfl⟩
      exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
theorem briefs_made : Made (2 ^ 22 + 1 + 2 * H.size + 2 * P.size) (Briefs k H W B F P 1) :=
  have h₀ := brief_step k H W B F P (.num 0); have h₁ := brief_step k H W B F P h₀.code
  ⟨h₁.code, h₁.spec 1 fun j e₁ => h₀.spec j fun _ e₃ => by omega, by
    have := h₀.choose_spec.2; have := h₁.choose_spec.2
    simp only [Made.code, Code.size, sizes] at *; omega⟩

variable {k} in
theorem brief_eq (η : Hooks G (Prog Q R)) (c ts msg x) (s : State G) : State.answer η (.fastSign c ts msg x) s =
    s.runs[c]?.elim (pure (.quiet, s)) fun a => a.result.join.elim (pure (.quiet, s)) fun p => if Opens s a p ts ∧ a.party ∈ a.transcript.task.signers then
      State.fastSettle η (opened s c a p ts).runs.length x (fastSigning a.transcript.task a.party p ts msg) { opened s c a p ts with
        runs := (opened s c a p ts).runs ++ [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩] }
      else pure (.quiet, s) := by
  rw [State.answer]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some]
    rcases a.result with _ | _ | p <;> try rfl
    simp only [opened, List.length_set]; exact if_congr (by simp only [Opens, and_assoc]) rfl rfl
theorem beginShort_made : Made (2 ^ 22 + 2 ^ 18 + 2 * H.size + 2 * P.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ nP, Padded β E δ J η.pad P nP →
    ∀ n (s : State G) (j : Party G) d o x p ts m ws wj wd wo wx wy, n + 4 < 2 ^ 299 → state β n s ws → cnt j wj → digest β d wd → _root_.Cost.both cnt keep o wo →
    vals x wx → (shortKind β G).starts d.task j (fastSigning d.task j p ts m) wy → j ∈ seats d.task → d.past.length ≤ 36 →
    _root_.Cost.Ex E δ J (pair (tuple [ws, wj, wx]) (tuple [wd, wo, wy])) (State.fastSettle η s.runs.length x (fastSigning d.task j p ts m)
                  { s with runs := s.runs ++ [⟨j, d, o, [], none, none⟩] }) (_root_.Cost.both said (state β (n + 4))) c
                  (531 * 2 ^ 38 + 412 * π + nP + 2 ^ 10 * f) :=
  ⟨_, fun E β π _ δ Q R J ideal η first u f nW nB nF hk nP hP n s j d o x p ts m ws wj wd wo wx wy hn h₀ h₁ h₂ h₃ h₄ h₅ e₀ e₁ => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ j wj := ⟨h₁⟩; have : Has _ d wd := ⟨h₂⟩; have : Has _ o wo := ⟨h₃⟩; have : Has _ x wx := ⟨h₄⟩
    have : Has _ _ wy := ⟨h₅⟩; have := h₀.1.1
    rw [tuple3, tuple3]
    exact exLe (exUse2 (((ev_lates (ev s.runs) h₀.1.1).cnt (by omega)).two (ev x))
      (((going.start (K := shortKind β G) (d := d) (j := j) (d.past.length + 6) (ev (fastSigning d.task j p ts m)) (short_within ..)
        (by omega) le_rfl (by omega) (calls_short _ _ _ _ _ (fun _ _ _ => trivial) fun _ _ _ _ => trivial)
          (Late.asks_le (Late.asks_more (by decide) (short_asks ..)) (by decide))).as fun _ => going.once).two
        (ev_state (s := { s with runs := s.runs ++ [⟨j, d, o, [], none, none⟩] }) (n := n + 1) (by simpa) (h₀.1.2.trans (by omega))
          (use2 (ev s.runs) (ev_running (K := lateKind β G) (rH := fun _ => _root_.Cost.both cnt keep) (rK := ready) (x := (⟨j, d, o, [], none, none⟩ : OnlineRun G)) e₀ nofun
            (ev j) (ev d) (ev o) evNone evNone (evNone.as fun _ q => ⟨q, nofun⟩)) fun _ _ p₀ p₁ => (latePush_made k).spec E β π _ _ _ _ p₀ p₁ (by omega))
          (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (ev s.attemptsSpent) ((ev s.fast).as fun _ q => q.push)))
      fun _ _ ⟨_, _, e', p₀, p₃⟩ ⟨_, _, e, p₁, p₂⟩ => e' ▸ e ▸ ((briefs_made k H W B F P).spec E β π δ Q R J ideal η first u f nW nB nF hk nP hP (n + 1) _ _ _ _
        ⟨j, d, o, [], none, none⟩ _ _ _ _ (by omega) p₀ p₃ p₁ p₂ ⟨by simp, rfl, rfl, rfl, rfl, h₀.2.2.2.2.2.2.2.free⟩).mono
          (r₁ := _root_.Cost.both said (state β (n + 4))) (fun _ _ q => ⟨q.1, q.2.mono (by omega)⟩) le_rfl) (by omega),
  Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
theorem shortOpen_made : Made (2 ^ 22 + 2 ^ 20 + 2 * H.size + 2 * P.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ nP, Padded β E δ J η.pad P nP → ∀ n c ts msg x (s : State G) wc wt wm wx ws, n + 4 < 2 ^ 299 →
    cnt c wc → many (sized 9) β ts wt → sized β msg wm → vals x wx → state β n s ws →
    _root_.Cost.Ex E δ J (pair (tuple [wc, wt, wm, wx]) ws) (State.answer η (.fastSign c ts msg x) s) (_root_.Cost.both (waved ts) (state β (n + 4))) g
                  (542 * 2 ^ 38 + 1602 * π + 2 ^ 10 * f + nP) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk nP hP n c ts msg x s wc wt wm wx ws hn h₀ h₁ h₂ hx h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ msg wm := ⟨h₂⟩; have : Has _ x wx := ⟨hx⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large; have := L.caps
    have quiet : ∀ v c m, Ev E v s (state β n) c m → _root_.Cost.Ex E δ J v (pure ((Response.quiet : Response G), s)) (_root_.Cost.both (waved ts) (state β (n + 4))) _ _ :=
      fun v c m h => exPure (ev_pair (ev_quiet.as fun _ q => ⟨q, nofun⟩) (h.as fun _ q => state.mono (n := n) q (by omega)))
    change _root_.Cost.Ex E δ J (pair (pair wc (pair wt (pair wm (pair wx (num 0))))) ws) _ _ _ _
    rw [brief_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ (ev s)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (Ev.caseOption (r := maybe pool) Option.join ((ev a.result).as fun _ q => q.1) evNone fun z => ev_snd z.ok)
        (quiet _ _ _ (ev s)) fun p wp e' hp => ?x₃
      case x₃ =>
        have : Has _ p wp := ⟨hp⟩
        have gt : Ev E (pair (pair (pair (pair wc (pair wt (pair wm (pair wx (num 0))))) ws) wa) wp) () (same wt)
          (.comp (placeCode 1) (.comp .fst (.comp .fst .fst))) 9 := ⟨_, _, rfl, rfl, le_rfl⟩
        refine' exIte ((use2 ((ev s).two (ev a)) ((ev p).two gt) ?x₄).andThen fun _ => ev (a.party ∈ a.transcript.task.signers)) (fun o => ?x₅)
          fun _ => quiet _ _ _ (ev s)
        case x₄ =>
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, rfl⟩
          exact (opens_made k).spec E β π n s a p ts _ _ _ _ p₀ p₁ p₂ h₁
        case x₅ =>
          have lt : ∀ τ ∈ ts, τ < 32 := fun τ e => image_lt hp (o.1.2.2.1 τ e)
          have few := few_tries o.1.2.1 lt
          have short := ha.2.2.2.2.2.2.2 (by simp [e'])
          have gt' := gt.as (e' := ts) (r' := tries) fun _ q => q ▸ ⟨h₁.le few, lt⟩
          have g₂ := use2 ((ev s).two (ev c)) (ev_three (ev a) (ev p) gt') (s := state β n) (by
            rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
            exact (waveOpened_made k).spec E β π n s c a p ts _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ e e' o.1)
          refine' (exUse2 (ev_three g₂ (ev a.party) (ev x)) (ev_three (use2 (ev a.transcript) (use2 gt' (ev msg) fun _ _ =>
            (opening_made G true).spec E β ts msg _ _ (by omega)) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ (by omega)) (ev a.own)
            (ev_three (ev p) gt' (ev msg))) ?x₇ (s := _root_.Cost.both said (state β (n + 4)))).mono (fun _ _ q => ⟨⟨q.1, fun _ _ => ⟨few, lt⟩⟩, q.2⟩) le_rfl
          case x₇ =>
            rintro _ _ ⟨_, _, _, rfl, p₀, p₁, p₅⟩ ⟨_, _, _, rfl, p₂, p₃, _, _, _, rfl, p₄⟩
            exact (beginShort_made k H W B F P).spec E β π δ Q R J ideal η first u f nW nB nF hk nP hP n _ _ _ _ _ p ts msg _ _ _ _ _ _ hn p₀ p₁ p₂ p₃ p₅
              ⟨p, ts, msg, _, _, _, rfl, rfl, p₄⟩ ha.1.1 (by simp; omega)
    case x₂ => exact billed β π f nP nW G.n L.large.2.1 (by decide +kernel),
  Sized.out.trans (by simp only [sizes, sizes']; omega)⟩

theorem lookup_less {γ : Type} (c z : ℕ) : ∀ l : List (ℕ × γ), (l.filter (·.1 ≠ c)).lookup z = if z = c then none else l.lookup z
  | [] => by simp
  | (a, b) :: l => by
    have := lookup_less c z l
    by_cases e : a = c
    · subst e; rw [List.filter_cons_of_neg (by simp), this]; split_ifs with g; exacts [rfl, (lookup_other g).symm]
    · rw [List.filter_cons_of_pos (by simpa using e)]
      by_cases e' : z = a
      · subst e'; simp [e]
      · rw [lookup_other e', lookup_other e', this]
variable {k} in
def resumed (s : State G) (c : ℕ) (a : OnlineRun G) (r : Broadcast G) : State G :=
  { s with runs := s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := s.fast.waits.filter (·.1 ≠ c) }
variable {k} in
theorem onward_eq (η : Hooks G (Prog Q R)) (c r x) (s : State G) : State.answer η (.fastNext c r x) s =
    s.runs[c]?.elim (pure (.quiet, s)) fun a => (paused s.runs s.fast.waits c).elim (pure (.quiet, s)) fun y =>
      State.fastSettle η c x (y.2.2 r 0) (resumed s c a r) := by
  rw [State.answer, paused]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> rfl
theorem resumed_made : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] n (s : State G) c a r ws wc wa wr, state β n s ws → cnt c wc →
    lateRun β a wa → common β r wr → s.runs[c]? = some a → a.wait = none → a.result.join = none → a.transcript.past.length < 44 →
    Ev E (pair (pair ws wc) (pair wa wr)) (resumed s c a r) (state β n) g (10 * 2 ^ 38 + π) :=
  ⟨_, fun E β π _ n s c a r ws wc wa wr h₀ h₁ h₂ h₃ e e₁ e₂ e₃ => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ c wc := ⟨h₁⟩; have : Has _ a wa := ⟨h₂⟩; have : Has _ r wr := ⟨h₃⟩
    let a' : OnlineRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    have g : Ev E (pair (pair ws wc) (pair wa wr)) (s.fast.waits.filter (·.1 ≠ c)) (pauses β (s.runs.set c a')) _ _ :=
      (table.put (f' := paused (s.runs.set c a') (s.fast.waits.filter (·.1 ≠ c))) ((ev s.fast.waits).as fun _ q => q.2) (ev c) evNone
        (by rw [paused, lookup_less, if_pos rfl]; rfl) fun z q => by rw [paused, paused, lookup_less, if_neg q, List.getElem?_set_ne q.symm]).as
        fun _ q => ⟨fun z u => by
          rw [lookup_less] at u; split_ifs at u with g
          · cases u
          · rw [List.getElem?_set_ne (Ne.symm g)]; exact h₀.2.2.2.2.2.2.2.1.1 z u, q⟩
    exact (ev_state (s := resumed s c a r) (by simpa [resumed] using h₀.1.1) h₀.1.2 (use3 (ev s.runs) (ev c) (ev_running (x := a') h₂.1.1
      (by simp [a', e₁]) (ev a.party) (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ e₃) (ev a.own) (ev a.log.head?)
      (evNone.as fun _ q => by simpa [waiting, a', e₁] using q) ((ev a.result).as fun _ q => ⟨q.1, by simp [a', e₂]⟩)) fun _ _ _ p₀ p₁ p₂ =>
        (lateSet_made k).spec E β π _ _ _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩) (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (ev s.attemptsSpent)
      (ev_sideHeld g (ev (sideAt s.fast)) (ev_sideDrawn (x := s.fast) (h := ev s.fast)) (ev s.fast.extra))).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem shortOn_made : Made (2 ^ 22 + 2 ^ 20 + 2 * H.size + 2 * P.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ nP, Padded β E δ J η.pad P nP → ∀ n c r x (s : State G) wc wr wx ws, n + 4 < 2 ^ 299 →
    cnt c wc → common β r wr → vals x wx → state β n s ws →
    _root_.Cost.Ex E δ J (pair (tuple [wc, wr, wx]) ws) (State.answer η (.fastNext c r x) s) (_root_.Cost.both said (state β (n + 4))) g
                  (542 * 2 ^ 38 + 1602 * π + 2 ^ 10 * f + nP) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk nP hP n c r x s wc wr wx ws hn h₀ h₁ h₂ h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has _ x wx := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have := L.large
    have quiet : ∀ v c m, Ev E v s (state β n) c m → _root_.Cost.Ex E δ J v (pure ((Response.quiet : Response G), s)) (_root_.Cost.both said (state β (n + 4))) _ _ :=
      fun v c m h => exPure (ev_pair ev_quiet (h.as fun _ q => state.mono (n := n) q (by omega)))
    rw [tuple3, onward_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ (ev s)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (table.get (f := paused s.runs s.fast.waits) ((ev s.fast.waits).as fun _ q => q.2) (ev c)) (quiet _ _ _ (ev s)) fun y wy e' hy => ?x₃
      case x₃ =>
        obtain ⟨g, e₀, rfl⟩ : ∃ g, s.fast.waits.lookup c = some g ∧ (a.transcript, a.party, g) = y := by
          simpa [paused, e, Option.bind_eq_some_iff] using e'
        obtain ⟨z, hz⟩ := hy
        obtain ⟨a₀, q₀, q₁, q₂⟩ := h₃.2.2.2.2.2.2.2.1.1 c (by simp [e₀])
        obtain rfl := Option.some.inj (e.symm.trans q₀)
        refine' (exUse2 ((ev c).two (ev x)) (((going.reply (ev_snd hz) (ev r) (evEnd.as fun _ q => q ▸ sparse_zero vals_zero)).as fun _ => going.once).two
          (use2 ((ev s).two (ev c)) ((ev a).two (ev r)) (s := state β n) ?x₄)) ?x₅ (s := _root_.Cost.both said (state β (n + 1)))).mono
          (fun _ _ q => ⟨q.1, q.2.mono (by omega)⟩) le_rfl
        case x₄ =>
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (resumed_made k).spec E β π n s c a r _ _ _ _ p₀ p₁ p₂ p₃ e q₁ q₂ hz.room
        case x₅ =>
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (briefs_made k H W B F P).spec E β π δ Q R J ideal η first u f nW nB nF hk nP hP n _ c x _ { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
            _ _ _ _ (by omega) p₀ p₁ p₂ p₃ ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, rfl, rfl, q₁, q₂, by
              rw [resumed, lookup_less, if_pos rfl]⟩
    case x₂ => exact billed β π f nP nW G.n L.large.2.1 (by decide +kernel),
  Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
end MoulinHelped.Counted.Programs
