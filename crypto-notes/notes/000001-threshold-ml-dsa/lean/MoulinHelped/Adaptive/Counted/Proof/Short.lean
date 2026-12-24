import MoulinHelped.Adaptive.Counted.Proof.Code.GameLate
import MoulinHelped.Adaptive.Counted.Proof.ShortStep
/-! # The code for the moves of a phase of four rounds -/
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
variable {G : Setup} {k : Kit G} (h : Rounding k)

include h in
theorem beginShort_made : Made (2 ^ 26 + 2 ^ 22 + 2 ^ 18) fun c => ∀ E β π [Lends E G k β π] δ φ [Bad] n (w : World G) l (s : State G) (j : Party G) d o x
    p ts m i ww wl ws wj wd wo wx wy, n + 4 < 2 ^ 299 → world β n w ww → beside β l wl → state β n s ws → cnt j wj → digest β d wd → Cost.both cnt keep o wo →
    vals x wx → (shortKind β G).starts d.task j (fastSigning d.task j p ts m) wy → j ∈ seats d.task → d.past.length ≤ 36 → d.past ≠ [] → s.runs.length = i →
    Cost.Ex E δ (notePort β φ) (pair (pair ww wl) (pair (tuple [ws, wj, wx]) (tuple [wd, wo, wy]))) (State.fastSettle (Stored.shortHooks w i) i x
      (fastSigning d.task j p ts m) { s with runs := s.runs ++ [⟨j, d, o, [], none, none⟩] } l) (Cost.both (Cost.both said (state β (n + 4))) (beside β)) c
      (531 * 2 ^ 38 + 414 * π + roundFee π φ + 2 ^ 10 * liftFee β φ) :=
  ⟨_, fun E β π _ δ φ _ n w l s j d o x p ts m i ww wl ws wj wd wo wx wy hn hw hl h₀ h₁ h₂ h₃ h₄ h₅ e₀ e₁ e₂ e₃ => by
    subst e₃
    have : Has _ s ws := ⟨h₀⟩; have : Has _ j wj := ⟨h₁⟩; have : Has _ d wd := ⟨h₂⟩; have : Has _ o wo := ⟨h₃⟩; have : Has _ x wx := ⟨h₄⟩
    have : Has _ _ wy := ⟨h₅⟩; have : Has (same (pair ww wl)) () (pair ww wl) := ⟨rfl⟩; have := h₀.1.1
    rw [tuple3, tuple3]
    refine' exLe (exUse2 ((Ev.want (e := ()) (r := same (pair ww wl))).two ((((ev_lates (ev s.runs) h₀.1.1).cnt (by omega)).two (ev x)).two evEnd))
      (((going.start (K := shortKind β G) (d := d) (j := j) (d.past.length + 6) (ev (fastSigning d.task j p ts m)) (short_within ..)
        (by omega) le_rfl (by omega) (calls_short _ _ _ _ _ (fun _ _ _ => trivial) fun _ _ _ _ => trivial)
          (Late.asks_le (Late.asks_more (by decide) (short_asks ..)) (by decide))).as fun _ => going.once).two
        (ev_state (s := { s with runs := s.runs ++ [⟨j, d, o, [], none, none⟩] }) (n := n + 1) (by simpa) (h₀.1.2.trans (by omega))
          (use2 (ev s.runs) (ev_running (K := lateKind β G) (rH := fun _ => Cost.both cnt keep) (rK := ready) (x := (⟨j, d, o, [], none, none⟩ : OnlineRun G)) e₀ nofun
            (ev j) (ev d) (ev o) evNone evNone (evNone.as fun _ q => ⟨q, nofun⟩)) fun _ _ p₀ p₁ => (latePush_made k).spec E β π _ _ _ _ p₀ p₁ (by omega))
          (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (state_flags (ev s)) ((ev s.fast).as fun _ q => q.push))) ?x₁) ?x₂
    case x₁ =>
      rintro _ _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨_, _, rfl, p₀, p₃⟩, rfl⟩ ⟨_, _, rfl, p₁, p₂⟩
      exact (briefs_made h).spec E β π δ φ (n + 4) (n + 1) w l _ _ _ _ ⟨j, d, o, [], none, none⟩ _ _ _ _ _ _ _ (by omega) hn (hw.mono (by omega)) hl p₀ p₃
        ⟨rfl, Nat.zero_le _⟩ p₁ p₂ ⟨by simp, rfl, rfl, rfl, rfl, h₀.2.2.2.2.2.2.2.free⟩ (List.length_pos_iff.2 e₂)
    case x₂ => generalize roundFee π φ = R; generalize liftFee β φ = F; omega, Sized.out.trans (by decide +kernel)⟩
theorem openFour_eq [Bad] {L} (η : Hooks G (StateT L (Stored.Over G))) (c ts msg x) (s : State G) (l : L) : State.openFour η c ts msg x s l =
    s.runs[c]?.elim (pure (((.quiet, []), s), l)) fun a => a.result.join.elim (pure (((.quiet, []), s), l)) fun p =>
      if Opens p ts ∧ a.party ∈ a.transcript.task.signers then (fun y => (((y.1.1, [(a.party, a.transcript.task, ts.length)]), y.1.2), y.2)) <$>
        State.fastSettle η s.runs.length x (fastSigning a.transcript.task a.party p ts msg) { opened s c a p ts with runs := (opened s c a p ts).runs ++
          [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩] } l
      else pure (((.quiet, []), s), l) := by
  rw [State.openFour]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some]
    rcases a.result with _ | _ | p <;> try rfl
    simp only [Option.join, Option.bind_some, id, Option.elim_some, Opens, and_assoc]
    split_ifs
    exacts [bind_pure_comp (m := Stored.Over G) .., rfl]
include h in
theorem shortOpen_made : Made (2 ^ 26 + 2 ^ 22 + 2 ^ 20) fun g => ∀ E β π [Lends E G k β π] δ φ [Bad] n (w : World G) l c ts msg x (s : State G)
    ww wl wc wt wm wx ws, n + 4 < 2 ^ 299 → world β n w ww → beside β l wl → cnt c wc → many (sized 9) β ts wt → sized β msg wm → vals x wx → state β n s ws →
    Cost.Ex E δ (notePort β φ) (pair (pair ww wl) (pair (tuple [wc, wt, wm, wx]) ws)) (State.openFour (Stored.shortHooks w s.runs.length) c ts msg x s l)
      (Cost.both (Cost.both (Cost.both said (many opener 1)) (state β (n + 4))) (beside β)) g (542 * 2 ^ 38 + 1602 * π + 2 ^ 10 * liftFee β φ + roundFee π φ) :=
  ⟨_, fun E β π L δ φ _ n w l c ts msg x s ww wl wc wt wm wx ws hn hw hl h₀ h₁ h₂ hx h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ msg wm := ⟨h₂⟩; have : Has _ x wx := ⟨hx⟩; have : Has _ s ws := ⟨h₃⟩; have : Has _ l wl := ⟨hl⟩
    have : Has (same (pair ww wl)) () (pair ww wl) := ⟨rfl⟩; have := L.large
    have quiet : ∀ v c m c' m', Ev E v s (state β n) c m → Ev E v l (beside β) c' m' → Cost.Ex E δ (notePort (G := G) β φ) v
        (pure ((((Response.quiet : Response G), []), s), l)) (Cost.both (Cost.both (Cost.both said (many (opener (G := G)) 1)) (state β (n + 4))) (beside β)) _ _ :=
      fun v c m c' m' g g' => exPure (ev_pair (ev_pair (ev_pair ev_quiet (evEnd.as fun _ q => many_nil.2 q)) (g.as fun _ q => state.mono (n := n) q (by omega))) g')
    change Cost.Ex E δ _ (pair (pair ww wl) (pair (pair wc (pair wt (pair wm (pair wx (num 0))))) ws)) _ _ _ _
    rw [openFour_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ _ _ (ev s) (ev l)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (Ev.caseOption (r := maybe pool) Option.join ((ev a.result).as fun _ q => q.1) evNone fun z => ev_snd z.ok)
        (quiet _ _ _ _ _ (ev s) (ev l)) fun p wp e' hp => ?x₃
      case x₃ =>
        have : Has _ p wp := ⟨hp⟩
        have gt : Ev E (pair (pair (pair (pair ww wl) (pair (pair wc (pair wt (pair wm (pair wx (num 0))))) ws)) wa) wp) ts (many (sized 9) β)
          (.comp (placeCode 1) (.comp .fst (.comp .snd (.comp .fst .fst)))) 11 := ⟨_, _, rfl, h₁, le_rfl⟩
        refine' exIte ((use2 (ev p) gt ((opens_made k).spec E β π p ts)).andThen fun _ => ev (a.party ∈ a.transcript.task.signers)) (fun o => ?x₅)
          fun _ => quiet _ _ _ _ _ (ev s) (ev l)
        case x₅ =>
          have lt : ∀ τ ∈ ts, τ < 32 := fun τ e => image_lt hp (o.1.2.2 τ e)
          have few := few_tries o.1.2.1 lt
          have short := ha.2.2.2.2.2.2.2 (by simp [e'])
          have gt' := gt.as (e' := ts) (r' := tries) fun _ q => ⟨q.le few, lt⟩
          have gt'' := gt'.as (e' := ts) (r' := many (sized 9) 32) fun _ q => q.1
          have g₂ := use2 ((ev s).two (ev c)) (ev_three (ev a) (ev p) gt') (s := state β n) (by
            rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
            exact (waveOpened_made k).spec E β π n s c a p ts _ _ _ _ _ p₀ p₁ p₂ p₃ p₄ e e')
          have g₁ := ev_pair (ev a.party) (ev_pair (ev a.transcript.task) ((Ev.wantCode (E := E)
            (v := pair (pair (pair (pair ww wl) (pair (pair wc (pair wt (pair wm (pair wx (num 0))))) ws)) wa) wp) (e := ts.length)).upto (N := 32) few))
          refine' exMap (exUse2 (Ev.want (e := ()) (r := same (pair ww wl))) ((ev_three g₂ (ev a.party) (ev x)).two (ev_three (use2 (ev a.transcript)
            (use2 gt' (ev msg) fun _ _ => (opening_made G true).spec E β ts msg _ _ (by omega)) fun _ _ p₀ p₁ =>
              (longer_made G).spec E β _ _ _ _ p₀ p₁ (by omega)) (ev a.own) (ev_three (ev p) gt' (ev msg)))) ?x₇
            (s := Cost.both (Cost.both said (state β (n + 4))) (beside β))) fun z =>
              have := ev_first (E := E) (v := pair (pair (pair (pair ww wl) (pair (pair wc (pair wt (pair wm (pair wx (num 0))))) ws)) wa) wp) z.ok
              ev_pair (ev_pair (ev_pair (ev z.a.1.1) ((g₁.inRound.two evEnd).as ?x₈)) (ev z.a.1.2)) (ev_second z.ok)
          case x₇ =>
            rintro _ _ rfl ⟨_, _, rfl, ⟨_, _, _, rfl, p₀, p₁, p₅⟩, _, _, _, rfl, p₂, p₃, _, _, _, rfl, p₄⟩
            exact (beginShort_made h).spec E β π δ φ n w l (opened s c a p ts) _ _ _ _ p ts msg _ _ _ _ _ _ _ _ _ hn hw hl p₀ p₁ p₂ p₃ p₅
              ⟨p, ts, msg, _, _, _, rfl, rfl, p₄⟩ ha.1.1 (by simp; omega) nofun List.length_set
          case x₈ => rintro _ ⟨_, _, rfl, q, rfl⟩; exact many.cons (k := 0) q (many_nil.2 rfl)
    case x₂ => generalize roundFee π φ = R; generalize liftFee β φ = F; exact billed β π F R 0 0 L.large.2.1 (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
theorem fastNext_eq [Bad] {L} (η : Hooks G (StateT L (Stored.Over G))) (c r x) (s : State G) (l : L) : State.answer η (.fastNext c r x) s l =
    s.runs[c]?.elim (pure ((.quiet, s), l)) fun a => (paused s.runs s.fast.waits c).elim (pure ((.quiet, s), l)) fun y =>
      State.fastSettle η c x (y.2.2.1 r 0) (resumed s c a r) l := by
  rw [State.answer, paused]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> rfl
include h in
theorem shortOn_made : Made (2 ^ 26 + 2 ^ 22 + 2 ^ 20) fun g => ∀ E β π [Lends E G k β π] δ φ [Bad] n (w : World G) l c r x (s : State G)
    ww wl wc wr wx ws, n + 4 < 2 ^ 299 → world β n w ww → beside β l wl → cnt c wc → common β r wr → vals x wx → state β n s ws →
    Cost.Ex E δ (notePort β φ) (pair (pair ww wl) (pair (tuple [wc, wr, wx]) ws)) (State.answer (Stored.shortHooks w c) (.fastNext c r x) s l)
      (Cost.both (Cost.both said (state β (n + 4))) (beside β)) g (542 * 2 ^ 38 + 1602 * π + 2 ^ 10 * liftFee β φ + roundFee π φ) :=
  ⟨_, fun E β π L δ φ _ n w l c r x s ww wl wc wr wx ws hn hw hl h₀ h₁ h₂ h₃ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has _ x wx := ⟨h₂⟩; have : Has _ s ws := ⟨h₃⟩; have : Has _ l wl := ⟨hl⟩
    have : Has (same (pair ww wl)) () (pair ww wl) := ⟨rfl⟩; have := L.large
    have quiet : ∀ v c m c' m', Ev E v s (state β n) c m → Ev E v l (beside β) c' m' → Cost.Ex E δ (notePort (G := G) β φ) v
        (pure (((Response.quiet : Response G), s), l)) (Cost.both (Cost.both said (state β (n + 4))) (beside β)) _ _ :=
      fun v c m c' m' g g' => exPure (ev_pair (ev_pair ev_quiet (g.as fun _ q => state.mono (n := n) q (by omega))) g')
    rw [tuple3, fastNext_eq]
    refine' exLe (exSome (use2 (ev s.runs) (ev c) ((lateAt_made k).spec E β π _ s.runs c)) (quiet _ _ _ _ _ (ev s) (ev l)) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      refine' exSome (ev_paused (ev s.fast.waits) (ev c)) (quiet _ _ _ _ _ (ev s) (ev l))
        fun y wy e' hy => ?x₃
      case x₃ =>
        obtain ⟨g, e₀, rfl⟩ : ∃ g, s.fast.waits.lookup c = some g ∧ (a.transcript, a.party, g, a.log.length) = y := by
          simpa [paused, e, Option.bind_eq_some_iff] using e'
        obtain ⟨⟨z, hz⟩, hm, hm'⟩ := hy
        obtain ⟨a₀, q₀, q₁, q₂⟩ := h₃.2.2.2.2.2.2.2.1.1 c (by simp [e₀])
        obtain rfl := Option.some.inj (e.symm.trans q₀)
        have hy : Cost.both (going β (shortKind β G) a.transcript a.party 3) (upto 44) (.send z g, a.log.length) wy := ⟨hz, hm, hm'.trans hz.room.le⟩
        refine' exUse2 ((Ev.want (e := ()) (r := same (pair ww wl))).two (((ev c).two (ev x)).two (ev_second hy)))
          (((going.reply (ev_first hy) (ev r) (evEnd.as fun _ q => q ▸ sparse_zero vals_zero)).as fun _ => going.once).two
          (use2 ((ev s).two (ev c)) ((ev a).two (ev r)) (s := state β n) ?x₄)) ?x₅
        case x₄ =>
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (resumed_made k).spec E β π n s c a r _ _ _ _ p₀ p₁ p₂ p₃ e q₁ q₂ hz.room
        case x₅ =>
          rintro _ _ ⟨_, _, rfl, rfl, _, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, p₄⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (briefs_made h).spec E β π δ φ (n + 4) n w l _ c x _ { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } _ _ _ _ _ _ _
            (by omega) hn (hw.mono (by omega)) hl p₀ p₁ p₄ p₂ p₃ ⟨List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1, rfl, rfl, q₁, q₂, by
              rw [resumed, lookup_less, if_pos rfl]⟩ (Nat.lt_succ_of_le hm')
    case x₂ => generalize roundFee π φ = R; generalize liftFee β φ = F; exact billed β π F R 0 0 L.large.2.1 (by decide +kernel),
  Sized.out.trans (by decide +kernel)⟩
/-- The parts of the state that a move of four rounds does not change are put back. -/
theorem ev_relinked {E β n v c c₁ c₂ c₃ m m₁ m₂ m₃} {z : Stand G} {s o l} (g : Ev E v z (stand β n) c m)
    (g₁ : Ev E v s (@state G β (Bad.of z.fallen) (n + 4)) c₁ m₁) (g₂ : Ev E v o (many opener 1) c₂ m₂) (g₃ : Ev E v l (linkedBy β) c₃ m₃) :
    Ev E v { z with s := s, opened := z.opened ++ o, links := l } (stand β (n + 4)) (five (.comp (placeCode 0) c) c₁ (.comp (placeCode 2) c)
      (walk c₂ (.comp (placeCode 3) c) (.pair .snd (.comp .snd .fst))) c₃) (3 * m + m₁ + m₂ + m₃ + 80) :=
  (ev_stand (z := { z with s := s, opened := z.opened ++ o, links := l })
    ((stand_world g).as fun _ q => @world.mono G β _ (Bad.of z.fallen) _ _ _ q (by omega)) g₁ (g.place 2 fun _ q => q.2.2.1)
    ((g₂.revAppend (g.place (y := z.opened.reverse) 3 fun _ q => q.2.2.2.1)).as fun _ q => List.reverse_append ▸ q.le (q.1.trans (by omega))) g₃).le
      (by simp only [sizes]; omega)
include h in
theorem shorts : Shorts k := by
  refine' ⟨Cost.pick (tagLess 7) [.id, .id, .id, _, _] 0, fun E β π L δ φ n x ⟨z, y⟩ wx wz hn e hx hz => ?a, ?b⟩
  case a =>
    letI := Bad.of z.fallen
    have f : Ev E (pair wx wz) z (stand β n) _ _ := ev_first hz
    have f₀ := (stand_world f).two (ev_pair (stand_links f) (ev_second hz))
    have f₁ := (⟨_, _, rfl, rfl, le_rfl⟩ : Ev E (pair wx wz) () (same wx.snd) (.comp .snd .fst) 3).two (stand_state f)
    cases x with
    | fastSign c ts msg x =>
      obtain ⟨a, b, d, u, rfl, p₀, p₁, p₂, p₃⟩ := hx
      refine' exLe (exTagged 7 28 (by decide) (by decide) rfl rfl (exMap (exUse2 f₀ f₁
        (s := Cost.both (Cost.both (Cost.both said (many opener 1)) (state β (n + 4))) (beside β)) ?c) fun t =>
          have := ev_first (E := E) (v := pair (tuple [num 28, a, b, d, u]) wz) t.ok
          have := ev_second (E := E) (v := pair (tuple [num 28, a, b, d, u]) wz) t.ok
          have : Ev E (pair (pair (tuple [num 28, a, b, d, u]) wz) t.w) t.a.1.1 _ _ _ := ev _
          ev_pair (r := said) (ev t.a.1.1.1) (ev_pair (ev_relinked f.inRound (ev t.a.1.2) (ev t.a.1.1.2) (ev t.a.2.1)) (ev t.a.2.2)))) ?d
      case c =>
        rintro _ _ ⟨_, _, rfl, q₀, q₁⟩ ⟨_, _, rfl, rfl, q₂⟩
        exact (shortOpen_made h).spec E β π δ φ n z.w (z.links, y) c ts msg x z.s _ _ _ _ _ _ _ (by omega) q₀ q₁ p₀ p₁.1 p₂ p₃ q₂
      case d => rw [shortFee, liftFee]; generalize roundFee π φ = R; omega
    | fastNext c r x =>
      obtain ⟨a, b, u, rfl, p₀, p₁, p₂⟩ := hx
      refine' exLe (exTagged 7 29 (by decide) (by decide) rfl rfl (exMap (exUse2 f₀ f₁
        (s := Cost.both (Cost.both said (state β (n + 4))) (beside β)) ?e) fun t =>
          have := ev_first (E := E) (v := pair (tuple [num 29, a, b, u]) wz) t.ok
          have := ev_second (E := E) (v := pair (tuple [num 29, a, b, u]) wz) t.ok
          ev_pair (r := said) (ev t.a.1.1) (ev_pair ((ev_relinked (o := []) f.inRound (ev t.a.1.2) evNil (ev t.a.2.1)).as fun _ q => by
            simpa only [List.append_nil] using q) (ev t.a.2.2)))) ?f
      case e =>
        rintro _ _ ⟨_, _, rfl, q₀, q₁⟩ ⟨_, _, rfl, rfl, q₂⟩
        exact (shortOn_made h).spec E β π δ φ n z.w (z.links, y) c r x z.s _ _ _ _ _ _ (by omega) q₀ q₁ p₀ p₁ p₂ q₂
      case f => rw [shortFee, liftFee]; generalize roundFee π φ = R; omega
    | _ => cases e
  case b =>
    have : Sized (tagLess 7) 64 := ⟨by decide +kernel⟩
    exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code
