import MoulinHelped.Counted.Proof.Programs.GameHost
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
variable {G : Setup} {Q : Type} {R : Q → Type} (k : Kit G)

theorem via_self {α : Type} (p : Prog Q R α) : p.via call = p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
abbrev passOn : Code := .comp .ask .snd
variable {k} in
theorem hooked {E β π δ} [Lends E G k β π] {f : ℕ} {wide : Bool → X Vals} {u W nW pad}
    (h : ∀ b : Bool, Cost.Ex E δ (oraPort β f) (pair u (code b)) (wide b) vals W nW) :
    Hooked β E δ (oraPort β f) false (G := G) ⟨id, wide, fun _ _ => pure, pad⟩ (fun _ _ _ => pure 0) u passOn W (placeCode 2) (.num 0)
      (f + big β + 16) nW 5 fun _ => 1 where
  lift p v r c n e := by
    have := lift_via β (E := E) (δ := δ) (J := oraPort β f) (g := call) (H := passOn) (f := f + big β + 16) (fun t => Vias.of (fun _ _ g => by cases g.1) fun y w g =>
      ⟨_, Safe.asked (s := big β) (f := f) (ev_snd (r := same w) (x := ()) rfl) fun _ q => q ▸ ⟨g, (Sum.inl.inj g.1) ▸ g.2, le_rfl⟩,
        by change _ ≤ f + big β + 16; omega⟩) p v r c n e
    rwa [via_self] at this
  wide := h
  before n _ a x s wa wx ws _ _ e := exPure ⟨_, _, run_place 2 _, ⟨e, rfl, rfl⟩, le_rfl⟩
  first n _ z a κ _ _ _ _ _ _ := exPure ⟨_, _, rfl, fun _ _ => (get_zero _).symm ▸ keep_zero, le_rfl⟩

variable {k} in
def heardOn (c : ℕ) (r : Broadcast G) (p : Private G) (d : ℕ → Pair) (v : Vals) (w : World G) (s : State G) (a : PrepRun G) :
    Option (Response G ⊕ PreCommit G (PrepResult G)) → X (Response G × GameState G)
  | some (.inr y) => let n := a.transcript.past.length
    (fun r => (r.1.1, r.1.2, r.2)) <$> (w.settle (mode { realHooks with wideMask := fun _ => pure v } fun _ _ _ => pure 0) c
      { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := (⟨if n = 0 then p.named else a.own.1.named,
        a.transcript.task.receives n a.own.1.received p.received, ∅⟩, if n = 1 then d else a.own.2) } y).run s
  | o => pure ((o.bind (·.getLeft?)).getD .quiet, { w with runs := w.runs.set c { a with wait := none } }, s)
variable {k} in
theorem bareReply_eq [Fair G] (c r p d v) (w : World G) (s) : StepCall.answer (.reply c r p d v) (w, s) =
    w.runs[c]?.elim (pure (.quiet, w, s)) fun a => heardOn c r p d v w s a (takeBy a (fun _ _ => False) r p) := by
  rw [StepCall.answer]
  rcases w.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some, ← heard_eq]
    rcases a.heard r p with _ | _ | _ <;> rfl
theorem closed_made (G : Setup) : Made (2 ^ 10) fun g => ∀ E β n (z : World G) (c : ℕ) a wz wc wa, world β false n z wz → cnt c wc →
    earlyRun β a wa → z.runs[c]? = some a →
    Ev E (tuple [wz, wc, wa]) { z with runs := z.runs.set c { a with wait := none } } (world β false n) g (2 ^ 13) :=
  ⟨_, fun E β n z c a wz wc wa h₀ h₁ h₂ e => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ c wc := ⟨h₁⟩; have : Has _ a wa := ⟨h₂⟩
    rw [tuple3]
    exact (ev_world (z := { z with runs := z.runs.set c { a with wait := none } }) (fun q => absurd q Bool.false_ne_true) (by simpa using h₀.1.2.1) h₀.1.2.2
      (use3 (ev z.runs) (ev c) (ev_running (K := earlyKind G) (rH := holding) (rK := fun _ => any) (x := { a with wait := none }) h₂.1.1 nofun
        (ev a.party) (ev a.transcript) (ev a.own) (ev a.log.head?) evNone (ev a.result)) fun _ _ _ p₀ p₁ p₂ =>
        (earlySet_made G).spec E β _ _ _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl, rfl⟩) (ev z.tags) (ev z.tables) (ev z.committed)).le (by omega),
    Sized.out.trans (by decide +kernel)⟩
theorem heard_made : Made (2 ^ 28 + 2 ^ 21) fun g => ∀ E β π [Lends E G k β π] δ f n c r p d v (z : GameState G) wc wr wp wd wv wz, n < 2 ^ 298 →
    cnt c wc → common β r wr → privE p wp → diths d wd → vals v wv → wholly β false n z wz →
    Cost.Ex E δ (oraPort β f) (pair (tuple [wc, wr, wp, wd, wv]) wz) (StepCall.answer (.reply c r p d v) z) (Cost.both said (wholly β false (n + 4))) g
           (earlySteps + earlyBoxes * π + 3035 * 2 ^ 38 + 7592 * π) :=
  ⟨_, fun E β π L δ f n c r p d v ⟨z, s⟩ wc wr wp wd wv wz hn h₀ h₁ h₂ h₃ h₄ h₅ => by
    have : Has _ c wc := ⟨h₀⟩; have : Has _ r wr := ⟨h₁⟩; have : Has _ p wp := ⟨h₂⟩; have : Has _ d wd := ⟨h₃⟩; have : Has _ v wv := ⟨h₄⟩
    have := L.large
    have g₀ : Ev E (pair (tuple [wc, wr, wp, wd, wv]) wz) z (world β false n) (.comp .fst .snd) 3 := ⟨_, _, rfl, h₅.1, le_rfl⟩
    have g₁ : Ev E (pair (tuple [wc, wr, wp, wd, wv]) wz) s (state β n) (.comp .snd .snd) 3 := ⟨_, _, rfl, h₅.2, le_rfl⟩
    have up : ∀ y w, wholly (G := G) β false n y w → wholly β false (n + 4) y w := fun _ _ q => ⟨world.mono q.1 (by omega), state.mono q.2 (by omega)⟩
    change Cost.Ex E δ _ (pair (pair wc (pair wr (pair wp (pair wd (pair wv (num 0)))))) wz) _ _ _ _
    change Ev E (pair (pair wc (pair wr (pair wp (pair wd (pair wv (num 0)))))) wz) _ _ _ _ at g₀ g₁
    rw [bareReply_eq]
    refine' exLe (exSome (ev_earlyAt (ev z.runs) (ev c)) (exPure (ev_pair ev_quiet ((ev_pair g₀ g₁).as (up _)))) fun a wa e ha => ?x₁) ?x₂
    case x₁ =>
      have : Has _ a wa := ⟨ha⟩
      have shut := (ev_pair (use3 g₀.inRound (ev c) (ev a) fun _ _ _ p₀ p₁ p₂ => (closed_made G).spec E β n z c a _ _ _ p₀ p₁ p₂ e)
        (g₁.inRound (s := wa))).as (up _)
      refine' exKeep (use2 evEnd ((ev a).two ((ev r).two (ev p))) (s := took β (earlyKind G) a r) ?x₃) fun wy hy => ?x₄
      case x₃ =>
        rintro _ _ rfl ⟨_, _, rfl, p₀, _, _, rfl, p₁, p₂⟩
        exact (takingBy_made k (.num 0)).spec E β π _ _ _ _ _ _ _ _ _ a _ r p _ 1 _ _ _ p₀ p₁ (heeded_early p₀ p₂) fun _ _ _ _ _ => ev_false id
      case x₄ =>
        generalize takeBy a (fun _ _ => False) r p = o at hy
        refine' Ex.caseOption (r := fun y w => Cost.either said (going β (earlyKind G) ⟨a.transcript.task, r :: a.transcript.past⟩ a.party 3) y w ∧ a.transcript.past.length < 44)
          (heardOn c r p d v z s a) ((ev_snd hy).as fun _ q => by cases o; exacts [q.1, ⟨q.1.1, q.1.2, (q.2 rfl).1⟩])
          (exPure (ev_pair ev_quiet shut.inRound)) fun y => Ex.caseSum (fun x => heardOn c r p d v z s a (some x)) (ev_snd y.ok.1)
            (fun x => exPure (ev_pair (ev_snd x.ok) shut.inRound.inRound.inRound)) fun x => ?x₅
        case x₅ =>
          have gn : Ev E (pair (pair (pair (pair (pair (pair wc (pair wr (pair wp (pair wd (pair wv (num 0)))))) wz) wa) wy) y.w) x.w)
            a.transcript.past.length (upto 128) _ _ := ev _
          refine' exMap (r := Cost.both (Cost.both said (world β false (n + 1))) (state β (n + 4))) (exUse2 (ev v)
            (((g₀.two g₁).inRound.inRound.inRound.inRound).two (ev_three (ev c) (ev_running (K := earlyKind G) (rH := holding) (rK := fun _ => any)
              (x := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := (⟨if a.transcript.past.length = 0 then p.named else a.own.1.named,
                a.transcript.task.receives a.transcript.past.length a.own.1.received p.received, ∅⟩, if a.transcript.past.length = 1 then d else a.own.2) })
              ha.1.1 nofun (ev a.party) (use2 (ev a.transcript) (ev r) fun _ _ p₀ p₁ => (longer_made G).spec E β _ _ _ _ p₀ p₁ y.ok.2)
              ((ev_pair (evIte (ev (a.transcript.past.length = 0)) (fun _ => (ev p.named (r := fits (2 ^ 45) (table (maybe arcs)))).as
                (e' := p.named) (r' := atSeats a.transcript.task (maybe arcs)) fun _ q j _ => q.1 j) fun _ => ev_named (ev a))
                (ev_pair (ev_hands (ev a) (ev p))
                  (evIte (ev (a.transcript.past.length = 1)) (fun _ => ev d) fun _ => ev_dith (ev a)))).as fun _ => id)
              (ev a.log.head?) evNone (ev a.result)) (ev_snd x.ok)))
            (n := earlySteps + earlyBoxes * π + 169 * 2 ^ 38 + 700 * π + (2856 * 2 ^ 38 + 6632 * π + 1 + 5 + 1)) ?x₆) fun t => ?x₇
          case x₆ =>
            rintro _ _ q ⟨_, _, rfl, ⟨_, _, rfl, p₀, p₁⟩, _, _, _, rfl, p₂, p₃, p₄⟩
            exact exLe ((onward_made k passOn .fst (placeCode 2) (.num 0)).spec E β π δ _ _ _ false _ _ _ _ 1 5 _
              (hooked fun _ => exPure ⟨_, _, rfl, q, le_rfl⟩) n z s c _ _ _ _ _ _ _ (by omega) p₀ p₁ p₂ p₃ p₄ ⟨a, e, rfl, rfl⟩ fun q => absurd q Bool.false_ne_true)
              (Nat.add_le_add_left (by cases x.a <;> simp only [doneFee, Nat.zero_le, le_refl]) _)
          case x₇ =>
            exact (ev (t.a.1.1, t.a.1.2, t.a.2) (r := Cost.both said (Cost.both (world β false (n + 1)) (state β (n + 4))))).as
              fun _ q => ⟨q.1, world.mono q.2.1 (by omega), q.2.2⟩
    case x₂ => generalize earlyBoxes * π = X; exact billed β π X earlySteps f G.n L.large.2.1 (by decide +kernel),
  Sized.out.trans (by simp only [Code.size, placeCode]; decide +kernel)⟩

def bareLook : StepCall G → Bool | .move x => isLook x | _ => false
variable {k} in
theorem move_low {β w} {x : Move G} (h : moveCall β x w) (e : ¬ isShort x) (e' : ∀ c r, x ≠ .online (.peek c r)) : ∃ j ≤ 7, w.fst = num j := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first
    | exact absurd rfl e
    | exact absurd rfl (e' _ _)
    | exact ⟨_, by omega, h.1⟩
    | (obtain rfl : w = _ := h; exact ⟨_, by omega, rfl⟩)
    | (obtain ⟨_, rfl, -⟩ := h; exact ⟨_, by omega, rfl⟩)
    | (obtain ⟨_, _, _, rfl, -⟩ := h; exact ⟨_, by omega, rfl⟩)
omit k in
theorem not_short {β w i} {x : Move G} : bareCall β i (.move x) w → ¬ (x matches .reply ..) ∧ ¬ isShort x := fun h => by
  have := h.2; revert this; clear h; rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [isShort, shortCall]
variable {k} in
theorem next_bare [Fair G] (c r p) (z : GameState G) : StepCall.answer (.next c r p) z =
    (fun y => (y.1, z.1, y.2)) <$> nextBy realHooks (fun _ _ _ => False) c r p z.2 := by
  obtain ⟨w, s⟩ := z
  rw [StepCall.answer, nextBy]
  rcases s.runs[c]? with _ | a
  · rfl
  · simp only [Option.elim_some, ← heard_eq]
    cases a.heard r p <;> rfl
variable {k} in
theorem bare_reply {x : Move G} {z y w} (h : moveReply x (masked x z y) w) : bareReply false (.move x) y w := by
  cases x
  case abort c =>
    cases y <;> simp only [bareReply, moveReply, masked, said] at h ⊢
    · rw [h]; simp [tuple, Val.fst, Val.size]
    all_goals rw [h.1]; simp [Val.size, sizes, sizes']
  all_goals exact h
theorem moved_made : Made (2 ^ 30 + 2 ^ 28 + 2 ^ 23) fun g => ∀ E β π [Lends E G k β π] δ f n (x : Move G) z wx wz, n < 2 ^ 298 →
    moveCall β x wx → ¬ x.isOra → ¬ x matches .reply .. → ¬ isShort x → wholly β false n z wz →
    Cost.Ex E δ (oraPort β f) (pair wx wz) (StepCall.answer (.move x) z) (Cost.both (bareReply false (.move x)) (wholly β false (if isLook x then n else n + 4))) g
           (if isLook x then 2 ^ 13 + 4 else max lateSteps replySteps + max lateBoxes replyBoxes * π + 2 ^ 40 + 2 ^ 14 * π + 2 ^ 11 * f) :=
  ⟨.comp (host_made k passOn wide_made.code (placeCode 2) (.num 0) (.num 0)).code (.pair (.num 0) .id), fun E β π L δ f n x z wx wz hn h e e' e₂ hz => by
    have := L.large
    have g : run E (.pair (.num 0) .id) (pair wx wz) = pure (pair (num 0) (pair wx wz), 3) := rfl
    refine (((host_made k _ _ _ _ _).spec E β π δ _ _ _ false _ _ _ _ _ _ _ (hooked fun _ => wide_made.spec E _ _ δ _ _) 0 n x z wx wz (fun q => absurd q e₂) hn h e
      (fun _ => e') hz).after g).mono (fun y w q => ⟨bare_reply q.1, q.2⟩) ?_
    have g : drawFee (tableSteps + 2 ^ 32) x z.1 = 0 ∧ passFee (fun _ => 1 + 2 ^ 33 + 5 + (passSteps + passBoxes * π)) x z.1 = 0 := by
      cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl e'
    have := Nat.mul_le_mul_right π (le_max_left lateBoxes replyBoxes); have := Nat.mul_le_mul_right π (le_max_right lateBoxes replyBoxes)
    rw [big, g.1, g.2, if_neg e₂]; split_ifs <;> omega, by
    have := wide_made.choose_spec.2; have := (host_made k passOn wide_made.code (placeCode 2) (.num 0) (.num 0)).choose_spec.2
    simp only [Code.size, placeCode, Made.code, sizes] at *; omega⟩
theorem nextBare_made : Made (2 ^ 28) fun g => ∀ E β π [Lends E G k β π] δ f n c r p (z : GameState G) wc wr wp wz, n < 2 ^ 298 →
    cnt c wc → common β r wr → priv p wp → wholly β false n z wz →
    Cost.Ex E δ (oraPort β f) (pair (tuple [wc, wr, wp]) wz) (StepCall.answer (.next c r p) z) (Cost.both said (wholly β false (n + 4))) g
           (6879 * 2 ^ 38 + (12779 + 2 ^ 14) * π + 2 ^ 11 * f) :=
  ⟨_, fun E β π L δ f n c r p z wc wr wp wz hn p₀ p₁ p₂ hz => by
    have := L.large
    have g : run E (.pair .fst (.comp .snd .snd)) (pair (tuple [wc, wr, wp]) wz) = pure (pair (tuple [wc, wr, wp]) wz.snd, 5) := rfl
    rw [next_bare]
    exact exLe (exMap (((nextBy_made k passOn wide_made.code (placeCode 2) (.num 0) .id (.num 0)).spec E β π δ _ _ _ false _ _ (num 0) _ _ _ _
      (hooked fun _ => wide_made.spec E _ _ δ _ _) n _ c r p z.2 wc wr wp wz.snd (fun _ => any) 1 1 (by omega) p₀ p₁ p₂ hz.2
      (fun _ _ _ => ev_id trivial) fun _ _ _ _ _ _ _ _ => ev_false id).after g) fun y =>
      (⟨_, _, rfl, ⟨y.ok.1, world.mono hz.1 (by omega), y.ok.2⟩, le_rfl⟩ : Ev E _ _ _
        (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd))) 13)) (by rw [big]; omega),
  Sized.out.trans (by simp only [Code.size, placeCode]; decide +kernel)⟩
theorem shortBare_made : Made (2 ^ 24) fun g => ∀ E β π [Lends E G k β π] δ f n (x : OnlineMove G) (z : GameState G) wx wz, n < 2 ^ 298 →
    afterCall β x wx → shortCall x → wholly β false n z wz → Cost.Ex E δ (oraPort β f) (pair wx wz) ((fun r => (r.1, z.1, r.2)) <$> State.answer bared x z.2)
      (Cost.both (afterReply x) (wholly β false (n + 4))) g (812 * 2 ^ 38 + (2672 + 2 ^ 13) * π + 2 ^ 10 * f) := by
  refine' ⟨.comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd))) (.pair .id (Cost.pick (tagLess 7) [.id, .id, .id,
    .comp (shortOpen_made k passOn wide_made.code (placeCode 2) (.num 0) (barePad_made k).code).code (.pair (.comp .snd .fst) (.comp .snd .snd)),
    .comp (shortOn_made k passOn wide_made.code (placeCode 2) (.num 0) (barePad_made k).code).code (.pair (.comp .snd .fst) (.comp .snd .snd))] 0)),
    fun E β π L δ f n x z wx wz hn h e hz => ?_, ?_⟩
  · have := L.large
    have g : run E (.pair (.comp .snd .fst) (.comp .snd .snd)) (pair wx wz) = pure (pair wx.snd wz.snd, 7) := rfl
    have up (y : Held (Cost.both (afterReply x) (state β (n + 4)))) : Ev E (pair (pair wx wz) y.w) (y.a.1, z.1, y.a.2) (Cost.both (afterReply x) (wholly β false (n + 4)))
        (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd))) 13 :=
      ⟨_, _, rfl, ⟨y.ok.1, world.mono hz.1 (by omega), y.ok.2⟩, le_rfl⟩
    cases x <;> try cases e
    · obtain ⟨a, b, d, y, rfl, p₀, p₁, p₂, p₃⟩ := h
      exact exLe (exMap (exTagged 7 28 (by decide) (by decide) rfl rfl (((shortOpen_made k _ _ _ _ _).spec E β π δ _ _ _ false bared _ (num 0) _ _ _ _
        (hooked fun _ => wide_made.spec E _ _ δ _ _) _ ((barePad_made k).spec E β π δ f) n _ _ _ _ z.2 a b d y _ (by omega) p₀ p₁.1 p₂ p₃ hz.2).after g)) up)
        (by rw [big]; omega)
    · obtain ⟨a, b, y, rfl, p₀, p₁, p₂⟩ := h
      exact exLe (exMap (exTagged 7 29 (by decide) (by decide) rfl rfl (((shortOn_made k _ _ _ _ _).spec E β π δ _ _ _ false bared _ (num 0) _ _ _ _
        (hooked fun _ => wide_made.spec E _ _ δ _ _) _ ((barePad_made k).spec E β π δ f) n _ _ _ z.2 a b y _ (by omega) p₀ p₁ p₂ hz.2).after g)) up)
        (by rw [big]; omega)
  · have := (barePad_made k).choose_spec.2
    have := (shortOpen_made k passOn wide_made.code (placeCode 2) (.num 0) (barePad_made k).code).choose_spec.2
    have := (shortOn_made k passOn wide_made.code (placeCode 2) (.num 0) (barePad_made k).code).choose_spec.2
    have : Nat.size 27 = 5 ∧ Nat.size 25 = 5 := by decide +kernel
    simp only [Cost.pick, Code.size, Made.code, zero_add, Nat.reduceAdd, sizes, sizes'] at *; omega
theorem peekBare_made : Made (2 ^ 23) fun g => ∀ E β π [Lends E G k β π] δ f n c r (z : GameState G) wx wz, n < 2 ^ 298 →
    afterCall β (.peek c r) wx → wholly β false n z wz → Cost.Ex E δ (oraPort β f) (pair wx wz) (StepCall.answer (.move (.online (.peek c r))) z)
      (Cost.both step (wholly β false (n + 4))) g (812 * 2 ^ 38 + (2672 + 2 ^ 13) * π + 2 ^ 10 * f) := by
  refine' ⟨.comp (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd))) (.pair .id
    (.comp (peekOn_made k passOn wide_made.code (placeCode 2) (.num 0)).code (.pair (.comp .snd .fst) (.comp .snd .snd)))),
    fun E β π L δ f n c r z wx wz hn h hz => ?_, ?_⟩
  · have := L.large
    have g : run E (.pair (.comp .snd .fst) (.comp .snd .snd)) (pair wx wz) = pure (pair wx.snd wz.snd, 7) := rfl
    obtain ⟨a, b, rfl, p₀, p₁⟩ := h
    refine exAs _ (host_after realHooks (fun _ _ _ => pure 0) (.peek c r) z) (exLe (exMap (((peekOn_made k _ _ _ _).spec E β π δ _ _ _ false realHooks _ (num 0) _ _ _ _
      (hooked fun _ => wide_made.spec E _ _ δ _ _) n c r z.2 a b _ (by omega) p₀ p₁ hz.2).after g) fun y =>
        (⟨_, _, rfl, ⟨y.ok.1, world.mono hz.1 (by omega), y.ok.2⟩, le_rfl⟩ : Ev E (pair (pair (tuple [num 30, a, b]) wz) y.w) (y.a.1, z.1, y.a.2) (Cost.both step (wholly β false (n + 4)))
          (.pair (.comp .fst .snd) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd .snd))) 13)) (by rw [big]; omega))
  · have := (peekOn_made k passOn wide_made.code (placeCode 2) (.num 0)).choose_spec.2
    simp only [Code.size, Made.code, zero_add, Nat.reduceAdd, sizes, sizes'] at *; omega
def bareSteps : ℕ := max (earlySteps + 3036 * 2 ^ 38) (max lateSteps replySteps + 5 * 2 ^ 38)
def bareBoxes : ℕ := max lateBoxes replyBoxes + 2 ^ 14
omit k in
theorem bare_ge (π : ℕ) : earlySteps + 3036 * 2 ^ 38 ≤ bareSteps ∧ max lateSteps replySteps + 5 * 2 ^ 38 ≤ bareSteps ∧
    bareBoxes * π = max lateBoxes replyBoxes * π + 2 ^ 14 * π ∧ lateBoxes * π ≤ max lateBoxes replyBoxes * π ∧
    replyBoxes * π ≤ max lateBoxes replyBoxes * π :=
  ⟨le_max_left .., le_max_right .., Nat.add_mul .., Nat.mul_le_mul_right π (le_max_left ..), Nat.mul_le_mul_right π (le_max_right ..)⟩
theorem bare_made : Made (2 ^ 31) fun g => ∀ E β π [Lends E G k β π] δ f n (x : StepCall G) z wx wz, n < 2 ^ 298 →
    bareCall β false x wx → ¬ Beneath.isOra (.inl x) → wholly β false n z wz →
    Cost.Ex E δ (oraPort β f) (pair wx wz) (x.answer z) (Cost.both (bareReply false x) (wholly β false (if bareLook x then n else n + 4))) g
           (if bareLook x then 2 ^ 14 else bareSteps + bareBoxes * π + 2 ^ 11 * f) :=
  ⟨Cost.pick (tagLess 7) [(moved_made k).code, .comp (heard_made k).code (.pair (.comp .snd .fst) .snd),
      .comp (nextBare_made k).code (.pair (.comp .snd .fst) .snd), (shortBare_made k).code, (shortBare_made k).code,
      (peekBare_made k).code] 0, fun E β π L δ f n x z wx wz hn h e hz => by
    have := host_ge π; have := bare_ge π
    have g : run E (.pair (.comp .snd .fst) .snd) (pair wx wz) = pure (pair wx.snd wz, 5) := rfl
    cases x with
    | move x =>
      have e₁ := not_short h
      by_cases pk : ∃ c r, x = .online (.peek c r)
      · obtain ⟨c, r, rfl⟩ := pk
        exact exLe (exTagged 7 30 (by decide) (by decide) (let ⟨_, _, q, _⟩ := h.1; q ▸ rfl) rfl ((peekBare_made k).spec E β π δ f n c r z wx wz hn h.1 hz))
          (by simp only [bareLook, isLook, Bool.false_eq_true, if_false]; omega)
      obtain ⟨j, hj, q⟩ := move_low h.1 e₁.2 fun c r e => pk ⟨c, r, e⟩
      refine exLe (exTagged 7 j (by decide) (by omega) q (by rw [if_neg (by omega), Nat.sub_eq_zero_of_le hj]; rfl)
        ((moved_made k).spec E β π δ f n x z wx wz hn h.1 e e₁.1 e₁.2 hz)) ?_
      rw [bareLook]; split_ifs <;> omega
    | reply c r p d v =>
      obtain ⟨a, b, e, g', h, rfl, p₀, p₁, p₂, p₃, -⟩ := h
      exact exLe (exTagged 7 8 (by decide) (by decide) rfl rfl (((heard_made k).spec E β π δ f n c r p d v z a b e g' h wz hn p₀ p₁ p₂
        (p₃ rfl).1 (p₃ rfl).2 hz).after g)) (by simp only [bareLook, sizes, sizes', Bool.false_eq_true, if_false]; omega)
    | next c r p =>
      obtain ⟨a, b, d, rfl, p₀, p₁, p₂⟩ := h
      exact exLe (exTagged 7 9 (by decide) (by decide) rfl rfl (((nextBare_made k).spec E β π δ f n c r p z a b d wz hn p₀ p₁ p₂ hz).after g))
        (by simp only [bareLook, sizes, sizes', Bool.false_eq_true, if_false]; omega)
    | fastSign c ts msg x =>
      exact exLe (exTagged 7 28 (by decide) (by decide) (let ⟨_, _, _, _, q, _⟩ := h; q ▸ rfl) rfl ((shortBare_made k).spec E β π δ f n (.fastSign c ts msg x)
        z wx wz hn h rfl hz)) (by simp only [bareLook, Bool.false_eq_true, if_false]; omega)
    | fastNext c r x =>
      exact exLe (exTagged 7 29 (by decide) (by decide) (let ⟨_, _, _, q, _⟩ := h; q ▸ rfl) rfl ((shortBare_made k).spec E β π δ f n (.fastNext c r x)
        z wx wz hn h rfl hz)) (by simp only [bareLook, Bool.false_eq_true, if_false]; omega),
  Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Programs
