import MoulinHelped.Counted.Proof.Programs.GameSettle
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
variable {G : Setup} {k : Kit G} {α γ γ' O Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' : Code} {m n : ℕ}

section
variable {ok : Q → Prop} {P : γ → Prop} {P' : γ' → Prop}
theorem Closes.bind {f : γ → PartySteps G O Q R γ'} (hf : ∀ x, P x → Closes ok P' (f x)) : ∀ {p : PartySteps G O Q R γ}, Closes ok P p → Closes ok P' (p.bind f)
  | .done x, h => hf x h | .fail, _ => trivial
  | .send .., h => fun r l => Closes.bind hf (h r l) | .ask .., h => ⟨h.1, fun y => Closes.bind hf (h.2 y)⟩
abbrev Calls (ok : Q → Prop) (p : PartySteps G O Q R γ) : Prop := Closes ok (fun _ => True) p
theorem Calls.seq {p : PartySteps G O Q R γ} {f : γ → PartySteps G O Q R γ'} (h : Calls ok p) (hf : ∀ x, Calls ok (f x)) : Calls ok (p >>= f) :=
  Closes.bind (fun x _ => hf x) h
theorem Calls.map {p : PartySteps G O Q R γ} {f : γ → γ'} (h : Calls ok p) (hf : ∀ x, P' (f x)) : Closes ok P' (f <$> p) :=
  Closes.bind (f := fun x => .done (f x)) (fun x _ => hf x) h
theorem calls_flight (s : Outgoing G O) : Calls ok (exchange s : PartySteps G O Q R _) := fun _ _ => trivial
theorem calls_require (p : Prop) : Calls ok (require p : PartySteps G O Q R _) := by unfold require; split_ifs <;> trivial
theorem calls_fitted (s f l) : Calls ok (fitted s f l : PartySteps G O Q R _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem calls_listing (i s e x y) : Calls ok (listing i s e x y : PartySteps G O Q R _) := (calls_flight _).map fun _ => trivial
end
section
variable {ok : Ask → Prop} (t : Task G) (i : Party G)
theorem calls_ask {x : Ask} (h : ok x) : Calls ok (MoulinHelped.ask x : PostCommit G _) := ⟨h, fun _ => trivial⟩
theorem calls_opened (x y) : Calls ok (openChecked t i x y) := (calls_listing _ _ _ _ _).seq fun _ => (calls_fitted _ _ _).seq fun _ => trivial
theorem calls_spread (n x y z) : Calls ok (openBatched t i n x y z) := (calls_flight _).seq fun _ => (calls_fitted _ _ _).seq fun _ =>
  (calls_listing _ _ _ _ _).seq fun _ => (calls_fitted _ _ _).seq fun _ => trivial
theorem calls_storing {s key x} (h : ok (.store key x)) (h' : ok (.report key)) : Calls ok (storing s key x : PostCommit G _) :=
  (calls_ask h).seq fun _ => (calls_flight _).seq fun _ => calls_ask h'
theorem calls_tagTest (of n x s y) : Calls ok (tagTest t i of n x s y) :=
  have g (k z) : Calls ok (listing i t.testers t.testers z (.tag k of x s) >>= fun l => fitted t.testers (t.degree true) l >>= fun c =>
      (pure (c 0) : PostCommit G Vals)) := (calls_listing _ _ _ _ _).seq fun _ => (calls_fitted _ _ _).seq fun _ => trivial
  (g _ _).seq fun _ => (g _ _).seq fun _ => (g _ _).seq fun _ => (g _ _).seq fun _ => calls_require _
theorem calls_short (p ts m) (h : ∀ x y z, ok (.spend x y z)) (h' : ∀ x y z u, ok (.offsets x y z u)) : Calls ok (fastSigning t i p ts m) :=
  have g (l n x y z u) : Calls ok (summed l n x y z u : PostCommit G Vals) := (calls_flight _).map fun _ => trivial
  (calls_ask (h ..)).seq fun _ => (g _ _ _ _ _ _).seq fun _ => (calls_ask (h' ..)).seq fun _ => (calls_require _).seq fun _ => (g _ _ _ _ _ _).seq fun _ =>
    (g _ _ _ _ _ _).seq fun _ => (g _ _ _ _ _ _).seq fun _ => trivial
def Start.loads : Start → Bool | .loading .. => true | _ => false
theorem late_closes {s : Start} {lim : ℕ} (ht : t.Ok) (h : start β t s w) (e : s.loads → lim ≤ 35) :
    Closes (lateKind β G).ok ((lateKind β G).P lim) (s.flow t i) := by
  cases s with
  | keying rid no of =>
    exact Calls.map ((calls_flight _).seq fun _ => (calls_opened _ _ _ _).seq fun _ => (calls_ask trivial).seq fun _ => (calls_ask trivial).seq fun _ =>
      (calls_spread _ _ _ _ _ _).seq fun _ => (calls_require _).seq fun _ => (calls_require _).seq fun _ => (calls_tagTest _ _ _ _ _ _ _).seq fun _ =>
      calls_storing trivial (ht.2.1.mono ht.1)) fun _ => nofun
  | loading key word told =>
    exact Calls.map ((calls_spread _ _ _ _ _ _).seq fun _ => (calls_ask trivial).seq fun _ => trivial) fun _ _ => e rfl
  | signing p ts m =>
    exact Calls.map ((calls_ask trivial).seq fun _ => (calls_flight _).seq fun _ => (calls_spread _ _ _ _ _ _).seq fun _ => (calls_ask trivial).seq fun _ =>
      (calls_require _).seq fun _ => (calls_opened _ _ _ _).seq fun _ => (calls_opened _ _ _ _).seq fun _ => (calls_require _).seq fun _ _ _ => trivial)
      fun _ => nofun
  | handing key ρ no =>
    obtain ⟨-, -, S, rfl⟩ := h
    exact Calls.map ((calls_flight _).seq fun _ => (calls_require _).seq fun _ => (calls_tagTest _ _ _ _ _ _ _).seq fun _ =>
      calls_storing trivial ht.2.2.2.2.2) fun _ => nofun
  | short p ts m => exact Calls.map (calls_short _ _ _ _ _ (fun _ _ _ => trivial) fun _ _ _ _ => trivial) fun _ => nofun
end

theorem ev_up (e : n ≤ 128) : Ev E v n (upto 128) (.num n) 9 :=
  ⟨_, _, rfl, ⟨rfl, e⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
theorem exKind [Fair G] {δ} {J : Port Q R} {t : Task G} {y : Prog Q R γ} {r : Cost.Rep γ} {c₀ c₁ c₂ : Code} {n₀ n₁ n₂ : ℕ} (h : Ev E v t task c m)
    (h₀ : ∀ ρ, t = .keygen ρ → Cost.Ex E δ J v y r c₀ n₀) (h₁ : ∀ S key K, t = .batch S key K → Cost.Ex E δ J v y r c₁ n₁)
    (h₂ : ∀ S key ρ, t = .reshare S key ρ → Cost.Ex E δ J v y r c₂ n₂) :
    Cost.Ex E δ J v y r (Cost.pick (.comp .fst c) [c₀, c₁, c₂] 0) (max n₀ (max n₁ n₂) + 3 * m + 60) := by
  obtain ⟨u, i, h1, h2, h3⟩ := (h.comp (e' := t.cap.1) (r' := fun x u => u = num x) (m' := 1) fun _ u => ⟨_, _, u.1.1 ▸ run_kind t, rfl, le_rfl⟩).out
  subst h2
  cases t
  · exact exLe (Ex.pick h1 rfl (h₀ _ rfl)) (by simp only [Task.cap, sizes]; omega)
  · exact exLe (Ex.pick h1 rfl (h₁ _ _ _ rfl)) (by simp only [Task.cap, sizes]; omega)
  · exact exLe (Ex.pick h1 rfl (h₂ _ _ _ rfl)) (by simp only [Task.cap, sizes]; omega)

variable (k) (H W B F : Code)
theorem begin_made : Made (3 * 2 ^ 26 - 2 ^ 23 + 3 * H.size + 3 * B.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n (s : State G) (j : Party G) d o (y : Start) ws wj wd wo wy, n + 4 < 2 ^ 299 →
    state β n s ws → cnt j wj → digest β d wd → Cost.both cnt keep o wo → start β d.task y wy → j ∈ seats d.task → d.past.length + y.span ≤ 44 →
    (y.loads → d.past.length ≤ 32) →
    Cost.Ex E δ J (pair (pair ws wj) (tuple [wd, wo, wy])) (State.settle η s.runs.length (y.flow d.task j) { s with runs := s.runs ++ [⟨j, d, o, [], none, none⟩] })
           (Cost.both said (state β (n + 4))) c (3007 * 2 ^ 38 + 6312 * π + nB + y.opens * (1930 * 2 ^ 38 + 3105 * π + 2 ^ 10 * f)) :=
  ⟨_, fun E β π _ δ Q R J ideal η first u f nW nB nF hk n s j d o y ws wj wd wo wy hn h₀ h₁ h₂ h₃ h₄ e₀ e₁ e₂ => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ j wj := ⟨h₁⟩; have : Has _ d wd := ⟨h₂⟩; have : Has _ o wo := ⟨h₃⟩; have : Has _ y wy := ⟨h₄⟩
    have := h₀.1.1
    have e₃ : y.opens ≤ 1 ∧ y.span ≤ 13 ∧ (y.loads → y.span = 3) := by cases y <;> simp [Start.opens, Start.span, Start.loads]
    rw [tuple3]
    exact exLe (exUse2 ((ev_lates (ev s.runs) h₀.1.1).cnt (by omega))
      (((going.start (K := lateKind β G) (d := d) (j := j) (d.past.length + y.span) ((ev y).as fun _ q => ⟨y, rfl, q⟩) (late_span _ _ _)
        (by omega) le_rfl e₁ (late_closes _ _ h₂.1.2.1 h₄ fun g => by have := e₂ g; have := e₃.2.2 g; omega) (late_asks ..)).as
          (r' := going β (lateKind β G) d j y.opens) fun _ ⟨a, b, c, l, p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, _⟩ =>
            ⟨a, b, c, l, p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, Late.asks_more (by decide) (late_opens ..)⟩).two
        (ev_state (s := { s with runs := s.runs ++ [⟨j, d, o, [], none, none⟩] }) (n := n + 1) (by simpa) (h₀.1.2.trans (by omega))
          (use2 (ev s.runs) (ev_running (K := lateKind β G) (rH := fun _ => Cost.both cnt keep) (rK := ready) (x := (⟨j, d, o, [], none, none⟩ : OnlineRun G)) e₀ nofun (ev j) (ev d) (ev o) evNone evNone
            (evNone.as fun _ q => ⟨q, nofun⟩)) fun _ _ p₀ p₁ => (latePush_made k).spec E β π _ _ _ _ p₀ p₁ (by omega))
          (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (ev s.attemptsSpent) ((ev s.fast).as fun _ q => q.push)))
      fun _ _ p₀ ⟨_, _, e, p₁, p₂⟩ => e ▸ ((settle_made k H W B F).spec _ (by omega) E β π δ Q R J ideal η first u f nW nB nF hk (n + 1) _ _ _ d j
        ⟨j, d, o, [], none, none⟩ _ _ _ (by omega) p₀ p₁ p₂ ⟨by simp, rfl, rfl, rfl, rfl, h₀.2.2.2.2.2.2.2.free⟩).mono (r₁ := Cost.both said (state β (n + 4))) (fun _ _ q => ⟨q.1, q.2.mono (by omega)⟩) le_rfl) (by omega),
  Sized.out.trans (by simp only [sizes, sizes']; omega)⟩

def entered (β : ℕ) : Cost.Rep (Entry G) := fun e w => (e.party ∈ seats e.transcript.task ∧ e.transcript.past.length ≤ 31 ∧ ∀ τ, 32 ≤ τ → e.revealed τ = none) ∧
  cnt e.party (place 0 w) ∧ digest β e.transcript (place 1 w) ∧ cnt e.runNo (place 2 w) ∧ cnt e.keyNo (place 3 w) ∧
  table (maybe vecP) e.revealed (place 4 w) ∧ keep e.out (place 5 w)
def handKeep (old : Prop) (out : OutputShares) (share : Vals) : OutputShares := if old then
  update (Pi.single .key share) .pad (cut (5912, 2608) (out .pad - out .part)) else
  update (update (Pi.single .keyMask (cut (5912, 2608) (out .keyMask))) .tagTest (skip (5912, 2608) (out .keyMask))) .pad (out .pad)
theorem handKeep_made : Made (2 ^ 14) fun c => ∀ E old out share u w w', sized 2 old u → keep out w → vals share w' →
    Ev E (tuple [u, w, w']) (handKeep old out share) keep c (2 ^ 36) :=
  ⟨_, fun E old out share u w w' h h' h'' => by
    have : Has _ old u := ⟨h⟩; have : Has _ out w := ⟨h'⟩; have : Has _ share w' := ⟨h''⟩
    rw [tuple3, handKeep]
    exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
def keyKeep (out : OutputShares) (share : Vals) : OutputShares := update out .key (cut (2944, 1280) share)
theorem keyKeep_made : Made (2 ^ 12) fun c => ∀ E out share w w', keep out w → vals share w' → Ev E (pair w w') (keyKeep out share) keep c (2 ^ 22) :=
  ⟨_, fun E out share w w' h' h'' => by
    have : Has _ out w := ⟨h'⟩; have : Has _ share w' := ⟨h''⟩
    rw [keyKeep]
    exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable {k} in
def begins (η : Hooks G (Prog Q R)) (e : Entry G) (share : Vals) : Task G → Prog Q R (OutputShares × Start)
  | .keygen _ => (fun w => (e.out + Pi.single .wideMask w, .keying (e.transcript.reply 1).sid e.runNo e.keyNo)) <$> η.wideMask (e.transcript.task.IsLeader e.party)
  | .batch _ key _ => pure (keyKeep e.out share, .loading key (e.transcript.reply 4).word e.revealed)
  | .reshare _ key ρ => pure (handKeep (e.party ∈ e.transcript.task.parties) e.out share, .handing key ρ e.runNo)
theorem enter_eq (η : Hooks G (Prog Q R)) (e : Entry G) (s : State G) : State.enter η e s =
    begins η e ((s.share e.transcript.task e.party).getD 0) e.transcript.task >>= fun y => State.settle η s.runs.length (y.2.flow e.transcript.task e.party)
      { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, y.1), [], none, none⟩] } := by
  obtain ⟨j, ⟨t, l⟩, no, of, told, out⟩ := e
  cases t with
  | keygen ρ => simp only [State.enter, begins, bind_map_left]; rfl
  | batch => rfl
  | reshare S key ρ =>
    refine congrArg (fun o => State.settle η s.runs.length _ { s with runs := s.runs ++ [⟨j, _, (no, o), [], none, none⟩] }) (funext fun x => ?_)
    by_cases g : j ∈ S <;> cases x <;> simp [handKeep, g, Task.parties]
theorem begins_made : Made (2 ^ 16 + W.size) fun c => ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) η u nW,
    (∀ h : Bool, Cost.Ex E δ J (pair u (code h)) (η.wideMask h) vals W nW) → ∀ (e : Entry G) share we wx, entered β e we → vals share wx →
    Cost.Ex E δ J (pair u (pair we wx)) (begins η e share e.transcript.task)
           (fun y w => Cost.both keep (start β e.transcript.task) y w ∧ y.2.opens = 0) c (2 ^ 39 + 390 * π + nW) :=
  ⟨_, fun E β π L δ Q R J η u nW hW e share we wx h₀ h₁ => by
    have : Has _ share wx := ⟨h₁⟩; have := L.large
    have g : Ev E (pair u (pair we wx)) () (same we) (.comp .fst .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have gu : Ev E (pair u (pair we wx)) () (same u) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₀ := part 0 h₀.2.1 g; have g₁ := part 1 h₀.2.2.1 g; have g₂ := part 2 h₀.2.2.2.1 g; have g₃ := part 3 h₀.2.2.2.2.1 g
    have g₄ := part 4 h₀.2.2.2.2.2.1 g; have g₅ := part 5 h₀.2.2.2.2.2.2 g
    have gk : Ev E (pair u (pair we wx)) (keyOf e.transcript.task) (maybe record) _ _ := ev _
    have r₁ := use2 g₁ (ev_up (n := 1) (by omega)) fun _ _ => (reply_made G).spec E β e.transcript 1 _ _ (by omega)
    have r₄ := use2 g₁ (ev_up (n := 4) (by omega)) fun _ _ => (reply_made G).spec E β e.transcript 4 _ _ (by omega)
    refine' exLe (exKind (ev e.transcript.task) (fun ρ q => ?a) (fun S key K q => ?b) fun S key ρ q => ?c) ?d
    case a =>
      rw [q, begins]
      refine' exMap (exUse2 gu (ev (decide (e.transcript.task.IsLeader e.party))) fun _ _ p p' => p ▸ p'.1 ▸ hW _) fun z => (ev_pair (r := keep) (r' := start β (.keygen ρ))
        (use2 g₅.inRound (ev_snd z.ok) fun a b p p' => have : Has _ e.out a := ⟨p⟩; have : Has _ z.a b := ⟨p'⟩; Ev.want)
        (Ev.inRound (((evTag 0).two (ev_three (ev (e.transcript.reply 1).sid) g₂ g₃)).as ?rel))).as fun _ g => ⟨g, rfl⟩
      case rel =>
        rintro _ ⟨_, _, rfl, rfl, _, _, _, rfl, p₀, p₁, p₂⟩
        exact ⟨by rw [p₀.1, p₁.1, p₂.1]; rfl, cnt_lt p₁, cnt_lt p₂⟩
    case b =>
      rw [q, begins]
      refine' exPure ((ev_pair (r := keep) (r' := start β (.batch S key K)) (use2 g₅ (ev share) (keyKeep_made.spec E _ _))
        (((evTag 1).two (ev_three (gk.got (by rw [q]; rfl)) (ev (e.transcript.reply 4).word) g₄)).as ?rel)).as fun _ g => ⟨g, rfl⟩)
      case rel =>
        rintro _ ⟨_, _, rfl, rfl, _, _, _, rfl, p₀, p₁, p₂⟩
        exact ⟨_, _, _, rfl, p₀, p₁, p₂, h₀.1.2.2⟩
    case c =>
      rw [show begins η e share e.transcript.task = pure (handKeep (e.party ∈ e.transcript.task.parties) e.out share, .handing key ρ e.runNo) by rw [← begins, q]]
      refine' exPure ((ev_pair (r' := start β e.transcript.task) (use3 (ev (e.party ∈ e.transcript.task.parties)) g₅ (ev share) (handKeep_made.spec E _ _ _))
        (((evTag 3).two (g₂.two evEnd)).as ?rel)).as fun _ g => ⟨g, rfl⟩)
      case rel =>
        rintro _ ⟨_, _, rfl, rfl, _, _, rfl, p, rfl⟩
        exact ⟨by rw [p.1]; rfl, cnt_lt p, S, q⟩
    case d => simp only [sizes, sizes']; omega,
  by have : Sized W W.size := ⟨le_rfl⟩; exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
theorem enter_made : Made (3 * 2 ^ 26 + 3 * H.size + W.size + 3 * B.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ n (e : Entry G) s we ws, n + 4 < 2 ^ 299 → entered β e we → state β n s ws →
    Cost.Ex E δ J (pair u (pair we ws)) (State.enter η e s) (Cost.both said (state β (n + 4))) c
           (3010 * 2 ^ 38 + 6718 * π + nW + nB) :=
  ⟨_, fun E β π L δ Q R J ideal η first u f nW nB nF hk n e s we ws hn h₀ h₁ => by
    have : Has _ s ws := ⟨h₁⟩
    have g : Ev E (pair u (pair we ws)) () (same we) (.comp .fst .snd) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
    have gu : Ev E (pair u (pair we ws)) () (same u) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have g₀ := part 0 h₀.2.1 g; have g₁ := part 1 h₀.2.2.1 g; have g₂ := part 2 h₀.2.2.2.1 g
    have g₃ := use3 (ev s) (ev e.transcript.task) g₀ fun _ _ _ p p' p'' => p''.1 ▸ (recShare_made k).spec E β π n s _ e.party _ _ p p'
    have g₄ : Ev E (pair u (pair we ws)) ((s.share e.transcript.task e.party).getD 0) vals _ _ :=
      Ev.caseOption (·.getD 0) g₃ ev_vals0 fun z => ev_snd z.ok
    rw [enter_eq]
    refine' exLe (exBind (exUse2 gu (g.two g₄) fun _ _ p ⟨_, _, q, p', p''⟩ => p ▸ q ▸ p' ▸
      (begins_made k W).spec E β π δ Q R J η u nW hk.wide e _ _ _ h₀ p'') fun z => ?a) ?b
    case a =>
      have : Has (Cost.both keep (start β e.transcript.task)) z.a z.w := ⟨z.ok.1⟩
      refine' exUse2 (((ev s).two g₀).inRound) (ev_three g₁.inRound (ev_pair g₂.inRound (ev z.a.1)) (ev z.a.2)) ?c
      case c =>
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
        exact exLe ((begin_made k H W B F).spec E β π δ Q R J ideal η first u f nW nB nF hk n s _ _ _ _ _ _ _ _ _ hn p₀ p₁ p₂ p₃ p₄ h₀.1.1
          (Nat.add_le_add h₀.1.2.1 (by cases z.a.2 <;> simp [Start.span] : _ ≤ 13)) fun _ => h₀.1.2.1.trans (by decide)) (by rw [z.ok.2, zero_mul, add_zero])
    case b => omega,
  Sized.out.trans (by simp only [sizes, sizes']; omega)⟩
end MoulinHelped.Counted.Programs
