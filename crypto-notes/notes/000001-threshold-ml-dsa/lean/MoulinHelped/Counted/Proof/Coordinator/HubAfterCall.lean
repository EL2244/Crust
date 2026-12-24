import MoulinHelped.Counted.Proof.Coordinator.EndStub
import MoulinHelped.Counted.Proof.Coordinator.HubBase
import MoulinHelped.Counted.Proof.Coordinator.HubLogWords
import MoulinHelped.Counted.Proof.Coordinator.HubOwed
import MoulinHelped.Counted.Proof.Programs.GameRun
open Common Cost MoulinMajority MoulinHelped.ByteBlame
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Cheaters.Coordinator
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val MoulinHelped.Counted.Programs
open Cost.Data (code)
open MoulinHelped.Counted.Cheaters.Ending (begun namesFee dithersFee closingFee)
variable {G : Setup} {k : Kit G} {X Y : Type} {E : Library} {δ : ENNReal} {φ : Fees} {v u : Val} {c c' c'' : Code} {m m' m'' n j s β π : ℕ}
  {b : Turn G} {l : Link G} {t : Task G}

instance {r : ℕ → _root_.Cost.Rep X} {f : X → Y} {r' P} {H : Makes k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
instance {r : ℕ → _root_.Cost.Rep X} {f : X → Acts G Y} {r' P} {H : Runs k s r f r' P} : Sized (Made.code H) s := ⟨H.choose_spec.2⟩
theorem var (x : X) {r : _root_.Cost.Rep X} [h : Var v x r c m] : Ev E v x r c m := h.out E
theorem task_eq (h : Ev E v l (along β b t) c m) : l.task = t := h.fact fun _ g => g.1.2
theorem seats_in [Homed b t] {i : Party G} (e : i ∈ seats t) : i ∈ seats b.task := by
  rw [mem_seats, Homed.new (b := b), union_empty] at e; exact mem_seats.2 (mem_union_left _ (Homed.old e))
theorem shutAt {y s r} (h : Ev E v (b, y, s, r) (_root_.Cost.both (turn β j) (_root_.Cost.both (maybe (found b.home)) (_root_.Cost.both flag (many dig 1)))) c m) :
    Ev E v (Entry.shut b y s r) (entry β j) (.pair (.num 0) c) (m + 3) := (h.tag 0 fun _ g => ⟨rfl, g⟩).le (by simp; omega)
theorem noFlag : Ev E v false flag (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, by decide⟩, le_rfl⟩
theorem evFailed {y : Finding G} (h : Ev E v b (turn β j) c m) (h' : Ev E v y (found b.home) c' m') :
    Ev E v (Entry.shut b (some y) false []) (entry β j) (.pair (.num 0) (.pair c (.pair (.pair (.num 1) c') (.pair (.num 0) (.num 0)))))
      (m + m' + 11) := (shutAt (ev_pair h (ev_pair h'.some (ev_pair noFlag evNil)))).le (by omega)
theorem evCrew [Homed b t] (h : Ev E v b (turn β j) c m) : Ev E v b.task.partyList (crew t) (.comp (.comp .fst (placeCode 3)) c) (m + 10) :=
  h.comp fun _ u => ⟨_, _, rfl, by
    rw [u.olds]; exact ⟨Homed.home (b := b) (t := t) ▸ u.2.2.2.1.1.1, u.2.2.2.1.2.1.imp ne_of_lt⟩, le_rfl⟩
variable [Lends E G k β π] [Homed b t] (h : Ev E v l (along β b t) c m)
include h
section
variable {w : Party G → Option Bytes} (h' : Ev E v w (words β t) c' m')
include h'
theorem evHeard {S} (h'' : Ev E v S (crew t) c'' m'') : Ev E v (heard l w S) (_root_.Cost.both (found b.home) (msgs t))
    (.comp (Made.code (heard_makes k)) (.pair c (.pair c' c''))) (m + m' + m'' + 3 + heardFee.pure β π) :=
  (((heard_makes k).call (x := (l, w, S)) (evOnLink (r := fun β t => _root_.Cost.both (words β t) (crew t)) h (ev_pair h' h''))).as fun _ g => by
    have g : _root_.Cost.both (found l.task.committee) (msgs l.task) _ _ := g; rwa [task_eq h, Homed.home (b := b)] at g).le (by omega)
omit h' in
theorem evOnly (h' : Ev E v w (words β t) c' m') : Ev E v (Form.onlyOf l.task.signers w) (words β t)
    (.comp (only_made k).code (.pair (.comp (placeCode 1) c) c')) (m + m' + 6 + (2 ^ 26 + 2 ^ 8 * π)) :=
  task_eq h ▸ (use2 (evTask h) h' fun _ _ p q => (only_made k).spec E β π t w _ _ p (Homed.new b) q).le (by omega)
theorem exClosing {p : ByteBlame.RoundLog G} (h'' : Ev E v p (begun β t) c'' m'') :
    _root_.Cost.Ex E δ (wiredPort β φ) v (Ending.closing l p w) (found b.home) (.comp (Ending.closing_made k).code (.pair c (.pair c'' c')))
                  (m + m' + m'' + 3 + closingFee.at β π φ + p.length * replayFee π) := by
  refine (Ex.from (evOnLink (r := fun β t => _root_.Cost.both (begun β t) (words β t)) h (ev_pair h'' h')) fun u g =>
    (Ending.closing_made k).spec E β π δ φ (l, p, w) u g).mono (fun _ _ g => ?_) (by rw [replay_eq]; dsimp only; omega)
  have g : found l.task.committee _ _ := g; rwa [task_eq h, Homed.home (b := b)] at g
end
variable {y : Party G → ByteBlame.Parts G}
theorem evFormed {x : Bytes} (e : Shaped l y) (e' : t.slots = 0) (h' : Ev E v y (msgs t) c' m') (h'' : Ev E v x (sized (2 ^ 21)) c'' m'') :
    Ev E v (ByteBlame.formReply l y x) (seen b.task) (.comp (Made.code (formed_makes k)) (.pair c (.pair c' c'')))
      (m + m' + m'' + 3 + formedFee.pure β π) :=
  (((formed_makes k).call (x := (l, y, x)) ((evOnLink (r := fun _ t => _root_.Cost.both (msgs t) (sized (2 ^ 21))) h (ev_pair h' h'')).as
    fun _ g => ⟨g, e, (congrArg Task.slots (task_eq h)).trans e'⟩)).as fun _ g => ⟨g, fun i q => h.fact fun _ p =>
      formed_off p.1.1 (task_eq h ▸ fun a => q (seats_in a)) _ _⟩).le (by omega)
theorem evSummed {x : Vals} (h' : Ev E v x listing c' m') : Ev E v (summed l x) (seen b.task)
    (.comp (Made.code (summed_makes k)) (.pair c c')) (m + m' + 2 + summedFee.pure β π) := by
  obtain ⟨u, i, g, ⟨s, rfl, e⟩, q⟩ := h'.out
  exact (((summed_makes k).call (x := (l, s)) (evOnLink (r := fun _ _ (s : List Twin) w => w = code s) h ⟨u, i, g, e, q⟩)).as
    fun _ g => ⟨g, fun _ _ => rfl⟩).le (by omega)
theorem evAnswer {x : Bytes} {p : ByteBlame.RoundLog G} (e : Shaped l y)
    (h' : Ev E v (p, y, x) (_root_.Cost.both (past β t) (_root_.Cost.both (msgs t) (sized (2 ^ 21)))) c' m') :
    Ev E v (answer l p y x) (seen b.task) (.comp (Made.code (answer_makes k)) (.pair c c')) (m + m' + 2 + answerFee.pure β π) :=
  (((answer_makes k).call (x := (l, p, y, x)) ((evOnLink (r := fun β t => _root_.Cost.both (past β t) (_root_.Cost.both (msgs t) (sized (2 ^ 21)))) h h').as
    fun _ g => ⟨g, e⟩)).as fun _ g => ⟨g, fun i q => h.fact fun _ p => answer_off p.1.1 (task_eq h ▸ fun a => q (seats_in a)) _ _ _⟩).le (by omega)
theorem evSquares {p : ByteBlame.RoundLog G} (h' : Ev E v (p, y) (_root_.Cost.both (past β t) (msgs t)) c' m') :
    Ev E v (Squares l p y) (sized 2) (.comp (Made.code (squares_makes k)) (.pair c c')) (m + m' + 2 + squaresFee.pure β π) :=
  ((squares_makes k).call (x := (l, p, y)) (evOnLink (r := fun β t => _root_.Cost.both (past β t) (msgs t)) h h')).le (by omega)
def takenBy (β : ℕ) (b : Turn G) (t : Task G) (l : Link G) : _root_.Cost.Rep (Link G × Broadcast G × Cut G) := fun y w =>
  _root_.Cost.both (along β b t) (_root_.Cost.both (common β) any) y w ∧ y.1.n = l.n + 1
theorem exTaking {x : ByteBlame.View G} (e : l.n ≤ 128) (h' : Ev E v x (seen b.task) c' m') :
    _root_.Cost.Ex E δ (wiredPort β φ) v (takingLow l x) (takenBy β b t l) (.comp (Made.code (taking_runs k)) (.pair c c'))
                  (m + m' + 2 + takingFee.at β π φ) :=
  ((taking_runs k).call (x := (l, x)) ((evOnLink (r := fun _ _ => view) h (h'.as fun _ g => g.1)).as fun _ g =>
    ⟨g, e.trans_lt (by norm_num)⟩)).mono (fun _ _ g => ⟨⟨⟨⟨g.1.1.1, g.1.1.2.trans (task_eq h)⟩, g.2.2.1.trans (h.fact fun _ p => p.2.1), h.fact fun _ p => p.2.2⟩,
      g.1.2⟩, g.2.1⟩) (by omega)
theorem exWord {key : KeyInfo} {p : ByteBlame.RoundLog G} {r : Broadcast G}
    (h' : Ev E v (key, p, r, y) (_root_.Cost.both record (_root_.Cost.both (past β t) (_root_.Cost.both (common β) (msgs t)))) c' m') :
    _root_.Cost.Ex E δ (wiredPort β φ) v (wordLow l key p r y) (sized (2 ^ 21)) (.comp (Made.code (word_runs k)) (.pair c c'))
                  (m + m' + 2 + wordFee.at β π φ) :=
  ((word_runs k).call (x := (l, key, p, r, y)) (evOnLink (r := fun β t => _root_.Cost.both record (_root_.Cost.both (past β t) (_root_.Cost.both (common β) (msgs t)))) h h')).mono
    (fun _ _ => id) (by omega)
theorem exNames {p : ByteBlame.RoundLog G} (h' : Ev E v (p, y) (_root_.Cost.both (begun β t) (msgs t)) c' m') :
    _root_.Cost.Ex E δ (wiredPort β φ) v (Ending.seedNames l p y) (seatsOn b.home 128) (.comp (Made.code (Ending.seedNames_runs k)) (.pair c c'))
                  (m + m' + 2 + namesFee.at β π φ) :=
  ((Ending.seedNames_runs k).call (x := (l, p, y)) (evOnLink (r := fun β t => _root_.Cost.both (begun β t) (msgs t)) h h')).mono
    (fun _ _ g => by have g : seatsOn l.task.committee 128 _ _ := g; rwa [task_eq h, Homed.home (b := b)] at g) (by omega)
theorem exDithers (h' : Ev E v y (msgs t) c' m') :
    _root_.Cost.Ex E δ (wiredPort β φ) v (Ending.seedDithers l y) shown (.comp (Made.code (Ending.seedDithers_runs k)) (.pair c c'))
                  (m + m' + 2 + dithersFee.at β π φ) :=
  ((Ending.seedDithers_runs k).call (x := (l, y)) (evOnLink (r := fun _ t => msgs t) h h')).mono (fun _ _ => id) (by omega)
theorem evAudits {p : ByteBlame.RoundLog G} {r : Broadcast G} {d}
    (h' : Ev E v (p, r, y, d) (_root_.Cost.both (past β t) (_root_.Cost.both (common β) (_root_.Cost.both (msgs t) shown))) c' m') :
    Ev E v (Audits l p r y d) (sized 2) (.comp (Made.code (audits_makes k)) (.pair c c'))
      (m + m' + 2 + auditsFee.pure β π) :=
  ((audits_makes k).call (x := (l, p, r, y, d))
    (evOnLink (r := fun β t => _root_.Cost.both (past β t) (_root_.Cost.both (common β) (_root_.Cost.both (msgs t) shown))) h h')).le (by omega)
theorem evTested {x x' : Bool} {q : Prop} {due : Option Vals}
    (h' : Ev E v (x, x', q, y, due) (_root_.Cost.both flag (_root_.Cost.both flag (_root_.Cost.both (sized 2) (_root_.Cost.both (msgs t) (maybe vals))))) c' m') :
    Ev E v (tested' l x x' q y due) (_root_.Cost.either (found b.home) (_root_.Cost.both vals (_root_.Cost.both (upto 32) (sparse 0 vals))))
      (.comp (Made.code (tested_makes k)) (.pair c c')) (m + m' + 2 + testedFee.pure β π) :=
  (((tested_makes k).call (x := (l, x, x', q, y, due))
    (evOnLink (r := fun _ t => _root_.Cost.both flag (_root_.Cost.both flag (_root_.Cost.both (sized 2) (_root_.Cost.both (msgs t) (maybe vals))))) h h')).as fun _ g => by
      have g : _root_.Cost.either (found l.task.committee) _ _ _ := g; rwa [task_eq h, Homed.home (b := b)] at g).le (by omega)
omit h [Lends E G k β π] [Homed b t]

theorem flowing.room {O Q γ A : Type} {R : Q → Type} {K : Kind G O Q R γ A} {s : Outgoing G O} {f q w} (h : flowing β b t K n q (.send s f) w) : 0 < q :=
  h.2.1
theorem evReplied {O Q γ A : Type} {R : Q → Type} {K : Kind G O Q R γ A} {s : Outgoing G O} {f} {r : Broadcast G} {x : Party G → Vals} {q q' : ℕ}
    (h : Ev E v (.send s f) (flowing β b t K n q) c m) (h' : Ev E v r (common β) c' m') (h'' : Ev E v x (sparse 0 vals) c'' m'')
    (e : q' = q - 1) : Ev E v (f r x) (flowing β b t K 3 q') (.comp (event_made G).code (.pair c (.pair (.num 0) (.pair c' c''))))
      (m + m' + m'' + 2 ^ 13 + 5) := by
  obtain ⟨w, i, g₁, ⟨⟨_, g₂⟩, g₃⟩, g₄⟩ := h.out
  exact (going.reply ⟨w, i, g₁, g₂, g₄⟩ h' h'').as fun _ g => ⟨⟨_, g⟩, e ▸ g₃.2 r x⟩
theorem first_append {p : ByteBlame.RoundLog G} {x} (h : First p) (e : p = [] → ∀ i, ∀ z ∈ (x.2.1 i)[0]?, z.1 = .nonces) : First (p ++ [x]) := by
  cases p with
  | nil => rintro _ ⟨⟩; exact e rfl
  | cons a t => exact h
theorem past_made : Made 256 fun c => ∀ (G : Setup) E β (t : Task G) (p : ByteBlame.RoundLog G) x wp wx, past β t p wp → p.length < 32 →
    _root_.Cost.both (hlOn β t) (_root_.Cost.both (msgs t) (_root_.Cost.both view (common β))) x wx → Ev E (pair wp wx) (p ++ [x]) (past β t) c (2 ^ 12) :=
  ⟨_, fun G E β t p x wp wx h e h' => by
    have : Has _ x wx := ⟨h'⟩; have : Has _ p wp := ⟨h⟩
    refine' ((inferInstance : Ev E _ (p ++ [x]) (many _ _) _ _).as ?a).le ?b
    case a => exact fun _ g => g.le (by simp; omega)
    case b => decide +kernel, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Counted.Cheaters.Coordinator
