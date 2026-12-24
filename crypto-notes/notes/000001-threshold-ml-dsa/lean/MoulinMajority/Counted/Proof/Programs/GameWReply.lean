import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Counted.Proof.Programs.BoxHash
import MoulinMajority.Counted.Proof.Programs.EarlyDeal
import MoulinMajority.Counted.Proof.Programs.GameWOwn
import MoulinMajority.Proof.Packed.SizeForms
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Counted.Programs.Game MoulinMajority.Counted.Programs.Safe MoulinMajority.Safe
variable {G : Setup} {k : Kit G} {α γ Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s : ℕ}

def tabled (draw : Prog Q R (Table G)) (z : World G) (o : Option (SessionId G)) : Prog Q R (World G) := o.elim (pure z) fun I =>
  if (z.tables.lookup I).isSome then pure z else (fun T => { z with tables := (I, T) :: z.tables }) <$> draw
def naming (a : PrepRun G) (p : Private G) (j : Party G) : Option (PairStreams × PairStreams) :=
  if j ∈ G.corrupt ∨ a.transcript.task matches .keygen _ ∨ j ∈ a.transcript.task.receivers ∨ a.party ∈ a.transcript.task.receivers then p.named j else none
def replied (a : PrepRun G) (r : Broadcast G) (p : Private G) (x : ℕ → Pair) : PrepRun G := let n := a.transcript.past.length
  { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none,
           own := (⟨if n = 0 then naming a p else a.own.1.named, a.transcript.task.receives n a.own.1.received p.received, ∅⟩, x) }
variable (η : Hooks G (Prog Q R)) (first : World G → PrepRun G → PrepResult G → Prog Q R (Party G → OutputShares))
def dithed (a : PrepRun G) : Prog Q R (ℕ → Pair) := if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then
  nth <$> η.lift (sample (each 64 fun _ => dither a.transcript.task.roundingRow)) else pure a.own.2
def goOn (z : World G) (s : State G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (f : PreCommit G (PrepResult G)) : Prog Q R ((Response G × World G) × State G) :=
  tabled (η.lift (sample (unif _))) z (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) >>= fun z' => dithed η a >>= fun x =>
    (z'.settle (mode η first) c (replied a r p x) f).run s
def Counted (z : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) : Prop :=
  a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < z.runs.length)
def halted (z : World G) (c : ℕ) (a : PrepRun G) : World G := { z with runs := z.runs.set c { a with wait := none } }
omit η first in
theorem two_sides {X Y Y' Z : Type} {p : Prog Q R X} {f : X → Prog Q R Y} {f' : X → Prog Q R Y'} {g : Y → Prog Q R Z} {g' : Y' → Prog Q R Z}
    (h : ∀ x, (f x).bind g = (f' x).bind g') : (p.bind f).bind g = (p.bind f').bind g' :=
  (bind_bind _ _ _).trans ((congrArg _ (funext h)).trans (bind_bind _ _ _).symm)
theorem reply_eq (z : World G) (s c r p) : (MoulinMajority.answer Task.plan (mode η first) (.reply c r p) z).run s =
    z.runs[c]?.elim (pure ((.quiet, z), s)) fun a => (a.take z.tags (fun j => a.transcript.past.length = 2 ∧ z.KeysDiffer a j) r p).elim
      (pure ((.quiet, z), s)) fun y => if Counted z c a r then pure ((.quiet, halted z c a), s) else
        Sum.elim (fun x => pure ((x, halted z c a), s)) (goOn η first z s c a r p) y := by
  rw [MoulinMajority.answer]
  cases z.runs[c]? with
  | none => rfl
  | some a =>
    simp only [Option.elim]
    cases a.take z.tags (fun j => a.transcript.past.length = 2 ∧ z.KeysDiffer a j) r p with
    | none => rfl
    | some y =>
      simp only
      by_cases e : Counted z c a r
      · rw [if_pos e, if_pos (by exact e)]; rfl
      · rw [if_neg e, if_neg (by exact e)]
        cases y with
        | inl x => rfl
        | inr f =>
          simp only [Sum.elim_inr, goOn, tabled, dithed]
          by_cases e₁ : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 <;>
            (first | simp only [if_pos e₁] | simp only [if_neg e₁]) <;> cases Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ with
          | none => first | rfl | exact two_sides fun _ => rfl
          | some I =>
            simp only [Option.elim]
            by_cases e₂ : (z.tables.lookup I).isSome
            · simp only [if_pos e₂]; first | rfl | exact two_sides fun _ => rfl
            · simp only [if_neg e₂]
              refine Eq.trans ?_ (bind_bind _ _ _).symm
              refine ((bind_bind _ _ _).trans (bind_bind _ _ _)).trans (congrArg _ (funext fun T => ?_))
              first | rfl | exact two_sides fun _ => rfl

def passFee (n : Task G → ℕ) : Move G → World G → ℕ
  | .reply c r p, z => z.runs[c]?.elim 0 fun a => match a.take z.tags (fun j => a.transcript.past.length = 2 ∧ z.KeysDiffer a j) r p with
      | some (.inr (.done _)) => n a.transcript.task | _ => 0
  | _, _ => 0
def newFee (n : ℕ) (z : World G) (o : Option (SessionId G)) : ℕ := o.elim 0 fun I => if (z.tables.lookup I).isSome then 0 else n
def drawFee (n : ℕ) : Move G → World G → ℕ
  | .reply c r _, z => z.runs[c]?.elim 0 fun a => if a.wait.isSome then newFee n z (Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩) else 0
  | _, _ => 0

theorem naming_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] (a : PrepRun G) p wa wp, earlyRun β a wa → privE p wp →
    Ev E (pair wa wp) (naming a p) (atSeats a.transcript.task (maybe arcs)) c (2 ^ 28 + 2 ^ 10 * π) :=
  ⟨_, fun E β π _ a p wa wp h₀ h₁ => by
    have : Has _ a wa := ⟨h₀⟩; have : Has _ p wp := ⟨h₁⟩
    refine' ((ev_laidAt (s := 0) (ev (seats a.transcript.task)) fun j => ?ga).as fun _ q => q.1).le ?gb
    case ga =>
      have : Has _ j.a j.w := ⟨j.ok.1⟩
      exact evIte ((Ev.want (e := j.a ∈ G.corrupt ∨ a.transcript.task.cap.1 = 0 ∨ j.a ∈ a.transcript.task.receivers ∨ a.party ∈ a.transcript.task.receivers) (r := sized 2)).test
        (or_congr_right (or_congr_left (by cases a.transcript.task <;> simp [Task.cap])))) (fun _ => table.get (f := p.named) Ev.want (ev j.a)) fun _ => evNone
    case gb => simp only [wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem ev_hands [Lends E G k β π] {a : PrepRun G} {p : Private G} (h : Ev E v a (earlyRun β) c m) (h' : Ev E v p privE c' m') :
    Ev E v (a.transcript.task.receives a.transcript.past.length a.own.1.received p.received) (handedAt a.transcript.task) (.comp (hands_made G).code (.pair (.pair
      (.comp (placeCode 0) (.comp (placeCode 1) c)) (walk (.comp (placeCode 1) (.comp (placeCode 1) c)) (.num 0) (ap .add (.comp .snd .fst) (.num 1))))
      (.pair (.comp (.comp .fst .snd) (.comp (placeCode 2) c)) (.comp (placeCode 1) c')))) (3 * m + m' + 371 * 2 ^ 30 + 2 ^ 21 + 4 * π) :=
  (use2 ((ev a.transcript.task).two (ev a.transcript.past.length (r := upto 128))) ((ev_handed h).two (ev p.received)) (by
    rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩; exact (hands_made G).spec k E β π _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃)).le (by simp only [sizes]; omega)
theorem replied_made (k : Kit G) : Made (2 ^ 19) fun c => ∀ E β π [Lends E G k β π] (a : PrepRun G) r p x wa wr wp wx, earlyRun β a wa →
    common β r wr → privE p wp → diths x wx → a.transcript.past.length < 44 →
    Ev E (pair (pair wa wr) (pair wp wx)) (replied a r p x) (earlyRun β) c (10 * 2 ^ 38 + 1028 * π) :=
  ⟨_, fun E β π L a r p x wa wr wp wx h₀ h₁ h₂ h₃ e => by
    have : Has _ a wa := ⟨h₀⟩; have : Has _ p wp := ⟨h₂⟩; have := L.large
    refine' (ev_running (x := replied a r p x) h₀.1.1 (fun e => by simp [replied] at e) (ev a.party)
      (use2 (ev a.transcript) (fetch h₁) fun _ _ q q' => (longer_made G).spec E β a.transcript r _ _ q q' e) (Ev.as (ev_pair
        (evIte (Ev.want (e := a.transcript.past.length = 0) (r := sized 2)) (fun _ => use2 (ev a) (ev p) ((naming_made k).spec E β π a p))
          fun _ => ev_named (ev a))
        (ev_pair (ev_hands (ev a) (ev p)) (fetch h₃)))
        fun _ => id)
      (ev a.log.head?) evNone (evEnd.as fun _ _ => trivial)).le ?ga
    case ga => simp only [wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem counted_made (G : Setup) : Made (2 ^ 10) fun g => ∀ E [Fair G] β ideal n (z : World G) c a r wz wc wa wr, n < 2 ^ 300 →
    world β ideal n z wz → cnt c wc → earlyRun β a wa → common β r wr →
    Ev E (pair (pair wz wc) (pair wa wr)) (Counted z c a r) (sized 2) g (2 ^ 20) :=
  ⟨_, fun E _ β ideal n z c a r wz wc wa wr hn h₀ h₁ h₂ h₃ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has _ c wc := ⟨h₁⟩; have : Has _ a wa := ⟨h₂⟩; have : Has _ r wr := ⟨h₃⟩
    obtain ⟨S, hS, hS'⟩ : ∃ S : Finset (Party G), seatSet S (place 3 wr).fst ∧ ∀ j ∉ S, r.nonces j = .inr 0 :=
      let ⟨_, _, _, _, _, _, _, _, _, e, u⟩ := h₃; let ⟨S, p, _, p'⟩ := u.2.2.2.1.2; ⟨S, e ▸ p, p'⟩
    have g₀ : Ev E (pair (pair wz wc) (pair wa wr)) S seatSet (.comp .fst (.comp (placeCode 3) (.comp .snd .snd))) 13 := ⟨_, _, rfl, hS, le_rfl⟩
    have g₁ := ev_left (ev_nonce (E := E) (v := pair (pair wz wc) (pair wa wr)) (β := β) (ev r) (ev a.party))
    have g₂ : ∀ j : Held seat, Ev E (pair (pair (pair wz wc) (pair wa wr)) j.w) ((r.nonces j.a).getLeft?.elim True (· < z.runs.length))
        (sized 2) _ _ := fun j => Ev.caseOption (·.elim True (· < z.runs.length)) (ev_left (ev_nonce (β := β) (ev r) (ev_snd j.ok)))
      (ev_true trivial) fun i =>
        have := (ev_count (E := E) (v := pair (pair (pair (pair wz wc) (pair wa wr)) j.w) i.w) (ev z.runs) (fun _ u => u.1) h₀.1.2.1).cnt hn
        Ev.want (e := i.a < z.runs.length)
    refine ((Ev.want (e := a.transcript.past.length = 0 ∧ ¬ ((r.nonces a.party).getLeft? = some c ∧
      ∀ j ∈ S.sort (· ≤ ·), (r.nonces j).getLeft?.elim True (· < z.runs.length))) (r := sized 2)).test ?_).le (by decide +kernel)
    refine and_congr_right fun _ => not_congr (and_congr (by cases r.nonces a.party <;> simp) ⟨fun h j i e => ?_, fun h j _ => ?_⟩)
    · by_cases u : j ∈ S
      · simpa [e] using h j (by simpa using u)
      · rw [hS' j u] at e; cases e
    · cases e : r.nonces j; exacts [h j _ e, trivial], Sized.out.trans (by decide +kernel)⟩
theorem spoiled_made (k : Kit G) : Made (2 ^ 16) fun g => ∀ E β π [Lends E G k β π] n (z : World G) a l (j : Party G) wz wa wt wl,
    world β true n z wz → earlyRun β a wa → tagsAt a.transcript (tagParts z.tags a.transcript) wt → sparse 0 vals l wl → j ∈ seats a.transcript.task →
    Ev E (pair (pair (pair wz wa) wt) (pair wl (code j))) ((a.transcript.past.length = 2 ∧ z.KeysDiffer a j) ∨ untagged a z.tags l j) (sized 2) g
      (13 * 2 ^ 30 + 8 * π) :=
  ⟨_, fun E β π _ n z a l j wz wa wt wl h₀ h₁ h₂ h₃ e => by
    have : Has _ a wa := ⟨h₁⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    have g₀ := use3 (E := E) (v := pair (pair (pair wz wa) wt) (pair wl (code j))) (fetch h₀) (ev a) (ev j) fun _ _ _ p p' p'' =>
      p''.1 ▸ (parted_made k).spec E β π n z a j _ _ p p' e
    have g₁ := ev_cell (E := E) (v := pair (pair (pair wz wa) wt) (pair wl (code j))) (fetch h₃) (ev j)
    have g₂ := keyedBy.get (f := (tagParts z.tags a.transcript).2) ((fetch h₂).comp (c' := .snd) fun _ q => ⟨_, 1, rfl, q.2, le_rfl⟩)
      (ev_ekey (ev j) (ev a.party) g₁) ⟨h₁.1.1, g₁.fact fun _ q => q.2⟩
    exact (Ev.want (e := (a.transcript.past.length = 2 ∧ z.KeysDiffer a j) ∨ ¬ (tagParts z.tags a.transcript).2 (j, a.party, l j)) (r := sized 2)).le
      (by simp only [wd_eq, sizes]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Programs
