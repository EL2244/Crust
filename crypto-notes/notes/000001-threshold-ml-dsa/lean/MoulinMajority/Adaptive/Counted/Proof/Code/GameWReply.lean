import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyDeal
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWEq
import MoulinMajority.Adaptive.Counted.Proof.Code.GameWOwn
/-! # The parts of a reply before the commit point -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
variable {G : Setup} {k : Kit G} {α γ Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s : ℕ}

theorem naming_made (k : Kit G) : Made (2 ^ 13) fun c => ∀ E β π [Lends E G k β π] [Bad] (a : PrepRun G) p wa wp wF, earlyRun β a wa → privE p wp →
    flags G.corrupt wF → Ev E (pair (pair wa wp) wF) (naming a p) (atSeats a.transcript.task (maybe arcs)) c (2 ^ 28 + 2 ^ 10 * π) :=
  ⟨_, fun E β π _ _ a p wa wp wF h₀ h₁ h₂ => by
    have : Has _ a wa := ⟨h₀⟩; have : Has _ p wp := ⟨h₁⟩; have : Has _ G.corrupt wF := ⟨h₂⟩
    refine' ((ev_laidAt (s := 0) (ev (seats a.transcript.task)) fun j => ?ga).as fun _ q => q.1).le ?gb
    case ga =>
      have : Has _ j.a j.w := ⟨j.ok.1⟩
      exact evIte ((Ev.want (e := j.a ∈ G.corrupt ∨ a.transcript.task.cap.1 = 0) (r := sized 2)).test
        (or_congr_right (by cases a.transcript.task <;> simp [Task.cap]))) (fun _ => table.get (f := p.named) Ev.want (ev j.a)) fun _ => evNone
    case gb => simp only [wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem ev_hands [Lends E G k β π] {a : PrepRun G} {p : Private G} (h : Ev E v a (earlyRun β) c m) (h' : Ev E v p privE c' m') :
    Ev E v (a.transcript.task.receives a.transcript.past.length a.own.1.received p.received) (handedAt a.transcript.task) (.comp (hands_made G).code (.pair (.pair
      (.comp (placeCode 0) (.comp (placeCode 1) c)) (walk (.comp (placeCode 1) (.comp (placeCode 1) c)) (.num 0) (ap .add (.comp .snd .fst) (.num 1))))
      (.pair (.comp (.comp .fst .snd) (.comp (placeCode 2) c)) (.comp (placeCode 1) c')))) (3 * m + m' + 371 * 2 ^ 30 + 2 ^ 21 + 4 * π) :=
  (use2 ((ev a.transcript.task).two (ev a.transcript.past.length (r := upto 128))) ((ev_handed h).two (ev p.received)) (by
    rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩; exact (hands_made G).spec k E β π _ _ _ _ _ _ _ _ p₀ p₁ p₂ p₃)).le (by simp only [sizes]; omega)
theorem replied_made (k : Kit G) : Made (2 ^ 19) fun c => ∀ E β π [Lends E G k β π] [Bad] (a : PrepRun G) r p x wa wr wp wx wF, earlyRun β a wa →
    common β r wr → privE p wp → diths x wx → flags G.corrupt wF → a.transcript.past.length < 44 →
    Ev E (pair (pair wa wr) (tuple [wp, wx, wF])) (replied a r p x) (earlyRun β) c (10 * 2 ^ 38 + 1028 * π) :=
  ⟨_, fun E β π L _ a r p x wa wr wp wx wF h₀ h₁ h₂ h₃ h₄ e => by
    have : Has _ a wa := ⟨h₀⟩; have : Has _ p wp := ⟨h₂⟩; have := L.large
    rw [tuple3]
    refine' (ev_running (x := replied a r p x) h₀.1.1 (fun e => by simp [replied] at e) (ev a.party)
      (use2 (ev a.transcript) (fetch h₁) fun _ _ q q' => (longer_made G).spec E β a.transcript r _ _ q q' e) (Ev.as (ev_pair
        (evIte (Ev.want (e := a.transcript.past.length = 0) (r := sized 2)) (fun _ => use2 ((ev a).two (ev p)) (fetch h₄) ?gb) fun _ => ev_named (ev a))
        (ev_pair (ev_hands (ev a) (ev p)) (fetch h₃))) fun _ => id)
      (ev a.log.head?) evNone (ev a.result)).le ?ga
    case gb => rintro _ _ ⟨_, _, rfl, q, q'⟩ q''; exact (naming_made k).spec E β π a p _ _ _ q q' q''
    case ga => simp only [wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem misnumbered_made (G : Setup) : Made (2 ^ 10) fun g => ∀ E [Fair G] β [Bad] n (z : World G) c a r wz wc wa wr, n < 2 ^ 300 →
    world β n z wz → cnt c wc → earlyRun β a wa → common β r wr →
    Ev E (pair (pair wz wc) (pair wa wr)) (Misnumbered z c a r) (sized 2) g (2 ^ 20) :=
  ⟨_, fun E _ β _ n z c a r wz wc wa wr hn h₀ h₁ h₂ h₃ => by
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
theorem spoiled_made (k : Kit G) : Made (2 ^ 16) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) a l (j : Party G) wz wa wt wl,
    world β n z wz → earlyRun β a wa → tagsAt a.transcript (tagParts z.tags a.transcript) wt → sparse 0 vals l wl → j ∈ seats a.transcript.task →
    Ev E (pair (pair (pair wz wa) wt) (pair wl (code j)))
      (j ∉ G.corrupt ∧ ((a.transcript.past.length = 2 ∧ z.KeysDiffer a j) ∨ untagged a z.tags l j)) (sized 2) g (13 * 2 ^ 30 + 8 * π) :=
  ⟨_, fun E β π _ _ n z a l j wz wa wt wl h₀ h₁ h₂ h₃ e => by
    have : Has _ a wa := ⟨h₁⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    have g₀ := use3 (E := E) (v := pair (pair (pair wz wa) wt) (pair wl (code j))) (fetch h₀) (ev a) (ev j) fun _ _ _ p p' p'' =>
      p''.1 ▸ (parted_made k).spec E β π n z a j _ _ p p' e
    have g₁ := ev_cell (E := E) (v := pair (pair (pair wz wa) wt) (pair wl (code j))) (fetch h₃) (ev j)
    have g₂ := keyedBy.get (f := (tagParts z.tags a.transcript).2) ((fetch h₂).comp (c' := .snd) fun _ q => ⟨_, 1, rfl, q.2, le_rfl⟩)
      (ev_ekey (ev j) (ev a.party) g₁) ⟨h₁.1.1, g₁.fact fun _ q => q.2⟩
    have g₃ := world_flags (E := E) (v := pair (pair (pair wz wa) wt) (pair wl (code j))) (fetch h₀)
    exact (Ev.want (e := ¬ j ∈ G.corrupt ∧ ((a.transcript.past.length = 2 ∧ z.KeysDiffer a j) ∨ ¬ (tagParts z.tags a.transcript).2 (j, a.party, l j)))
      (r := sized 2)).le (by simp only [wd_eq, sizes]; omega), Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code
