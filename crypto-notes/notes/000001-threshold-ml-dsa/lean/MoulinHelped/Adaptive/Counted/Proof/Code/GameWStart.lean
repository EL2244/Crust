import MoulinHelped.Adaptive.Counted.Proof.Code.GameWorld
import MoulinHelped.Adaptive.Counted.Proof.Code.GameZero
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatOk
/-! # The start and the abort of a run -/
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
variable {G : Setup} {α γ O Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s : ℕ}

theorem closes_all {ok : Q → Prop} {P : γ → Prop} (h : ∀ x, ok x) (h' : ∀ x, P x) : ∀ p : PartySteps G O Q R γ, Closes ok P p
  | .done x => h' x | .fail => trivial | .send _ k => fun r l => closes_all h h' (k r l) | .ask x k => ⟨h x, fun y => closes_all h h' (k y)⟩
theorem asks_none {N : ℕ} : ∀ (p : PreCommit G γ) n, Asks N p n
  | .done _, _ => trivial | .fail, _ => trivial | .send _ k, _ => fun r l => asks_none (k r l) N | .ask x _, _ => x.elim
theorem admits_made (k : Kit G) : Made (2 ^ 18) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) s (j : Party G) t wz ws wt, n < 2 ^ 300 →
    world β n z wz → state β n s ws → draft β t wt →
    Ev E (pair (pair wz ws) (pair (code j) wt)) (Admits z s j t) (sized 2) g (2 ^ 31 + 8599 * π) :=
  ⟨_, fun E β π _ _ n z s j t wz ws wt hn h₀ h₁ h₂ => by
    have : Has _ z wz := ⟨h₀⟩; have : Has seat j (code j) := ⟨rfl, seat_size j⟩
    refine' ((call1 ((ok_made G).spec k E β π) (fetch h₂)).andThen fun e => ?ga).le ?gb
    case ga =>
      have : Has _ t wt := ⟨h₂.2 e⟩
      have g₀ := (ev_count (E := E) (v := pair (pair wz ws) (pair (code j) wt)) (ev z.runs) (fun _ u => u.1) h₀.1.2.1).cnt hn
      have g₁ := use3 (E := E) (v := pair (pair wz ws) (pair (code j) wt)) (fetch h₁) (ev t) (ev j) fun _ _ _ p p' p'' =>
        p''.1 ▸ (recShare_made k).spec E β π n s t j _ _ p p'
      have g₂ := world_flags (E := E) (v := pair (pair wz ws) (pair (code j) wt)) (ev z)
      exact (Ev.want (e := ((j ∈ t.parties ∨ j ∈ t.receivers) ∧ ¬ j ∈ G.corrupt) ∧ z.runs.length < G.maxRuns ∧ (s.share t j).isSome)
        (r := sized 2)).test (by simp)
    case gb => simp only [wd_eq, sizes, add_max, max_add, max_le_iff]; (repeat' apply And.intro) <;> omega, Sized.out.trans (by decide +kernel)⟩
def startFee (π : ℕ) (N : Counts) : ℕ := onwardFee π N + 2 ^ 38 + 8700 * π
theorem onStart_made (k : Kit G) (C : Codes) : Made (2 ^ 28 + 2 ^ 20 + 4 * C.size) fun g =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N, Hooked β E δ J Y C N →
    ∀ I n (z : World G) s (j : Party G) t wz ws wt, n + 4 < 2 ^ 299 → world β n z wz → state β n s ws → draft β t wt →
    _root_.Cost.Ex E δ J (pair (pair wz ws) (pair (code j) wt)) ((begin (Y.mode I) j t z).run s)
      (_root_.Cost.both (_root_.Cost.both said (world β (n + 1 + 1))) (state β (n + 4))) g (startFee π N) :=
  ⟨_, fun E β π L δ Q R J _ Y N hk I n z s j t wz ws wt hn h₀ h₁ h₂ => by
    have : Has _ z wz := ⟨h₀⟩
    rw [start_eq]
    refine' exLe (exIte ((admits_made k).spec E β π n z s j t wz ws wt (by omega) h₀ h₁ h₂) (fun e => ?ga) fun _ =>
      exPure (ev_pair (ev_pair ev_quiet (fetch (h₀.mono (by omega)))) (fetch (h₁.mono (by omega))))) ?gb
    case ga =>
      have e₀ : j ∈ seats t := mem_seats.2 (mem_sdiff.1 e.2.1).1
      have e₁ : Numbered (z.runs ++ [fresh0 j t]) := fun c b q => by
        rcases lt_or_ge c z.runs.length with g | g
        · exact h₀.1.1 c b (by rwa [List.getElem?_append_left g] at q)
        · rw [List.getElem?_append_right g] at q
          obtain rfl := List.mem_singleton.1 (List.mem_of_getElem? q); simp [fresh0]
      have g₀ : Ev E (pair (pair wz ws) (pair (code j) wt)) (fresh0 j t) (earlyRun β) _ _ :=
        ev_running e₀ (fun e => by simp [fresh0] at e) (fetch (r := cnt) (u := code j) ⟨rfl, (seat_size j).trans (by decide)⟩)
          (ev_digest0 (fetch (h₂.2 e.1))) (Ev.as (ev_pair (r := atSeats t (maybe arcs)) (x := fun _ => none)
            (evEnd.as fun _ e _ _ => by rw [e]; exact get_zero _) (ev_pair (r := handedAt t) (x := (0 : Bool → Party G → MoulinMajority.Vals))
              (c := .pair (.num 0) (.num 0)) (m := 3) ⟨_, _, rfl, ⟨⟨fun _ _ => (get_zero _).symm ▸ vals_zero, by decide⟩,
                ⟨fun _ _ => (get_zero _).symm ▸ vals_zero, by decide⟩, rfl⟩, le_rfl⟩
              (diths0_made.spec E _))) fun _ => id) evNone evNone (evEnd.as fun _ e => e)
      refine' exKeep g₀ fun wa ha => exUse2 ((ev_world (z := { z with runs := z.runs ++ [fresh0 j t] }) e₁
        (by simpa using h₀.1.2.1) (h₀.1.2.2.trans (Nat.le_succ n)) (use2 (ev z.runs) (ev_snd ha) fun _ _ p p' =>
          (earlyPush_made G).spec E β _ _ _ _ p p' (by have := h₀.1.2.1; omega)) (ev z.tags) (ev z.tables) (ev z.committed) (world_flags (ev z))).two
        (fetch h₁)) (ev_three ((ev_count (ev z.runs) (fun _ u => u.1) h₀.1.2.1).cnt (by omega)) (ev_snd ha) (going.start (K := earlyKind G) (d := ⟨t, []⟩) 30
          (evEnd.as fun _ _ => rfl) (early_within L.ok.1 e.1 j) (by decide) (by simp) (by decide)
          (closes_all (fun _ => trivial) (fun _ => (by decide : 30 ≤ 31)) _) (asks_none _ _))) (n := onwardFee π N) ?gc
      case gc =>
        rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, _, rfl, p₂, p₃, p₄⟩
        exact (onward_made k C).spec E β π δ Q R J Y N hk I (n + 1) n _ s _ _ _ _ _ _ _ _ (by omega) hn nofun p₀ p₁ p₂ p₃ p₄
          ⟨fresh0 j t, by simp, rfl⟩ (e₁.same (by simp))
    case gb => rw [startFee]; exact billed β π (onwardFee π N) n n n L.large.2.1 (by decide +kernel),
  by exact Sized.out.trans (by simp only [sizes, sizes']; omega)⟩

theorem ev_lock' {x : Step} (h : Ev E v x step c m) : Ev E v (isLock x = true) (sized 2) (ap .eq (.comp .fst c) (.num 1)) (m + 16) :=
  ((h.comp (c' := .fst) (m' := 1) (e' := x) (r' := fun x u => ∃ i < 7, u = num i ∧ (i = 1 ↔ x = .commit)) fun w u => ⟨_, _, rfl, by
    cases x
    exacts [⟨0, by decide, u.2, by simp⟩, ⟨1, by decide, u.2, by simp⟩, ⟨2, by decide, u.2.1, by simp⟩, ⟨3, by decide, u.2.1, by simp⟩,
      ⟨4, by decide, u.2.1, by simp⟩, ⟨5, by decide, u.2.1, by simp⟩,
      let ⟨_, _, _, _, _, e, _⟩ := u.2; ⟨6, by decide, e ▸ rfl, by simp⟩], le_rfl⟩).op (k := 6) .eq (evTag 1) (by
    rintro _ _ ⟨i, e, rfl, g⟩ rfl
    have := Nat.size_le.2 (e.trans (by decide : 7 < 2 ^ 3))
    refine ⟨⟨?_, by simp only [Op.run]; split_ifs <;> decide⟩, by simp only [Op.run, Val.size, sizes]; omega⟩
    cases x <;> simp_all [Op.run, code, isLock])).le (by simp only [sizes]; omega)
theorem stop_made (k : Kit G) : Made (2 ^ 16) fun g => ∀ E β π [Lends E G k β π] [Bad] n (z : World G) s (c : ℕ) a wz wc wa,
    world β n z wz → cnt c wc → earlyRun β a wa → z.runs[c]? = some a → Ev E (tuple [wz, wc, wa])
      (if Discloses a then .disclosed (z.own a).streams a.own.2 else .quiet) (fun y => said (masked (.abort c) (z, s) y)) g (2 ^ 33 + 2 ^ 9 * π) :=
  ⟨_, fun E β π _ _ n z s c a wz wc wa h₀ h₁ h₂ e => by
    have : Has _ a wa := ⟨h₂⟩
    rw [tuple3]
    have g₀ := Ev.caseOption (E := E) (v := pair wz (pair wc (pair wa (num 0)))) (r' := sized 2)
      (fun o : Option (Outgoing G (PartyState G) × Message G) => o.elim True fun y => ¬ isLock y.1.step = true) (ev a.log.head?) (ev_true trivial) fun y =>
      have := ev_lock' (E := E) (v := pair (pair wz (pair wc (pair wa (num 0)))) y.w) (ev y.a.1.step)
      Ev.want (e := ¬ isLock y.a.1.step = true)
    refine' (evIte ((Ev.want (e := (waiting a).isSome ∧ ¬ a.transcript.task.attempts = 0 ∧ ¬ a.transcript.past = [] ∧
      a.log.head?.elim True fun y => ¬ isLock y.1.step = true) (r := sized 2)).test ?ga) (fun _ => ?gb) fun _ => ?gc).le ?gd
    case ga =>
      have := h₂.1.2
      refine and_congr ?_ (and_congr_right fun _ => and_congr_right fun _ => by cases a.log.head? <;> simp)
      unfold waiting; cases e : a.wait <;> cases e' : a.log <;> simp_all
    case gb =>
      refine ((use2 (fetch h₀) (ev a) ((ownAll_made k).spec E β π n z a)).place (y := (z.own a).streams)
        (r' := laidAt a.transcript.task (2 ^ 36 + 1) arcs) 0 (fun _ q => q.2) |>.two (ev_dith (ev a))).tag 3 ?_
      rintro _ ⟨w, _, rfl, p, p'⟩
      refine ⟨rfl, ⟨fun j => ?_, (p.2.2 fun _ _ q => q.2).trans (by decide)⟩, p'⟩
      by_cases u : j ∈ seats a.transcript.task
      · simpa [e, u, Val.snd, Val.fst] using p.1 j u
      · simpa [e, u, Val.snd, Val.fst, p.2.1 j u] using arcs_zero
    case gc => exact ev_quiet.as fun _ => id
    case gd => simp only [wd_eq, sizes, add_max, max_add, max_le_iff]; (repeat' apply And.intro) <;> omega, Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code
