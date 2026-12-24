-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyTop`.
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyCheck
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyKept
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyShow
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {β : ℕ} {x : Ctx G}

theorem ev_locking {S : Finset (Party G)} (h : Ev E v S (crew x.t n) c m) (e : n ≤ 256 := by decide) :
    Ev E v ({ echo := S, step := .commit } : Outgoing G (PartyState G)) (sent x.t x.o)
      (five blankBody c (.num 0) (.num 0) (.pair (.num 1) (.num 0))) (m + 31) :=
  (ev_sent (s := { echo := S, step := .commit }) ev_body0 (ev_echo h e).1 (ev_echo h e).2 (ev_bool false) (ev_bool false) ev_lock).le (by omega)
def walked (x : Ctx G) (n : ℕ) : ℕ := if x.t.receivers = ∅ then n + 2 ^ 43 else 21 * 2 ^ 30
theorem steps_made : ∃ F : Code → Code → Code → Code → Code, (∀ c₁ c₂ c₃ c, c₁.size ≤ 2 ^ 18 → c₂.size ≤ 2 ^ 16 → c₃.size ≤ 2 ^ 14 → c.size ≤ 2 ^ 21 →
    (F c₁ c₂ c₃ c).size ≤ 2 ^ 23) ∧ ∀ (G : Setup) E β (x : Ctx G) s s' b q c₁ c₂ c₃ c m n u, ctx0 x u → x.t.slots = 0 →
    Ev E u s (sent x.t x.o) c₁ m → (∀ u₁, ctx x u₁ → Ev E u₁ s' (sent x.t x.o) c₂ (21 * 2 ^ 35)) →
    (∀ r u₁ u₂, ctx x u₁ → common β r u₂ → Ev E (pair u₁ u₂) (b r x.o) body c₃ (11 * 2 ^ 32)) →
    (∀ κ l k u₁ u₂ u₃ u₄, ctx x u₁ → seenAt x l u₂ → upto 30 k u₃ → keptAt x.i x.o κ u₄ → x.t.receivers = ∅ →
      PlaysEarly β E x.t x.o (pair (pair (pair u₁ u₂) u₃) u₄) (q κ l k) (keptAt x.i x.o) c n) →
    PlaysEarly β E x.t x.o u (steps x.t x.i s s' b q) (keptAt x.i x.o) (F c₁ c₂ c₃ c) (max (m + 100) (walked x n)) := by
  apply Exists.intro; refine And.symm ⟨fun G E β x s s' b q c₁ c₂ c₃ c m n u h hk hs hs' hb hq => ?_, fun c₁ c₂ c₃ c e₁ e₂ e₃ e => ?_⟩
  · have h1 := fun (r : Broadcast G) u₁ u₂ u₃ (p₁ : ctx x u₁) (p₂ : common β r u₂) (e : x.t.receivers = ∅) (y : Held (shownAt x)) =>
      Plays.on (v := pair (pair (pair u₁ u₂) u₃) y.w) ((((ev_at' (.comp .fst (.comp .fst .fst)) 5 p₁).two
        (ev_at' (.comp .fst (.comp .snd .snd)) 5 y.ok.2.1)).two (ev_at' (.comp .snd (.comp .snd .snd)) 5 y.ok.2.2)).two
        (use3 (ev_at' (.comp .fst (.comp .fst .fst)) 5 p₁) (ev_at' (.comp .snd (.comp .fst .fst)) 5 p₂) (ev_at' (.comp .fst .snd) 3 y.ok.1)
          fun _ _ _ g₁ g₂ g₃ => ended_made.spec G E β x r y.a.1 _ _ _ ⟨g₁⟩ ⟨g₂⟩ ⟨g₃⟩))
        (p := q (ended x.t r y.a.1) y.a.2.1 y.a.2.2) (by
          rintro _ ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, g₁, g₂⟩, g₃⟩, g₄⟩; exact hq _ _ _ _ _ _ _ g₁ g₂ g₃ g₄ e)
    have h2 := fun (r : Broadcast G) u₁ u₂ (p₁ : ctx x u₁) (p₂ : common β r u₂) (e : x.t.receivers = ∅) =>
      Plays.guard (v := pair u₁ u₂) (f := fun _ => (showing x.t x.i r (b r)).bind fun y => q (ended x.t r y.1) y.2.1 y.2.2)
        (use2 (ev_at' (.comp (placeCode 0) .fst) 3 p₁.1.1) (ev_snd p₂) fun _ _ g₁ g₂ => squared_made.spec G E β x.t r _ _ ⟨g₁⟩ ⟨g₂⟩)
        fun g => Plays.once (hb r u₁ u₂ p₁ p₂) fun u₃ p₃ =>
          Plays.bind (showing_made.spec G E β x r _ u₁ u₂ u₃ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ e g hk) (h1 r u₁ u₂ u₃ p₁ p₂ e)
    have h3 := fun u₁ (p₁ : ctx x u₁) =>
      have : Has ctx x u₁ := ⟨p₁⟩
      Plays.ite (d := inferInstance) (a := walked x n - (pointsFor x.t + 2 ^ 10)) (b := walked x n - (pointsFor x.t + 2 ^ 10))
        (seek E u₁ (x.t.receivers = ∅))
        (fun e => (Plays.fly (f := fun r _ => (require (Squared x.t r)).bind fun _ =>
            (showing x.t x.i r (b r)).bind fun y => q (ended x.t r y.1) y.2.1 y.2.2) (hs' u₁ p₁) fun z =>
          Plays.on ((ev_at' .fst 1 p₁).two (ev_at' (.comp .fst .snd) 3 z.ok.1)) (by
            rintro _ ⟨_, _, rfl, g₁, g₂⟩; exact h2 _ _ _ g₁ g₂ e)).le (by rw [walked, pointsFor, if_pos e, if_pos e]; omega))
        fun e => (Plays.fly (f := fun _ _ => .done (handed x.t)) (ev_locking (seek E u₁ (x.t.parties ∪ x.t.receivers))) fun z =>
          Plays.done (handed_made.spec G E x u₁ this e).inRound).le (by rw [walked, pointsFor, if_neg e, if_neg e]; omega)
    unfold steps
    refine Plays.le (Plays.fly (ev_plain (f := fun _ => {}) ev_body0) fun z => Plays.fly hs.inRound fun _ =>
      Plays.on (ctxFor_made.spec G E x u ⟨h⟩).inRound.inRound h3) ?_
    have : pointsFor x.t + 2 ^ 10 ≤ walked x n := by unfold walked pointsFor; split_ifs <;> omega
    omega
  · have : Sized c₁ (2 ^ 18) := ⟨e₁⟩
    have : Sized c₂ (2 ^ 16) := ⟨e₂⟩
    have : Sized c₃ (2 ^ 14) := ⟨e₃⟩
    have : Sized c (2 ^ 21) := ⟨e⟩
    exact Sized.out.trans (by decide +kernel)
theorem checked_made : Made (2 ^ 21) fun g => ∀ (G : Setup) E β (x : Ctx G) κ l k u₁ u₂ u₃ u₄, ctx x u₁ → seenAt x l u₂ → upto 30 k u₃ →
    keptAt x.i x.o κ u₄ → x.t.receivers = ∅ → PlaysEarly β E x.t x.o (pair (pair (pair u₁ u₂) u₃) u₄) (checked x.t x.i κ l k) (keptAt x.i x.o) g
      (124 * 2 ^ 41 + 2 ^ 10) := by
  apply Exists.intro; refine ⟨fun G E β x κ l k u₁ u₂ u₃ u₄ p₁ p₂ p₃ p₄ e => ?_, ?_⟩
  · have : Has ctx x u₁ := ⟨p₁⟩
    exact (Plays.bind (Plays.on (x := ()) (s := fun _ w => w = pair (pair u₁ u₂) u₃) (ev_at' .fst 1 rfl) fun _ g =>
      g ▸ check_made.spec G E β x l k u₁ u₂ u₃ this ⟨p₂⟩ ⟨p₃⟩ e) fun z =>
      Plays.fly (f := fun _ _ => .done κ) (ev_locking (seek E _ x.t.parties)) fun _ =>
        Plays.done (ev_at' (.comp .snd (.comp .fst .fst)) 5 p₄)).le (by omega)
  · exact Sized.out.trans (by decide +kernel)
theorem dealing_made : Made (2 ^ 18) fun g => ∀ (G : Setup) E (x : Ctx G) u, ctx0 x u →
    Ev E u (dealing x.t x.i) (sent x.t x.o) g (98 * 2 ^ 35 + 2 ^ 10) :=
  ⟨_, fun G E x u h => (ev_plain (f := fun o => { deal := fun b => x.t.plan.entry x.t x.i o b })
    (ev_body ev_vals0 ev_vals0 ev_entry0 (dealt_made.spec G E x u ⟨h⟩) ev_seeds0)).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem member_made : Made (2 ^ 23) fun g => ∀ (G : Setup) E β (x : Ctx G) u, ctx0 x u → x.t.slots = 0 →
    PlaysEarly β E x.t x.o u (x.t.plan.party x.t x.i) (keptAt x.i x.o) g (65 * 2 ^ 42) :=
  ⟨steps_made.choose dealing_made.code squaring_made.code audits_made.code checked_made.code, fun G E β x u h hk => member_eq x.t x.i hk ▸
    (steps_made.choose_spec.2 G E β x _ _ _ _ _ _ _ _ _ _ u h hk (dealing_made.spec G E x u h) (fun u p => squaring_made.spec G E x u ⟨p⟩ hk)
      (fun r _ _ p p' => audits_made.spec G E β x r _ _ ⟨p⟩ ⟨p'⟩ hk) (checked_made.spec G E β x)).le (by unfold walked; split_ifs <;> omega),
    steps_made.choose_spec.1 _ _ _ _ Sized.out (Sized.out.trans (by norm_num)) (Sized.out.trans (by norm_num)) Sized.out⟩
abbrev mute : Code := five blankBody (.num 0) (.num 0) (.num 0) (.num 0)
theorem ev_mute {t : Task G} {o : PartyState G} : Ev E v ({} : Outgoing G (PartyState G)) (sent t o) mute 29 := ev_plain (f := fun _ => {}) ev_body0
theorem ev_ended {t : Task G} {o : PartyState G} {p : PreCommit G γ} {r : _root_.Cost.Rep γ} {h κ u} (H : PlaysEarly β E t o u p r c n) (e : events β never h w)
    (e' : (playE h p).1 = .done κ) : Ev E (pair u w) κ r (.comp (.comp .snd .fst) c) (n + 3 + 1) :=
  (H.out h w e).comp fun u g => ⟨_, _, rfl, by have := g.2; rw [show (play _ h _).1 = _ from e'] at this; exact this.2, le_rfl⟩
theorem outs_made : Made (2 ^ 23 + 10) fun g => ∀ (G : Setup) E β (x : Ctx G) (i : Party G) h κ u w, ctx0 x u → x.t.slots = 0 → events β never h w →
    (playE h (x.t.plan.party x.t i)).1 = .done κ → Ev E (pair u w) κ (keptAt x.i x.o) g (walked x 9 + 4) :=
  ⟨.comp (.comp .snd .fst) (steps_made.choose mute mute blankBody (Plays.stay 0 .snd)), fun G E β x i h κ u w p hk e e' =>
    (ev_ended (steps_made.choose_spec.2 G E β x {} {} (fun _ _ => {}) (fun κ _ _ => .done κ) _ _ _ _ _ _ u p hk ev_mute
      (fun _ _ => ev_mute.le (by omega)) (fun _ _ _ _ _ => ev_body0.le (by omega)) fun _ _ _ _ _ _ _ _ _ _ g _ => Plays.done (ev_snd g)) e
      (steps_done hk e')).le (by unfold walked; split_ifs <;> omega),
    by have := steps_made.choose_spec.1 mute mute blankBody (Plays.stay 0 .snd) (by decide) (by decide) (by decide) (by decide); simp only [Code.size]; omega⟩
end MoulinMajority.Adaptive.Code.Early
