-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.EarlyKept`.
import Moulin.Counted.PhiState
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyFlow
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyRound
import MoulinHelped.Adaptive.Counted.Proof.Code.EarlyShowRoot
open Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinHelped.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {m₁ m₂ m₃ m₄ β : ℕ} {t : Task G} {x : Ctx G} {r : Broadcast G}

def tryOf : Output → ℕ | .nonce i | .cross i | .noise i => i | _ => 0
scoped instance {y : Output} [h : Ev E v y titled c m] : Ev E v (tryOf y) (upto 31) (.comp .snd c) (m + 1 + 1) := h.comp fun _ u =>
  ⟨_, _, rfl, ⟨by rw [u.1]; cases y <;> rfl, by
    have := mem_names.1 u.2 (tryOf y); cases y <;> simp [tryOf] at this ⊢ <;> omega⟩, le_rfl⟩
def endedAt (x : Ctx G) (z : Outputs Fp) (l : ℕ → ℕ) (y : Output) (k : ℕ) : MoulinMajority.Twin := (z.shared y k,
  if y = .tieMask then (if x.t.attempts = 0 ∧ k < 1301 then (x.t.plan.points x.t x.i x.o true k).2 else 0)
  else if y = .macKeys then (if k < (if x.t.attempts = 0 then 1328 else x.t.macCount.2) then
    (x.t.plan.points x.t x.i x.o true ((if x.t.attempts = 0 then 1301 else 5632 * x.t.attempts) + k)).2 else 0)
  else if y = .tagTest then (if x.t.attempts = 0 ∧ k < 112 then (x.t.plan.points x.t x.i x.o true (2629 + k)).2 else 0)
  else if y = .nonce (tryOf y) ∧ (z.revealed (tryOf y)).isSome ∧ k < 2816 then (x.t.plan.points x.t x.i x.o true (2816 * l (tryOf y) + k)).2 else 0)
theorem ended_eq (out : Outputs Affine) (y : Output) : (ended x.t r out).out x.i x.o y = endedAt x (out.map x.at) (candidateOf x.t r) y := by
  funext k; cases y <;> simp [ended, endedAt, tryOf, Outputs.map]
  split_ifs <;> rfl
scoped instance {z : Outputs Fp} [h : Ev E v z outs c m] : Ev E v z.revealed (table (maybe vecP)) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.1, le_rfl⟩
scoped instance {z : Outputs Fp} [h : Ev E v z outs c m] : Ev E v z.shared (table (table fp)) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, u.2.1, le_rfl⟩
theorem ended_made : Made 10000 fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Broadcast G) (out : Outputs Affine) u₁ u₂ u₃, Has ctx x u₁ →
    Has (common β) r u₂ → Has outs (out.map x.at) u₃ → Ev E (pair (pair u₁ u₂) u₃) (ended x.t r out) (keptAt x.i x.o) g (2 ^ 33) := by
  apply Exists.intro; refine ⟨fun G E β x r out u₁ u₂ u₃ h h' h'' => ?_, ?_⟩
  · obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := h''.out
    have e (y : Output) := ended_eq (x := x) (r := r) out y
    generalize hz : out.map x.at = z at h'' p₁ p₂ p₃ p₄ p₅ e
    have h1 := fun (l : Held (fits (2 ^ 12) (table (sized 8 : _root_.Cost.Rep ℕ)) : _root_.Cost.Rep (ℕ → ℕ))) (y : Held titled) =>
      ev_vals (N := 2 ^ 16) (E := E) (v := pair (pair (pair (pair u₁ u₂) u₃) l.w) y.w) (x := endedAt x z l.a y.a) (ev_upto (by decide)) (by decide)
        (fun i _ => by unfold endedAt; exact seekAs _ _ _ _) fun i l => by
          unfold endedAt; rw [p₃ _ _ l, if_neg (by omega : ¬ (x.t.attempts = 0 ∧ i < 1301)), if_neg (c := _ ∧ _ ∧ i < 2816) fun g => absurd g.2.2 (by omega),
            if_neg (c := i < _) (by have := h.out.1.1.guards.2.2; split_ifs <;> omega), if_neg (by omega : ¬ (x.t.attempts = 0 ∧ i < 112)),
            ite_self, ite_self, ite_self]; rfl
    have h2 := hold (endedAt x z) (seek E (pair (pair u₁ u₂) u₃) (candidateOf x.t r)) fun l => ev_keep (h1 l)
    exact (((seek E (pair (pair u₁ u₂) u₃) z.revealed).two h2).as (r' := keptAt x.i x.o) fun _ ⟨_, _, g, q, q'⟩ => g ▸
      ⟨by subst hz; exact q, funext e ▸ q', fun τ l => by subst hz; exact (p₅ τ l).1⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem of_eq (E : Library) (v : Val) {y y' : γ} {p : _root_.Cost.Rep γ} (e : y = y') [h : Ev E v y' p c m] : Ev E v y p c m := e ▸ h
theorem handed_eq : (handed x.t).out x.i x.o = Function.update (Function.update (0 : OutputShares)
    .keyMask (x.t.plan.points x.t x.i x.o true))
    .part (if x.i ∈ x.t.parties then mixed x.t true [(G.point x.i, x.o.curve x.t x.i true 0)] else 0) := by
  funext y; cases y <;> simp [handed, outputs_eq]
theorem handed_made : Made 60000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctx x u → x.t.receivers ≠ ∅ → Ev E u (handed x.t) (keptAt x.i x.o) g (19 * 2 ^ 29) := by
  apply Exists.intro; refine ⟨fun G E x u h e => ?_, ?_⟩
  · have b : bulk x.t true = 382464 := if_neg e
    have b' : span x.t true = 5976 := if_neg e
    have h0 := (ev_pair (seekTo E u (G.point x.i) 128) (ev_curve' (e := 0) (ev_id h.out.1) (ev_bool true) ((ev_num 0 1).upto (by decide))
      (seekTo E u (deepest x.t true) (2 ^ 22)))).two (evNil (r := _root_.Cost.both (upto 128) (lower (deepest x.t true) twin)) (k := 0))
    have := use3 (seek E u x.t) (ev_bool true) (h0.as (e' := [(G.point x.i, x.o.curve x.t x.i true 0)])
      (r' := many (_root_.Cost.both (upto 128) (lower (deepest x.t true) twin)) 128) fun _ ⟨_, _, q, p, p'⟩ => q ▸ (many.cons p p').le (by simp))
      fun _ _ _ p₁ p₂ p₃ => mixed_made.spec G E _ x.t true _ _ _ _ ⟨p₁⟩ ⟨p₂⟩ ⟨p₃⟩ le_rfl
    rw [b, b'] at this
    have h1 := of_eq E u (handed_eq (x := x))
    exact ((evEnd.two h1).as (r' := keptAt x.i x.o) fun _ ⟨_, _, g, q, q'⟩ => by
      subst g; subst q; exact ⟨fun _ => get_zero _, q', fun _ _ => rfl⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

theorem at_cell (y : Bool) (n : ℕ) : x.t.plan.eval x.t x.i x.o (cell y n) = (x.t.plan.points x.t x.i x.o y n).1 := rfl
theorem ev_echo {S : Finset (Party G)} (h : Ev E v S (crew t n) c m) (e : n ≤ 256 := by decide) :
    Ev E v S seatSet c m ∧ ∀ j ∈ S, j ∈ seats t :=
  ⟨h.as fun _ u => crew_set u e, let ⟨_, _, _, u, _⟩ := h.out; crew_seats u⟩
theorem squaring_made : Made 60000 fun g => ∀ (G : Setup) E (x : Ctx G) u, Has ctx x u → x.t.slots = 0 → Ev E u (squaring x.t x.i) (sent x.t x.o) g (21 * 2 ^ 35) := by
  apply Exists.intro; refine ⟨fun G E x u h hk => ?_, ?_⟩
  · have h1 := ev_lower (f := fun n => x.t.plan.eval x.t x.i x.o (cell false n) ^ 2) (seek E u x.t.plan.signs) fun i _ =>
      (seekAs E (pair u i.w) ((x.t.plan.points x.t x.i x.o false i.a).1 * (x.t.plan.points x.t x.i x.o false i.a).1) fp).as
        (r' := fp) fun _ p => by rw [at_cell, sq]; exact p
    have h2 := ev_paddedTo (a := 3) (ev_id h.out.1) ((ev_num 3 3).upto (by decide)) (seek E u x.t.plan.signs) h1
    have h3 := ev_echo (seek E u x.t.parties)
    exact (ev_sent (s := squaring x.t x.i) (ev_summed h2 ((ev_plainr (ev_id h.out) hk).comp fun u p => told_made.spec G E x u ⟨p⟩)) h3.1 h3.2 (ev_bool false) (ev_bool false) ev_other).le
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance {S : Finset ℕ} [h : Ev E v (∀ y ∈ S.sort (· ≤ ·), y < n) (sized b) c m] : Ev E v (S ⊆ range n) (sized 2) c m :=
  h.test (by simp [subset_iff])
theorem squared_made : Made 10000 fun g => ∀ (G : Setup) E β (t : Task G) (r : Broadcast G) u₁ u₂, Has view t u₁ → Has (common β) r u₂ →
    Ev E (pair u₁ u₂) (Squared t r) (sized 2) g (111 * 2 ^ 33) :=
  ⟨_, fun _ E _ t r u₁ u₂ _ _ => by
    have := fun i : Held (upto (2 ^ 21)) => call1 (f := fun y : Fp => y ≠ 0 ∧ IsSquare y) (squareF_made.spec E)
      (seekAs E (pair (pair u₁ u₂) i.w) (r.sum i.a).1 fp)
    unfold Squared; exact Ev.le (seek _ _ _) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem audits_made : Made 11000 fun g => ∀ (G : Setup) E β (x : Ctx G) (r : Broadcast G) u₁ u₂, Has ctx x u₁ → Has (common β) r u₂ → x.t.slots = 0 →
    Ev E (pair u₁ u₂) (audits x.t x.i r x.o) body g (11 * 2 ^ 32) :=
  ⟨_, fun G E β x r u₁ u₂ h h' hk => ((seek E _ (x.t.attempts = 0)).branch (fun _ => test_zero)
    (fun e => ev_body0.as fun _ p => by rw [audits, if_pos e]; exact p)
    fun e => (use2 (ev_plainr (ev_id h.out).inRound hk) (ev_snd h'.out) fun _ _ p p' => audit_made.spec G E β x r _ _ ⟨p⟩ ⟨p'⟩).as fun _ p => by rw [audits, if_neg e]; exact p).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
end MoulinHelped.Adaptive.Code.Early
