import Stateless.Steps.Proof.Completes.Evaluator
/-! # The rounds of an honest session, up to reply `E + 3`

By induction on the rounds, each party's replay gives the messages of the session, so the coordinator delivers them and each
party opens them under the common view. -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R)

/-- A message on its link. -/
def wireOf (n : ℕ) (V : B64) (x y : Place) : Payload P → Wire P
  | .sealed b => w.onLink n V x y b
  | m => (m, w.dr (.link (w.s.party x) (w.s.party y) V m))

theorem res_wireOf (n : ℕ) (V : B64) (x y : Place) (m : Payload P) :
    res w.o (encrypt w.h w.s n V x y m) = some (w.wireOf n V x y m) := by
  cases m with
  | sealed b => exact w.res_encrypt ..
  | _ => simp only [encrypt, res_bind, res_pure, w.dr_eq, Option.bind_some]; rfl

/-- The state with the view and the streams of round `n`. -/
def draw (y : Place) (n : ℕ) (z : Run P Unit) : Run P Unit :=
  { z with views := update z.views n (w.V n)
           stA := update z.stA n (if n ≤ w.s.C.E + 1 ∧ y ≠ 2 then w.dr (.adder w.s.S.E₂ (w.V n)) else 0)
           stB := update z.stB n (if n ≤ w.s.C.E + 1 ∧ y ≠ 1 then w.dr (.adder w.s.S.E₁ (w.V n)) else 0) }
/-- The role's part of a round. -/
def role (y : Place) (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Unit) : Option (Said P × Run P Unit) :=
  if y = 0 then (ev w.o (dealerRound w.h w.A w.s w.l n inbox z)).map (·, z)
  else ev w.o (evaluatorRound w.h w.A w.s w.l w.g y n inbox z)

variable {w} {y : Place} {n : ℕ} {z : Run P Unit}
theorem Drawn.succ (hd : w.Drawn y n z) : w.Drawn y (n + 1) (w.draw y n z) := by
  refine ⟨fun m hm => ?_, fun hy m hm => ?_, fun hy m hm => ?_⟩ <;> by_cases e : m = n
  · subst e; exact update_self ..
  · exact (update_of_ne e ..).trans (hd.views m (by omega))
  · subst e; simp only [draw, update_self, a, hy, ne_eq, not_false_eq_true, and_true]
  · exact (update_of_ne e ..).trans (hd.stA hy m (by omega))
  · subst e; simp only [draw, update_self, b, hy, ne_eq, not_false_eq_true, and_true]
  · exact (update_of_ne e ..).trans (hd.stB hy m (by omega))

theorem ev_round {inbox : Place → Option (Payload P)} {said : Said P} {z' : Run P Unit}
    (h : w.role y n inbox (w.draw y n z) = some (said, z')) :
    ev w.o (round w.h w.A w.s w.l w.g y n (w.V n) inbox z) =
      some (said, { z' with sent := fun x => (said.out x).map (w.wireOf n (w.V n) y x) }) := by
  have sent := res_each w.o (fun x : Place => (said.out x).elim (pure none) fun m => some <$> encrypt w.h w.s n (w.V n) y x m)
    (fun x => (said.out x).map (w.wireOf n (w.V n) y x)) fun x => by
      cases said.out x with
      | none => rfl
      | some m => rw [Option.elim_some, res_map, res_wireOf]; rfl
  have take {α : Type} (c : Prop) [Decidable c] (j : Party) (f : Planes → OptionT (Prog Q R) α) :
      ev w.o (if c then OptionT.lift (w.h.draw (.adder j (w.V n))) >>= f else pure 0 >>= f) =
        ev w.o (f (if c then w.dr (.adder j (w.V n)) else 0)) := by
    split_ifs
    · rw [ev_bind, ev_lift, w.dr_eq]; rfl
    · rw [ev_bind]; rfl
  unfold role draw at h
  unfold round
  dsimp only
  rw [take, take]
  by_cases e : y = 0
  · rw [if_pos e] at h ⊢
    rw [Option.map_eq_some_iff] at h
    obtain ⟨said', h, h'⟩ := h
    cases h'
    simp only [ev_bind, ev_lift, ev_pure, ev_map, h, sent, Option.map_some, Option.bind_some]
  · rw [if_neg e] at h ⊢
    simp only [ev_bind, ev_lift, ev_pure, h, sent, Option.bind_some]

theorem ev_open (hv : z.views n = w.V n) (hs : z.sent = w.sent n y) :
    ev w.o (openDelivery w.h w.s y n ⟨fun x => w.sent n x y, fun x y => w.slot (w.sent n x y)⟩ z) =
      some (w.inbox n y, w.ro (.next (w.V n) fun x y => w.slot (w.sent n x y))) := by
  have self (x) : ¬ w.s.Due n x x := fun h => h.1 rfl
  unfold openDelivery
  rw [ev_bind, ev_need _ fun x => ⟨by simp [sent, self, slot], by simp only [sent]; split_ifs <;> simp [*]⟩, Option.bind_some,
    ev_bind, ev_each _ _ (w.inbox n y) fun x => ?_, Option.bind_some, ev_bind, ev_lift, hv, w.ro_eq]
  · rfl
  · split_ifs with h
    · rw [h, inbox, if_neg (self y)]; rfl
    · simp only [ev_bind, ev_lift, res_slotOf, Option.bind_some, hs, ev_need _ trivial, hv]
      simp only [sent, inbox]
      split_ifs
      · simp only [ev_map, ev_decrypt]; rfl
      · rfl

theorem Says.sent {said : Said P} (h : w.Says n y said) :
    (fun x => (said.out x).map (w.wireOf n (w.V n) y x)) = w.sent n y := by
  funext x
  obtain ⟨h1, h2⟩ | ⟨h1, b, h2, h3⟩ := h x
  · rw [h2, Scene.sent, if_neg h1]; rfl
  · rw [h2, Scene.sent, if_pos h1]; exact congrArg some (w.onLink_congr _ h3)

theorem last_zero : w.s.last 0 = w.s.C.E + 2 := if_pos rfl
theorem le_last (hy : y ≠ 0) : w.s.C.E + 4 ≤ w.s.last y := by
  unfold Sess.last; rw [if_neg hy]; split_ifs <;> omega

/-- The role's part of reply `n + 1` gives the messages of the session. -/
theorem role_gives (hn : n + 1 ≤ w.s.C.E + 3) (hl : n + 1 ≤ w.s.last y) (hd : w.Drawn y (n + 2) z)
    (hh : y ≠ 0 → w.Holds y (n + 1) z) : w.Gives y (n + 1) (w.role y (n + 1) (w.inbox n y) z) := by
  unfold role
  split_ifs with hy
  · subst hy
    rw [last_zero] at hl
    have : ∃ said, ev w.o (dealerRound w.h w.A w.s w.l (n + 1) (w.inbox n 0) z) = some said ∧ w.Says (n + 1) 0 said := by
      obtain h | h | h : n + 1 ≤ w.s.C.E ∨ n = w.s.C.E ∨ n = w.s.C.E + 1 := by omega
      · exact dealer_low h hd _
      · rw [h] at hd ⊢; exact dealer_prove hd _
      · rw [h] at hd ⊢; exact dealer_verdict hd
    obtain ⟨said, e, hs⟩ := this
    exact ⟨said, z, by rw [e]; rfl, hs, hd, fun h => absurd rfl h⟩
  · have hh := hh hy
    obtain h | h | h : n ≤ w.s.C.E ∨ n = w.s.C.E + 1 ∨ n = w.s.C.E + 2 := by omega
    · exact evaluator_low h hy hd hh
    · rw [h] at hd hh ⊢; exact evaluator_check hy hd hh
    · rw [h] at hd hh ⊢; exact evaluator_unmask hy hd hh

variable (w)
/-- Each party that has not finished gives reply `n` of the session. -/
def At (n : ℕ) : Prop := ∀ y, n ≤ w.s.last y → ∃ said z, w.replay y (w.dels n y) = some (said, z) ∧ z.sent = w.sent n y ∧
  w.Drawn y (n + 1) z ∧ (y ≠ 0 → w.Holds y (n + 1) z)

theorem at_zero : w.At 0 := by
  intro y _
  have hd : w.Drawn y 1 (w.draw y 0 blank) := Drawn.succ ⟨fun _ h => by omega, fun _ m hm => (if_neg (by omega)).symm,
    fun _ m hm => (if_neg (by omega)).symm⟩
  have : w.Gives y 0 (w.role y 0 (fun _ => none) (w.draw y 0 blank)) := by
    unfold role
    split_ifs with hy
    · subst hy
      obtain ⟨said, e, hs⟩ := dealer_low (Nat.zero_le _) hd fun _ => none
      exact ⟨said, _, by rw [e]; rfl, hs, hd, fun h => absurd rfl h⟩
    · exact evaluator_zero hy hd ⟨fun _ => w.gotTo_zero.symm, (w.upTo_zero _).symm, (w.upTo_zero _).symm, fun h => by omega,
        fun h => by omega⟩ _
  obtain ⟨said, z, e, hs, hd, hh⟩ := this
  refine ⟨said, { z with sent := fun x => (said.out x).map (w.wireOf 0 (w.V 0) y x) }, ?_, hs.sent, ⟨hd.1, hd.2, hd.3⟩, fun hy => have := hh hy; ⟨this.1, this.2, this.3, this.4, this.5⟩⟩
  unfold replay
  erw [ev_round e]
  rfl

variable {w}
theorem At.outs (h : w.At n) (hn : n ≤ w.s.C.E + 3) : w.outs (w.dels n) = w.sent n := by
  funext x y
  by_cases hl : n ≤ w.s.last x
  · obtain ⟨said, z, e, hs, -⟩ := h x hl
    obtain ⟨m, e', ho, -⟩ := w.reply_of (ds := w.dels n) (by rwa [length_dels]) e
    rw [Scene.outs, e', Option.bind_some, ho, hs]
  · have hx : x = 0 := by by_contra hx; have := le_last (w := w) hx; omega
    subst hx
    obtain rfl : n = w.s.C.E + 3 := by rw [last_zero] at hl; omega
    rw [Scene.outs, reply, ev, w.res_late (ds := w.dels _) (by rw [length_dels]; omega), sent, if_neg (by simp [due_three])]
    rfl

/-- The replay with one more delivery runs the next round on the messages of the session. -/
theorem At.next (h : w.At n) (hn : n ≤ w.s.C.E + 3) (hl : n + 1 ≤ w.s.last y) : ∃ z, w.Drawn y (n + 1) z ∧
    (y ≠ 0 → w.Holds y (n + 1) z) ∧
    w.replay y (w.dels (n + 1) y) = ev w.o (round w.h w.A w.s w.l w.g y (n + 1) (w.V (n + 1)) (w.inbox n y) z) := by
  obtain ⟨said, z, e, hs, hd, hh⟩ := h y (by omega)
  refine ⟨z, hd, hh, ?_⟩
  rw [dels, replay_concat, e, Option.bind_some, length_dels, V, h.outs hn, step, ev_bind, ev_open (hd.views n (by omega)) hs]
  rfl

theorem at_le (n : ℕ) (hn : n ≤ w.s.C.E + 3) : w.At n := by
  induction n with
  | zero => exact w.at_zero
  | succ n ih =>
    intro y hl
    obtain ⟨z, hd, hh, e⟩ := (ih (by omega)).next (by omega) hl
    obtain ⟨said, z', e', hs, hd', hh'⟩ := role_gives hn hl hd.succ fun hy => have := hh hy; ⟨this.1, this.2, this.3, this.4, this.5⟩
    exact ⟨said, _, e.trans (ev_round e'), hs.sent, ⟨hd'.1, hd'.2, hd'.3⟩,
      fun hy => have := hh' hy; ⟨this.1, this.2, this.3, this.4, this.5⟩⟩
end Scene
end Stateless.Steps.Honest
