import Stateless.Steps.Proof.Completes.Last
/-! # Replies `E + 4` to `E + 7` of an honest session for attempts

If steps 6 to 9 answer the messages `m6`, `m7` and `m8` on right roundings, the session carries them, and reply `E + 7` of `E₁` holds
what step 9 gives. -/
noncomputable section
namespace Stateless.Steps.Honest
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Item Claims Finals)

namespace Scene
variable {P : Setup} {Q : Type} {R : Q → Type} (w : Scene P Q R) (m6 m7 : Claims) (m8 : Finals) (σ : Item → Option Sig)

/-- Steps 6 to 9 answer on right roundings. -/
structure Answers : Prop where
  kind : w.s.kind = .attempts
  six : ∀ o, w.Right o → w.six (w.ctx 2) o = m6
  seven : ∀ o, w.Right o → ev w.o (w.h.step7 (w.ctx 1) () o m6) = some m7
  eight : ∀ o, w.Right o → ev w.o (w.h.step8 (w.ctx 2) () o m7) = some m8
  formed : Formed8 w.s.S m7 m8
  nine : ∀ o, w.Right o → ev w.o (w.h.step9 (w.ctx 1) () o m6 m8) = some σ

/-- The messages of reply `E + 4 + n`. -/
def late (n : ℕ) (x y : Place) : Option (Payload P) :=
  if n = 0 ∧ x = 2 ∧ y = 1 then some (.six m6) else if n = 1 ∧ x = 1 ∧ y = 2 then some (.seven m7)
  else if n = 2 ∧ x = 2 ∧ y = 1 then some (.eight m8) else none
/-- The same on their links. -/
def lateSent (n : ℕ) (x y : Place) : Option (Wire P) :=
  (late m6 m7 m8 n x y).map (w.wireOf (w.s.C.E + 4 + n) (w.V (w.s.C.E + 4 + n)) x y)
/-- What an evaluator holds after reply `E + 4 + n`. -/
structure Keeps (y : Place) (n : ℕ) (z : Run P Unit) : Prop where
  right : w.Right z.out
  memo : z.memo = some ()
  tags : z.tags = (w.ctx y).tags
  msgs : y = 1 → 1 ≤ n → z.m6 = m6 ∧ z.m7 = m7
/-- Each evaluator that has not finished gives reply `E + 4 + n`. -/
def AtLate (n : ℕ) : Prop := ∀ y ≠ 0, w.s.C.E + 4 + n ≤ w.s.last y → ∃ said z,
  w.replay y (w.dels (w.s.C.E + 4 + n) y) = some (said, z) ∧ z.sent = w.lateSent m6 m7 m8 n y ∧
    w.Drawn y (w.s.C.E + 4 + n + 1) z ∧ w.Keeps m6 m7 y n z ∧ (n = 3 → said.sig = σ)

variable {w m6 m7 m8 σ} {n : ℕ} {y : Place} {z : Run P Unit}
theorem due_late (hk : w.s.kind = .attempts) (x y : Place) :
    w.s.Due (w.s.C.E + 4 + n) x y ↔ (late (P := P) m6 m7 m8 n x y).isSome := by
  have : (late (P := P) m6 m7 m8 n x y).isSome ↔ (n = 0 ∧ x = 2 ∧ y = 1) ∨ (n = 1 ∧ x = 1 ∧ y = 2) ∨ (n = 2 ∧ x = 2 ∧ y = 1) := by
    unfold late; split_ifs <;> simp [*]
  simp only [this, Sess.Due, hk, show ¬ w.s.C.E + (4 + n) ≤ w.s.C.E by omega, add_assoc, Nat.add_left_cancel_iff, if_false, true_and,
    show 4 + n ≠ 1 by omega, show 4 + n ≠ 2 by omega, show 4 + n ≠ 3 by omega, ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_two]
  omega

theorem ev_decrypt_late {x : Place} {m : Payload P} (h : late m6 m7 m8 n x y = some m) (k : ℕ) (V : B64) :
    ev w.o (decrypt w.h w.s k V x y (w.wireOf k V x y m)) = some m := by
  unfold late at h
  split_ifs at h <;> cases h <;>
    rw [decrypt, ev_bind, ev_lift, w.dr_eq, Option.bind_some, ev_bind, ev_need _ (by rfl), Option.bind_some] <;> rfl

theorem ev_open_late (hk : w.s.kind = .attempts) (hv : z.views (w.s.C.E + 4 + n) = w.V (w.s.C.E + 4 + n))
    (hs : z.sent = w.lateSent m6 m7 m8 n y) :
    ev w.o (openDelivery w.h w.s y (w.s.C.E + 4 + n) ⟨fun x => w.lateSent m6 m7 m8 n x y,
      fun x y => w.slot (w.lateSent m6 m7 m8 n x y)⟩ z) = some (fun x => late m6 m7 m8 n x y,
        w.ro (.next (w.V (w.s.C.E + 4 + n)) fun x y => w.slot (w.lateSent m6 m7 m8 n x y))) := by
  have self (x) : late (P := P) m6 m7 m8 n x x = none := by
    have := (due_late (m6 := m6) (m7 := m7) (m8 := m8) (n := n) hk x x).not.1 fun h => h.1 rfl
    simpa using this
  unfold openDelivery
  rw [ev_bind, ev_need _ fun x => ⟨by simp [lateSent, self, slot], by simp [lateSent, due_late (m6 := m6) (m7 := m7) (m8 := m8) hk]⟩,
    Option.bind_some, ev_bind, ev_each _ _ (fun x => late m6 m7 m8 n x y) fun x => ?_, Option.bind_some, ev_bind, ev_lift, hv,
    w.ro_eq]
  · rfl
  · split_ifs with h
    · rw [h, self]; rfl
    · simp only [ev_bind, ev_lift, res_slotOf, Option.bind_some, hs, ev_need _ trivial, hv]
      simp only [lateSent]
      rcases e : late m6 m7 m8 n x y with _ | m
      · rfl
      · simp only [Option.map_some, ev_map, ev_decrypt_late e]

theorem AtLate.outs (h : w.AtLate m6 m7 m8 σ n) (hk : w.s.kind = .attempts) (hn : n ≤ 2) :
    w.outs (w.dels (w.s.C.E + 4 + n)) = w.lateSent m6 m7 m8 n := by
  funext x y
  by_cases hx : x = 0
  · subst hx
    rw [Scene.outs, reply, ev, w.res_late (ds := w.dels _) (by rw [length_dels, last_zero]; omega)]
    simp [lateSent, late]
  · have hl : w.s.C.E + 4 + n ≤ w.s.last x := by simp only [Sess.last, hk, if_neg hx, reduceCtorEq, if_false]; split_ifs <;> omega
    obtain ⟨said, z, e, hs, -⟩ := h x hx hl
    rw [Scene.outs, w.reply_eq (ds := w.dels _) (by rwa [length_dels]) e, Option.bind_some, hs]

theorem Answers.at_zero (h : w.Answers m6 m7 m8 σ) (hc : Computes) : w.AtLate m6 m7 m8 σ 0 := by
  intro y hy _
  obtain ⟨said, o, z, e, he, hd, rfl, hm, ht, hs⟩ := replay_last (w := w) hc hy
  refine ⟨said, z, e, ?_, hd, ⟨he.right, hm, ht, fun _ h => by omega⟩, fun h => by omega⟩
  rw [hs, he.out h.kind, h.six _ he.right]
  funext x
  simp only [lateSent, late, true_and, zero_ne_one, false_and, if_false, show (0 : ℕ) ≠ 2 by omega, add_zero]

theorem Answers.role (h : w.Answers m6 m7 m8 σ) (hy : y ≠ 0) (hn : n ≤ 2) (hl : y = 2 → n ≤ 1) (hz : w.Keeps m6 m7 y n z) :
    ∃ said z', ev w.o (evaluatorRound w.h w.A w.s w.l w.g y (w.s.C.E + 4 + n + 1) (fun x => late m6 m7 m8 n x y) z) =
      some (said, z') ∧ said.out = late m6 m7 m8 (n + 1) y ∧ z'.views = z.views ∧ z'.stA = z.stA ∧ z'.stB = z.stB ∧
      w.Keeps m6 m7 y (n + 1) z' ∧ (n + 1 = 3 → said.sig = σ) := by
  have memo : ev w.o (some' z.memo) = some () := by rw [hz.memo]; rfl
  have ctx : (⟨y, w.s, w.l, w.g, z.tags⟩ : Ctx) = w.ctx y := by rw [hz.tags]; rfl
  unfold evaluatorRound
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), ev_bind, memo, Option.bind_some, if_neg (by omega),
    ctx]
  obtain rfl | rfl := evaluator_cases hy
  · obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · erw [ev_bind, ev_need _ rfl, Option.bind_some, ev_bind, h.seven _ hz.right]
      exact ⟨_, _, rfl, funext fun x => by simp [late, across], rfl, rfl, rfl, ⟨hz.1, hz.2, hz.3, fun _ _ => ⟨rfl, rfl⟩⟩,
        fun h => by omega⟩
    · exact ⟨_, _, rfl, funext fun x => by simp [late, Said.only], rfl, rfl, rfl, ⟨hz.1, hz.2, hz.3, fun _ _ => hz.msgs rfl le_rfl⟩,
        fun h => by omega⟩
    · obtain ⟨e6, e7⟩ := hz.msgs rfl (by omega)
      erw [ev_bind, e6, e7, ev_need _ ⟨rfl, h.formed⟩, Option.bind_some, ev_bind, h.nine _ hz.right]
      exact ⟨_, _, rfl, funext fun x => by simp [late], rfl, rfl, rfl, ⟨hz.1, hz.2, hz.3, fun _ _ => ⟨e6, e7⟩⟩, fun _ => rfl⟩
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by have := hl rfl; omega
    · exact ⟨_, _, rfl, funext fun x => by simp [late, Said.only], rfl, rfl, rfl, ⟨hz.1, hz.2, hz.3, fun h => absurd h (by decide)⟩,
        fun h => by omega⟩
    · erw [ev_bind, ev_need _ rfl, Option.bind_some, ev_bind, h.eight _ hz.right]
      exact ⟨_, _, rfl, funext fun x => by simp [late, across], rfl, rfl, rfl, ⟨hz.1, hz.2, hz.3, fun h => absurd h (by decide)⟩,
        fun h => by omega⟩

theorem Answers.atLate (h : w.Answers m6 m7 m8 σ) (hc : Computes) (n : ℕ) (hn : n ≤ 3) : w.AtLate m6 m7 m8 σ n := by
  induction n with
  | zero => exact h.at_zero hc
  | succ n ih =>
    intro y hy hl
    have ih := ih (by omega)
    obtain ⟨said, z, e, hs, hd, hz, -⟩ := ih y hy (by omega)
    have hd' := hd.succ
    obtain ⟨said', z', e', ho, h1, h2, h3, hz', hσ⟩ := h.role (z := w.draw y (w.s.C.E + 4 + n + 1) z) hy (by omega)
      (by rintro rfl; simp only [Sess.last, h.kind, reduceCtorEq, if_false, if_true, hy] at hl; omega) ⟨hz.1, hz.2, hz.3, hz.4⟩
    refine ⟨said', { z' with sent := w.lateSent m6 m7 m8 (n + 1) y }, ?_, rfl,
      ⟨h1 ▸ hd'.1, h2 ▸ hd'.2, h3 ▸ hd'.3⟩, ⟨hz'.1, hz'.2, hz'.3, hz'.4⟩, hσ⟩
    have e₂ := ev_round ((if_neg hy).trans e')
    rw [ho] at e₂
    rw [← add_assoc, dels, replay_concat, e, Option.bind_some, length_dels, ih.outs h.kind (by omega), step, ev_bind,
      ev_open_late h.kind (hd.views _ (by omega)) hs, ← ih.outs h.kind (by omega)]
    exact e₂

/-- Each request of the session, up to reply `E + 7`, has its reply. -/
theorem Answers.res_reply (h : w.Answers m6 m7 m8 σ) (hc : Computes) {n : ℕ} (hn : n ≤ w.s.C.E + 7) (y : Place) :
    res w.o (rounds w.h w.A w.l ⟨w.s.party y, w.s, [], w.dels n y⟩ y w.g).run = some (w.reply (w.dels n) y) := by
  by_cases h4 : n ≤ w.s.C.E + 4
  · exact Scene.res_reply hc h4 y
  obtain ⟨k, rfl⟩ : ∃ k, n = w.s.C.E + 4 + k := ⟨n - (w.s.C.E + 4), by omega⟩
  by_cases hl : w.s.C.E + 4 + k ≤ w.s.last y
  · obtain ⟨said, z, e, -⟩ := h.atLate hc k (by omega) y (by rintro rfl; rw [last_zero] at hl; omega) hl
    have e' := w.reply_eq (ds := w.dels _) (by rwa [length_dels]) e
    rw [e']; exact res_of_ev _ e'
  · have e := w.res_late (ds := w.dels (w.s.C.E + 4 + k)) (y := y) (by rw [length_dels]; omega)
    rw [reply, ev, e]; rfl

/-- Reply `E + 7` of `E₁` holds what step 9 gives. -/
theorem Answers.reply_sig (h : w.Answers m6 m7 m8 σ) (hc : Computes) :
    ∃ m, w.reply (w.dels (w.s.C.E + 7)) 1 = some m ∧ m.sig = σ := by
  have hl : w.s.C.E + 4 + 3 ≤ w.s.last 1 := by simp [Sess.last, h.kind]
  obtain ⟨said, z, e, -, -, -, hσ⟩ := h.atLate hc 3 le_rfl 1 (by decide) hl
  exact ⟨_, w.reply_eq (ds := w.dels _) (by rwa [length_dels]) e, hσ rfl⟩
end Scene
end Stateless.Steps.Honest
