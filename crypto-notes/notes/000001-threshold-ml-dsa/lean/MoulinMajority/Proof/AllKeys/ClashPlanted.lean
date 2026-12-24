import MoulinMajority.Proof.AllKeys.ClashNest
import MoulinMajority.Proof.AllKeys.ClashWire
open Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open scoped ENNReal
variable (C : Caps)

theorem nest_congr_on {W Y : Type} (q : PMF Y) (put : ℕ → Y → W → W) (Good : W → Prop)
    (hput : ∀ n v w, Good w → Good (put n v w)) {F G : W → ℝ≥0∞} (h : ∀ w, Good w → F w = G w) :
    ∀ n w, Good w → nest q put n F w = nest q put n G w := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih => exact fun w hw => congrArg _ (funext fun v => ih _ (hput n v w hw))

def planted (F : Plants → ℝ≥0∞) : ℝ≥0∞ :=
  nest keyLaw Plants.putS C.keys (fun w => nest (unif Omega) Plants.putO C.keys
    (fun w => nest (unif Moulin.Proof.Quotient) Plants.putQ C.keys F w) w) Plants.none

theorem val_planted (g : (z : Ora) → z.Ans) {α : Type} (fin : α → Logged → ℝ≥0∞) (p : Prog Call Call.Reply α) (s : Logged) :
    Hop.val (hostG C g Plants.none) fin p s = planted C fun w => Hop.val (hostG C g w) fin p s := by
  have q (w : Plants) (hw : ∀ m, w.2.2 m = Option.none) : Hop.val (hostG C g w) fin p s =
      nest (unif Moulin.Proof.Quotient) Plants.putQ C.keys (fun w => Hop.val (hostG C g w) fin p s) w :=
    val_nest _ _ _ fin p s (fun n w => w.2.2 n = Option.none)
      (fun n m v w hm h => by simp [Plants.putQ, update_of_ne (Nat.ne_of_lt hm), h])
      (fun n w hw => late_Q C g fin p s n w hw) C.keys w fun m _ => hw m
  have o (w : Plants) (hw : ∀ m, w.2.1 m = Option.none ∧ w.2.2 m = Option.none) : Hop.val (hostG C g w) fin p s =
      nest (unif Omega) Plants.putO C.keys (fun w => nest (unif Moulin.Proof.Quotient) Plants.putQ C.keys
        (fun w => Hop.val (hostG C g w) fin p s) w) w := by
    rw [val_nest _ _ _ fin p s (fun n w => w.2.1 n = Option.none)
      (fun n m v w hm h => by simp [Plants.putO, update_of_ne (Nat.ne_of_lt hm), h])
      (fun n w hw => late_O C g fin p s n w hw) C.keys w fun m _ => (hw m).1]
    exact nest_congr_on (unif Omega) Plants.putO (fun w => ∀ m, w.2.2 m = Option.none) (fun n v w h m => h m) (fun w h => q w h) C.keys w
      fun m => (hw m).2
  unfold planted
  rw [val_nest _ _ _ fin p s (fun n w => w.1 n = Option.none)
    (fun n m v w hm h => by simp [Plants.putS, update_of_ne (Nat.ne_of_lt hm), h])
    (fun n w hw => late_S C g fin p s n w hw) C.keys Plants.none fun m _ => rfl]
  exact nest_congr_on keyLaw Plants.putS (fun w => ∀ m, w.2.1 m = Option.none ∧ w.2.2 m = Option.none) (fun n v w h m => h m)
    (fun w h => o w h) C.keys Plants.none fun m => ⟨rfl, rfl⟩
end MoulinMajority.AllKeys
