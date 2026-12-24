import Quantum.Proof.WalkTree
import Quantum.Proof.BaseLaw
import Common.Oracle
import Common.Laws
import Common.Prog
/-! # Recording each classical call of a tree -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X α : Type} {Y : X → Type} {S : Regs}

/-- The tree with the bit true at each classical call. Routines keep their bits. -/
def recorded : Tree S (Bit X) (Bit.Reply Y) α → Tree S (Bit X) (Bit.Reply Y) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => recorded (k b)
  | .ask c k => .ask (c.1, true) fun r => recorded (k r)
  | .act n op k => .act n op fun o => recorded (k o)
  | .layer l f k => .layer l f (recorded k)
theorem law_recorded (μ : (x : X) → PMF (Y x)) (t : Tree S (Bit X) (Bit.Reply Y) α) (ψ s) :
    lawWith (seen μ) ((recorded t).shadow ψ) s = lawWith (seen μ) (t.shadow ψ) s := by
  induction t generalizing ψ s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b ψ s)
  | ask c k ih => exact congrArg (seen μ c s).bind (funext fun r => ih r.1 ψ r.2)
  | act n op k ih => exact congrArg (born op ψ).bind (funext fun o => ih o _ s)
  | layer l f k ih =>
    exact ((lawWith_bind (every f) (fun v => (recorded k).shadow (Quantum.shift l v ψ)) s).trans
      (congrArg _ (funext fun r => ih (Quantum.shift l r.1 ψ) r.2))).trans
      (lawWith_bind (every f) (fun v => k.shadow (Quantum.shift l v ψ)) s).symm
theorem caps_recorded {ok} {t : Tree S (Bit X) (Bit.Reply Y) α} {q d : ℕ} (h : t.Caps (fun _ => false) ok q d 0) :
    (recorded t).Caps (fun _ => false) ok q d 0 := by
  induction t generalizing q d with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask c k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | act n op k ih => exact ⟨h.1, fun o => ih o (h.2 o)⟩
  | layer l f k ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩
/-- A call that c marks once recorded is marked by a or by b in the tree, so the two counts add. -/
theorem calls_recorded {a b c : Bit X → Bool} (hc : ∀ y : Bit X, c (y.1, true) → a y ∨ b y)
    {t : Tree S (Bit X) (Bit.Reply Y) α} {n m : ℕ} (ha : Law.Calls a t.skel n) (hb : Law.Calls b t.skel m) :
    Law.Calls c (recorded t).skel (n + m) := by
  induction t generalizing n m with
  | ret x => trivial
  | draw p k ih => exact fun y hy => ih y (ha y hy) (hb y hy)
  | act j op k ih => exact fun o ho => ih o (ha o ho) (hb o ho)
  | layer l f k ih => exact ih ha hb
  | ask y k ih =>
    have h1 := ha.1
    have h2 := hb.1
    have le : (c (y.1, true)).toNat ≤ (a y).toNat + (b y).toNat := by
      cases e : c (y.1, true)
      · simp
      · rcases hc y e with u | u <;> simp [u]
    exact ⟨by omega, fun r => Law.calls_mono (ih r (ha.2 r) (hb.2 r)) (by omega)⟩
theorem calls_recorded_none {c : Bit X → Bool} (hc : ∀ x, c (x, true) = false) (t : Tree S (Bit X) (Bit.Reply Y) α) :
    Law.Calls c (recorded t).skel 0 := by
  induction t with
  | ret x => trivial
  | draw p k ih => exact fun y _ => ih y
  | act j op k ih => exact fun o _ => ih o
  | layer l f k ih => exact ih
  | ask y k ih => exact ⟨by simp [hc], fun r => by simpa using ih r⟩
variable {t : Tree S (Bit X) (Bit.Reply Y) α} {a : Bit X → Bool} {pt : X → Bool} {J q d h n n' : ℕ}
theorem Counts.recorded (H : Counts t a pt J q d h n n') : Counts (recorded t) a pt J q d 0 (n + h) (n' + h) :=
  ⟨caps_recorded H.caps, H.asks, calls_recorded_none (by simp) t, calls_recorded_none (by simp) t,
    calls_recorded (fun y _ => by cases y.2 <;> simp) H.own H.peeks,
    calls_recorded (fun y e => by cases y.2 <;> simp_all) H.part H.peeks⟩
/-- If the calls that a marks lie off the points that pt marks, the count there stays. -/
theorem Counts.recorded_off (H : Counts t a pt J q d h n n') (off : ∀ c, a c → pt c.1.point = false) :
    Counts (Walk.recorded t) a pt J q d 0 (n + h) n' :=
  { H.recorded with
    part := calls_recorded (m := 0) (fun y e => by
      have := off y
      cases u : y.2 <;> cases v : a y <;> simp_all) H.part H.only }
theorem looked_recorded (μ : (x : X) → PMF (Y x)) (E) (t : Tree S (Bit X) (Bit.Reply Y) α) (ψ) :
    looked μ E ((recorded t).shadow ψ) = looked μ E (t.shadow ψ) := by
  unfold looked Quantum.mean; rw [law_recorded]
end Common.Walk
