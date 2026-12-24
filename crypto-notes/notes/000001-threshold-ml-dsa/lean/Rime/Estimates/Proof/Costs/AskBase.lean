import Common.Hops.Proof.Eval
import Common.Hops.Proof.PassOwn
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Common
variable {I Q α I' Q' α' τ β : Type} {R : Q → Type} {R' : Q' → Type}
theorem spends_and {c : Q → Bool} {p : Prog Q R β} {n : ℕ} {P : β → ℕ → Prop} {P' : β → Prop} (h : Law.Spends c p n P)
    (l : Leaves P' p) : Law.Spends c p n fun y m => P y m ∧ P' y := by
  induction p generalizing n with
  | ret a => exact ⟨h, l⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (l r)⟩
def Pays (h : (y : Q) → τ → Prog Q' R' (R y × τ)) (a : Q → Bool) (c : Q' → Bool) (Inv : τ → Prop) (Φ : τ → ℕ) : Prop :=
  ∀ y t m, Inv t → Law.Spends c (h y t) ((a y).toNat + Φ t + m) fun r j => Inv r.2 ∧ Φ r.2 + m ≤ j
theorem Pays.serve {h : (y : Q) → τ → Prog Q' R' (R y × τ)} {a c Inv Φ} (u : Pays h a c Inv Φ) {p : Prog Q R β} {P : β → ℕ → Prop}
    {n N d : ℕ} {t : τ} (v : Law.Spends a p n P) (i : Inv t) (l : n + Φ t + d ≤ N) :
    Law.Spends c (p.serve h t) N fun r m => ∃ j, P r.1 j ∧ Inv r.2 ∧ j + Φ r.2 + d ≤ m := by
  induction p generalizing n N t with
  | ret y => exact ⟨n, v, i, l⟩
  | draw q g ih => exact fun y hy => ih y (v y hy) i l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    have := v.1
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show (a y).toNat + Φ t ≤ N by omega)
    exact (u y t e i).imp fun r m w => ih r.1 (v.2 r.1) w.1 (by omega)
theorem run_pays (L : Layer I R α I' R' α') {a : Q → Bool} {c : Q' → Bool} {Inv Φ} {n n₀ : ℕ}
    (first : ∀ i, Law.Spends (onBelow c) (L.first i) n₀ fun y r => Inv y.2 ∧ Φ y.2 ≤ r) (host : Pays L.host a (onBelow c) Inv Φ)
    (last : ∀ b t, Inv t → Law.Calls (onBelow c) (L.last b t) (Φ t)) {A : I → Prog Q R α} (h : ∀ i, Law.Calls a (A i) n) (i : I') :
    Law.Calls c (L.run A i) (n + n₀) := by
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  refine spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (Pass.spends_up (first i) (Nat.le_add_left ..) fun y m m' e e' => ?_))) _
  exact Law.calls_bind.2 ((host.serve (d := 0) (Law.calls_iff.1 (h y.1)) e.1 (by omega)).imp fun r j ⟨_, _, w, l⟩ =>
    Law.calls_mono (last _ _ w) (by omega))
theorem leaves_serve {h : (y : Q) → τ → Prog Q' R' (R y × τ)} {S : τ → Prop} (u : ∀ y t, S t → Leaves (S ·.2) (h y t))
    {P : β → Prop} {p : Prog Q R β} (l : Leaves P p) {t : τ} (v : S t) : Leaves (fun r => P r.1 ∧ S r.2) (p.serve h t) := by
  induction p generalizing t with
  | ret a => exact ⟨l, v⟩
  | draw q k ih => exact fun b => ih b (l b) v
  | ask y k ih => exact leaves_bind (u y t v) fun r e => ih r.1 (l r.1) e
theorem leaves_through {P : β → Prop} {p : Prog Q R β} (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun y _ => ih y (h y)
theorem leaves_imp {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p) (i : ∀ b, P b → P' b) : Leaves P' p := by
  induction p with
  | ret a => exact i _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
end Rime.Estimates.Costs
