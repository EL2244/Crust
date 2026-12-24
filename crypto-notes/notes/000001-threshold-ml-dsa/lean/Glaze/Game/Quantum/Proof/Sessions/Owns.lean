import Glaze.Game.Proof.Sessions.StepsCosts
import Common.Hops.Proof.PassOwn
/-! # A layer's own calls, from weights on the adversary's moves -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions
open Common Common.Hop Classical
open Sess (Costs)
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool}
  {wt : Q → ℕ} {Inv : L.σ → Prop} {a n e : ℕ}

theorem mine_of_costs (host : ∀ x s, ¬ o x → Inv s → Law.Spends c (L.host x s) (wt x) fun y _ => Inv y.2)
    (last : ∀ r s, Inv s → Law.Calls c (L.last r s) e) {p : Prog Q R α} (hp : Costs wt p n) {s : L.σ} (hs : Inv s) :
    L.Mine o c p s (n + e) := by
  induction p generalizing s n with
  | ret r => exact Law.calls_mono (last r s hs) (Nat.le_add_left _ _)
  | draw q k ih => exact fun b hb => ih b (hp b hb) hs
  | ask x k ih =>
    unfold Layer.Mine
    split_ifs with hx
    · exact fun r => Pass.mine_mono (ih r (hp.2 r) hs) (by omega)
    · have := hp.1
      exact Pass.spends_up (host x s hx hs) (by omega) fun y m m' i l => Pass.mine_mono (ih _ (hp.2 _) i) (by omega)
/-- The layer answers a message `x` by at most `wt x` marked calls on states of `Inv`, and the adversary's moves weigh at most `n`. -/
theorem own_of_inv {A : I → Prog Q R α} (first : ∀ i, Law.Spends c (L.first i) a fun y _ => Inv y.2)
    (host : ∀ x s, ¬ o x → Inv s → Law.Spends c (L.host x s) (wt x) fun y _ => Inv y.2)
    (last : ∀ r s, Inv s → Law.Calls c (L.last r s) e) (hA : ∀ i, Costs wt (A i) n) : L.Own o c A (a + n + e) := fun i =>
  Pass.spends_up (first i) (by omega) fun _ _ _ h l => Pass.mine_mono (mine_of_costs host last (hA _) h) (by omega)
/-- The same with no invariant, from weighted counts. -/
theorem own_of_costs {A : I → Prog Q R α} (first : ∀ i, Costs (fun y => (c y).toNat) (L.first i) a)
    (host : ∀ x s, ¬ o x → Costs (fun y => (c y).toNat) (L.host x s) (wt x))
    (last : ∀ r s, Costs (fun y => (c y).toNat) (L.last r s) e) (hA : ∀ i, Costs wt (A i) n) : L.Own o c A (a + n + e) :=
  own_of_inv (Inv := fun _ => True) (fun i => Law.calls_iff.1 (first i).calls) (fun x s hx _ => Law.calls_iff.1 (host x s hx).calls)
    (fun r s _ => (last r s).calls) hA

end Glaze.Game.Quantum.Sessions
