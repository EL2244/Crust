import Gyre.Async.Proof.Forms.Shape
import Gyre.Async.Proof.Signing.Run
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Base.Eager
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
open scoped ENNReal
variable {α : Type} {H : Bytes → Common.Out}

def Fresh : Arith.Circ Fq α → ℕ → Prop
  | .ret _, _ => True
  | .coin .., _ => False
  | .ask (.fresh m) k, n => m ≤ n ∧ ∀ v, Fresh (k v) (n - m)
  | .ask (.hash _) k, n => ∀ o, Fresh (k o) n
  | .ask (.reveal ..) k, n => ∀ v, Fresh (k v) n
  | .ask (.multiply ..) k, n => ∀ v, Fresh (k v) n

theorem fresh_of_follows {early : α → Prop} {c : Arith.Circ Fq α} {L : List Forms.Sig} (h : Follows early c L) :
    ∀ n, freshTotal L ≤ n → Fresh c n := by
  induction h with
  | done a => exact fun _ _ => trivial
  | stop L _ => exact fun _ _ => trivial
  | @ask x k L _ ih =>
    intro n hn
    cases x with
    | fresh m =>
      have : m + freshTotal L ≤ n := hn
      exact ⟨by omega, fun v => ih v _ (by omega)⟩
    | hash y => exact fun o => ih o n hn
    | reveal m v => exact fun v => ih v n hn
    | multiply m x y l => exact fun v => ih v n hn

def nextAt : Arith.Circ Fq α → ℕ → Coin.P (List Fq × Arith.Circ Fq α × ℕ)
  | .ret a, u => pure ([], .ret a, u)
  | .coin n k, u => .coin n fun i => nextAt (k i) u
  | .ask (.fresh n) k, u => Coin.unif (Fin n → Fq) >>= fun v => nextAt (k v) (u + n)
  | .ask (.hash x) k, u => .ask x fun o => nextAt (k o) u
  | .ask (.reveal _ v) k, u => pure (List.ofFn v, k v, u)
  | .ask (.multiply _ x y l) k, u => pure (List.ofFn (x * y - l), k (x * y - l), u)

theorem next_eq (c : Arith.Circ Fq α) : ∀ u, next Coin.call c = nextAt c u >>= fun r => pure (r.1, r.2.1) := by
  induction c with
  | ret a => exact fun _ => rfl
  | coin n k ih => exact fun u => congrArg (Prog.coin n) (funext fun i => ih i u)
  | ask x k ih =>
    intro u
    cases x with
    | fresh n =>
      simp only [next, nextAt, bind_assoc]
      exact congrArg _ (funext fun v => ih v _)
    | hash y => exact congrArg (Coin.Prog.ask y) (funext fun o => ih o u)
    | reveal n v => rfl
    | multiply n x y l => rfl

theorem nextAt_fresh {N : ℕ} (c : Arith.Circ Fq α) : ∀ u, u ≤ N → Fresh c (N - u) → ∀ r, Arith.Leaf (nextAt c u) r →
    r.2.2 ≤ N ∧ Fresh r.2.1 (N - r.2.2) := by
  induction c with
  | ret a => intro u hu hc r hr; rw [leaf_pure.1 hr]; exact ⟨hu, hc⟩
  | coin n k ih => exact fun _ _ hc => hc.elim
  | ask x k ih =>
    intro u hu hc r hr
    cases x with
    | fresh n =>
      obtain ⟨v, -, hv⟩ := leaf_bind.1 hr
      have := hc.1
      exact ih v _ (by omega) (by rw [← Nat.sub_sub]; exact hc.2 v) r hv
    | hash y => obtain ⟨o, ho⟩ := Base.leaf_ask.1 hr; exact ih o u hu (hc o) r ho
    | reveal n v => rw [leaf_pure.1 hr]; exact ⟨hu, hc _⟩
    | multiply n x y l => rw [leaf_pure.1 hr]; exact ⟨hu, hc _⟩

theorem nextOn_congr {sup sup' : ℕ → Fq} (c : Arith.Circ Fq α) : ∀ u, (∀ w, u ≤ w → sup w = sup' w) →
    nextOn H sup c u = nextOn H sup' c u ∧ u ≤ (nextOn H sup c u).2.2 := by
  induction c with
  | ret a => exact fun _ _ => ⟨rfl, le_rfl⟩
  | coin n k ih => exact fun u e => ih 0 u e
  | ask x k ih =>
    intro u e
    cases x with
    | fresh n =>
      have e1 : (fun i : Fin n => sup' (u + i)) = fun i : Fin n => sup (u + i) :=
        funext fun i => (e _ (Nat.le_add_right _ _)).symm
      have := ih (fun i : Fin n => sup (u + i)) (u + n) fun w hw => e w (by omega)
      simp only [nextOn, e1]
      exact ⟨this.1, le_trans (Nat.le_add_right _ _) this.2⟩
    | hash y => exact ih _ u e
    | reveal n v => exact ⟨rfl, le_rfl⟩
    | multiply n x y l => exact ⟨rfl, le_rfl⟩

end Gyre.Async.Base.Eager
