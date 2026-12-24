import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Proof.Whole.Committees.VaultKemBase
import MoulinUnaided.Proof.Whole.Committees.VaultPlan
open _root_.Common Common.Coin Shared.Circuit Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
open Classical Finset
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {X X' Q α β σ : Type} {V : X → Type} {V' : X' → Type} {R : Q → Type}

theorem under_bind (p : Over V α) (k : α → Over V β) (lift : (a : Ask) → Coin.Prog Q R a.Reply)
    (h : (x : X) → Unit → Coin.Prog Q R (V x × Unit)) :
    (Over.under (p >>= k) lift h ()) = p.under lift h () >>= fun a => (k a).under lift h () := by
  simp only [under_def, serve_bind, _root_.map_bind, bind_map_left]
theorem under_unif (β : Type) [Fintype β] [Nonempty β] (lift : (a : Ask) → Coin.Prog Q R a.Reply)
    (h : (x : X) → σ → Coin.Prog Q R (V x × σ)) (s : σ) : Over.under (Coin.unif β : Over V β) lift h s = Coin.unif β := rfl
theorem under_under (p : Over V α) (h : (x : X) → σ → Over V' (V x × σ)) (lift : (a : Ask) → Coin.Prog Q R a.Reply)
    (h' : (x : X') → Unit → Coin.Prog Q R (V' x × Unit)) (s : σ) :
    Over.under (p.under (fun a => Coin.call (With.base a)) h s) lift h' () =
      p.under lift (fun x s => (h x s).under lift h' ()) s := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih =>
    have e (l : (a : Ask) → Coin.Prog Q R a.Reply) (g : (x : X) → σ → Coin.Prog Q R (V x × σ)) :
      Over.under (.ask x k) l g s = (match x, k with
        | .base a, k => l a >>= fun r => Over.under (k r) l g s
        | .ora y, k => g y s >>= fun r => Over.under (k r.1) l g r.2) := by
      cases x <;> simp only [under_def, serve_ask, _root_.map_bind, bind_map_left]
    have e' : Over.under (.ask x k) (fun a => Coin.call (With.base a)) h s = (match x, k with
        | .base a, k => Coin.call (With.base a) >>= fun r => Over.under (k r) (fun a => Coin.call (With.base a)) h s
        | .ora y, k => h y s >>= fun r => Over.under (k r.1) (fun a => Coin.call (With.base a)) h r.2) := by
      cases x <;> simp only [under_def, serve_ask, _root_.map_bind, bind_map_left]
    rw [e, e']
    cases x with
    | base a =>
      dsimp only
      rw [under_bind]
      refine congrArg₂ _ ?_ (funext fun r => ih r s)
      simp only [under_def, Coin.call, serve_ask, serve_ret, _root_.map_bind, bind_map_left]
      exact bind_pure _
    | ora y => dsimp only; rw [under_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)
variable (f : Prf G T) {level level' : ℕ} (tab : Slot N → Bytes)
theorem serve_call {Q' : Type} {R' : Q' → Type} (h : (x : Q') → σ → Coin.Prog Q R (R' x × σ)) (x : Q') (s : σ) :
    (Coin.call x : Coin.Prog Q' R' (R' x)).serve h s = h x s :=
  (congrArg (h x s >>= ·) (funext fun _ => rfl)).trans (bind_pure (h x s))
theorem vault_congr {h h' : (y : Ora N T) → σ → Coin.Prog Q R (y.Reply × σ)} (hl : level < 2) (hl' : level' < 2)
    (ho : ∀ a c x s, (opened f level tab a c x).serve h s = (opened f level' tab a c x).serve h' s)
    (ht : ∀ t x s, h (.table t x) s = h' (.table t x) s) (hn : ∀ k x s, h (.named k x) s = h' (.named k x) s)
    (y : Svc N T) (v : Vault N T) (s : σ) : (vault f level tab y v).serve h s = (vault f level' tab y v).serve h' s := by
  have n2 : ¬ 2 ≤ level := by omega
  have n2' : ¬ 2 ≤ level' := by omega
  have un (l : ℕ) (hl : l < 2) (k e) : ¬ v.Unsent l k e := fun u => absurd u.1 (by omega)
  have val (k x s) : (v.value (N := N) f k x).serve h s = (v.value f k x).serve h' s := by
    unfold Vault.value
    cases v.key k with
    | inl k => rfl
    | inr k => exact (serve_call ..).trans ((hn ..).trans (serve_call ..).symm)
  cases y with
  | pair s label ct =>
    simp only [vault]
    split
    · split
      · rfl
      · simp only [serve_bind, serve_call, ho, ht]
        rfl
    · rfl
  | pairC j i own label ct =>
    simp only [vault]
    split
    · simp only [serve_bind, ho]
      rfl
    · rfl
  | _ =>
    simp only [vault, un _ hl, un _ hl', if_false, serve_map, ho, val]
    all_goals rfl
theorem asked_serve {Q' : Type} {R' : Q' → Type} (p : Asking N T α)
    (g : (y : With (Ora N T)) → σ → Coin.Prog Q' R' (y.Reply Ora.Reply × σ)) (s : σ) :
    (asked p).serve g s = p.serve (fun x => g (.ora x)) s := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih => exact congrArg (g (.ora x) s >>= ·) (funext fun r => ih r.1 r.2)
theorem onStore_congr {h h' : (y : Ora N T) → σ → Coin.Prog Q R (y.Reply × σ)} (lift : (a : Ask) → Coin.Prog Q R a.Reply)
    (e : ∀ y v s, (vault f level tab y v).serve h s = (vault f level' tab y v).serve h' s)
    (p : Over (Svc.Reply (N := N) (T := T)) Bool) (s : σ) :
    (onStore f level tab p).under lift h s = (onStore f level' tab p).under lift h' s := by
  unfold onStore
  simp only [under_def, serve_bind, _root_.map_bind, serve_serve, bind_map_left]
  refine congrArg₂ _ (congrArg (Coin.Prog.serve · p _) (funext fun x => funext fun u => congrArg _ ?_)) rfl
  cases x with
  | base a => simp only [serve_map, serve_call]
  | ora y => dsimp only; rw [asked_serve, asked_serve]; exact e ..
end MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
