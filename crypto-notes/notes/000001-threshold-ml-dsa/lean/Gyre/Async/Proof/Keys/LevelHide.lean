import Gyre.Async.Proof.Arith.Base4
import Gyre.Async.Proof.Keys.LevelHideEarly
open Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {α β : Type} (u : Public) (mix : Mix) (H : Bytes → Common.Out) (Ex : Rho → Arith.Mat)
attribute [local irreducible] prepare finish Coin.unif box told St.step fresh

theorem coin_comm {n : ℕ} (q : Coin.P β) (k : β → Fin (n + 1) → Coin.P α) :
    Eqv (q >>= fun b => .coin n (k b)) (.coin n fun i => q >>= fun b => k b i) :=
  Eqv.comm q (.coin n .ret) k
theorem coin_congr {n : ℕ} {k k' : Fin (n + 1) → Coin.P α} (h : ∀ i, Eqv (k i) (k' i)) : Eqv (.coin n k) (.coin n k') :=
  Eqv.bind_right (p := .coin n .ret) fun i _ => h i

def at' (j : ℕ) (o : Option (Coin.P (Vec 6 Fq))) : Mix := fun k => if k = j then o else mix k

theorem defer (j : ℕ) (q : Coin.P (Vec 6 Fq)) (p : Coin.Prog Ask Ask.Reply α) : ∀ g : Many, g.count ≤ j →
    Eqv (q >>= fun y => p.serve (own u (at' mix j (some (pure y)))) g) (p.serve (own u (at' mix j (some q))) g) := by
  induction p with
  | ret a => exact fun g _ => Eqv.drop _ _
  | coin n k ih => exact fun g h => (coin_comm _ _).trans (coin_congr fun i => ih i g h)
  | ask x k ih =>
    intro g h
    simp only [serve_ask]
    by_cases hx : isCommit x = true ∧ g.count = j
    · refine .of_eq ?_
      have e (y) : (own u (at' mix j (some (pure y))) x g >>= fun r => (k r.1).serve (own u (at' mix j (some (pure y)))) r.2) =
          own u (at' mix j (some (pure y))) x g >>= fun r => (k r.1).serve (own u (at' mix j (some q))) r.2 :=
        bind_leaf fun r hr => serve_above u _ _ _ _ fun i hi => by
          have := (leaf_own u _ hr).1
          rw [hx.1, hx.2, Bool.toNat_true] at this
          simp only [at', if_neg (show i ≠ j by omega)]
      rw [funext e]
      cases x with
      | commit κ c l x =>
        have e1 (o) : at' mix j o g.count = o := if_pos hx.2
        simp only [own_some u _ (e1 _), bind_assoc, pure_bind]
      | _ => exact absurd hx.1 (by simp [isCommit])
    · have e (y) : own u (at' mix j (some (pure y))) x g = own u (at' mix j (some q)) x g :=
        own_mix u _ _ fun hc => by simp only [at', if_neg fun e => hx ⟨hc, e⟩]
      simp only [e]
      refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun r hr => ih r.1 r.2 ?_)
      have := (leaf_own u _ hr).1
      cases hc : isCommit x with
      | false => rw [hc] at this; exact this ▸ h
      | true =>
        have hne : g.count ≠ j := fun e => hx ⟨hc, e⟩
        rw [hc, Bool.toNat_true] at this; omega

variable (K : α × Many → Coin.P Bool) (hK : ∀ a g κ b, κ ∉ g.order → K (a, put g κ b) = K (a, g))
include hK
theorem early (κ : ℕ) (p : Coin.Prog Ask Ask.Reply α) : ∀ g : Many, Drawn g →
    Eqv (g.get κ >>= fun z => p.serve (own u mix) z.2 >>= K) (p.serve (own u mix) g >>= K) := by
  have pre (p : Coin.Prog Ask Ask.Reply α) (g : Many) (hg : Drawn g) (h : g.blank κ = none → κ ∉ g.order →
      Eqv (fresh >>= fun b => p.serve (own u mix) (put g κ b) >>= K) (p.serve (own u mix) g >>= K)) :
      Eqv (g.get κ >>= fun z => p.serve (own u mix) z.2 >>= K) (p.serve (own u mix) g >>= K) := by
    cases e : g.blank κ with
    | some b => rw [get_some e, pure_bind]; exact .refl _
    | none =>
      rw [get_none e, bind_assoc]
      simp only [pure_bind]
      exact h e fun ho => by simpa [e] using hg κ ho
  induction p with
  | ret a =>
    refine fun g hg => pre _ g hg fun _ ho => ?_
    exact (Eqv.of_eq (bind_congr fun b => hK a g κ b ho)).trans (Eqv.drop _ _)
  | coin n k ih =>
    exact fun g hg => (coin_comm (g.get κ) fun z i => (k i).serve (own u mix) z.2 >>= K).trans
      (coin_congr fun i => ih i g hg)
  | ask x k ih =>
    refine fun g hg => pre _ g hg fun hb ho => ?_
    have h := (early_own u mix hb ho x).bind_left fun r => (k r.1).serve (own u mix) r.2 >>= K
    simp only [serve_ask, bind_assoc, pure_bind] at h ⊢
    exact h.trans (Eqv.bind_right fun r hr => ih r.1 r.2 ((leaf_own u mix hr).2 hg))

theorem uniform (j : ℕ) (p : Coin.Prog Ask Ask.Reply α) : ∀ g : Many, Drawn g →
    Eqv (p.serve (own u (at' mix j (some (Coin.unif _)))) g >>= K) (p.serve (own u (at' mix j none)) g >>= K) := by
  induction p with
  | ret a => exact fun _ _ => .refl _
  | coin n k ih => exact fun g hg => coin_congr fun i => ih i g hg
  | ask x k ih =>
    intro g hg
    simp only [serve_ask, bind_assoc]
    refine (Eqv.bind_right fun r hr => ih r.1 r.2 ((leaf_own u _ hr).2 hg)).trans ?_
    by_cases hx : isCommit x = true ∧ g.count = j
    · cases x with
      | commit κ c l x =>
        have e1 (o) : at' mix j o g.count = o := if_pos hx.2
        simp only [own_some u _ (e1 _), own_none u _ (e1 _), bind_assoc, pure_bind]
        refine (Eqv.comm _ _ _).trans (Eqv.trans (Eqv.bind_right fun z _ => Eqv.trans (.of_eq ?_) (Eqv.unif_equiv
          (Equiv.addRight (padded 0 (x + l • z.1.chunk c)))
          fun y => (k y).serve (own u (at' mix j none)) z.2 >>= K).symm) ?_)
        · refine bind_congr fun y => ?_
          congr 3
          funext i
          simp [padded]
        · exact (Eqv.comm _ _ _).trans (Eqv.bind_right fun y _ => early u _ K hK κ (k y) (more g) hg)
      | _ => exact absurd hx.1 (by simp [isCommit])
    · rw [own_mix u _ (at' mix j none) fun hc => by simp only [at', if_neg fun e => hx ⟨hc, e⟩]]
      exact .refl _
omit hK

def last (test : Test) (r : Forgery × Many) : Coin.P Bool :=
  test Coin.call (r.2.order.filterMap fun κ => (r.2.blank κ).map fun b => (b.key u, (r.2.st κ).msgs)) r.1
theorem last_put (test : Test) (a g κ b) (h : κ ∉ g.order) : last u test (a, put g κ b) = last u test (a, g) := by
  unfold last
  congr 1
  refine List.filterMap_congr fun κ' h' => ?_
  show (Function.update g.blank κ b κ').map _ = _
  rw [Function.update_of_ne fun e : κ' = κ => h (e ▸ h')]; rfl
theorem world_eq (𝒮 : User) (test : Test) (B : Com) : world mix Ex 𝒮 test B =
    Coin.unif (Omega → Rho) >>= fun v => (𝒮 (B, v, Ex)).serve (own (B, v, Ex) mix) .init >>= last (B, v, Ex) test := rfl
theorem drawn_init : Drawn .init := fun _ h => absurd h List.not_mem_nil

def hybrid (B : Com) (j : ℕ) : Mix := fun k => if k < j then none else some (opened B)
variable (𝒮 : User) (test : Test) (j : ℕ) (B : Com)
theorem toHide_sample (q : Coin.P (Vec 6 Fq)) :
    Eqv (q >>= toHide Ex 𝒮 test j B) (world (at' (hybrid B j) j (some q)) Ex 𝒮 test B) := by
  have e (y) : toHide Ex 𝒮 test j B y = world (at' (hybrid B j) j (some (pure y))) Ex 𝒮 test B := by
    unfold toHide
    congr 1
    funext k
    simp only [at', hybrid]
    split_ifs <;> first | rfl | omega
  rw [funext e]
  simp only [world_eq]
  refine (Eqv.comm _ _ _).trans (Eqv.bind_right fun v _ => ?_)
  have h := (defer (B, v, Ex) (hybrid B j) j q (𝒮 (B, v, Ex)) .init (Nat.zero_le _)).bind_left (last (B, v, Ex) test)
  rwa [bind_assoc] at h
theorem Eqv.PrH {p p' : Coin.P Bool} (h : Eqv p p') : Circuit.PrH H p = Circuit.PrH H p' := by
  unfold Circuit.PrH; rw [show Coin.law p (fun x => some (H x)) true = prob p _ from rfl, h.prob]; rfl
theorem hop : PrH H (Coin.unif Com >>= fun B => world (hybrid B j) Ex 𝒮 test B) ≤
    PrH H (Coin.unif Com >>= fun B => world (hybrid B (j + 1)) Ex 𝒮 test B) + hides H (toHide Ex 𝒮 test j) := by
  have h1 : Eqv (do let B ← Coin.unif Com; toHide Ex 𝒮 test j B (← opened B))
      (Coin.unif Com >>= fun B => world (hybrid B j) Ex 𝒮 test B) := Eqv.bind_right fun B _ => by
    have e : at' (hybrid B j) j (some (opened B)) = hybrid B j := funext fun k => by
      simp only [at', hybrid]; split_ifs <;> first | rfl | omega
    have h := toHide_sample Ex 𝒮 test j B (opened B)
    rwa [e] at h
  have h2 : Eqv (do toHide Ex 𝒮 test j (← Coin.unif Com) (← Coin.unif (Vec 6 Fq)))
      (Coin.unif Com >>= fun B => world (hybrid B (j + 1)) Ex 𝒮 test B) := Eqv.bind_right fun B _ => by
    have e : at' (hybrid B j) j none = hybrid B (j + 1) := funext fun k => by
      simp only [at', hybrid]; split_ifs <;> first | rfl | omega
    refine (toHide_sample Ex 𝒮 test j B (Coin.unif _)).trans ?_
    rw [← e, world_eq, world_eq]
    exact Eqv.bind_right fun v _ => uniform (B, v, Ex) _ _ (last_put (B, v, Ex) test) j _ _ drawn_init
  unfold hides
  rw [Eqv.PrH H h1, Eqv.PrH H h2]
  linarith

theorem hide_chain (𝒮 : User) (test : Test) (n : ℕ) (h : ∀ u, (𝒮 u).Calls (· matches .commit ..) n) :
    PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex 𝒮 test B) ≤
      PrH H (do world (fun _ => none) Ex 𝒮 test (← Coin.unif Com)) + ∑ j ∈ Finset.range n, hides H (toHide Ex 𝒮 test j) := by
  have up (m : ℕ) : PrH H (Coin.unif Com >>= fun B => world (hybrid B 0) Ex 𝒮 test B) ≤
      PrH H (Coin.unif Com >>= fun B => world (hybrid B m) Ex 𝒮 test B) + ∑ j ∈ Finset.range m, hides H (toHide Ex 𝒮 test j) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; linarith [hop H Ex 𝒮 test m]
  have e0 (B) : hybrid B 0 = fun _ => some (opened B) := funext fun k => if_neg (Nat.not_lt_zero k)
  have en (B) : world (hybrid B n) Ex 𝒮 test B = world (fun _ => none) Ex 𝒮 test B := by
    rw [world_eq, world_eq]
    exact bind_congr fun v => congrArg (· >>= _) (serve_below (B, v, Ex) _ _ _ n _ (h _) fun k hk =>
      if_pos (by simpa [Many.init] using hk))
  simpa only [e0, en] using up n
end Gyre.Async.Game.Level
