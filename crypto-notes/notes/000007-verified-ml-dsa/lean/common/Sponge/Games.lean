import Sponge.Core
/-! From the model of the permutation to the model of the oracles, for any game. -/
namespace MlDsa.Sponge
open Skel Skel.Dist Skel.Prog Classical
open Problems (Y bytesOf unifT)
open Orc (under)

variable {C R W F α β : Type} {fit : XQ → Prop}

def up : Orc α → Prog (XQ ⊕ PQ) (Y ⊕ St) α
  | .ret a => .ret a
  | .ask p k => .ask (.inl p) fun | .inl y => up (k y) | .inr _ => Prog.fail
  | .coin d k => .coin d fun b => up (k b)
/-- The game as a distinguisher. -/
def game (step : W → C → Orc (R × W)) (won : F → W → Orc Bool) : Prog (C ⊕ PQ) (R ⊕ St) F → W → Dis
  | .ret f, w => (up (won f w)).bind .ret
  | .ask (.inl c) k, w => (up (step w c)).bind fun r => game step won (k (.inl r.1)) r.2
  | .ask (.inr p) k, w => .ask (.inr p) fun | .inr y => game step won (k (.inr y)) w | .inl _ => Prog.fail
  | .coin d k, w => .coin d fun b => game step won (k b) w

theorem under_up (π : St → St) (T : Orc α) (g : α → Rat) : (under (world π) (up T)).E g = (under (sponge π) T).E g := by
  induction T with
  | ret a => rfl
  | ask p k ih => rw [up, Orc.under_ask, Orc.under_ask]; exact ih _
  | coin d k ih => simp only [up, Orc.under_coin, ih]
variable {step : W → C → Orc (R × W)} {won : F → W → Orc Bool}
theorem game_real (π : St → St) {b : W → C ⊕ PQ → Orc ((R ⊕ St) × W)} (h1 : ∀ w c, b w (.inl c) = (step w c).map fun r => (.inl r.1, r.2))
    (h2 : ∀ w p, b w (.inr p) = .ret (.inr (answer π p), w)) (A : Prog (C ⊕ PQ) (R ⊕ St) F) (w : W) :
    (under (sponge π) ((A.via b w).bind fun r => won r.1 r.2)).E ind = (under (world π) (game step won A w)).E ind := by
  induction A generalizing w with
  | ret f => rw [game, bind_ret, under_up]; rfl
  | ask q k ih =>
    cases q with
    | inl c =>
      rw [game, via, h1, Orc.bind_bind, Orc.map_bind', Orc.under_bind, Orc.under_bind, under_up]
      exact E_congr _ fun r => ih _ _
    | inr p => rw [game, via, h2, Orc.under_ask]; exact ih _ _
  | coin d k ih => simp only [game, via, Prog.bind, Orc.under_coin, ih]

theorem via_bind {Q A Q' A' τ : Type} (impl : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (f : α → Prog Q A β) (t : τ) :
    (T.bind f).via impl t = (T.via impl t).bind fun r => (f r.1).via impl r.2 := by
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [Prog.bind, via, Orc.bind_bind, ih]
  | coin d k ih => simp only [Prog.bind, via, ih]
variable {xof : XQ → C} {ans : Y → R} {get : R → Option Y}
theorem lift_via (hx : ∀ w p, step w (xof p) = .ask p fun y => .ret (ans y, w)) (hg : ∀ y, get (ans y) = some y) (T : Orc α) (w : W) :
    (lift xof get T).via step w = T.map (·, w) := by
  induction T with
  | ret a => rfl
  | ask p k ih =>
    rw [lift, via, hx]
    refine congrArg (Prog.ask p) (funext fun y => ?_)
    simp only [Prog.bind, hg]; exact ih y
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem paid_up {π : St → St} {P : α → Prop} {T : Orc α} {f : α → Dis} {l : List XQ} {n N : Nat} (h : Spends fit (sponge π) P T l n)
    (hf : ∀ a u, P a → Covered u n → Paid fit π (f a) u N) : Paid fit π ((up T).bind f) l N := by
  induction T generalizing l with
  | ret a => exact hf a l h.2 h.1
  | ask p g ih => rw [up]; exact ⟨h.1, ih _ h.2⟩
  | coin d g ih => rw [up]; exact fun b hb => ih b (h b hb)
theorem lift_budget {c : C → Nat} {b : Nat} (h : ∀ p, c (xof p) ≤ b) {T : Orc α} {n : Nat} (hT : T.Budget (fun _ => 1) n) :
    (lift xof get T).Budget c (n * b) := by
  induction T generalizing n with
  | ret a => trivial
  | ask p k ih =>
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have : 1 ≤ n := hT.1; omega⟩
    have := h p
    rw [lift]
    refine ⟨by rw [Nat.succ_mul]; omega, fun a => ?_⟩
    dsimp only
    split
    · exact (ih _ (hT.2 _)).mono (by rw [Nat.add_sub_cancel, Nat.succ_mul]; omega)
    · exact budget_fail _ _
  | coin d k ih => exact fun x hx => ih x (hT x hx)
theorem via_budget {Q A τ : Type} {impl : τ → C ⊕ PQ → Prog Q A ((R ⊕ St) × τ)} {c : C → Nat} {c' : Q → Nat} {b : Nat}
    (h1 : ∀ t x, (impl t (.inl x)).Budget c' (c x)) (h2 : ∀ t p, (impl t (.inr p)).Budget c' b)
    (T : Prog (C ⊕ PQ) (R ⊕ St) α) {k q : Nat} (hk : T.Budget (onCmd c) k) (hq : T.Budget isPerm q) (t : τ) :
    (T.via impl t).Budget c' (k + b * q) := by
  induction T generalizing k q t with
  | ret a => trivial
  | ask x f ih =>
    cases x with
    | inl x =>
      have a : c x ≤ k := hk.1
      exact ((h1 t x).bind fun r => ih r.1 (hk.2 _) (hq.2 _) r.2).mono (by simp only [isPerm, onCmd, Nat.sub_zero]; omega)
    | inr p =>
      obtain ⟨q, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by have : 1 ≤ q := hq.1; omega⟩
      exact ((h2 t p).bind fun r => ih r.1 (hk.2 _) (hq.2 _) r.2).mono
        (by simp only [isPerm, onCmd, Nat.sub_zero, Nat.add_sub_cancel, Nat.mul_succ]; omega)
  | coin d f ih => exact fun x hx => ih x (hk x hx) (hq x hx) t

variable {next : Rule}
theorem up_via (T : Orc α) (s : Sim) : (up T).via (both next) s = T.map (·, s) := by
  induction T with
  | ret a => rfl
  | ask p k ih => rw [up]; exact congrArg (Prog.ask p) (funext ih)
  | coin d k ih => rw [up]; exact congrArg (Prog.coin d) (funext ih)
theorem game_ideal (hx : ∀ w p, step w (xof p) = .ask p fun y => .ret (ans y, w)) (hg : ∀ y, get (ans y) = some y)
    {b : Sim → C ⊕ PQ → Prog C R ((R ⊕ St) × Sim)} (h1 : ∀ s c, b s (.inl c) = .ask c fun a => .ret (.inl a, s))
    (h2 : ∀ s p, b s (.inr p) = (lift xof get (s.step next p)).map fun r => (.inr r.1, r.2)) (A : Prog (C ⊕ PQ) (R ⊕ St) F) (w : W) (s : Sim) :
    ((game step won A w).via (both next) s).map (·.1) = ((A.via b s).via step w).bind fun r => won r.1.1 r.2 := by
  induction A generalizing w s with
  | ret f => rw [game, bind_ret, up_via, Orc.map_map']; exact bind_ret _
  | ask q k ih =>
    cases q with
    | inl c =>
      rw [game, via_bind, up_via, Orc.map_bind', Orc.bind_map', via, h1]
      simp only [Prog.bind, via, Orc.bind_bind, ih]
    | inr p =>
      rw [game, via, via, h2, Orc.map_bind', via_bind, lift_via hx hg, both, Orc.map_bind', Orc.map_bind', Orc.bind_map', Orc.bind_bind]
      simp only [ih]
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b w s)
end MlDsa.Sponge
