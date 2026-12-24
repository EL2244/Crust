import Gyre.Async.Proof.Signing.CoverLoc
import Gyre.Async.Proof.Signing.Run
open Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.CoverRun
open Gyre.Async.Arith Filter Classical Gyre.Async.Base.Cover
variable {Qu : Type} {Re : Qu → Type} {α σ T : Type} {l : Filter T} {t₀ : T}

def nodes (h : (x : Qu) → σ → Re x × σ) : Prog Qu Re α → σ → Set (Option Qu × σ)
  | .ret _, s => {(none, s)}
  | .coin _ k, s => ⋃ i, nodes h (k i) s
  | .ask x k, s => insert (some x, s) (nodes h (k (h x s).1) (h x s).2)

theorem nodes_finite (h : (x : Qu) → σ → Re x × σ) : ∀ (p : Prog Qu Re α) (s : σ), (nodes h p s).Finite
  | .ret _, _ => Set.finite_singleton _
  | .coin _ k, s => Set.finite_iUnion fun i => nodes_finite h (k i) s
  | .ask _ k, _ => (nodes_finite h (k _) _).insert _

theorem nodes_loc {h : T → (x : Qu) → σ → Re x × σ} (hh : ∀ x s, Loc l t₀ fun t => h t x s) :
    ∀ (p : Prog Qu Re α) (s : σ), Loc l t₀ fun t => nodes (h t) p s
  | .ret _, _ => .const _
  | .coin _ k, s => by
    filter_upwards [(Loc.pi fun i => nodes_loc hh (k i) s).ev] with t e
    simp only [nodes]
    rw [e]
  | .ask x k, s => by
    refine Loc.app (fun t (r : Re x × σ) => insert (some x, s) (nodes (h t) (k r.1) r.2)) (hh x s) ?_
    exact (nodes_loc hh (k _) _).comp _

theorem stage_ret (h : (x : Qu) → σ → Re x × σ) (a : α) (s : σ) (n : ℕ) : stage h (.ret a) s n = ⟨.ret a, s⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stage, Function.iterate_succ_apply', ← stage, ih]; rfl

theorem stage_ask (h : (x : Qu) → σ → Re x × σ) (x : Qu) (k : Re x → Prog Qu Re α) (s : σ) (n : ℕ) :
    stage h (.ask x k) s (n + 1) = stage h (k (h x s).1) (h x s).2 n := by
  rw [stage, Function.iterate_succ_apply]; rfl

theorem stage_mem (h : (x : Qu) → σ → Re x × σ) : ∀ (p p' : Prog Qu Re α) (s : σ), Resolves p p' → ∀ n,
    ((stage h p' s n).head, (stage h p' s n).st) ∈ nodes h p s
  | .ret a, p', s, e, n => by
    cases e
    rw [stage_ret]
    exact rfl
  | .coin _ k, p', s, ⟨i, e⟩, n => Set.mem_iUnion.2 ⟨i, stage_mem h (k i) p' s e n⟩
  | .ask x k, p', s, ⟨k', e, hk⟩, n => by
    subst e
    cases n with
    | zero => exact Set.mem_insert _ _
    | succ n =>
      rw [stage_ask]
      exact Set.mem_insert_of_mem _ (stage_mem h (k _) (k' _) _ (hk _) n)

theorem stage_agree {h h₁ : (x : Qu) → σ → Re x × σ} : ∀ (p p' : Prog Qu Re α) (s : σ),
    (∀ v ∈ nodes h p s, ∀ x ∈ v.1, h₁ x v.2 = h x v.2) → Resolves p p' → ∀ n, stage h₁ p' s n = stage h p' s n
  | .ret a, p', s, _, e, n => by cases e; rw [stage_ret, stage_ret]
  | .coin _ k, p', s, hv, ⟨i, e⟩, n => stage_agree (k i) p' s (fun v hv' => hv v (Set.mem_iUnion.2 ⟨i, hv'⟩)) e n
  | .ask x k, p', s, hv, ⟨k', e, hk⟩, n => by
    subst e
    have e1 : h₁ x s = h x s := hv _ (Set.mem_insert _ _) x rfl
    cases n with
    | zero => rfl
    | succ n =>
      rw [stage_ask, stage_ask, e1]
      exact stage_agree (k _) (k' _) _ (fun v hv' => hv v (Set.mem_insert_of_mem _ hv')) (hk _) n

variable {β γ : Type}
theorem serve_bind {Q' : Type} {R' : Q' → Type} (h : (x : Qu) → σ → Prog Q' R' (Re x × σ)) (f : α → Prog Qu Re β) :
    ∀ (p : Prog Qu Re α) (s : σ), (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2
  | .ret _, _ => rfl
  | .coin n k, s => congrArg (Prog.coin n) (funext fun i => serve_bind h f (k i) s)
  | .ask x k, s => by
    show (h x s >>= fun r => (k r.1 >>= f).serve h r.2) = (h x s >>= fun r => (k r.1).serve h r.2) >>= _
    rw [bind_assoc]
    exact congrArg _ (funext fun r => serve_bind h f (k r.1) r.2)

theorem bind_loc {k : T → β → P γ} (hk : ∀ r, Loc l t₀ fun t => k t r) : ∀ p : P β, Loc l t₀ fun t => p >>= k t
  | .ret r => hk r
  | .coin n f => (Loc.pi fun i => bind_loc hk (f i)).comp (Prog.coin n)
  | .ask x f => (Loc.pi fun o => bind_loc hk (f o)).comp (Prog.ask x)
theorem bind_loc' {p : T → P β} {k : T → β → P γ} (hp : Loc l t₀ p) (hk : ∀ r, Loc l t₀ fun t => k t r) :
    Loc l t₀ fun t => p t >>= k t := Loc.app (fun t (q : P β) => q >>= k t) hp (bind_loc hk _)

end Gyre.Async.Base.CoverRun
