import Gyre.Async.Proof.Arith.Base4
import Gyre.Async.Proof.Signing.CoverRunNodes
open Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical Filter Gyre.Async.Base.Cover Gyre.Async.Base.CoverRun
namespace CoverRun
variable {ι α β X X' Y Y' : Type} {l : Filter ι}

theorem leaves_finite : ∀ p : Coin.P α, {a | Arith.Leaf p a}.Finite
  | .ret a => (Set.finite_singleton a).subset fun _ h => leaf_pure.1 h
  | .coin _ k => (Set.finite_iUnion fun i => leaves_finite (k i)).subset fun _ h => Set.mem_iUnion.2 (Base.leaf_coin.1 h)
  | .ask _ k => (Set.finite_iUnion fun o => leaves_finite (k o)).subset fun _ h => Set.mem_iUnion.2 (Base.leaf_ask.1 h)

def Stab (l : Filter ι) (f : ι → Coin.P α) : Prop := ∃ g, ∀ᶠ S in l, Eqv (f S) g
def Settled (l : Filter ι) (u : ι → ℝ) : Prop := ∃ x, ∀ᶠ S in l, u S = x

theorem Stab.const (p : Coin.P α) : Stab l fun _ => p := ⟨p, .of_forall fun _ => .refl p⟩
theorem Stab.bind {f : ι → Coin.P α} {k : ι → α → Coin.P β} (hf : Stab l f) (hk : ∀ a, Stab l fun S => k S a) :
    Stab l fun S => f S >>= k S := by
  obtain ⟨g, hg⟩ := hf
  choose g' hg' using hk
  refine ⟨g >>= g', ?_⟩
  filter_upwards [hg, (eventually_all_finite (leaves_finite g)).2 fun a _ => hg' a] with S e1 e2
  exact (e1.bind_left _).trans (Eqv.bind_right e2)
theorem Stab.pr {f : ι → Coin.P Bool} (hf : Stab l f) : Settled l fun S => Coin.Pr (f S) :=
  let ⟨g, hg⟩ := hf; ⟨Coin.Pr g, hg.mono fun _ e => e.Pr⟩
theorem Settled.const (x : ℝ) : Settled l fun _ => x := ⟨x, .of_forall fun _ => rfl⟩
theorem Settled.op (g : ℝ → ℝ → ℝ) {u v : ι → ℝ} (hu : Settled l u) (hv : Settled l v) : Settled l fun S => g (u S) (v S) := by
  obtain ⟨x, hx⟩ := hu
  obtain ⟨y, hy⟩ := hv
  exact ⟨g x y, by filter_upwards [hx, hy] with S e1 e2; rw [e1, e2]⟩
theorem Settled.add {u v : ι → ℝ} (hu : Settled l u) (hv : Settled l v) : Settled l fun S => u S + v S :=
  .op (· + ·) hu hv
theorem Settled.sum (s : Finset α) {u : ι → α → ℝ} (h : ∀ a, Settled l fun S => u S a) :
    Settled l fun S => ∑ a ∈ s, u S a := by
  choose x hx using h
  refine ⟨∑ a ∈ s, x a, ?_⟩
  filter_upwards [(eventually_all_finset s).2 fun a _ => hx a] with S e
  exact Finset.sum_congr rfl e

def U (β : Type) [Finite β] [Nonempty β] : Coin.P β := @Coin.unif _ _ β (Fintype.ofFinite β) _
theorem unif_U (β : Type) [i : Fintype β] [Nonempty β] : (Coin.unif β : Coin.P β) = U β := by
  rw [U, Subsingleton.elim i (Fintype.ofFinite β)]

theorem drawn_eqv [Finite Y] [Zero Y] {S₀ S : Finset X} (hS : S₀ ⊆ S) {Q : (X → Y) → Coin.P α}
    (hQ : ∀ τ τ₁, (∀ x ∈ S₀, τ₁ x = τ x) → Q τ₁ = Q τ) :
    Eqv (U (S → Y) >>= fun a => Q (table S a)) (U (S₀ → Y) >>= fun a => Q (table S₀ a)) := by
  have _ := Fintype.ofFinite Y
  rw [← unif_U, ← unif_U]
  refine (Eqv.of_eq ?_).trans (Eqv.unif_comp (e := fun x : S₀ => (⟨x.1, hS x.2⟩ : S))
    (fun x y e => Subtype.ext (congrArg Subtype.val e :)) fun a => Q (table S₀ a))
  refine congrArg _ (funext fun a => hQ _ _ fun x hx => ?_)
  simp only [table, dif_pos hx, dif_pos (hS hx), Function.comp]

theorem serve_unif {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Coin.P (R x × σ)) (β : Type) [Fintype β] [Nonempty β]
    (f : β → Coin.Prog Q R α) (s : σ) : (Coin.unif β >>= f).serve h s = U β >>= fun b => (f b).serve h s := by
  rw [← unif_U]; rfl
theorem serve_fst {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Coin.P (R x × σ)) (y : Coin.Prog Q R (α × β)) (s : σ) :
    (Prod.fst <$> y).serve h s = y.serve h s >>= fun r => pure (r.1.1, r.2) := serve_bind h _ y s

variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {s : ι → Finset (Place (V L))}

section Real
variable {T Q σ : Type} {R : Q → Type} {m : Filter T} {t₀ : T}
theorem pure_serve_loc {h : T → (x : Q) → σ → R x × σ} (hh : ∀ x s, Loc m t₀ fun t => h t x s) :
    ∀ (a : Coin.Prog Q R α) (s : σ), Loc m t₀ fun t => (a.serve (fun x s => pure (h t x s)) s : Coin.P (α × σ))
  | .ret _, _ => .const _
  | .coin n f, s => (Loc.pi fun i => pure_serve_loc hh (f i) s).comp (Prog.coin n)
  | .ask x f, s => Loc.app (fun t (r : R x × σ) => ((f r.1).serve (fun x s => pure (h t x s)) r.2 : Coin.P (α × σ)))
      (hh x s) (pure_serve_loc hh (f _) _)
end Real

end CoverRun

end Gyre.Async.Base
