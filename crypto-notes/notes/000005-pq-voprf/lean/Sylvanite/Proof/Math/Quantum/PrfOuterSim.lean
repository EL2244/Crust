import Sylvanite.Spec.Final.RedSlim
import Sylvanite.Spec.Math.Protocol.Omu.Queries
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Math.Quantum.Via
import Sylvanite.Proof.Math.Final.SlimQ
import Sylvanite.Proof.Math.Quantum.Via
import Sylvanite.Proof.Math.Final.TransferVia
/-! A translation of the adversary's own calls, placed in front of a simulator. -/
open ENNReal
namespace Sylvanite.Final
open Model Quantum
open Sylvanite.Comp hiding pure

section Pre
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak τ α : Type} {M M₁ : Model Q R}
  {N : Model Q' R'} (f : ∀ x : M.E ⊕ Q, τ → M₁.Prog (SumR M.RE R x × τ))

/-- The translation of an adversary; game calls pass. -/
def Model.liftT {G : Type} {RG : G → Type} : ∀ x : (M.E ⊕ Q) ⊕ G, τ →
    M₁.Adv G RG (SumR (SumR M.RE R) RG x × τ)
  | .inl x, t => alone (f x t)
  | .inr g, t => (·, t) <$> call g

def Simulator.pre (t₀ : τ) (Y : Simulator M₁ N Leak) : Simulator M N Leak where
  σ := τ × Y.σ
  init := (t₀, Y.init)
  step
    | .inl x, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (f x s.1).sim (fun y => Y.step (.inl y)) s.2
    | .inr q, s => (fun o => (o.1, s.1, o.2)) <$> Y.step (.inr q) s.2

namespace Scheme
variable (S : Scheme Q R Leak)

def preT : ∀ x : Tk × SI M, τ → Tkd Leak M₁ (SA Leak M x.2 × τ)
  | (κ, .inl x), t => (f x t).subst fun y => under κ (.inl y)
  | (κ, .inr q), t => (·, t) <$> under κ (.inr q)

theorem back_sim (Y : Simulator M₁ N Leak) (F κ) {β} (c : M₁.Prog β) (s g) :
    (c.subst fun y => under (Leak := Leak) κ (.inl y)).sim (S.back Y F) (s, g) =
      fix F ((fun o => (o.1.1, o.1.2, o.2)) <$> wrap (S.limitedO { corrupt := κ.1, cnt := κ.2 })
        (c.sim (fun y => Y.step (.inl y)) s) g) := by
  induction c generalizing s g with
  | pure a => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s g)
  | query y k ih =>
    simp only [subst_query, sim_bind, under, sim_ask, sim_query, wrap_bind, back, simStepO, fix] at ih ⊢
    simp only [map_def, bind_assoc', subst_bind] at ih ⊢
    congr 1; funext o; exact ih _ _ _

theorem back_pre (t₀) (Y : Simulator M₁ N Leak) (F x) (s : τ × Y.σ × Fn) :
    S.back (Y.pre f t₀) F x ((s.1, s.2.1), s.2.2) =
      (fun o => (o.1.1, (o.1.2, o.2.1), o.2.2)) <$> (preT f x s.1).sim (S.back Y F) s.2 := by
  obtain ⟨κ, x | q⟩ := x
  · rw [preT, back_sim]
    simp only [back, simStepO, Simulator.pre, wrap_map, fix, subst_map, Functor.map_map]
  · simp only [back, simStepO, Simulator.pre, wrap_map, fix, subst_map, Functor.map_map, preT, under,
      sim_map, sim_ask]

theorem abs_pre (F) (x : (M.E ⊕ Q) ⊕ Srv) (b t) :
    (S.absStep F x b).sim (preT f) t =
      (fun o => ((o.1.1, o.2), o.1.2)) <$> (liftT f x t).sim (S.absStep (M := M₁) F) b := by
  rcases x with x | q
  · have : ∀ {β} (c : M₁.Prog β), (alone c : M₁.Adv Srv (Srv.Ans Leak) β).sim (S.absStep F) b =
        (·, b) <$> c.subst fun y => under b.tk (.inl y) := fun c => by
      induction c with
      | pure a => rfl
      | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
      | query y k ih => exact congrArg (Comp.query _) (funext ih)
    simp only [absStep, liftT, this, sim_map, under, sim_ask, preT, Functor.map_map]
  · have : (S.absCall F b q).sim (preT f) t = (·, t) <$> S.absCall (M := M₁) F b q := by
      cases q <;> simp only [absCall, under, sim_map, sim_bind, sim_ask, preT, Functor.map_map,
        bind_map_left, _root_.map_bind]
      congr 1; funext o; split <;> simp [preT, under, map_def]
    simp only [absStep, liftT, sim_map, this, call, sim_ask, Functor.map_map]

theorem ideal_congr' (X : Simulator M N Leak) (X' : Simulator M₁ N Leak)
    {A : M.Adv Srv (Srv.Ans Leak) α} {A' : M₁.Adv Srv (Srv.Ans Leak) α}
    (h : ∀ F, Prod.fst <$> fix F (S.idealO X A) = Prod.fst <$> fix F (S.idealO X' A')) :
    S.ideal X A = S.ideal X' A' := by
  rw [ideal_eq, ideal_eq]; congr 1; funext m
  have e : ∀ F (E : α → Prop), Pr ((S.idealO X A).run (fixedFn N F) m) (E ·.1.1) =
      Pr ((S.idealO X' A').run (fixedFn N F) m) (E ·.1.1) := fun F E => by
    have := congrArg (fun c => Pr (c.run N.step m) (E ·.1)) (h F)
    simpa only [run_map, Privacy.Pr_map, run_fix] using this
  refine close_zero fun E => ?_
  simp only [Privacy.Pr_map, add_zero]
  exact ⟨S.lazyFn_le (E := fun o : α × _ => E o.1) (E' := fun o : α × _ => E o.1) m fun F _ => (e F E).le,
    S.lazyFn_le (E := fun o : α × _ => E o.1) (E' := fun o : α × _ => E o.1) m fun F _ => (e F E).ge⟩

theorem ideal_pre (t₀) (Y : Simulator M₁ N Leak) (A : M.Adv Srv (Srv.Ans Leak) α) :
    S.ideal (Y.pre f t₀) A = S.ideal Y (Prod.fst <$> A.sim (liftT f) t₀) := by
  refine S.ideal_congr' _ _ fun F => ?_
  rw [S.fix_idealO, S.fix_idealO]
  have a := sim_map_state (fun s : τ × Y.σ × Fn => ((s.1, s.2.1), s.2.2))
    (h := S.back (Y.pre f t₀) F) (h' := fun x s => (fun o => (o.1.1, o.1.2, o.2)) <$>
      (preT f x s.1).sim (S.back Y F) s.2)
    (fun x s => (S.back_pre f t₀ Y F x s).trans (by simp only [Functor.map_map]; rfl))
    (Prod.fst <$> A.sim (S.absStep F) {}) (t₀, Y.init, {})
  have b : Prod.fst <$> (Prod.fst <$> A.sim (S.absStep F) {}).sim (preT f) t₀ =
      Prod.fst <$> (Prod.fst <$> A.sim (liftT f) t₀).sim (S.absStep (M := M₁) F) {} := by
    rw [sim_map, sim_map, sim_sim, sim_sim]
    have := sim_map_state (Prod.swap (α := τ) (β := Book))
      (h := fun x s => (fun o => (o.1.1, o.1.2, o.2)) <$> (S.absStep F x s.1).sim (preT f) s.2)
      (h' := fun x s => (fun o => (o.1.1, o.1.2, o.2)) <$>
        (liftT f x s.1).sim (S.absStep (M := M₁) F) s.2)
      (fun x s => by simp only [Prod.swap, abs_pre, Functor.map_map]) A (t₀, {})
    erw [this]
    simp only [Functor.map_map]
  refine (congrArg _ a).trans ?_
  rw [← b]
  generalize (Prod.fst <$> A.sim (S.absStep F) {} : Tkd Leak M α) = c
  rw [sim_map, sim_sim]
  simp only [Functor.map_map]

end Scheme
end Pre

section Via
variable {Q Q₁ Q₂ Q' : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {R' : Q' → Type}
  {Leak α : Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]
  [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]

theorem QSim.exec_map {M : Reg Q} (X : QSim R R' M Leak) {β γ} (cs) (g : β → γ) (c ψ) :
    X.exec cs (g <$> c) ψ = (fun o => (g o.1, o.2)) <$> X.exec cs c ψ := by
  simp only [QSim.exec, sim_map, subst_map]

variable [DecidableEq (Q ⊕ Q₁)] [∀ q, Fintype (SumR R R₁ q)] [∀ q, Nonempty (SumR R R₁ q)]
  (S : Local R (SumR R R₁) R₂) (ι : ∀ q : Q ⊕ Q₁, Comp Q R (SumR R R₁ q)) {M : Reg Q}

/-- A simulator over independent oracles serves adversaries that read typed values from strings. -/
noncomputable def qviaSim {N : Model Q' R'} (Y : Simulator (qrom (SumR R R₁) (S.reg M)) N Leak) :
    Simulator ((qrom R M).via ι) N Leak :=
  Simulator.pre (M := (qrom R M).via ι) (viaProg S) [] Y

theorem ideal_qviaSim (Z : Scheme (Q ⊕ Q₁) (SumR R R₁) Leak) {N : Model Q' R'}
    (Y : Simulator (qrom (SumR R R₁) (S.reg M)) N Leak)
    (A : ((qrom R M).via ι).Adv Srv (Srv.Ans Leak) α) :
    Z.ideal (qviaSim S ι Y) A = Z.ideal Y (viaAdv S ι A) := by
  have e : liftT (M := (qrom R M).via ι) (M₁ := qrom (SumR R R₁) (S.reg M)) (G := Srv)
      (RG := Srv.Ans Leak) (viaProg S) = viaStep S := by
    funext x L
    rcases x with (o | q | q) | g <;> rfl
  exact (Scheme.ideal_pre (M := (qrom R M).via ι) (M₁ := qrom (SumR R R₁) (S.reg M)) (viaProg S) Z []
    Y A).trans (congrArg (fun h => Z.ideal Y (Prod.fst <$> Comp.sim h A [])) e)

end Via
end Sylvanite.Final
