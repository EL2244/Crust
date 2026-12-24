import Sylvanite.Spec.Lemmas.Math.Uc.QLocal
import Sylvanite.Proof.Math.Uc.QRel
import Sylvanite.Proof.Math.Uc.Fixed
import Sylvanite.Proof.Math.Quantum.Closure
/-!
Lemmas for the quantum engine under a fixed oracle: the handler `at₁` that answers with a function `ω`, reads and
purchases through `access`, the handler `innerH`, and leaf lemmas for `Comp.sim` and `Joint`.
-/
set_option linter.unusedSectionVars false
namespace Sylvanite

theorem Comp.Leaves.sim {X Y α σ : Type} {RX : X → Type} {RY : Y → Type} {p : α → Prop}
    {c : Comp X RX α} (h : c.Leaves p) (k : ∀ x, σ → Comp Y RY (RX x × σ)) (s) :
    (c.sim k s).Leaves fun o => p o.1 := by
  induction h generalizing s with
  | pure a => exact .pure a
  | query _ ih => exact .bind _ fun o => ih _ _
  | sample _ ih => exact .sample fun b => ih b s

theorem Joint.leaves {X X' τ τ' α β : Type} {RX : X → Type} {RX' : X' → Type}
    {h : ∀ x, τ → PMF (RX x × τ)} {h' : ∀ x, τ' → PMF (RX' x × τ')} {P : τ → τ' → Prop}
    {c : Comp X RX α} {c' : Comp X' RX' β} {Ψ : α → β → τ → τ' → Prop} (e : Joint h h' P c c' Ψ)
    {p : β → Prop} (l : c'.Leaves p) : Joint h h' P c c' fun a b u u' => p b ∧ Ψ a b u u' :=
  fun u u' r => (e u u' r).mono_support fun _ _ b hb x => ⟨l.run h' u' b hb, x⟩

namespace Final.Uc.Wrap
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} {S : Scheme Q R Leak} [Fintype O] [Nonempty O] (K : Kit S O)
  {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ q, Nonempty (R' q)]
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} (X : Final.QSim R R' M Leak) (ω : ∀ x, XR R O x)

noncomputable abbrev W₁ := World.rom Q R K.bytes
/-- The handler that answers the queries of the world `W₁` with the function `ω`. -/
noncomputable def at₁ : ∀ x : (W₁ K).M.E ⊕ (Q ⊕ Point), Unit → PMF (SumR (W₁ K).M.RE (XR R O) x × Unit)
  | .inl e, _ => e.elim
  | .inr x, u => PMF.pure (ω x, u)

noncomputable abbrev A₁ := compose (access (W := W₁ K)) (at₁ K ω)
noncomputable abbrev seen (f : Fn) := blanked (Classical.arbitrary O) f.locked ω

section
variable {W : World Q R O} {τ : Type} {h : ∀ x, τ → PMF (SumR W.M.RE (XR R O) x × τ)} {ω}
  (hx : ∀ x u, h (.inr x) u = PMF.pure (ω x, u))
include hx

theorem read_at (p) (u : Fn × τ) : (alone (read p) : SimProg W O).run (compose access h) u =
    PMF.pure (blanked W.blank u.1.locked ω (.inr p), u) := by
  show (compose access h (.inl (.inr (.inr p))) u).bind _ = _
  by_cases e : u.1.locked p <;> simp [compose, access, e, blanked, PMF.pure_map, Uc.read, hon, hx] <;> rfl

theorem buy_at (p : Triple) (u : Fn × τ) :
    (call (M := W.M) (RG := fun _ => Option O) p).run (compose access h) u =
    PMF.pure ((u.1.spend p.1 p.2.1 1).elim (none, u) fun g => (some (ω (.inr (.own p.1, p.2))), g, u.2)) := by
  obtain ⟨i, t, x⟩ := p
  simp only [call, run_ask, compose, access]
  split <;> simp [PMF.pure_map, Uc.read, hon, *]
end

theorem read₁ (p) (u) : (alone (read p) : SimProg (W₁ K) O).run (A₁ K ω) u =
    PMF.pure (seen ω u.1 (.inr p), u) := read_at (fun _ _ => rfl) p u

/-- The handler inside `inner`. -/
noncomputable def innerH {W : World Q R O} : ∀ x : ((rom Q' R').E ⊕ Q') ⊕ Triple, Log Q' R' × Purse O →
    SimProg W (SumR (SumR (rom Q' R').RE R') (fun _ => Option Bytes) x × (Log Q' R' × Purse O))
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), t => (fun o => (o.1, o.2, t.2)) <$> Comp.coin (ro (unif R') q t.1)
  | .inr p, t => (fun o => (o.1, t.1, o.2)) <$> purchase (S := S) p t.2

abbrev askCs (cs : List ℕ) : ∀ q : Q' ⊕ Triple, Comp (Q' ⊕ Triple) (SimR R') (SimR R' q) := fun
  | .inl q => Comp.ask (R := SimR R') (.inl q)
  | .inr p => if p.1 ∈ cs then Comp.ask (R := SimR R') (.inr p) else pure none

end Final.Uc.Wrap
end Sylvanite
