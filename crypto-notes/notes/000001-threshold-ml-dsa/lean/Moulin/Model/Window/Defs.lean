import Shared.Gauss.Lemmas.RimeDefs
/-! # The acceptance test as a family of actions -/

open scoped ENNReal BigOperators Classical Matrix

namespace Moulin.Proof.Window
open Shared.Mldsa.WhiteoutG (run unif)
open Shared.Mldsa.Rime (piP coin)

structure Ty extends Shared.Mldsa.WhiteoutG.Ty where
  ι : Type
  J : Type
  Bk : Type
  Ω : Type
  Pv : Type
  Inf : Type
  Pm : ℕ
  NR : ℕ
  [fι : Fintype ι] [dι : DecidableEq ι] [fJ : Fintype J] [dJ : DecidableEq J]
  [fBk : Fintype Bk] [dBk : DecidableEq Bk] [fΩ : Fintype Ω] [nPm : NeZero Pm]
attribute [instance] Ty.fι Ty.dι Ty.fJ Ty.dJ Ty.fBk Ty.dBk Ty.fΩ Ty.nPm

variable (τ : Ty)

abbrev Pub := τ.G × τ.Pv

structure Key where
  inf : τ.Inf
  s : τ.Z
  hs : Finset τ.Pa → τ.Pa → τ.V
  ok : Prop

structure Par where
  Abar : τ.Z →+ τ.G
  pr : τ.Z →+ τ.V
  Cz : τ.Ch → Matrix τ.κ τ.κ ℤ
  cV : τ.Ch → τ.V →+ τ.V
  cG : τ.Ch → τ.G →+ τ.G
  pr_C : ∀ c x, pr (Cz c *ᵥ x) = cV c (pr x)
  Abar_C : ∀ c x, Abar (Cz c *ᵥ x) = cG c (Abar x)
  SIB : τ.CT → τ.Ch
  Trunc : τ.G → τ.Wh
  Lift : τ.Wh → τ.G
  TL : ∀ w, Lift (Trunc w) = w
  LT : ∀ h, Trunc (Lift h) = h
  List : Pub τ → τ.Msg → τ.G → Fin τ.K2 → τ.W1
  Pick : Pub τ → τ.Msg → τ.G → (Fin τ.K2 → τ.Ch) → Option (Fin τ.K2)
  adm : τ.Ch → Prop
  Pick_adm : ∀ p m w cs j, Pick p m w cs = some j → adm (cs j)
  allowed : Finset τ.Pa → Prop
  C : Finset τ.Pa
  des : Finset τ.Pa → τ.Pa
  des_mem : ∀ S, allowed S → des S ∈ S ∧ des S ∉ C
  tL : PMF τ.Ω
  tv : τ.Ω → ℤ
  U : Matrix τ.ι τ.ι ℤ
  I : τ.J → τ.κ → τ.ι
  I_inj : ∀ j, Function.Injective (I j)
  I_disj : ∀ j j' k k', j ≠ j' → I j k ≠ I j' k'
  kk : τ.κ → ℕ
  kap : τ.κ → ℤ
  qq : ℕ
  dith : (τ.κ → ℝ) → PMF τ.Z
  cdig : Fin 11 → ℕ
  ctop : ℕ × ℕ
  Dc : ℕ
  Th : ℕ
  ThM : ℕ
  cell : ZMod τ.Pm → ℕ → Prop
  cell_ok : ∀ l lam, cell l lam → ∀ r : ℕ, Dc * lam ≤ r → r < min (Dc * (lam + 1)) τ.Pm →
    Th ≤ (l - (r : ZMod τ.Pm)).val ∧ (l - (r : ZMod τ.Pm)).val < ThM
  nq : ℕ
  normOK : Pub τ → τ.Sig → Prop
  w1Of : Pub τ → τ.Sig → τ.W1
  ctOf : τ.Sig → τ.CT
  Kg : PMF (Key τ)
  pub : τ.Inf → Pub τ

variable {τ} (P : Par τ)

def Par.sl {A : Type} (j : τ.J) (x : τ.ι → A) : τ.κ → A := fun k => x (P.I j k)

def Par.cs (c : τ.Ch) (s : τ.Z) : τ.Z := P.Cz c *ᵥ s
def Par.Y (s : τ.Z) (c : τ.Ch) (x : τ.κ → ℤ) : ℤ :=
  -6 * ∑ k, x k * (P.kap k * P.cs c s k) - 3 * ∑ k, (P.kap k * P.cs c s k) ^ 2

noncomputable def bit46 (c : ℕ) : PMF ℤ := (unif (Fin (2 ^ 46))).map fun u => if u.val < c then 1 else 0

noncomputable def Par.y0law : PMF ℤ :=
  (piP fun i : Fin 11 => bit46 (P.cdig i)).bind fun e =>
    ((unif (Fin (2 ^ 46))).map fun u =>
        ((if u.val < P.ctop.1 then 1 else 0) + (if u.val < P.ctop.2 then 1 else 0) : ℤ)).bind fun et =>
      (piP fun _ : Fin 4 => (unif (Fin (2 ^ 31))).map fun n => (n.val : ℤ)).map fun ns =>
        (2 : ℤ) ^ 31 * (∑ i, (2 : ℤ) ^ i.val * e i + 2 ^ 11 * et) + ∑ k, ns k

def Par.okCell (l : ZMod τ.Pm) (lam : ℕ) : Prop :=
  ∀ r : ℕ, P.Dc * lam ≤ r → r < min (P.Dc * (lam + 1)) τ.Pm →
    P.Th ≤ (l - (r : ZMod τ.Pm)).val ∧ (l - (r : ZMod τ.Pm)).val < P.ThM
lemma Par.cell_okCell {l : ZMod τ.Pm} {lam : ℕ} (h : P.cell l lam) : P.okCell l lam := P.cell_ok l lam h
def Par.Adm (l v : ZMod τ.Pm) : Prop := P.cell l ((l - v).val / P.Dc)

end Moulin.Proof.Window
