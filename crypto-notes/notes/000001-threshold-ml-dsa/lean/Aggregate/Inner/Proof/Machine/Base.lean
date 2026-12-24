import Aggregate.Inner.Statement.Machine

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees
open scoped Classical

namespace Aggregate.Iop.Inner

def mono {E : Type} [Field E] (η : ℕ → E) (x : ℕ → ℕ) : E := ∏ t ∈ range 9, η t ^ x t

namespace Rm
variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E]

def grp : Group := ⟨M.kappa, M.hc + 1, 0, 0⟩

noncomputable def V1 (η : ℕ → E) (b : Tab K) (π : Fin 2) (x : ℕ) : E := mono η (M.baseVec b π x)
noncomputable def Cc (η : ℕ → E) (b : Tab K) (π : Fin 2) (c : ℕ) : E := mono η (M.cellVec b π c)
noncomputable def LT (η : ℕ → E) (b : Tab K) (π : Fin 2) (ρ : ℕ) : E := mono η (M.ltVec b π ρ)
noncomputable def Rt (η : ℕ → E) (b : Tab K) (π : Fin 2) (ρ : ℕ) : E := mono η (M.tau b π ρ)
noncomputable def Rk (η : ℕ → E) (b : Tab K) (π : Fin 2) (ρ : ℕ) : E :=
  mono η fun t => prime π * M.kf b π ρ t
noncomputable def LN (η : ℕ → E) (a b : Tab K) (k0 : ℕ) (π : Fin 2) (ρ : ℕ) : E :=
  mono η (M.linkVec a b π k0 ρ)

noncomputable def summand (η : ℕ → E) (a b : Tab K) (π : Fin 2) (ρ : ℕ) : E :=
  M.LT η b π ρ + M.LN η a b 0 π ρ + 1 + (if ρ = M.one then η 0 + 1 else 0) +
    M.Rt η b π ρ * M.Rk η b π ρ * M.LN η a b 1 π ρ

def B2True (η : ℕ → E) (a b : Tab K) (o : B2 E) : Prop :=
  o.lt = extHalves M.lr o.pt (o.pt M.lr) (M.LT η b) ∧
  o.ll = extHalves 11 o.pt (o.pt M.lr) (M.LN η a b 0) ∧
  o.nl = extHalves 11 o.pt (o.pt M.lr) (M.LN η a b 1) ∧
  o.rt = extHalves M.lr o.pt (o.pt M.lr) (M.Rt η b) ∧
  o.rk = extHalves M.lr o.pt (o.pt M.lr) (M.Rk η b)

def R2True (D : Data E) (η : ℕ → E) (b : Tab K) (o : (ℕ → E) × E × Leaving E) : Prop :=
  o.2.1 + 1 = extHalves M.lc o.1 (o.1 M.lc) (M.Cc η b) ∧ o.2.2.Holds D

noncomputable def slotBase (η : ℕ → E) (b : Tab K) (π : Fin 2) (c j : ℕ) : E :=
  match M.beta (16 * c + j) with
  | some x => M.V1 η b π x + 1
  | none => 0

def VTrue (η : ℕ → E) (b : Tab K) (c : CellOut E) : Prop :=
  c.v = ∑ j ∈ range 16, eqv 4 (drop (M.lc + 1) c.xp) j *
    extHalves M.lc c.xp (c.xp M.lc) fun π x => M.slotBase η b π x j

def DTrue (b : Tab K) (c : CellOut E) : Prop :=
  ∀ l : Fin 64, c.d l = extHalves M.l3 (drop 1 c.lp) (c.lp (M.l3 + 1)) fun π j =>
    bitE M.β (M.c3 b π (j / 8 / 2 ^ M.le) (j / 8 % 2 ^ M.le) (j % 8)) l

def R3True (D : Data E) (η : ℕ → E) (b : Tab K) (c : CellOut E) : Prop :=
  M.VTrue η b c ∧ M.DTrue b c ∧ (⟨3, skip M.lc c.pa, c.lp, c.va⟩ : Leaving E).Holds D

def R45In (η : ℕ → E) (b : Tab K) (o : B2 E) (lo : LinkOut E) (c : CellOut E) : Prop :=
  M.VTrue η b c ∧ M.DTrue b c ∧ o.rt = extHalves M.lr o.pt (o.pt M.lr) (M.Rt η b) ∧
  o.rk = extHalves M.lr o.pt (o.pt M.lr) (M.Rk η b) ∧
  extHalves (M.n + 2) lo.gPt lo.half (fun π x => M.Rt η b π (M.we + x)) = lo.gVal ∧
  extHalves M.n lo.gkPt lo.half (fun π x => M.Rt η b π (M.wk + x)) = lo.gkVal ∧
  ∀ π ρ, In M.ck M.lck ρ → M.Rt η b π ρ = 1

def R45True (D : Data E) (η : ℕ → E) (b : Tab K) (f : Claim E × (ℕ → E) × E × Leaving E) : Prop :=
  f.1.Holds M.β M.grp b ∧ f.2.2.1 + 1 = extHalves M.lv1 f.2.1 (f.2.1 M.lv1) (M.V1 η b) ∧
    f.2.2.2.Holds D

def Both (b : Tab K) (x : Claim E × Claim E) : Prop := x.1.Holds M.β M.grp b ∧ x.2.Holds M.β M.grp b

noncomputable def wd [Algebra K E] (η' : E) (b : Tab K) (g e : ℕ) : E :=
  ∑ w ∈ range 5, η' ^ w * ((1 + η' ^ 5) * algebraMap K E (M.c3 b 0 g e w) +
    η' ^ 5 * algebraMap K E (M.c3 b 1 g e w))

noncomputable def rankSum [Algebra K E] (χ χ' η' : E) (b : Tab K) : E :=
  ∑ x ∈ range (2 ^ M.n), ((if x ∈ M.bm then χ ^ M.slotOf x else χ' ^ (x + 1)) * M.wd η' b 2 x +
    (if 16 ≤ x ∧ x < M.s then χ ^ x else 0) * M.wd η' b 0 (M.we + 4 * x))

end Rm

section Owes
variable (K E : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [Fintype E]

def StepOwes {S : Type} (E : Type) [Fintype E] (In : Prop) (Out : S → Prop) (p : Prot S) : Prop :=
  (∀ κ : ℚ, (2 ^ 22 : ℚ) / Fintype.card E ≤ κ → ¬ In → Doomed (ENNReal.ofReal κ) Out p) ∧
  (∀ δ : ℚ, 0 ≤ δ → δ < 1 - 1 / (Fintype.card E : ℚ) → In → ¬ Doomed (ENNReal.ofReal δ) Out p)

def R1Owes : Prop := ∀ (M : Rm K) (η : ℕ → E) (u₁ : E) (a b : Tab K), M.Ok →
  StepOwes E (extHalves M.lr (fun k => u₁ ^ 2 ^ k) (u₁ ^ 2 ^ M.lr) (M.summand η a b) = 0)
    (M.B2True η a b) (M.r1 (η 0) u₁)

def R2Owes : Prop := ∀ (M : Rm K) (D : Data E) (η : ℕ → E) (b : Tab K) (x : ℕ → E) (lt : E),
  M.Ok → M.Wired D →
  StepOwes E (lt = extHalves M.lr x (x M.lr) (M.LT η b)) (M.R2True D η b) (M.r2 x lt)

def R3Owes : Prop := ∀ (M : Rm K) (D : Data E) (η : ℕ → E) (b : Tab K) (pc : ℕ → E) (u : E),
  M.Ok → M.Wired D →
  StepOwes E (u + 1 = extHalves M.lc pc (pc M.lc) (M.Cc η b)) (M.R3True D η b) (M.r3 pc u)

def R45Owes : Prop := ∀ (M : Rm K) (D : Data E) (η : ℕ → E) (b : Tab K) (o : B2 E) (lo : LinkOut E)
  (c : CellOut E), M.Ok → M.Wired D → M.lck + 12 ≤ 127 →
  StepOwes E (M.R45In η b o lo c) (M.R45True D η b) (M.r45 o lo c)

def R6Owes : Prop := ∀ (M : Rm K) (η : ℕ → E) (b : Tab K) (px : ℕ → E) (uv : E), M.Ok →
  StepOwes E (uv + 1 = extHalves M.lv1 px (px M.lv1) (M.V1 η b)) (M.Both b) (M.r6 η px uv)

def R7Owes : Prop := ∀ (M : Rm K) (b : Tab K) (χ χ' η' : E), M.Ok → M.Count → χ ≠ 1 →
  StepOwes E (M.s ≤ 2 ^ M.n ∧ M.rankSum χ χ' η' b = 0) (M.Both b) (M.r7 χ χ' η')

def OnC3Owes : Prop := ∀ (M : Rm K) (b : Tab K) (wc : ℕ × ℕ × ℕ → E) (wbit : ℕ → E) (y : E)
  (prow : ℕ → E) (val : E), M.Ok →
  ((M.onC3 wc wbit y prow val).Holds M.β M.grp b ↔
    ∑ g ∈ range 4, ∑ w ∈ range 8, ∑ e ∈ range (2 ^ M.le),
      wc (g, w, e / 2 ^ M.hc) * eqv M.hc prow (e % 2 ^ M.hc) *
        ((1 + y) * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 0 g e w) l +
          y * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 1 g e w) l) = val)

end Owes

end Aggregate.Iop.Inner
