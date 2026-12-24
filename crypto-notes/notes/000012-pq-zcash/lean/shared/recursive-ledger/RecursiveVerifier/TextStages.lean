import RecursiveVerifier.TextArithmetic
/-! What the stages of the text hand on. -/
namespace RecursiveVerifier.NodeText
open CompiledCircuits TowerField Leaf Finset
open TowerProofs (mle folds trunc push)
open TowerProofs.HiddenFolds (ek xw ptE σ Cl)
def sp (S : Shp) (dm : ℕ) : Sp := ⟨S.zk, dm, S.nb, S.R, S.ns, S.H, S.k0, S.d0, S.t0, S.g0, S.kk, S.d1, S.t1, S.g1, S.r, S.mm, S.mh, S.mq, S.li⟩
/-- sizes that the text relies on -/
def Fit (S : Shp) : Prop := S.k0 = 6 ∧ 42 < S.R ∧ S.R ≤ 64 ∧ 6 < S.nb ∧ S.mh + (S.kk + S.mm) = 2 + S.nb ∧ S.mh ≤ S.mq ∧ 3 * 2 ^ S.kk ≤ 2 ^ S.li ∧ 2 ^ S.mm * S.H + S.r + 1 ≤ 2 ^ S.mm * 2 ^ S.mq ∧
  2 ^ S.mm * (S.H + 3) ≤ 2 ^ S.mm * 2 ^ S.mq + 1 ∧ 0 < S.t0 ∧ 0 < S.t1 ∧ S.nb ≤ 20 ∧ 0 < S.H ∧ (S.zk = false → S.ns = 0)
instance (S) : Decidable (Fit S) := by unfold Fit; infer_instance
variable (ρ : Env) (S : Shp) (mb : ℕ → ℕ → ℕ → Bool) (Mg : ℕ → ℕ → ℕ → FF) (f : Fo) (o : Op)
@[reducible] noncomputable def frM : Fr FF Cl := { S.fr mb with Mg := Mg }
noncomputable def padv (P : Pd) (l : List FF) : List FF := P.foldl (fun l x => if x.1 then l.map (· * ev ρ x.2) else l ++ [ev ρ x.2]) l
noncomputable def padTable : List FF := (List.range 63).map fun j => ev ρ f.z ^ j * (S.fr mb).s6 (ev ρ f.z)
/-- the table that the front returns -/
noncomputable def tabA (y : ℕ) : FF := (vs ρ f.rl).prod * (frM S mb Mg).Ag (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) y +
  ∑ j ∈ range 64, ((if j < 32 then ev ρ f.g0 else ev ρ f.g1) * (frM S mb Mg).wt (vs ρ f.rl ++ (vs ρ f.xz).drop 8) (ev ρ f.l2) y) ^ 2 ^ j + if y = (frM S mb Mg).star then ev ρ f.l2 else 0
/-- the first of the two claims is true -/
def V1 : Prop := ev ρ f.v1 = ∑ b ∈ range 64, mle (vs ρ f.rl) (fun j => (S.fr mb).M (ev ρ f.z) (ev ρ f.al) (vs ρ f.xz) (j + 256 * b)) * fn ρ f.s b
def V2 (rw : List E) (v2 : E) : Prop := ev ρ v2 = mle (vs ρ rw) fun y => ∑ q ∈ range 32, (S.fr mb).cf (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) q * mle ((vs ρ f.xz).drop 6) (Mg q · y)
structure FoOk : Prop where
  xz : f.xz.length = S.nb + 8
  rl : f.rl.length = 8
  s : f.s.length = 64
  a8 : ev ρ f.a8 = ev ρ f.al ^ 8
  s0 : ev ρ f.s0 = (vs ρ f.rl).prod
  s6 : ev ρ f.s6 = (S.fr mb).s6 (ev ρ f.z) ∧ ev ρ f.s6 ≠ 0
  l2 : S.zk = false → ev ρ f.l2 = 0
  cf : f.cf.length = 32 ∧ ∀ q < 32, fn ρ f.cf q = (S.fr mb).cf (ev ρ f.mu) (ev ρ f.al) (vs ρ f.xz) q
  sel : vs ρ f.sel = [ev ρ f.al, ev ρ f.al ^ 2, 1]
  P : (f.P.filter (!·.1)).length = 2 * S.nb + 41
/-- the data of the opening: seeds, messages, coins and positions of both query rounds, columns of the second -/
structure Od where
  sd : Fin (S.r + 1) → KK × KK
  (g g2 h : List K)
  (γ0 γ1 : FF)
  (X0 X1 : ℕ → ℕ)
  cs : ℕ → List K
variable (d : Od S)
structure OpOk : Prop where
  rr : o.rr.length = S.k0
  c0 : fn ρ o.c0 = trunc S.R (TowerProofs.eqT (vs ρ o.rr))
  r1 : o.r1.length = S.kk + S.mm
  ri : o.ri.length = S.li
  ra : o.ra.length = S.mq
  fin : fn ρ o.fin = trunc S.H (dE d.h)
  g0 : o.g0.length = S.t0 ∧ ∀ j < S.t0, fn ρ o.g0 j = d.γ0 ^ (j + 1)
  g1 : o.g1.length = S.t1 ∧ ∀ j < S.t1, fn ρ o.g1 j = d.γ1 ^ (j + 1)
  sd : ∀ j, fk ρ o.sd (2 * j.1) = oF (d.sd j).1 ∧ fk ρ o.sd (2 * j.1 + 1) = oF (d.sd j).2
  gg : fk ρ o.gg = trunc (S.pn.k + S.r) fun i => oF (dF d.g i)
  g2 : fk ρ o.g2 = trunc S.pn.k2 fun i => oF (dF d.g2 i)
  A : o.A.length = S.t0 ∧ ∀ y, ∀ j < S.t0, (vk ρ (o.A.getD j y).2).map ek = R (8 - S.k0 + S.nb) (σ^[·] (ptE (d.X0 j)))
  D : o.D.length = S.t1 ∧ ∀ y, ∀ j < S.t1, vk ρ (o.D.getD j y).2.1 = d.cs j ∧ (d.cs j).length = 3 * 2 ^ S.kk ∧ (vk ρ (o.D.getD j y).2.2).map ek = R (S.mm + S.mq) (σ^[·] (ptE (d.X1 j)))
  P : (o.P.filter (!·.1)).length = 2 * S.k0
/-- the weight on table 1 -/
noncomputable def tabB (A : ℕ → FF) (l : List FF) (i : ℕ) : FF := ev ρ o.l3 * mle (vs ρ o.rr) (fun r => A ((S.builtIop mb).ix i r)) +
  (if S.zk then push (range l.length) (l.getD · 0) (fun j => some (RecursiveVerifier.pos j)) i else 0) + ∑ j : Fin S.t0, d.γ0 ^ (j.1 + 1) * xw (ptE (d.X0 j)) i
/-- the last test of Pn.fin -/
def Last (A : ℕ → FF) : Prop := let ri := vs ρ o.ri; let ra := vs ρ o.ra
  ev ρ o.c = ri.prod * mle ra (trunc S.H (dE d.h)) * mle ra (trunc (2 ^ S.mh) (folds (vs ρ o.r1) A)) + ∑ j : Fin S.t1, let x := ptE (d.X1 j)
    d.γ1 ^ (j.1 + 1) * mle ra (fun a => ∑ b ∈ range (2 ^ S.mm), (ri.prod * S.pn.gK d.g d.g2 (b + 2 ^ S.mm * a) + mle ri (trunc S.pn.w fun i => oF (dF (d.cs j) i)) * S.pn.cj d.sd ri (b + 2 ^ S.mm * a)) * xw x b) *
      mle ra fun a => xw x (2 ^ S.mm * a)
end RecursiveVerifier.NodeText
