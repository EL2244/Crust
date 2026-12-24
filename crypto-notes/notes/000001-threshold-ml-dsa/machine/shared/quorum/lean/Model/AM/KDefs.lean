import Model.AM.WithC
import Model.AM.Star
import Model.PE.CoreMain
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE

/-- ℓ − ℓ' (σ true) or ℓ' − ℓ (σ false), with ℓ' 0 at i too. -/
def mu {p : Nat} [FermatPrime p] (R : Par) (i : Id) (σ : Bool) (x : Zp p) : Zp p :=
  (if σ then 1 else -1) * (ell placePt R.cOld x - ell placePt (R.addC i).cOld x)

section
variable (R : Par) (c0 : List Common)
/-- D0 on the output values, the elements g of the check, and the blind bo of the output deal. -/
noncomputable def ext (D0 : Nat → FP) (g : Nat → EP) (bo : EP) : Val → FP
  | .inl n => if n < R.nsm then 0 else XP.coord (g ((n - R.nsm) / 12)) ((n - R.nsm) % 12)
  | .inr n => if n < R.nP then D0 n else if n < R.nP + 12 then XP.coord bo (n - R.nP) else 0
/-- The weight of the point ε in the last interpolation, and a point whose mask enters z alone with a weight that is not 0. -/
noncomputable def wz (ε : Nat) : EP := lag R.layout.q2 (List.range (2 * R.M2 + 1)) ε (R.coinAt c0 (R.k + 4))
noncomputable def epz : Nat := ((0 :: tab R.M2 (· + (R.M2 + 1))).find? fun ε => decide (wz R c0 ε ≠ 0)).getD 0
/-- The elements x_0, y_0 and ĥ. -/
noncomputable def els (D0 : Nat → FP) (e : Nat) : EP :=
  let K := chkOf R c0; let E0 := ext R D0 (fun _ => 0) 0
  if e = R.layout.ex0 then (K.x (fun _ => 0) - K.x E0) * (R.layout.lam0 K.γ'')⁻¹
  else if e = R.layout.ey0 then (K.y (fun _ => 0) - K.y E0) * (R.layout.lam0 K.γ'')⁻¹
  else if e = R.layout.m2 (epz R c0) then (K.z (fun _ => 0) - K.z E0) * (wz R c0 (epz R c0))⁻¹
  else 0
/-- All amounts modulo P and modulo q. -/
noncomputable def fillP (D0 : Nat → FP) : Val → FP :=
  ext R D0 (fun e => if e = R.layout.eblind then - (chkOf R c0).cw (ext R D0 (els R c0 D0) 0) else els R c0 D0 e)
    (- (chkOf R c0).co (ext R D0 (fun _ => 0) 0))
noncomputable def fillQ (D0 : Nat → Fq) : Val → Fq
  | .inl _ => 0
  | .inr n => if n < R.nq then D0 n else if n < R.nq + 32 then
      XQ.coord (- lsum (List.range R.nq) fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (D0 t)) (n - R.nq) else 0
end

noncomputable def dm {p : Nat} [FermatPrime p] (In : Val → Prop) (D : Val → Zp p) (μ : Zp p → Zp p) (v : Val) (x : Zp p) : Zp p :=
  if In v then D v * μ x else 0
noncomputable def showS (R : Par) (c0 : List Common) (sh : Id → Val → FP) (δ : Val → FP → FP) : Amt FP
  | .inl _, _, _, _ => 0
  | .inr x, a, b, n => if x.val < 32 ∧ n < 2 ^ 22 then star (R.hon R.D) (showU R (c0.take (x.val - 2)) sh δ n) a b else 0
/-- The amounts on the streams of the deals and on the show pads. σ is the sign. -/
noncomputable def coreAmt (R : Par) (t : RunSt) (c0 : List Common) (i : Id) (σ : Bool) (D0 : Nat → FP) (Q0 : Nat → Fq) (ω : Om) : Strm :=
  let δ := dm (InP R) (fillP R c0 D0) (mu R i σ)
  ⟨fun l a b n => dealD R δ l a b n + showS R c0 (shAtP R ω t) δ l a b n,
   dealD R (dm (InQ R) (fillQ R c0 Q0) (mu R i σ))⟩
noncomputable def linOut (R : Par) (c0 : List Common) (D0 : Nat → FP) (Q0 : Nat → Fq) : Sec :=
  (outOn R c0 (fillP R c0 D0) (fillQ R c0 Q0)).sub (outOn R c0 (fun _ => 0) fun _ => 0)

structure CoreM (R : Par) (i : Id) (t : RunSt) (c0 : List Common) : Prop where
  lowP : ∀ D0 n, n < R.nP → fillP R c0 D0 (.inr n) = D0 n
  lowW : ∀ D0 n, n < R.nsm → fillP R c0 D0 (.inl n) = 0
  lowQ : ∀ Q0 n, n < R.nq → fillQ R c0 Q0 (.inr n) = Q0 n
  wsumP : ∀ σ, lsum (R.hon R.D) (fun j => R.wt ptP j * mu R i σ (ptP j)) = 0
  wsumQ : ∀ σ, lsum (R.hon R.D) (fun j => R.wt ptQ j * mu R i σ (ptQ j)) = 0
  quiet : ∀ σ D0 Q0 ω, Quiet R.C (coreAmt R t c0 i σ D0 Q0 ω).p ∧ Quiet R.C (coreAmt R t c0 i σ D0 Q0 ω).q
  far : ∀ σ D0 Q0 ω l a b n, l = .round ∨ l = .late → (coreAmt R t c0 i σ D0 Q0 ω).p l a b n = 0 ∧ (coreAmt R t c0 i σ D0 Q0 ω).q l a b n = 0
  sh : ∀ σ D0 Q0 ω0 ω1, Near ω1 (tr (coreAmt R t c0 i σ D0 Q0 ω0) ω0) → ∀ j ∈ R.hon R.S,
    (∀ n, n < R.nP → shAtP R ω1 t j (.inr n) = shAtP R ω0 t j (.inr n) + D0 n * mu R i σ (ptP j)) ∧
    ∀ n, n < R.nq → shAtQ R ω1 t j (.inr n) = shAtQ R ω0 t j (.inr n) + Q0 n * mu R i σ (ptQ j)
  send : ∀ σ D0 Q0 ω0 ω1, ConsAll R ω0 t → Near ω1 (tr (coreAmt R t c0 i σ D0 Q0 ω0) ω0) → ∀ j ∈ R.hon R.S, ∀ r, r ≤ R.k + 6 →
    let m := R.sendKB (R.viewAt ω0 t j) j ((t.tr j).take r); let m' := R.sendKB (R.viewAt ω1 t j) j ((t.tr j).take r)
    m'.sum = m.sum ∧ m'.ent = m.ent ∧ m'.plain = m.plain ∧ m'.kept = m.kept
  cancel : ∀ D0 Q0 ω0 ω1, Near ω1 (tr (coreAmt R t c0 i false D0 Q0 ω0) ω0) → ∀ l a b n,
    (coreAmt R t c0 i false D0 Q0 ω0).p l a b n + (coreAmt R t c0 i true D0 Q0 ω1).p l a b n = 0 ∧
    (coreAmt R t c0 i false D0 Q0 ω0).q l a b n + (coreAmt R t c0 i true D0 Q0 ω1).q l a b n = 0
  out : ∀ D0 Q0 ω0 ω1, Near ω1 (tr (coreAmt R t c0 i false D0 Q0 ω0) ω0) → ∀ j ∈ R.hon R.S,
    R.outAt ω0 t c0 j = (R.outAt ω1 t c0 j).add (mAt (linOut R c0 D0 Q0) R i j)
  peek : ∀ σ D0 Q0 ω0 ω1, Near ω1 (tr (coreAmt R t c0 i σ D0 Q0 ω0) ω0) → SamePeek R ω0 ω1
def StCoreM : Prop := ∀ (R : Par) i t c0, R.Ok → (R.addC i).Ok → Open R i → R.kind ≠ .reshare → ¬ R.pk → Struct R t c0 → CoreM R i t c0

end E2E.AD.MK
