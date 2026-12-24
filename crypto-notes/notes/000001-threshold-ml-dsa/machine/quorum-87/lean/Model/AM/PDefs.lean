import Model.AM.WithC
import Model.AM.Round
import Model.PP.CoreMain
import Model.PP.BatchMk
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (Amt tr)
open E2E.PP

/-- ℓ − ℓ' (σ true) or ℓ' − ℓ (σ false), with ℓ' 0 at i too. -/
def mu {p : Nat} [FermatPrime p] (R : Par) (i : Id) (σ : Bool) (x : Zp p) : Zp p :=
  (if σ then 1 else -1) * (ell placePt R.cOld x - ell placePt (R.addC i).cOld x)
/-- b with the element e at the places from o on. -/
def setEl {F E : Type} [Field F] [Field E] (X : Ext F E) (b : Nat → F) (o : Nat) (e : E) (n : Nat) : F :=
  if o ≤ n ∧ n < o + X.dim then X.coord e (n - o) else b n

section
variable (R : Par) (c0 : List Common)
/-- The dealt value on W that place n of the outputs reads. -/
noncomputable def srcP (n : Nat) : Option Nat :=
  let T := R.task; let a := (n - 3840) / 4734; let m := (n - 3840) % 4734
  if n < 3840 then some (oS T + n)
  else if xb ≤ n then (if R.inX n then some (oX T + R.xNo n) else none)
  else if m < 4488 then (if ¬ a < R.K then none else if m < 3840 then some (R.xAt (3840 * R.live c0 a + m))
    else some (oU T + (648 * a + (m - 3840))))
  else (R.candP c0 a).map fun t => T.un (T.n11 (2 * T.G + 123 * t + (m - 4488))) (a % R.kap)
/-- The amounts on the values below those of the check. -/
noncomputable def lowW (Δ : Sec) (n : Nat) : FP :=
  lsum (List.range pv) fun y => if srcP R c0 y = some n then Δ.p y else 0
noncomputable def lowQ (Δ : Sec) (n : Nat) : Fq :=
  match (List.range R.task.K).find? (R.live c0 · = n / 3840) with | some a => Δ.q (3840 * a + n % 3840) | none => 0
/-- The lists x', y' and z on the values b. -/
noncomputable def LX (b : Nat → FP) : EP := let L := R.lay c0; L.P.lx' L.Φ (fun _ _ => 0) (upE b) L.γ L.γ1 L.γ2 0
noncomputable def LY (b : Nat → FP) : EP := let L := R.lay c0; L.P.ly' L.Φ (fun _ _ => 0) (upE b) L.γ L.γ1 L.γ2 0
noncomputable def LZ (b : Nat → FP) : EP := let L := R.lay c0; L.P.lz L.Φ (fun _ _ => 0) (upE b) L.ς L.γ L.γ1 L.γ2 L.s1 L.s2 0
/-- A point of the second fold whose mask enters z alone, with the weight wz. -/
noncomputable def jz : Nat := ((List.range (2 * R.task.M2 + 1)).find? fun j =>
  decide (R.task.M2 < j ∧ (R.lay c0).γ2 = (R.lay c0).Φ.e2 j)).getD 0
noncomputable def wz : EP := lag (R.lay c0).Φ.e2 (List.range (2 * (R.lay c0).Φ.M2 + 1)) (jz R c0) (R.lay c0).γ2
/-- All amounts on W, in the order of Comb, and modulo q. -/
noncomputable def fillW (Δ : Sec) : Nat → FP :=
  let T := R.task; let L := R.lay c0; let b0 := lowW R c0 Δ
  let b1 := setEl XP b0 (oE T + 12 * (2 * T.M1 + 2)) ((LX R c0 (fun _ => 0) - LX R c0 b0) * (L.Φ.l0 L.γ2)⁻¹)
  let b2 := setEl XP b1 (oE T + 12 * (2 * T.M1 + 3)) ((LY R c0 (fun _ => 0) - LY R c0 b0) * (L.Φ.l0 L.γ2)⁻¹)
  let b3 := setEl XP b2 (oE T + 12 * Layout.e2 T (jz R c0)) ((LZ R c0 (fun _ => 0) - LZ R c0 b0) * (wz R c0)⁻¹)
  setEl XP b3 (nW T) (- cmb XP (nW T) L.γ b3)
noncomputable def fillQ (Δ : Sec) : Nat → Fq :=
  setEl XQ (lowQ R c0 Δ) (3840 * R.task.Kc) (- cmb XQ (3840 * R.task.Kc) (R.pCoinQ c0) (lowQ R c0 Δ))
structure Filled (Δ : Sec) (b : Nat → FP) (c : Nat → Fq) : Prop where
  ret : ∀ n, RetW R n → b n = 0
  coin : ∀ n, oE R.task ≤ n → n < oE R.task + 48 → b n = 0
  coinq : ∀ x, x < 32 → c (3840 * R.task.Kc + 32 + x) = 0
  aud : ∀ u ∈ (R.pDraw c0).1, ∀ m, m < 3840 → b (R.xAt (3840 * u + m)) = 0 ∧ c (3840 * u + m) = 0
  gate : ∀ j a v u (s : FP) (s' : Fq), R.gateP j c0 a (fun n => v n + b n * s) (fun n => u n + c n * s') = R.gateP j c0 a v u
  out : ∀ v u (s : FP) (s' : Fq), R.outP c0 (fun n => v n + b n * s) (fun n => u n + c n * s')
    = (R.outP c0 v u).add ⟨fun n => Δ.p n * s, fun n => Δ.q n * s'⟩
end
def StFill : Prop := ∀ (R : Par) t c0 Δ, R.Ok → R.pk → Struct R t c0 → Supp R c0 Δ → Filled R c0 Δ (fillW R c0 Δ) (fillQ R c0 Δ)

section
variable (R : Par) (t : RunSt) (c0 : List Common) (b : Nat → FP) (c : Nat → Fq) (i : Id) (σ : Bool)
/-- The pairs that are not audited. -/
noncomputable def un (u : Nat) : Bool := decide (u ∉ (R.pDraw c0).1)
noncomputable def showU (ω : Om) (r n : Nat) (j : Id) : FP :=
  (terms R c0 r j (atS R ω t j) (atW R ω t j)).getD n 0
    - (terms R c0 r j (atS R ω t j) fun m => atW R ω t j m + b m * mu R i σ (ptP j)).getD n 0
/-- The moves of the shares of x̂ and ŷ. -/
def dX (j : Id) (n : Nat) : FP := b (R.xAt n) * mu R i σ (ptP j)
def dY (j : Id) (n : Nat) : Fq := c n * mu R i σ (ptQ j)
noncomputable def pads (ω : Om) (x : Fin 34) (u v : Id) (n : Nat) : FP :=
  if x.val < 32 then star (R.hon (grp R (x.val - 2))) (showU R t c0 b i σ ω (x.val - 2) n) u v
  else MK.rndP R t (3840 * R.task.Kc) (un R c0) i (dX R b i σ) ω (.inr x) u v n
noncomputable def amt (ω : Om) : Strm :=
  ⟨amtP R (fun _ _ => 0) (fun m y => b (ixW R m) * mu R i σ y) (fun _ _ => 0) (pads R t c0 b i σ ω),
   fun l u v n => amtQ R (fun m y => c m * mu R i σ y) l u v n + MK.rndQ R t (3840 * R.task.Kc) (un R c0) i (dY R c i σ) ω l u v n⟩
noncomputable def mv (ω : Om) : Om := tr (amt R t c0 b c i σ ω) (ω.1, ω.2.1, MK.swB (un R c0) i (MK.partner R i) ω.2.2)
end

/-- **The move of a packed batch.** -/
noncomputable def moveP (R : Par) (t : RunSt) (x : Fix) (i : Id) (h : Sec) (ω : Om) : Om :=
  mv R t x.cs (fillW R x.cs (x.mv.add h)) (fillQ R x.cs (x.mv.add h)) i true ω

structure Ctx (R : Par) (i : Id) : Prop where
  h : R.Ok
  h' : (R.addC i).Ok
  o : Open R i
  k : R.pk

end E2E.AD.MP
