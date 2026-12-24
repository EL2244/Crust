import Model.AM.RDefs
import Model.AM.PDefs
import Model.AM.KMove
/-! The moves that a simulator runs, with the inverses of Vandermonde matrices written out. -/
namespace E2E.AD
open Lean.Grind MM Fields Classical
open MM.Packed (spread)
open E2E.PE (Amt tr)

section
variable {F : Type} [Field F] (pt : Id → F)
/-- The coefficients of the product of (X − x_j) / (x_i − x_j) over l. -/
def lagC (i : Id) : List Id → List F
  | [] => [1]
  | j :: l => let u := lagC i l; padd (u.map (- pt j * (pt i - pt j)⁻¹ * ·)) (0 :: u.map ((pt i - pt j)⁻¹ * ·))
/-- Coefficient k of the Lagrange polynomial of i on H. -/
def vC (H : List Id) (k : Nat) (i : Id) : F := (lagC pt i (H.filter (· ≠ i))).getD k 0
end
def dealE {p : Nat} [FermatPrime p] (R : Par) (δ : Val → Zp p → Zp p) : Amt (Zp p) := fun l i j ι =>
  let u := fun kept => spread (PE.HW R) (vC placePt (PE.HW R)) (fun k => δ (PE.valOf kept (R.wd * ι + k)) (placePt j)) i
  if ι < 2 ^ 22 then match l with
    | .inl (false, kept) => if j ∈ R.seeded kept i then u kept else 0
    | .inl (true, kept) => if R.Sends kept i j then - u kept else 0
    | .inr _ => 0
  else 0
/-- The move of a key generation. -/
noncomputable def moveKE (R : Par) (t : RunSt) (x : Fix) (i : Id) (Δ : Sec) (ω : Om) : Om :=
  let δ := MK.dm (PE.InP R) (MK.fillP R x.cs (MK.dK Δ)) (MK.mu R i true)
  tr ⟨fun l a b n => dealE R δ l a b n + MK.showS R x.cs (PE.shAtP R ω t) δ l a b n + MK.lateS R (MK.lateP R t x i Δ true ω) l a b n,
      fun l a b n => dealE R (MK.dm (PE.InQ R) (MK.fillQ R x.cs Δ.q) (MK.mu R i true)) l a b n + MK.lateS R (MK.lateQ R t i Δ true ω) l a b n⟩
    (MK.swOm R.i0 (R.addC i).i0 ω)
def pointE {F : Type} [Field F] (pt : Id → F) (R : Par) (δ : Nat → F → F) : Amt F := fun l a b n =>
  if n < 2 ^ 22 ∧ l = .point true then PP.dAmt pt R.S (PP.HW R) (vC pt (PP.HW R)) R.task.wd δ a b n else 0
/-- The move of a batch. -/
noncomputable def movePE (R : Par) (t : RunSt) (c0 : List Common) (i : Id) (Δ : Sec) (ω : Om) : Om :=
  let b := MP.fillW R c0 Δ; let c := MP.fillQ R c0 Δ
  tr ⟨fun l u v n => match l with
        | .inl _ => pointE ptP R (fun m y => b (PP.ixW R m) * MK.mu R i true y) l u v n
        | .inr x => if n < 2 ^ 22 then MP.pads R t c0 b i true ω x u v n else 0,
      fun l u v n => pointE ptQ R (fun m y => c m * MK.mu R i true y) l u v n +
        MK.rndQ R t (3840 * R.task.Kc) (MP.un R c0) i (MP.dY R c i true) ω l u v n⟩
    (ω.1, ω.2.1, MK.swB (MP.un R c0) i (MK.partner R i) ω.2.2)
/-- Before the first pass nothing moves. -/
noncomputable def moves : Explain := fun R t fx i h ω => match fx with
  | none => ω
  | some x => if R.kind = .keygen then moveKE R t x i (x.mv.add h) ω else movePE R t x.cs i (x.mv.add h) ω
section
variable {F E : Type} [Field F] [Field E] (R : Par) (pt : Id → F) (X : Ext F E) (n d : Nat) (κ : Nat → F) (γ : E) (mO mN : F → F)
def mvE (kept : Bool) (ι : Nat) (i : Id) (x : F) : F :=
  spread (PR.dealers R) (vC pt (PR.dealers R)) (fun k => MR.muM X n d κ γ mO mN kept (R.wd * ι + k) x) i
/-- The translation of a resharing. -/
def amtZ : Ix → F
  | (_, .inl (false, kept), a, b, m) => if b ∈ R.seeded kept a then mvE R pt X n d κ γ mO mN kept m a (pt b) else 0
  | (_, .inl (true, kept), a, b, m) => if R.Sends kept a b then - mvE R pt X n d κ γ mO mN kept m a (pt b) else 0
  | (_, .inr r, a, b, m) => if r = 33 then MR.star (R.hon R.S) (fun i => pt i ^ (m.val % R.wd) *
      mvE R pt X n d κ γ mO mN true (m.val / R.wd) i 0 - R.wt pt i * MR.gM X n d κ γ mO mN m (pt i)) a b else 0
end

end E2E.AD
