import Frm.ConRevMain
import Frm.ConOffKo
import Frm.CmaAbs
namespace Frm.Con
open Skel Skel.Prog Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY} {P : Pol Pt} {Z : Shr Pt K}
  {uY : List HY}

theorem msum_hon (W : List Pt) (f : Pt → X) (h : ∀ j, P.cor j = true → f j = 0) : msum K (hon P W) f = msum K W f := by
  induction W with
  | nil => rfl
  | cons j W ih =>
    cases c : P.cor j with
    | true =>
      have : hon P (j :: W) = hon P W := by simp [hon, c]
      rw [this, ih, msum_cons, h j c, Mod.zero_add (K := K)]
    | false =>
      have : hon P (j :: W) = j :: hon P W := by simp [hon, c]
      rw [this, msum_cons, msum_cons, ih]
/-- The weights of each allowed set recover 1 from μ, and μ vanishes at corrupt parties, both in the action on X. -/
theorem Shr.ok_of (hW : ∀ W, P.ok W → W.Nodup ∧ ∀ x : X, smul (ksum W fun j => Z.lam W j * Z.μ j) x = x)
    (hc : ∀ j, P.cor j = true → ∀ x : X, smul (Z.μ j) x = 0) : Z.Ok X P := fun W o => ⟨(hW W o).1, fun _ x => by
  rw [ksum_smul, msum_hon W _ fun j c => by rw [Mod.mul_smul, hc j c, smul_zero], ← ksum_smul, (hW W o).2]⟩

/-- **With qH calls of H and responses, and qS reveals, a forgery against commit and reveal is a key-only forgery**, up to
qS (qH + qS) p. A message is counted as signed only if all honest parties of an allowed set approved it. -/
theorem cr_ko {p : Rat} (hS : S.Fit p) (hY : uY ≠ []) (hZ : Z.Ok X P) {qH qS : Nat}
    (T : Prog (CrQ Pt In X Y HX) (SB (Pub Pt Y) HY ⊕ (RC Pt In X Y ⊕ (Empty ⊕ HY))) (Pt × In × Y × X))
    (h1 : Budget rHash T qH) (h2 : Budget rReveal T qS) :
    forge P true S.vf (cr S P Z uY) T ≤ ko S uY (toKoO S uY ((simCr S P Z).absorb T)) + ((qS * (qH + qS) : Nat) : Rat) * p := by
  have a := Ev.forge_mono P true S.vf (cr_realizes hS hY hZ) T
  rw [Rat.add_zero, Ev.forge_absorb] at a
  have b := simCr_budget (S := S) (P := P) (Z := Z) h1 h2
  have e1 : (oHash : SH Pt In HX ⊕ OA Pt In Y HX → Nat) = oH := funext fun q => by rcases q with q | q <;> cases q <;> rfl
  have e2 : (oSign : SH Pt In HX ⊕ OA Pt In Y HX → Nat) = oS := funext fun q => by rcases q with q | q <;> first | rfl | (cases q <;> rfl)
  exact Rat.le_trans a (offs_ko uY hS P _ (e1 ▸ b.1) (e2 ▸ b.2))

end Frm.Con
