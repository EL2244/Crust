import Frm.ConBadAlg
import Frm.CmaAbs
namespace Frm.Con.Bad
open Skel Skel.Dist Comp Classical Frm.Lss Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (uY : List HY)
  (b : Y → List Pt → In → (Pt → Y × Y) → HX) (lam : List Pt → Pt → K)

/-- FROST2: one binding factor for all signers. -/
noncomputable def frost2 := twoNonce S (fun y W m B _ => b y W m B) lam
/-- The commitment that enters the challenge. -/
def joint (W : List Pt) (B : Pt → Y × Y) (ρ : K) : Y := msum K W fun j => (B j).1 + smul ρ (B j).2

theorem sum_run {y i W m n x B τ h} (e : look τ (b y W m B) = some h) (l : List Pt) (R : Y) (ρ : K) (G) :
    ((twoNonce.sum S (fun y W m B _ => b y W m B) lam y i W m n x B l R ρ).prog.run (lazy uY) τ).E G =
      (lazy uY τ (S.enc y (R + joint l B (S.chal h)) m)).E fun r =>
        G (some (n.1 + smul (if i ∈ l then S.chal h else ρ) n.2 + smul (S.chal r.1 * lam W i) x), r.2) := by
  induction l generalizing R ρ with
  | nil =>
    rw [show R + joint ([] : List Pt) B (S.chal h) = R from madd_zero (K := K) R, if_neg List.not_mem_nil]
    exact (E_ask _ _ _ _ _).trans (E_congr _ fun r => E_ret _ _ _ _)
  | cons j l ih =>
    refine (E_ask _ _ _ _ _).trans ((E_lazy_some e _).trans ((ih _ _).trans ?_))
    rw [Mod.add_assoc (K := K)]
    have : (if i ∈ l then S.chal h else if j = i then S.chal h else ρ) = if i ∈ j :: l then S.chal h else ρ := by
      by_cases c : j = i <;> by_cases d : i ∈ l <;> simp [c, d, eq_comm]
      exact fun z => absurd z.symm c
    rw [this]; rfl

/-- The first step of party i on a fresh slot, once the binding factor is fixed. -/
theorem act_begin (P : Pol Pt) {i : Pt} {W m y x B h l a} {n : X × X} {s : LSt Pt In (X × X) (Pt → Y × Y)} {lg τ}
    (e : look τ (b y W m B) = some h) (h1 : s.slot a = some n) (h2 : s.run a = none) (ok : P.ok W) (hi : i ∈ W)
    (ha : Approved l i W m) (hB : B i = (S.φ n.1, S.φ n.2)) (G) :
    ((act (frost2 S b lam) P.ok i (y, x) l s (.begin a W m B)).run (loH P uY) (lg, τ)).E G =
      (lazy uY τ (S.enc y (joint W B (S.chal h)) m)).E fun r =>
        G ((.msg (some (n.1 + smul (S.chal h) n.2 + smul (S.chal r.1 * lam W i) x)),
          { s with run := put s.run a (some (W, m, [B])) }), ((i, (W, m, [B])) :: lg, r.2)) := by
  simp only [act, h1, h2]
  rw [if_pos ⟨ok, hi, ha⟩, snd]
  simp only [frost2, twoNonce, hB, if_true]
  rw [sum_run S uY b lam e, Mod.zero_add (K := K), if_pos hi]
theorem act_draw {N Im Rep Msg Sh Pb : Type} (L : LPrg Pt In N Im Rep Msg Sh Pb HX HY) (P : Pol Pt) {i k l a} {s : LSt Pt In N Rep} (h : s.slot a = none) (lo) (G) :
    ((act L P.ok i k l s (.draw a)).run (loH P uY) lo).E G =
      L.law.E fun n => G ((.img (L.img n), { s with slot := put s.slot a (some n) }), lo) := by
  simp only [act, h, if_true, E_coin, E_ret]

end Frm.Con.Bad
