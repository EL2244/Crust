import Frm.SigInv
import Frm.ConRevDef
namespace Frm.Con
open Skel Skel.Dist Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

theorem phi_msum (l : List Pt) (u : Pt → X) : msum K l (fun j => S.φ (u j)) = S.φ (msum K l u) := by
  induction l with
  | nil => exact (Sig.phi_zero S).symm
  | cons i l ih =>
    have h := S.lin (u i) (msum K l u) 1
    rw [Mod.one_smul, Mod.one_smul] at h
    rw [msum_cons, msum_cons, ih, h]
def Parts (H : List Pt) (ν : Pt → K) (k : Pt → X) (k0 : X) (u : Pt → X) : Prop :=
  (∀ j ∈ H, k j = u j + smul (ν j) k0) ∧ msum K H u = 0
theorem Parts.total {H : List Pt} {ν : Pt → K} {k u : Pt → X} {k0 : X} (h : Parts H ν k k0 u) (h1 : ∀ x : X, smul (ksum H ν) x = x) :
    msum K H (fun j => S.φ (k j)) = S.φ k0 := by
  rw [phi_msum, msum_congr (g := fun j => u j + smul (ν j) k0) h.1, msum_add, h.2, ← ksum_smul, h1, Mod.zero_add (K := K)]
theorem resp_eq (u a x k0 : X) (c l m : K) :
    u + smul (l * m) k0 + smul (c * l) (a + smul m x) = u + smul (c * l) a + smul (l * m) (k0 + smul c x) := by
  rw [Mod.smul_add, Mod.smul_add, ← Mod.mul_smul, ← Mod.mul_smul, show c * l * m = l * m * c by grind, add4 (K := K)]

variable {S}
theorem coins_cons (i : Pt) (l : List Pt) (G : (Pt → X) → Rat) :
    (coins S (i :: l)).E G = (unif S.uX).E fun y => (coins S l).E fun e => G (setAt e i y) := by
  simp only [coins, prodF, E_bind, E_map]
noncomputable def shiftOn (K : Type) [CommRing K] [Mod K X] (l : List Pt) (t e : Pt → X) : Pt → X := fun j => if j ∈ l then e j + t j else e j
theorem coinsOn_shift (hs : ∀ (t : X) (G : X → Rat), (unif S.uX).E (fun z => G (z + t)) = (unif S.uX).E G) (t : Pt → X)
    (l : List Pt) (G : (Pt → X) → Rat) : (coins S l).E G = (coins S l).E fun e => G (shiftOn K l t e) := by
  induction l generalizing G with
  | nil => exact E_congr _ fun e => congrArg G (funext fun j => by simp [shiftOn])
  | cons i l ih =>
    rw [coins_cons, coins_cons, ← hs (t i)]
    refine E_congr _ fun y => (ih _).trans (E_congr _ fun e => congrArg G (funext fun j => ?_))
    by_cases c : j = i
    · subst c; simp [shiftOn]
    · simp [shiftOn, setAt, c]
theorem neg_parts (k0 σ : X) (n0 n : K) (h : smul (n0 + n) k0 = k0) :
    k0 + smul (-1 : K) (σ + smul n k0) = smul (-1 : K) σ + smul n0 k0 := by
  have e : smul n0 k0 = k0 + smul (-1 * n) k0 := by
    conv => rhs; lhs; rw [← h]
    rw [← Mod.add_smul, show n0 + n + -1 * n = n0 by grind]
  rw [Mod.smul_add, ← Mod.mul_smul, e, ← Mod.add_assoc (K := K), Mod.add_comm (K := K) k0, Mod.add_assoc (K := K)]
theorem coins_parts (hs : ∀ (t : X) (G : X → Rat), (unif S.uX).E (fun z => G (z + t)) = (unif S.uX).E G) {H : List Pt}
    (hn : H.Nodup) (hne : H ≠ []) {ν : Pt → K} (h1 : ∀ x : X, smul (ksum H ν) x = x) (F : (Pt → X) → Rat) (F' : X → (Pt → X) → Rat)
    (h : ∀ k k0 u, Parts H ν k k0 u → F k ≤ F' k0 u) : (coins S H).E F ≤ (unif S.uX).E fun k0 => (zs S H).E (F' k0) := by
  cases H with
  | nil => exact absurd rfl hne
  | cons i l =>
    have hi : i ∉ l := (List.nodup_cons.1 hn).1
    rw [coins_cons, E_comm]
    refine Rat.le_trans (le_of_eq' ((E_congr _ fun e => (hs (smul (-1 : K) (msum K l e)) _).symm).trans (E_comm _ _ _))) ?_
    refine E_mono _ fun k0 => ?_
    rw [coinsOn_shift hs (fun j => smul (ν j) k0), zs, E_map]
    refine E_mono _ fun u => h _ _ _ ⟨fun j hj => ?_, ?_⟩
    · by_cases c : j = i
      · subst c
        rw [setAt_self, setAt_self, msum_congr (g := fun j => u j + smul (ν j) k0) fun j hj => by simp [shiftOn, hj], msum_add,
          ← ksum_smul]
        exact neg_parts _ _ _ _ (h1 k0)
      · rw [setAt_ne _ _ c, setAt_ne _ _ c]
        simp [shiftOn, (List.mem_cons.1 hj).resolve_left c]
    · rw [msum_cons, setAt_self, msum_congr (g := u) fun j hj => setAt_ne _ _ fun (c : j = i) => hi (c ▸ hj), Mod.add_comm (K := K), Lss.add_neg]

end Frm.Con
