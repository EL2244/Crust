import Frm.ConMain
namespace Frm.Con
open Skel Skel.Dist Classical Frm.Lss Lean.Grind
open Frm.Mod (smul)
variable {Pt Pb X K J : Type}

section linear
variable [CommRing K] [Mod K X]
/-- Row i of the matrix M applied to the coins c: the sum over j of M i j • c j. -/
def row (M : Pt → J → K) (js : List J) (c : J → X) (i : Pt) : X := msum K js fun j => smul (M i j) (c j)
noncomputable def coinsJ (K : Type) [CommRing K] [Mod K X] (uX : List X) (js : List J) : Dist (J → X) :=
  prodF (fun _ => Dist.unif uX) (fun _ => 0) js
/-- **The real dealer** of a linear scheme: it does not know the corrupt set. -/
noncomputable def linDeal (gen : Dist X) (pub : X → Pb) (uX : List X) (M : Pt → J → K) (js : List J) (ν : Pt → K) : Dist (Pb × (Pt → X)) :=
  gen.bind fun x => (coinsJ K uX js).map fun c => (pub x, fun i => row M js c i + smul (ν i) x)
def linSplit (gen : Dist X) (pub : X → Pb) (μ : Pt → K) : Split Pt (Pt → X) X Pb X :=
  ⟨gen, fun _ x => pub x, fun a x i => a i + smul (μ i) x⟩

theorem coins_shift {uX : List X} (hs : ∀ (t : X) (G : X → Rat), (Dist.unif uX).E (fun z => G (z + t)) = (Dist.unif uX).E G)
    (t : J → X) {js : List J} (hn : js.Nodup) (G : (J → X) → Rat) :
    (coinsJ K uX js).E (fun c => G fun j => if j ∈ js then c j + t j else c j) = (coinsJ K uX js).E G := by
  induction js generalizing G with
  | nil => simp [coinsJ, prodF]
  | cons j l ih =>
    have hj : j ∉ l := (List.nodup_cons.1 hn).1
    have ih := fun G => ih (List.nodup_cons.1 hn).2 G
    simp only [coinsJ, prodF, E_bind, E_map] at ih ⊢
    rw [← hs (t j) fun x => (prodF (fun _ => Dist.unif uX) (fun _ => 0) l).E fun e => G (setAt e j x)]
    refine E_congr _ fun x => ?_
    rw [← ih fun e => G (setAt e j (x + t j))]
    refine E_congr _ fun e => congrArg G (funext fun k => ?_)
    by_cases c : k = j
    · subst c; simp [setAt]
    · simp [setAt, c]

/-- μ vanishes on the corrupt parties and differs from ν by a combination b of the columns of M. For Shamir sharing, M i j is
the power j + 1 of the point of i, ν = 1, and μ is the polynomial ℓ that is 1 at 0 and 0 on a set of T − 1 parties. -/
theorem linear_splits (cor : Pt → Bool) (gen : Dist X) (pub : X → Pb) {uX : List X} (M : Pt → J → K) {js : List J} (ν μ : Pt → K)
    (hs : ∀ (t : X) (G : X → Rat), (Dist.unif uX).E (fun z => G (z + t)) = (Dist.unif uX).E G) (hn : js.Nodup)
    (b : J → K) (hb : ∀ i, μ i = ν i + ksum js fun j => M i j * b j) (h0 : ∀ i, cor i = true → ∀ x : X, smul (μ i) x = 0) :
    Splits cor (linDeal gen pub uX M js ν) (linSplit gen pub μ) ((coinsJ K uX js).map (row M js)) fun a j => a j where
  law G := by
    simp only [linDeal, linSplit, E_bind, E_map]
    rw [E_comm (coinsJ K uX js)]
    refine E_congr _ fun x => ?_
    rw [← coins_shift (K := K) hs (fun j => smul (b j) x) hn]
    refine E_congr _ fun c => congrArg G (Prod.ext rfl (funext fun i => ?_))
    show row M js _ i + _ = row M js c i + smul (μ i) x
    have : row M js (fun j => if j ∈ js then c j + smul (b j) x else c j) i =
        row M js c i + smul (ksum js fun j => M i j * b j) x := by
      unfold row
      rw [ksum_smul, ← msum_add]
      exact msum_congr fun j hj => by
        show smul (M i j) (if j ∈ js then c j + smul (b j) x else c j) = _
        rw [if_pos hj, Mod.smul_add, Mod.mul_smul]
    rw [this, hb i, Mod.add_smul, Mod.add_assoc (K := K), Mod.add_comm (K := K) (smul (ν i) x)]
  vis a x j c := by
    show a j + smul (μ j) x = a j
    rw [h0 j c]; exact madd_zero (K := K) _

end linear

/-- Pieces drawn independently from d. Party i holds piece j if has i j. -/
noncomputable def pieceDeal (d : Dist X) (x0 : X) (js : List J) (pub : (J → X) → Pb) (has : Pt → J → Bool) : Dist (Pb × (Pt → J → X)) :=
  (prodF (fun _ => d) (fun _ => x0) js).map fun p => (pub p, fun i j => if has i j then p j else x0)
noncomputable def pieceSplit (d : Dist X) (x0 : X) (pub : (J → X) → Pb) (has : Pt → J → Bool) (j0 : J) : Split Pt (J → X) X Pb (J → X) :=
  ⟨d, fun a x => pub (setAt a j0 x), fun a x i j => if has i j then setAt a j0 x j else x0⟩
/-- **One piece that no corrupt party holds is the secret**, and all other pieces are known. -/
theorem pieces_split (cor : Pt → Bool) (d : Dist X) (x0 : X) {js : List J} (hn : js.Nodup) (pub : (J → X) → Pb) (has : Pt → J → Bool)
    {j0 : J} (hj : j0 ∈ js) (h0 : ∀ i, cor i = true → has i j0 = false) :
    Splits cor (pieceDeal d x0 js pub has) (pieceSplit d x0 pub has j0)
      (prodF (setAt (fun _ => d) j0 (Dist.pure x0)) (fun _ => x0) js) fun a i j => if has i j then a j else x0 where
  law G := by
    simp only [pieceDeal, pieceSplit, E_bind, E_map]
    rw [prodF_extract _ _ hn hj x0, E_comm]
  vis a x i c := funext fun j => by
    show (if has i j then setAt a j0 x j else x0) = _
    by_cases e : j = j0
    · subst e; simp [h0 i c]
    · simp [setAt, e]

end Frm.Con
