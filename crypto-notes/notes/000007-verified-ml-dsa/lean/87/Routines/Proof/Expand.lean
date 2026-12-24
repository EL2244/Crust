import Routines.Proof.Arith
/-! Lemmas for the contract of ExpandA. -/
namespace MlDsa.Code
open MlDsa.Lang MlDsa.Pf MlDsa.Spec
open Problems (Y bytesOf Rho Mat tab rhoBytes polysQ polyQ upd)
open Sig.Polys (Rq coef toq ofInts matVec)
variable (O : Oracle)

attribute [local irreducible] stream Pm.hat Pm.unhat
/-- The values below q among the first t triples. -/
def acc (s : Vec) : Nat → List Nat
  | 0 => []
  | t + 1 => if rd s (3 * t) + 256 * rd s (3 * t + 1) + 65536 * (rd s (3 * t + 2) % 2 ^ 7) < 8380417
    then acc s t ++ [rd s (3 * t) + 256 * rd s (3 * t + 1) + 65536 * (rd s (3 * t + 2) % 2 ^ 7)] else acc s t
theorem drop_rd {s : Vec} {i : Nat} (h : i < s.size) : s.toList.drop i = rd s i :: s.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), ← getD_toList]
  simp [List.getD_eq_getElem?_getD, h]
theorem acc_coeffs {s : Vec} (b : ∀ i, rd s i < 256) (t : Nat) (h : 3 * t ≤ s.size) :
    acc s t ++ Fips.coeffs (s.toList.drop (3 * t)) = Fips.coeffs s.toList := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih (by omega), drop_rd (i := 3 * t) (by omega), drop_rd (i := 3 * t + 1) (by omega), drop_rd (i := 3 * t + 1 + 1) (by omega),
      OnLists.coeffs_cons (b _) (b _), acc, show 3 * t + 1 + 1 + 1 = 3 * (t + 1) by omega, show 3 * t + 1 + 1 = 3 * t + 2 by omega,
      show 65536 * (rd s (3 * t + 2) % 128) + 256 * rd s (3 * t + 1) + rd s (3 * t) =
        rd s (3 * t) + 256 * rd s (3 * t + 1) + 65536 * (rd s (3 * t + 2) % 2 ^ 7) by omega]
    split
    · rw [List.append_assoc]; rfl
    · rfl
theorem acc_all {s : Vec} (b : ∀ i, rd s i < 256) (h : s.size = 1008) : acc s 336 = Fips.coeffs s.toList := by
  rw [← acc_coeffs b 336 (by omega), List.drop_of_length_le (by simp [h])]; simp [Fips.coeffs]
theorem coeffs_lt (l : List Nat) : ∀ x ∈ Fips.coeffs l, x < 8380417 := OnLists.coeffs_lt l
theorem getD_take_lt {l : List Nat} (h : ∀ x ∈ l, x < 8380417) (n k : Nat) : (l.take n).getD k 0 < 8380417 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : (l.take n)[k]? with
  | none => decide
  | some x => exact h x (List.mem_of_mem_take (List.mem_of_getElem? e))
theorem getD_snoc (l : List Nat) (z k : Nat) : (l ++ [z]).getD k 0 = if k = l.length then z else l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · next e => subst e; simp
  · next e =>
    by_cases c : k < l.length
    · rw [List.getElem?_append_left c]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Place n of the transform of the matrix. -/
def entryA (ρ : Bytes) (n : Nat) : Nat :=
  ((Fips.coeffs (stream O .shake128 (ρ ++ [n / 256 % 7, n / 256 / 7]) 1008)).take 256).getD (n % 256) 0
theorem hat_matrix (F : Nat → List Nat) (hF : ∀ m k, (F m).getD k 0 < 8380417) {m k : Nat} (hm : m < 56) (hk : k < 256) :
    Pm.hat (Fips.matrix (tab 56 F) (m / 7) (m % 7)) k = (F m).getD k 0 := by
  have e : (tab 56 F).getD m [] = F m := by simp [tab, List.getD_eq_getElem?_getD, hm]
  rw [Fips.matrix, Pm.hat_unhat _ hk, Nat.div_add_mod, e, Nat.mod_eq_of_lt (hF m k)]
theorem isA_of {A : Vec} {ρ : Bytes} (h : Is A 14336 (entryA O ρ)) : IsA A (matA O ρ) := by
  unfold IsA Hats matA
  refine Is.congr (n := 14336) h fun n hn => ?_
  rw [hat_matrix _ (fun _ _ => getD_take_lt (coeffs_lt _) _ _) (by omega) (Nat.mod_lt _ (by decide)), entryA]
theorem two_toList {ix : Vec} (h : ix.size = 2) (c r : Nat) : (wr (wr ix 0 c) 1 r).toList = [c, r] :=
  toList_of_rd (by simp [h]) fun i hi => by
    rw [size_wr, size_wr, h] at hi
    rw [rd_wr, rd_wr, size_wr, h]
    match i, hi with
    | 0, _ => simp
    | 1, _ => simp

end MlDsa.Code
