import Prog.Proof.Arith
import Prog.Code.Sample
/-! Contract of ExpandA. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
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
theorem acc_coeffs {s : Vec} (t : Nat) (h : 3 * t ≤ s.size) (hb : Bnd s 256) :
    acc s t ++ Fips.coeffs (s.toList.drop (3 * t)) = Fips.coeffs s.toList := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih (by omega), drop_rd (i := 3 * t) (by omega), drop_rd (i := 3 * t + 1) (by omega), drop_rd (i := 3 * t + 1 + 1) (by omega),
      OnLists.coeffs_cons (hb _) (hb _), acc, show 3 * t + 1 + 1 + 1 = 3 * (t + 1) by omega, show 3 * t + 1 + 1 = 3 * t + 2 by omega,
      show 65536 * (rd s (3 * t + 2) % 128) + 256 * rd s (3 * t + 1) + rd s (3 * t) =
        rd s (3 * t) + 256 * rd s (3 * t + 1) + 65536 * (rd s (3 * t + 2) % 2 ^ 7) by omega]
    split
    · rw [List.append_assoc]; rfl
    · rfl
theorem acc_all {s : Vec} (h : s.size = 1008) (hb : Bnd s 256) : acc s 336 = Fips.coeffs s.toList := by
  rw [← acc_coeffs 336 (by omega) hb, List.drop_of_length_le (by simp [h])]; simp [Fips.coeffs]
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

theorem rejntt.spec (a s : Vec) (ha : a.size = 256) (hs : s.size = 1008) (hb : Bnd s 256) :
    rejntt.Does O [] [a, s] fun _ out => Is (out 0) 256 fun k => ((Fips.coeffs s.toList).take 256).getD k 0 := by
  vc_start
  vc
  vc_for n ≤ 256 ∧ n ≤ (acc s t).length ∧ (n = 256 ∨ n = (acc s t).length) ∧ ∀ k, k < n → rd a k = (acc s t).getD k 0
  · simp [acc, *]
  · vc
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      rw [acc, ← hz, if_pos hc.1, List.length_append, List.length_singleton]
      refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
      rw [getD_snoc, rd_wr]
      by_cases e : k = n_0
      · rw [if_pos (by omega), if_pos (by omega)]
      · rw [if_neg (by omega), if_neg (by omega)]; exact i4 k (by omega)
    · obtain ⟨i1, i2, i3, i4⟩ := inv
      rw [acc, ← hz]
      split
      · rw [List.length_append, List.length_singleton]
        refine ⟨by omega, by omega, by omega, fun k hk => ?_⟩
        rw [getD_snoc, if_neg (by omega)]; exact i4 k hk
      · exact ⟨i1, i2, i3, i4⟩
  · vc
    vc_for (∀ k, k < n → rd a k = rd a₀ k) ∧ ∀ k, n ≤ k → k < j → rd a k = 0
    · exact ⟨fun _ _ => rfl, fun k _ _ => by omega⟩
    · vc
      refine ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩
      · rw [rd_wr_ne (by omega)]; exact inv.1 k hk
      · rw [rd_wr]; split
        · rfl
        · exact inv.2 k h1 (by omega)
    · vc
      obtain ⟨i1, i2, i3, i4⟩ := inv_0
      rw [acc_all hs hb] at i2 i3 i4
      refine ⟨sz_a, fun k hk => ?_⟩
      show _ = ((Fips.coeffs s.toList).take 256).getD k 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, ← List.getD_eq_getElem?_getD]
      by_cases c : k < n
      · rw [inv.1 k c, i4 k c]
      · rw [inv.2 k (by omega) hk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- Place n of the transform of the matrix. -/
def entryA (ρ : Bytes) (n : Nat) : Nat :=
  ((Fips.coeffs (stream O .shake128 (ρ ++ [n / 256 % 7, n / 256 / 7]) 1008)).take 256).getD (n % 256) 0
theorem hat_matrix (F : Nat → List Nat) (hF : ∀ m k, (F m).getD k 0 < 8380417) {m k : Nat} (hm : m < 56) (hk : k < 256) :
    Pm.hat (Fips.matrix (tab 56 F) (m / 7) (m % 7)) k = (F m).getD k 0 := by
  have e : (tab 56 F).getD m [] = F m := by simp [tab, List.getD_eq_getElem?_getD, hm]
  rw [Fips.matrix_eq, Pm.hat_unhat _ hk, Nat.div_add_mod, e, Nat.mod_eq_of_lt (hF m k)]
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

theorem expandA.spec (A rho : Vec) (hA : A.size = 14336) (hr : rho.size = 32) :
    expandA.Does O [] [A, rho] fun _ out => IsA (out 0) (matA O rho.toList) := by
  vc_start
  vc_for ∀ n, n < 1792 * r → rd A n = entryA O rho.toList n
  · intro n hn; omega
  · vc_for ∀ n, n < 1792 * r + 256 * c → rd A n = entryA O rho.toList n
    · exact inv
    · vc
      intro n hn
      by_cases e : n < 1792 * r + 256 * c
      · rw [rd_splice_out (by omega)]; exact inv n e
      · rw [rd_splice_in (by omega) (by omega) (by omega), h_rejntt.2 _ (by omega), xof_s, two_toList sz_ix, entryA,
          show n / 256 % 7 = c by omega, show n / 256 / 7 = r by omega, show n - 256 * (7 * r + c) = n % 256 by omega]
    · vc
      intro n hn; exact inv n (by omega)
  · vc
    exact isA_of O ⟨sz_A, inv⟩
end Threshold.Code
