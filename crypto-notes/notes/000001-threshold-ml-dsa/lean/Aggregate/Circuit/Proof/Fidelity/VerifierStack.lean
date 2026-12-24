import Aggregate.Circuit.Proof.Fidelity.VerifierAux
import Aggregate.Circuit.Proof.Fidelity.VerifierMove
open Aggregate.Iop.ClaimFold

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Move Aggregate.Iop.Inner Aggregate.Iop.MessageClaim
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {p : Top.Pins} {c : Ran.Class} {Z : Statement} {Cz : ℕ} {key : List (Entry E4)}

theorem getD_blocks (a n b k : ℕ) (h : k < n + b) :
    (List.range' a n ++ List.range b).getD k 0 = if k < n then a + k else k - n := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_append]
  by_cases hk : k < n
  · rw [dif_pos (by simpa using hk), if_pos hk]; simp
  · rw [dif_neg (by simpa using hk), if_neg hk]; simp

theorem getD_range (n k : ℕ) (h : k < n) : (List.range n).getD k 0 = k := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp

theorem getD_beta (lm d k : ℕ) (h : k < lm + 3 + d) :
    (List.range' lm 3 ++ List.range lm ++ List.range' (lm + 3) d).getD k 0 =
      if k < 3 then lm + k else if k < lm + 3 then k - 3 else k := by
  by_cases a : k < lm + 3
  · rw [List.getD_append _ _ _ _ (by simp; omega), getD_blocks _ _ _ _ (by omega), if_pos a]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), if_neg (by omega), if_neg a,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp; omega

theorem vals_range (l : List (Lc R)) (n j : ℕ) (h : j < n) :
    vals φ σ ((List.range n).map (l.getD · [])) j = vals φ σ l j := by
  rw [vals_pick, if_pos (by simpa using h), getD_range _ _ h]

theorem vals_slot (l : List (Lc R)) (q : ℕ → E4) (lc j : ℕ) (h : j < lc + 4)
    (hq : ∀ i < lc + 4, q i = vals φ σ l i) :
    vals φ σ ((List.range' lc 4 ++ List.range lc).map (l.getD · [])) j =
      if j < 4 then q (lc + j) else q (j - 4) := by
  rw [vals_pick, if_pos (by simp; omega), getD_blocks _ _ _ _ (by omega)]
  split_ifs <;> exact (hq _ (by omega)).symm

theorem vals_beta (l : List (Lc R)) (q : ℕ → E4) (lm d j : ℕ) (h : j < lm + 3 + d)
    (hq : ∀ i < lm + 3 + d, q i = vals φ σ l i) :
    vals φ σ ((List.range' lm 3 ++ List.range lm ++ List.range' (lm + 3) d).map (l.getD · [])) j =
      if j < 3 then q (lm + j) else if j < lm + 3 then q (j - 3) else q j := by
  rw [vals_pick, if_pos (by simp; omega), getD_beta _ _ _ h]
  split_ifs <;> exact (hq _ (by omega)).symm

theorem sizes_of (A : Agree p c Z) (S : Stacked Z p.stack.mu p.stack.m Cz key) :
    19 ≤ Cz ∧ p.lmc + 5 ≤ Cz ∧ 6 ≤ p.lc ∧ p.lc + 4 ≤ 19 ∧ p.lm + 3 ≤ p.lv1 ∧ p.lv1 ≤ Cz ∧
      p.l3 + 1 ≤ Cz := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := A.stack
  obtain ⟨⟨h1, -, -, h4, h5, -, h7, h8⟩, -⟩ := S
  rw [e1, e2, e3, e4, e5]
  exact ⟨h1, h4, h5, (h8 2 (by decide)).2, h7, (h8 2 (by decide)).1, (h8 3 (by decide)).1⟩

theorem wire_point (A : Agree p c Z) (S : Stacked Z p.stack.mu p.stack.m Cz key) (h1 : σ (stmt 0) = 1)
    (t : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (k : ℕ) (hk : k < 4) :
    (wirePoint X.O p k (ws.getD k ⟨[], [], []⟩)).map (val φ σ) =
      List.ofFn (claim p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p t ws a) (k + 1)).1 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes_of A S
  have len : 6 ≤ (order p k).2.1.length ∧ (order p k).2.1.length ≤ 19 ∧ (order p k).2.2.length ≤ Cz ∧
      (order p k).1 = decide (k + 1 = 1) := by
    interval_cases k <;> simp [order] <;> omega
  simp only [claim, if_neg (Nat.succ_ne_zero k), if_pos (show k + 1 < 5 by omega), wirePoint, len.2.2.2,
    decide_eq_true_eq, List.append_assoc (resize _ p.stack.mu), leftOf, Nat.add_sub_cancel]
  refine point_eq _ _ _ _ _ _ _ _ _ _ _ (by simpa using len.2.2.1) (by simp; omega) (by simp; omega)
    (by simp [bitForms, A.stack.2.2.2.2.2.2]) (fun _ => rfl) (fun _ _ => rfl)
    (fun j hj => by rw [V.vals_take, if_pos hj]) fun j hj => ?_
  rw [vals_bitForms h1 _ _ _ (by rw [A.stack.2.2.2.2.2.2]; exact hj), A.stack.2.2.2.2.2.1]

theorem table_point (A : Agree p c Z) (S : Stacked Z p.stack.mu p.stack.m Cz key) (h1 : σ (stmt 0) = 1)
    (t : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (hc : t.col.length = 19)
    (hr : t.row.length = 20) : (tablePoint X.O p t).map (val φ σ) =
      List.ofFn (claim p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p t ws a) 0).1 := by
  simp only [claim, if_true, tablePoint, A.oracles.1, List.append_assoc (resize _ p.stack.mu),
    List.append_assoc _ [t.lambda], leftOf]
  refine point_eq _ _ _ _ _ _ _ _ _ _ _ (by have := S.1.1; simp; omega) (by simp; omega) (by simp; omega)
    (by simp [bitForms, A.stack.2.2.2.2.2.2]) (fun _ => rfl) (fun j _ => ?_)
    (fun j hj => by rw [V.vals_take, if_pos hj, V.vals_drop, selOf]) fun j hj => ?_
  · rw [V.vals_append, V.vals_take, V.vals_drop, rowOf, show (t.row.take 4).length = 4 by simp; omega]
    split_ifs
    · rfl
    · exact congrArg _ (by omega)
  · cases j with
    | zero => rfl
    | succ j =>
      rw [if_neg (by omega), List.singleton_append, V.vals_cons_succ, V.vals_drop, add_comm 1,
        vals_bitForms h1 _ _ _ (by rw [A.stack.2.2.2.2.2.2]; exact hj), A.stack.2.2.2.2.2.1]

noncomputable def cutTab (Z : Statement) (k : Fin 5) (r y : ℕ) : E4 :=
  if r < 2 ^ Z.data.rb k ∧ y < 2 ^ Z.data.cb k then Z.data.tab k r y else 0

theorem holds_cut {w : Leaving E4} {k : Fin 5} (h : w.ty = k)
    (e : (xt (Z.data.rb k) w.pr fun x => xt (Z.data.cb k) w.pc fun y => cutTab Z k x y) = w.val) :
    w.Holds Z.data := by
  rw [holds_iff, h, ← e]
  exact ex_right fun x hx => ex_right fun y hy => (if_pos ⟨hx, hy⟩).symm

theorem wire_holds (A : Agree p c Z) (S : Stacked Z p.stack.mu p.stack.m Cz key)
    (t : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (k : Fin 4) (w : Leaving E4)
    (hw : IsWire φ σ Z.data k.succ (ws.getD k ⟨[], [], []⟩) w)
    (h : ClaimFold.Holds (entrySum p.stack.mu p.stack.m key)
      (claim p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p t ws a) (k + 1))) : w.Holds Z.data := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes_of A S
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := A.stack
  obtain ⟨h0, ⟨-, hr⟩, ⟨-, hc⟩, hv⟩ := hw
  have main (G : ℕ → ℕ → E4) (nr nc : ℕ) (l1 : (order p k).2.1.length = nr)
      (l2 : (order p k).2.2.length = nc) (b1 : 6 ≤ nr) (b2 : nr ≤ 19) (b3 : nc ≤ Cz)
      (hm : ∀ s x y, moved Z (9 + (k + 1)) s x y =
        if x.testBit 4 then 0 else G (x % 16 + 16 * s + 64 * (x / 32)) y) :=
    wire_sum (L := leftOf φ σ p t ws a) S (i := k + 1) (by omega) b2 b3
      (vals φ σ ((order p k).2.1.map ((if k.val + 1 = 1 then (ws.getD k ⟨[], [], []⟩).col
        else (ws.getD k ⟨[], [], []⟩).row).getD · []))) G
      (fun j hj => V.vals_past φ (by simpa [l1] using hj)) (fun j _ => V.vals_drop φ _ _ _)
      (fun j => vals_row _ (by simpa [l1] using b1) j)
      (fun j hj => V.vals_past φ (by simpa [l2] using hj)) hm h
  refine holds_cut h0 (Eq.trans ?_ hv.symm)
  fin_cases k
  · refine Eq.trans ?_ (main (fun r y => cutTab Z 1 y r) Z.M.lc (Z.M.lmc + 5) (by simp [order, e1])
      (by simp [order, e2]) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab])
    exact (ex_comm _ _ _ _ _).trans (ex_congr
      (fun j hj => (hc j hj).trans (vals_range _ p.lc j (e1 ▸ hj)).symm) fun _ _ => ex_congr
      (fun j hj => (hr j hj).trans (vals_range _ (p.lmc + 5) j (e2 ▸ hj)).symm) fun _ _ => rfl)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le s5
    refine Eq.trans ?_ (main (fun r y => if 2 ^ (Z.M.lc + 4) ≤ r then 0 else
      cutTab Z 2 (r / 2 ^ 4 + 2 ^ Z.M.lc * (r % 2 ^ 4)) (y / 8 % 2 ^ Z.M.lm + 2 ^ Z.M.lm * (y % 8) +
        2 ^ (Z.M.lm + 3) * (y / 2 ^ (Z.M.lm + 3)))) (4 + Z.M.lc) (Z.M.lm + 3 + d) (by simp [order, e1])
      (by simp [order]; omega) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab])
    refine (ex_swap Z.M.lc 4 _ _ _ fun j hj => ?_).symm.trans (ex_right fun r hr' => ?_)
    · rw [← e1] at hj ⊢
      exact vals_slot _ w.pr p.lc j hj fun i hi => hr i (by show _ < Z.M.lc + 4; omega)
    · have hcb : Z.data.cb 2 = Z.M.lm + 3 + d := by show Z.M.lv1 = _; omega
      simp only [if_neg (show ¬ 2 ^ (Z.M.lc + 4) ≤ r by rw [add_comm]; omega)]
      refine Eq.trans ?_ (ex_beta Z.M.lm d w.pc _ _ fun j hj => ?_).symm
      · rw [← hcb]; rfl
      · obtain rfl : d = p.lv1 - (p.lm + 3) := by omega
        rw [← e3] at hj ⊢
        exact vals_beta _ w.pc p.lm _ j hj fun i hi => hc i (by show _ < Z.M.lv1; omega)
  · refine Eq.trans ?_ (main (fun r y => if 2 ^ (Z.M.lc + 4) ≤ r then 0 else
      cutTab Z 3 (r / 2 ^ 4 + 2 ^ Z.M.lc * (r % 2 ^ 4)) y) (4 + Z.M.lc) (Z.M.l3 + 1) (by simp [order, e1])
      (by simp [order, e5]) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab])
    refine (ex_swap Z.M.lc 4 _ _ _ fun j hj => ?_).symm.trans (ex_right fun r hr' => ?_)
    · rw [← e1] at hj ⊢
      exact vals_slot _ w.pr p.lc j hj fun i hi => hr i (by show _ < Z.M.lc + 4; omega)
    · simp only [if_neg (show ¬ 2 ^ (Z.M.lc + 4) ≤ r by rw [add_comm]; omega)]
      exact ex_congr (fun j hj => (hc j hj).trans (vals_range _ (p.l3 + 1) j (e5 ▸ hj)).symm)
        fun _ _ => rfl
  · refine Eq.trans ?_ (main (cutTab Z 4) 11 9 (by simp [order]) (by simp [order]) (by omega) (by omega)
      (by omega) fun _ _ _ => by simp [moved, cutTab])
    exact ex_congr (fun j hj => (hr j hj).trans (vals_range _ 11 j hj).symm) fun _ _ =>
      ex_congr (fun j hj => (hc j hj).trans (vals_range _ 9 j hj).symm) fun _ _ => rfl

theorem stackOk (A : Agree p c Z) : StackOk X φ σ p Z := by
  intro Cz key t ws a h1 S hf cl
  simp only [pointsFit, Bool.and_eq_true, beq_iff_eq, A.oracles.1] at hf
  obtain ⟨⟨⟨hc, hr⟩, h4⟩, -⟩ := hf
  refine ⟨?_, fun t' w' ht hw h x hx => ?_⟩
  · refine List.ext_getElem (by simp [claimsOf, h4]) fun i i1 i2 => ?_
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    cases i with
    | zero => exact Prod.ext (table_point A S h1 t ws a hc hr) rfl
    | succ k =>
      have hk : k < 4 := by simp at i2; omega
      have e : (claimsOf X.O p t ws)[k + 1]'(by simpa using i1) =
          (wirePoint X.O p k (ws.getD k ⟨[], [], []⟩), (ws.getD k ⟨[], [], []⟩).value) := by
        simp [claimsOf, List.getElem?_eq_getElem (show k < ws.length by omega)]
      rw [e]
      refine Prod.ext (wire_point A S h1 t ws a k hk) ?_
      simp only [cl, claim, if_neg (Nat.succ_ne_zero k), if_pos (show k + 1 < 5 by omega), leftOf,
        Nat.add_sub_cancel]
  · rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨h0, ⟨-, hrow⟩, -, ⟨-, hcol⟩, hv⟩ := ht
      have l19 : (t.col.drop 13 ++ t.col.take 13).length = 19 := by simp; omega
      refine table_holds S h0 hrow (fun k hk => (hcol k (by omega)).trans ?_)
        (fun k hk => V.vals_past φ (by omega)) ((hcol 19 (by omega)).trans ?_) hv (h 0 (by omega))
      · rw [V.val_getD, V.vals_append, if_pos (by omega)]; rfl
      · rw [V.val_getD, V.vals_append, if_neg (by omega), l19]; rfl
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact wire_holds A S t ws a k _ (hw k) (h _ (by omega))

end Aggregate.Iop.Fidelity.Top
