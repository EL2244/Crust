import Aggregate.Circuit.Proof.Fidelity.VerifierStack
import Aggregate.Unregistered.Proof.Fidelity.InnerAux
open Aggregate.Circuit.Unregistered.Gm Aggregate.Iop.ClaimFold Aggregate.Iop.Inner.Any Aggregate.Iop.MessageClaim

open Finset hiding val
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Top.Any

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Move
open Aggregate.Iop.MessageClaim (pad rowOf selOf)
open Aggregate.Iop.Inner hiding Parts Rm itemLen itemsA nItems packA packB pinnedClasses frontA
open Aggregate.Iop.Inner.Any (Rm itemLen itemsA nItems packA packB pinnedClasses any6 any8 any10)
open Aggregate.Iop.InnerGame hiding half openingQ trees
open Aggregate.Iop.InnerGame.Any (half openingQ trees)
open Aggregate.Circuit.Unregistered.Gm (claimK colS colB)
open Aggregate.Iop.Fields (K E4)

section Move
variable {Z : Digested} {MU M Cz : ℕ} {key : List (Entry E4)}

theorem Stacked.at (S : Stacked Z MU M Cz key) {ty : ℕ} (h : ty ∈ Icc 8 13) (col row sel : ℕ → E4) :
    (xt 2 sel fun s => xt M row fun x => xt MU col fun y =>
      ((key.filter fun a => a.ty = ty ∧ a.sel = s ∧ a.x = x ∧ a.y = y).map (·.e)).sum) =
      xt 2 sel fun s => xt M row fun x => xt MU col fun y => moved Z ty s x y :=
  ex_right fun s hs => ex_right fun x hx => ex_right fun y hy => S.2.2 ty h s hs x hx y hy

theorem table_part (S : Stacked Z MU M Cz key) (b : ℕ) (hb : b < 2) (zc col : ℕ → E4) :
    (xt 2 (selOf zc) fun s => xt M (pad 18 (rowOf zc)) fun x => xt MU (pad 20 col) fun y =>
      moved Z (8 + b) s x y) = xt 20 zc fun r => xt 20 col fun y => Z.data.tab 0 r (y + 2 ^ 20 * b) := by
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := S
  have e := rows_table h3 zc fun r => xt 20 col fun y =>
    if r < 2 ^ 20 then Z.data.tab 0 r (y + 2 ^ 20 * b) else 0
  refine Eq.trans (ex_right fun s _ => ex_right fun x _ => ?_) (e.trans
    (ex_right fun r hr => ex_right fun y _ => if_pos hr))
  rw [ex_pad (h1.trans h2) fun k hk _ => by simp [pad, hk]]
  refine ex_congr (fun k hk => if_pos hk) fun y hy => ?_
  have : y + 2 ^ 20 * b < 2 ^ 21 := by omega
  simp only [moved]
  rw [if_pos (by omega), if_pos hy, Nat.add_sub_cancel_left]
  exact if_congr (and_iff_left this) rfl rfl

theorem table_holds (S : Stacked Z MU M Cz key) {ln i : ℕ} (hi : i < 2) {L : InnerK E4} {t : Leaving E4}
    (h0 : t.ty = 0) (hr : ∀ k < 20, t.pr k = L.zc k) (hc : ∀ k < 20, t.pc k = (if i = 0 then colS L else colB L) k)
    (hl : t.pc 20 = L.lam) (hv : t.val = L.v i)
    (h : ClaimFold.Holds (entrySum MU M key) (claimK MU M Cz ln 0 L i)) : t.Holds Z.data := by
  rw [holds_iff, h0, hv]
  simp only [ClaimFold.Holds, claimK, if_pos hi] at h
  rw [entrySum_point _ _ _ _ _ _ _ S.2.1] at h
  rw [← h]
  refine Eq.trans ?_ ((ex_split 1 3 _ _).trans (ex_one _ _)).symm
  have b3 (F : ℕ → E4) : xt 3 (drop 1 fun b => if b = 0 then L.lam else MessageClaim.bits 8 b) F = F 4 :=
    ex_bits (by norm_num) (fun k hk => by
      simp only [drop]; rw [if_neg (by omega)]; interval_cases k <;> rfl) F
  simp only [b3, if_true]
  rw [show 0 + 2 ^ 1 * 4 = 8 + 0 from rfl, show 1 + 2 ^ 1 * 4 = 8 + 1 from rfl, S.at (by simp),
    S.at (by simp), table_part S 0 (by omega), table_part S 1 (by omega), ← ex_mul, ← ex_mul, ← ex_add]
  refine ex_congr hr fun r _ => (ex_split 20 1 _ _).trans ?_
  rw [← ex_mul, ← ex_mul, ← ex_add]
  exact ex_congr hc fun y _ => by rw [ex_one, drop, hl]

theorem wire_sum (S : Stacked Z MU M Cz key) {ln i nr nc : ℕ} {L : InnerK E4} (hi : 2 ≤ i ∧ i < 6)
    (hn : nr ≤ 19) (hnc : nc ≤ Cz) (R : ℕ → E4) (G : ℕ → ℕ → E4) (hR : ∀ k, nr ≤ k → R k = 0)
    (hs : ∀ k < 2, L.sel i k = R (4 + k))
    (hr : ∀ k, L.row i k = if k < 4 then R k else if k = 4 then 0 else R (k + 1))
    (hc : ∀ k, nc ≤ k → L.col i k = 0)
    (hm : ∀ s x y, moved Z (8 + i) s x y =
      if x.testBit 4 then 0 else G (x % 16 + 16 * s + 64 * (x / 32)) y)
    (h : ClaimFold.Holds (entrySum MU M key) (claimK MU M Cz ln 0 L i)) :
    (xt nr R fun r => xt nc (L.col i) fun y => G r y) = L.v i := by
  simp only [ClaimFold.Holds, claimK, if_neg (show ¬ i < 2 by omega), if_pos hi.2] at h
  rw [entrySum_point _ _ _ _ _ _ _ S.2.1, ex_bits (t := 8 + i) (by omega) fun k _ => by
    rw [show 8 + 2 + (i - 2) = 8 + i by omega], S.at (by simp; omega)] at h
  obtain ⟨⟨-, h2, h3, -⟩, -⟩ := S
  rw [← h, ← rows_wire h3 hn R (L.row i) (L.sel i) _ hR hs hr]
  refine ex_right fun s _ => ex_right fun x _ => ?_
  simp only [hm]
  split_ifs
  · exact (ex_nil _ _).symm
  · rw [ex_pad (hnc.trans h2) (p := pad Cz _) fun k hk _ => by simp [pad, hc k hk]]
    exact ex_congr (fun k hk => (if_pos (by omega)).symm) fun _ _ => rfl

end Move

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}
  {p : Top.Pins} {c : Ran.Any.Class} {Z : Digested}

variable {Cz : ℕ} {key : List (Entry E4)}

theorem sizes_of (A : Agree p c Z) (S : Stacked Z p.stack.mu p.stack.m Cz key) :
    20 ≤ Cz ∧ p.lmc + 5 ≤ Cz ∧ 6 ≤ p.lc ∧ p.lc + 4 ≤ 19 ∧ p.lm + 3 ≤ p.lv1 ∧ p.lv1 ≤ Cz ∧
      p.l3 + 1 ≤ Cz := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := A.stack
  obtain ⟨⟨h1, -, -, h4, h5, -, h7, h8⟩, -⟩ := S
  rw [e1, e2, e3, e4, e5]
  exact ⟨h1, h4, h5, (h8 2 (by decide)).2, h7, (h8 2 (by decide)).1, (h8 3 (by decide)).1⟩

theorem wire_point (A : Agree p c Z) (S : Stacked Z p.stack.mu p.stack.m Cz key) (h1 : σ (stmt 0) = 1)
    (s b : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (k : ℕ) (hk : k < 4) :
    (wirePoint X.O p k (ws.getD k ⟨[], [], []⟩)).map (val φ σ) =
      List.ofFn (claimK p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p s b ws a) (k + 2)).1 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes_of A S
  have len : 6 ≤ (order p k).2.1.length ∧ (order p k).2.1.length ≤ 19 ∧ (order p k).2.2.length ≤ Cz ∧
      (order p k).1 = decide (k + 2 = 2) := by
    interval_cases k <;> simp [order, Top.order] <;> omega
  simp only [claimK, if_neg (show ¬ k + 2 < 2 by omega), if_pos (show k + 2 < 6 by omega), wirePoint, len.2.2.2,
    decide_eq_true_eq, List.append_assoc (resize _ p.stack.mu), leftOf, Nat.add_sub_cancel]
  refine point_eq _ _ _ _ _ _ _ _ _ _ _ (by simpa using len.2.2.1) (by simp; omega) (by simp; omega)
    (by simp [bitForms, A.stack.2.2.2.2.2.2]) (fun _ => rfl) (fun _ _ => rfl)
    (fun j hj => by rw [V.vals_take, if_pos hj]) fun j hj => ?_
  rw [vals_bitForms h1 _ _ _ (by rw [A.stack.2.2.2.2.2.2]; exact hj), A.stack.2.2.2.2.2.1]

theorem table_point (A : Agree p c Z) (h1 : σ (stmt 0) = 1) (t : TableClaim R) (zc col : ℕ → E4) (lam : E4)
    (hc : t.col.length = 20) (hr : t.row.length = 20) (e1 : zc = vals φ σ t.row) (e2 : lam = val φ σ t.lambda)
    (e3 : ∀ k < 20, col k = vals φ σ (t.col.drop 14 ++ t.col.take 14) k) :
    (tablePoint X.O p t).map (val φ σ) = List.ofFn (MessageClaim.point p.stack.mu p.stack.m (pad 20 col)
      (pad 18 (rowOf zc)) (selOf zc) fun b => if b = 0 then lam else MessageClaim.bits 8 b) := by
  subst e1 e2
  rw [show pad 20 col = pad 20 (vals φ σ (t.col.drop 14 ++ t.col.take 14)) from
    funext fun k => by unfold pad; split_ifs with h; exacts [e3 k h, rfl]]
  simp only [tablePoint, List.append_assoc (resize _ p.stack.mu), List.append_assoc _ [t.lambda]]
  refine point_eq _ _ _ _ _ _ _ _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)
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

theorem cols_are (h1 : σ (stmt 0) = 1) {s b : TableClaim R} (ws : List (Wire R)) (a : MessageClaim R)
    {pj ps : List (Lc R)} (lj : pj.length = 17) (ls : ps.length = 6)
    (es : s.col = pj.take 8 ++ pj.drop 12 ++ [[]] ++ ps) (eb : b.col = pj.take 7 ++ pj.drop 12 ++ [[], one X.O] ++ ps) :
    ∀ k < 20, colS (leftOf φ σ p s b ws a) k = vals φ σ (s.col.drop 14 ++ s.col.take 14) k ∧
      colB (leftOf φ σ p s b ws a) k = vals φ σ (b.col.drop 14 ++ b.col.take 14) k := by
  intro k hk
  iterate 17 (rcases pj with _ | ⟨_, pj⟩; · simp at lj)
  iterate 6 (rcases ps with _ | ⟨_, ps⟩; · simp at ls)
  obtain rfl : pj = [] := by simpa using lj
  obtain rfl : ps = [] := by simpa using ls
  simp only [colS, colB, leftOf, es, eb]
  interval_cases k <;> simp [vals, V.val_one φ h1]

noncomputable def cutTab (Z : Digested) (k : Fin 5) (r y : ℕ) : E4 :=
  if r < 2 ^ Z.data.rb k ∧ y < 2 ^ Z.data.cb k then Z.data.tab k r y else 0

theorem holds_cut {w : Leaving E4} {k : Fin 5} (h : w.ty = k)
    (e : (xt (Z.data.rb k) w.pr fun x => xt (Z.data.cb k) w.pc fun y => cutTab Z k x y) = w.val) :
    w.Holds Z.data := by
  rw [holds_iff, h, ← e]
  exact ex_right fun x hx => ex_right fun y hy => (if_pos ⟨hx, hy⟩).symm

theorem wire_holds (A : Agree p c Z) (S : Stacked Z p.stack.mu p.stack.m Cz key)
    (s b : TableClaim R) (ws : List (Wire R)) (a : MessageClaim R) (k : Fin 4) (w : Leaving E4)
    (hw : IsWire φ σ Z.data k.succ (ws.getD k ⟨[], [], []⟩) w)
    (h : ClaimFold.Holds (entrySum p.stack.mu p.stack.m key)
      (claimK p.stack.mu p.stack.m Cz p.n 0 (leftOf φ σ p s b ws a) (k + 2))) : w.Holds Z.data := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sizes_of A S
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := A.stack
  obtain ⟨h0, ⟨-, hr⟩, ⟨-, hc⟩, hv⟩ := hw
  have main (G : ℕ → ℕ → E4) (nr nc : ℕ) (l1 : (order p k).2.1.length = nr)
      (l2 : (order p k).2.2.length = nc) (b1 : 6 ≤ nr) (b2 : nr ≤ 19) (b3 : nc ≤ Cz)
      (hm : ∀ e x y, moved Z (8 + (k + 2)) e x y =
        if x.testBit 4 then 0 else G (x % 16 + 16 * e + 64 * (x / 32)) y) :=
    wire_sum (L := leftOf φ σ p s b ws a) S (i := k + 2) (by omega) b2 b3
      (vals φ σ ((order p k).2.1.map ((if k.val + 2 = 2 then (ws.getD k ⟨[], [], []⟩).col
        else (ws.getD k ⟨[], [], []⟩).row).getD · []))) G
      (fun j hj => V.vals_past φ (by simpa [l1] using hj)) (fun j _ => V.vals_drop φ _ _ _)
      (fun j => vals_row _ (by simpa [l1] using b1) j)
      (fun j hj => V.vals_past φ (by simpa [l2] using hj)) hm h
  refine holds_cut h0 (Eq.trans ?_ hv.symm)
  fin_cases k
  · refine Eq.trans ?_ (main (fun r y => cutTab Z 1 y r) Z.M.lc (Z.M.lmc + 5) (by simp [order, Top.order, e1])
      (by simp [order, Top.order, e2]) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab])
    exact (ex_comm _ _ _ _ _).trans (ex_congr
      (fun j hj => (hc j hj).trans (vals_range _ p.lc j (e1 ▸ hj)).symm) fun _ _ => ex_congr
      (fun j hj => (hr j hj).trans (vals_range _ (p.lmc + 5) j (e2 ▸ hj)).symm) fun _ _ => rfl)
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le s5
    refine Eq.trans ?_ (main (fun r y => if 2 ^ (Z.M.lc + 4) ≤ r then 0 else
      cutTab Z 2 (r / 2 ^ 4 + 2 ^ Z.M.lc * (r % 2 ^ 4)) (y / 8 % 2 ^ Z.M.lm + 2 ^ Z.M.lm * (y % 8) +
        2 ^ (Z.M.lm + 3) * (y / 2 ^ (Z.M.lm + 3)))) (4 + Z.M.lc) (Z.M.lm + 3 + d) (by simp [order, Top.order, e1])
      (by simp [order, Top.order]; omega) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab])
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
      cutTab Z 3 (r / 2 ^ 4 + 2 ^ Z.M.lc * (r % 2 ^ 4)) y) (4 + Z.M.lc) (Z.M.l3 + 1) (by simp [order, Top.order, e1])
      (by simp [order, Top.order, e5]) (by omega) (by omega) (by omega) fun _ _ _ => by simp [moved, cutTab])
    refine (ex_swap Z.M.lc 4 _ _ _ fun j hj => ?_).symm.trans (ex_right fun r hr' => ?_)
    · rw [← e1] at hj ⊢
      exact vals_slot _ w.pr p.lc j hj fun i hi => hr i (by show _ < Z.M.lc + 4; omega)
    · simp only [if_neg (show ¬ 2 ^ (Z.M.lc + 4) ≤ r by rw [add_comm]; omega)]
      exact ex_congr (fun j hj => (hc j hj).trans (vals_range _ (p.l3 + 1) j (e5 ▸ hj)).symm)
        fun _ _ => rfl
  · refine Eq.trans ?_ (main (cutTab Z 4) 12 10 (by simp [order, Top.order]) (by simp [order, Top.order]) (by omega) (by omega)
      (by omega) fun _ _ _ => by simp [moved, cutTab])
    exact ex_congr (fun j hj => (hr j hj).trans (vals_range _ 12 j hj).symm) fun _ _ =>
      ex_congr (fun j hj => (hc j hj).trans (vals_range _ 10 j hj).symm) fun _ _ => rfl

theorem stackOk (A : Agree p c Z) : StackOk X φ σ p Z := by
  rintro Cz key s b ws a h1 S hf ⟨er, el, pj, ps, lj, ls, es, eb⟩ cl
  simp only [pointsFit, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨hc, hr⟩, hc'⟩, hr'⟩, h4⟩, -⟩ := hf
  have cols := cols_are (φ := φ) (p := p) h1 ws a lj ls es eb
  have tab : ∀ {t : TableClaim R} {t' : Leaving E4} {i : ℕ}, i < 2 → IsTable φ σ t t' → t.row = s.row →
      t.lambda = s.lambda → val φ σ t.value = (leftOf φ σ p s b ws a).v i →
      (∀ k < 20, (if i = 0 then colS (leftOf φ σ p s b ws a) else colB (leftOf φ σ p s b ws a)) k =
        vals φ σ (t.col.drop 14 ++ t.col.take 14) k) →
      ClaimFold.Holds (entrySum p.stack.mu p.stack.m key) (cl i) → t'.Holds Z.data := by
    rintro t t' i hi ⟨h0, ⟨-, hrow⟩, lc, ⟨-, hcol⟩, hv⟩ e1 e2 e3 e4 h
    have l20 : (t.col.drop 14 ++ t.col.take 14).length = 20 := by simp; omega
    refine table_holds S hi h0 (fun k hk => (hrow k hk).trans (by rw [e1]; rfl)) (fun k hk => (hcol k (by omega)).trans ?_)
      ((hcol 20 (by omega)).trans ?_) (hv.trans e3) h
    · rw [V.val_getD, V.vals_append, if_pos (by omega), e4 k hk]
    · rw [V.val_getD, V.vals_append, if_neg (by omega), l20, e2]; rfl
  refine ⟨?_, fun s' b' w' hs hb hw h x hx => ?_⟩
  · refine List.ext_getElem (by simp [claimsOf, h4]) fun i i1 i2 => ?_
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    rcases i with _ | _ | k
    · exact Prod.ext (table_point A h1 s _ _ _ hc hr rfl rfl fun k hk => (cols k hk).1) rfl
    · exact Prod.ext (table_point A h1 b _ _ _ hc' hr' (er ▸ rfl) (el ▸ rfl) fun k hk => (cols k hk).2) rfl
    · have hk : k < 4 := by simp at i2; omega
      have e : (claimsOf X.O p s b ws)[k + 1 + 1]'(by simpa using i1) =
          (wirePoint X.O p k (ws.getD k ⟨[], [], []⟩), (ws.getD k ⟨[], [], []⟩).value) := by
        simp [claimsOf, List.getElem?_eq_getElem (show k < ws.length by omega)]
      rw [e]
      refine Prod.ext (wire_point A S h1 s b ws a k hk) ?_
      simp only [cl, claimK, if_neg (show ¬ k + 1 + 1 < 2 by omega), if_pos (show k + 1 + 1 < 6 by omega), leftOf,
        if_neg (show ¬ k + 1 + 1 = 0 by omega), if_neg (show ¬ k + 1 + 1 = 1 by omega),
        show k + 1 + 1 - 2 = k by omega]
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact tab (i := 0) (by omega) hs rfl rfl rfl (fun k hk => (cols k hk).1) (h 0 (by omega))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact tab (i := 1) (by omega) hb er el rfl (fun k hk => (cols k hk).2) (h 1 (by omega))
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact wire_holds A S s b ws a k _ (hw k) (h _ (by omega))

end Aggregate.Iop.Fidelity.Top.Any
