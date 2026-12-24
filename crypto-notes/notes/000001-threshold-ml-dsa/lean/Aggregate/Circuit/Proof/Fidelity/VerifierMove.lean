import Aggregate.Circuit.Proof.Fidelity.VerifierMoveAlg
import Aggregate.Circuit.Statement.Fidelity.InnerMeaning
open Aggregate.Iop.ClaimFold Aggregate.Iop.MessageClaim

open Finset hiding val
open Classical

namespace Aggregate.Iop.Fidelity.Top

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Move Aggregate.Iop.Inner Aggregate.Iop.MessageClaim
open Aggregate.Iop.Fields (K E4)

variable {Z : Statement} {MU M Cz : ℕ} {key : List (Entry E4)}

theorem holds_iff (D : Data E4) (c : Leaving E4) : c.Holds D ↔
    (xt (D.rb c.ty) c.pr fun x => xt (D.cb c.ty) c.pc fun y => D.tab c.ty x y) = c.val := by
  simp only [Leaving.Holds, xt, mul_sum, mul_assoc]

theorem Stacked.at (S : Stacked Z MU M Cz key) {ty : ℕ} (h : ty ∈ Icc 8 13) (col row sel : ℕ → E4) :
    (xt 2 sel fun s => xt M row fun x => xt MU col fun y =>
      ((key.filter fun a => a.ty = ty ∧ a.sel = s ∧ a.x = x ∧ a.y = y).map (·.e)).sum) =
      xt 2 sel fun s => xt M row fun x => xt MU col fun y => moved Z ty s x y :=
  ex_right fun s hs => ex_right fun x hx => ex_right fun y hy => S.2.2 ty h s hs x hx y hy

theorem table_part (S : Stacked Z MU M Cz key) (b : ℕ) (hb : b < 2) (zc col : ℕ → E4)
    (hc : ∀ k, 19 ≤ k → col k = 0) :
    (xt 2 (selOf zc) fun s => xt M (pad 18 (rowOf zc)) fun x => xt MU (pad Cz col) fun y =>
      moved Z (8 + b) s x y) = xt 20 zc fun r => xt 19 col fun y => Z.data.tab 0 r (y + 2 ^ 19 * b) := by
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := S
  have e := rows_table h3 zc fun r => xt 19 col fun y =>
    if r < 2 ^ 20 then Z.data.tab 0 r (y + 2 ^ 19 * b) else 0
  refine Eq.trans (ex_right fun s _ => ex_right fun x _ => ?_) (e.trans
    (ex_right fun r hr => ex_right fun y _ => if_pos hr))
  rw [ex_pad (h1.trans h2) fun k hk _ => by simp [pad, hc k hk]]
  refine ex_congr (fun k hk => if_pos (by omega)) fun y hy => ?_
  have : y + 2 ^ 19 * b < 2 ^ 20 := by omega
  simp only [moved]
  rw [if_pos (by omega), if_pos hy, Nat.add_sub_cancel_left]
  exact if_congr (and_iff_left this) rfl rfl

theorem table_holds (S : Stacked Z MU M Cz key) {ln : ℕ} {L : InnerClaims E4} {t : Leaving E4}
    (h0 : t.ty = 0) (hr : ∀ k < 20, t.pr k = L.zc k) (hc : ∀ k < 19, t.pc k = L.col₁ k)
    (hz : ∀ k, 19 ≤ k → L.col₁ k = 0) (hl : t.pc 19 = L.lam) (hv : t.val = L.v 0)
    (h : ClaimFold.Holds (entrySum MU M key) (claim MU M Cz ln 0 L 0)) : t.Holds Z.data := by
  rw [holds_iff, h0, hv]
  simp only [ClaimFold.Holds, claim, if_true] at h
  rw [entrySum_point _ _ _ _ _ _ _ S.2.1] at h
  rw [← h]
  refine Eq.trans ?_ ((ex_split 1 3 _ _).trans (ex_one _ _)).symm
  have b3 (F : ℕ → E4) : xt 3 (drop 1 fun b => if b = 0 then L.lam else MessageClaim.bits 8 b) F = F 4 :=
    ex_bits (by norm_num) (fun k hk => by
      simp only [drop]; rw [if_neg (by omega)]; interval_cases k <;> rfl) F
  simp only [b3, if_true]
  rw [show 0 + 2 ^ 1 * 4 = 8 + 0 from rfl, show 1 + 2 ^ 1 * 4 = 8 + 1 from rfl, S.at (by simp),
    S.at (by simp), table_part S 0 (by omega) _ _ hz, table_part S 1 (by omega) _ _ hz, ← ex_mul,
    ← ex_mul, ← ex_add]
  refine ex_congr hr fun r _ => (ex_split 19 1 _ _).trans ?_
  rw [← ex_mul, ← ex_mul, ← ex_add]
  exact ex_congr hc fun y _ => by rw [ex_one, drop, hl]

theorem wire_sum (S : Stacked Z MU M Cz key) {ln i nr nc : ℕ} {L : InnerClaims E4} (hi : 1 ≤ i ∧ i < 5)
    (hn : nr ≤ 19) (hnc : nc ≤ Cz) (R : ℕ → E4) (G : ℕ → ℕ → E4) (hR : ∀ k, nr ≤ k → R k = 0)
    (hs : ∀ k < 2, L.sel i k = R (4 + k))
    (hr : ∀ k, L.row i k = if k < 4 then R k else if k = 4 then 0 else R (k + 1))
    (hc : ∀ k, nc ≤ k → L.col i k = 0)
    (hm : ∀ s x y, moved Z (9 + i) s x y =
      if x.testBit 4 then 0 else G (x % 16 + 16 * s + 64 * (x / 32)) y)
    (h : ClaimFold.Holds (entrySum MU M key) (claim MU M Cz ln 0 L i)) :
    (xt nr R fun r => xt nc (L.col i) fun y => G r y) = L.v i := by
  simp only [ClaimFold.Holds, claim, if_neg (show i ≠ 0 by omega), if_pos hi.2] at h
  rw [entrySum_point _ _ _ _ _ _ _ S.2.1, ex_bits (t := 9 + i) (by omega) fun k _ => by
    rw [show 8 + 2 + (i - 1) = 9 + i by omega], S.at (by simp; omega)] at h
  obtain ⟨⟨-, h2, h3, -⟩, -⟩ := S
  rw [← h, ← rows_wire h3 hn R (L.row i) (L.sel i) _ hR hs hr]
  refine ex_right fun s _ => ex_right fun x _ => ?_
  simp only [hm]
  split_ifs
  · exact (ex_nil _ _).symm
  · rw [ex_pad (hnc.trans h2) (p := pad Cz _) fun k hk _ => by simp [pad, hc k hk]]
    exact ex_congr (fun k hk => (if_pos (by omega)).symm) fun _ _ => rfl

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {φ : R →ₐ[K] E4} {σ : ℕ → K}

theorem vals_pick (l : List (Lc R)) (o : List ℕ) (k : ℕ) :
    vals φ σ (o.map (l.getD · [])) k = if k < o.length then vals φ σ l (o.getD k 0) else 0 := by
  split_ifs with h
  · rw [V.vals_map φ _ _ _ h, List.getD_eq_getElem _ _ h]; rfl
  · exact V.vals_past φ (by simpa using h)

theorem vals_row (r : List (Lc R)) (h : 6 ≤ r.length) (k : ℕ) :
    vals φ σ (r.take 4 ++ [[]] ++ r.drop 6) k =
      if k < 4 then vals φ σ r k else if k = 4 then 0 else vals φ σ r (k + 1) := by
  have h4 : (r.take 4).length = 4 := by simp; omega
  rw [V.vals_append, V.vals_append, List.length_append, h4, V.vals_take, V.vals_drop, List.length_singleton]
  by_cases a : k < 4
  · simp only [a, show k < 4 + 1 by omega, if_true]
  by_cases b : k = 4
  · subst b; simp
  · simp only [a, b, show ¬ k < 4 + 1 by omega, if_false]; exact congrArg _ (by omega)

theorem vals_resize (l : List (Lc R)) (n k : ℕ) :
    vals φ σ (resize l n) k = if k < n then vals φ σ l k else 0 := by
  rw [resize, V.vals_take, V.vals_append]
  split_ifs with a b
  · rfl
  · rw [V.vals_replicate_nil, V.vals_past φ (by omega)]
  · rfl

omit [Field R] [Algebra K R] in
theorem length_resize (l : List (Lc R)) (n : ℕ) : (resize l n).length = n := by
  simp [resize]; omega

theorem vals_bitForms (h1 : σ (stmt 0) = 1) (x n k : ℕ) (hk : k < n) :
    vals φ σ (bitForms X.O x n) k = MessageClaim.bits x k := by
  rw [bitForms, V.vals_map_range, if_pos hk, MessageClaim.bits, ClaimFold.bit]
  split_ifs
  · rw [V.val_const φ h1, X.one, map_one]
  · exact V.val_nil φ

theorem point_eq (mu m Cz : ℕ) (c r s ty : List (Lc R)) (col row sel cod : ℕ → E4)
    (hc : c.length ≤ Cz) (hr : r.length ≤ 18) (hs : s.length = 2) (ht : ty.length = 4)
    (e1 : ∀ k, col k = vals φ σ c k) (e2 : ∀ k < 18, row k = vals φ σ r k)
    (e3 : ∀ k < 2, sel k = vals φ σ s k) (e4 : ∀ k < 4, cod k = vals φ σ ty k) :
    (resize (resize c mu ++ r) (mu + m) ++ s ++ ty).map (val φ σ) =
      List.ofFn (MessageClaim.point mu m (pad Cz col) (pad 18 row) sel cod) := by
  refine List.ext_getElem (by simp [length_resize, hs, ht]) fun i h1 h2 => ?_
  rw [List.getElem_map, ← V.vals_getElem φ, List.getElem_ofFn]
  simp only [List.length_ofFn] at h2
  simp only [V.vals_append, List.length_append, length_resize, vals_resize, hs, MessageClaim.point, pad]
  by_cases a : i < mu
  · simp only [a, show i < mu + m by omega, show i < mu + m + 2 by omega, if_true, e1]
    split_ifs with b
    · rfl
    · exact V.vals_past φ (by omega)
  by_cases b : i < mu + m
  · simp only [a, b, show i < mu + m + 2 by omega, if_true, if_false]
    split_ifs with d
    · exact (e2 _ d).symm
    · exact V.vals_past φ (by omega)
  by_cases d : i < mu + m + 2
  · simp only [a, b, d, if_true, if_false]; exact (e3 _ (by omega)).symm
  · simp only [a, b, d, if_false]; exact (e4 _ (by omega)).symm

end Aggregate.Iop.Fidelity.Top
