import Sylvanite.Proof.Impl.NizkProjByte
import Sylvanite.Proof.Impl.Ext
import Sylvanite.Gen.NizkProj
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

variable {W : Usize}

/-- Every lane is at most `B` and lane `l` is `f l` modulo `q`. -/
def LRep (q : ℕ) (a : Array U64 W) (B : ℕ) (f : ℕ → ZMod q) : Prop :=
  ∀ l < W.val, a.val[l]!.val ≤ B ∧ (a.val[l]!.val : ZMod q) = f l

theorem LRep.mono {a : Array U64 W} {B C f g} (h : LRep q a B f) (hB : B ≤ C) (hf : ∀ l < W.val, f l = g l) :
    LRep q a C g := fun l hl => ⟨(h l hl).1.trans hB, (h l hl).2.trans (hf l hl)⟩

theorem pj_zero (q : ℕ) : LRep q (Array.repeat W 0#u64) 0 fun _ => 0 := fun l hl => by
  rw [rep_get W _ hl]; simp

theorem pj_get_set {α} [Inhabited α] (l : List α) {i : ℕ} (x : α) (hi : i < l.length) (j : ℕ) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with h
  · subst h; simp [hi]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem pj_lanes_add (a b : Array U64 W) {A B f g} (ha : LRep q a A f) (hb : LRep q b B g) (h : A + B < 2 ^ 64) :
    nizk_proj.lanes_add a b ⦃ o => LRep q o (A + B) fun l => f l + g l ⦄ := by
  unfold nizk_proj.lanes_add nizk_proj.lanes_add_loop
  apply loop.spec_decr_nat (fun (p : Array U64 W × Usize) => W.val - p.2.val)
    (fun p => ∀ l < W.val, l < p.2.val → p.1.val[l]!.val ≤ A + B ∧ (p.1.val[l]!.val : ZMod q) = f l + g l)
  · rintro ⟨o, i⟩ h1
    dsimp only at h1 ⊢
    unfold nizk_proj.lanes_add_loop.body
    split
    · have hi : i.val < W.val := by scalar_tac
      step with aidx_spec as ⟨x, hx⟩
      step with aidx_spec as ⟨y, hy⟩
      have h2 := ha _ hi; have h3 := hb _ hi
      rw [← hx] at h2; rw [← hy] at h3
      step as ⟨s, hs⟩
      step with aupd_spec as ⟨o1, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨fun l hl hl' => ?_, by omega⟩
      rw [ho, pj_get_set _ _ (by simpa using hi)]
      split_ifs with c
      · subst c; rw [hs]; push_cast; exact ⟨by omega, by rw [h2.2, h3.2]⟩
      · exact h1 l hl (by omega)
    · simp only [WP.spec_ok]
      exact fun l hl => h1 l hl (by scalar_tac)
  · intro l _ h; simp at h

theorem pj_lanes_neg (Q : U64) (hQ : Q.val = q) (a : Array U64 W) {f} (ha : LRep q a q f) :
    nizk_proj.lanes_neg Q a ⦃ o => LRep q o q fun l => -f l ⦄ := by
  unfold nizk_proj.lanes_neg nizk_proj.lanes_neg_loop
  apply loop.spec_decr_nat (fun (p : Array U64 W × Usize) => W.val - p.2.val)
    (fun p => ∀ l < W.val, l < p.2.val → p.1.val[l]!.val ≤ q ∧ (p.1.val[l]!.val : ZMod q) = -f l)
  · rintro ⟨o, i⟩ h1
    dsimp only at h1 ⊢
    unfold nizk_proj.lanes_neg_loop.body
    split
    · have hi : i.val < W.val := by scalar_tac
      step with aidx_spec as ⟨x, hx⟩
      have h2 := ha _ hi
      rw [← hx] at h2
      step as ⟨s, hs⟩
      step with aupd_spec as ⟨o1, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨fun l hl hl' => ?_, by omega⟩
      rw [ho, pj_get_set _ _ (by simpa using hi)]
      split_ifs with c
      · subst c; rw [hs, hQ, Nat.cast_sub h2.1, h2.2]; exact ⟨by omega, by simp⟩
      · exact h1 l hl (by omega)
    · simp only [WP.spec_ok]
      exact fun l hl => h1 l hl (by scalar_tac)
  · intro l _ h; simp at h

theorem pj_lanes_at (gam : Slice VecU) (i : Usize) {e N G} (hg : IsMat q e N gam.val G) (he : e ≤ W.val)
    (hi : i.val < N) :
    nizk_proj.lanes_at W gam i ⦃ o => LRep q o q fun l => if l < e then G l i.val else 0 ⦄ := by
  unfold nizk_proj.lanes_at nizk_proj.lanes_at_loop
  have hl := hg.len
  apply loop.spec_decr_nat (fun (p : Array U64 W × Usize) => e - p.2.val)
    (fun p => p.2.val ≤ e ∧ LRep q p.1 q fun l => if l < p.2.val then G l i.val else 0)
  · rintro ⟨o, c⟩ ⟨h0, h1⟩
    dsimp only at h0 h1 ⊢
    unfold nizk_proj.lanes_at_loop.body
    dsimp only
    split
    · have hc : c.val < e := by scalar_tac
      step with idx_spec as ⟨v, hv⟩
      have hr := hg.row _ hc
      rw [← hv] at hr
      have := hr.len
      step with vidx_spec as ⟨x, hx⟩
      step with aupd_spec as ⟨o1, ho⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, fun l hl => ?_, by omega⟩
      rw [ho, pj_get_set _ _ (by simp; omega)]
      have := h1 l hl
      dsimp only at this ⊢
      split_ifs with a b b
      · subst a; rw [hx]; exact ⟨(hr.bd _ (by omega)).le, hr.val _ hi⟩
      · omega
      · rwa [if_pos (by omega)] at this
      · rwa [if_neg (by omega)] at this
    · simp only [WP.spec_ok]
      have : c.val = e := by scalar_tac
      exact this ▸ h1
  · exact ⟨by simp, (pj_zero q).mono (by omega) fun l _ => by simp⟩

/-- Entry `v < 2^b` of the table is the sum of the `cf k` over the bits `k` of `v`. -/
def TabRep (q : ℕ) (tb : Array (Array U64 W) 256#usize) (b : ℕ) (cf : ℕ → ℕ → ZMod q) : Prop :=
  ∀ v < 2 ^ b, LRep q tb.val[v]! (b * q) fun l => ∑ k ∈ range b, (bitNat v k : ZMod q) * cf k l

theorem pj_bit_low {b v : ℕ} (h : v < 2 ^ b) : bitNat v b = 0 := by simp [bitNat, Nat.div_eq_of_lt h]

theorem pj_bit_top {b v : ℕ} (h : v < 2 ^ b) : bitNat (2 ^ b + v) b = 1 := by
  rw [bitNat, Nat.add_div_left _ (by positivity), Nat.div_eq_of_lt h]

theorem pj_bit_keep {b v k : ℕ} (h : k < b) : bitNat (2 ^ b + v) k = bitNat v k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [bitNat, bitNat, show 2 ^ (k + d + 1) = 2 ^ k * (2 * 2 ^ d) by ring, Nat.mul_add_div (by positivity)]
  omega

theorem pj_double (hq : q < 2 ^ 48) (tb : Array (Array U64 W) 256#usize) (h : Usize) (c : Array U64 W) {b cf}
    (hb : b < 8) (hh : h.val = 2 ^ b) (ht : TabRep q tb b cf) (hc : LRep q c q (cf b)) :
    nizk_proj.double tb h c ⦃ o => TabRep q o (b + 1) cf ⦄ := by
  unfold nizk_proj.double nizk_proj.double_loop
  have h128 : 2 ^ b ≤ 128 := Nat.pow_le_pow_right (n := 2) (by decide) (show b ≤ 7 by omega)
  have hbq : b * q + q < 2 ^ 64 := by nlinarith
  apply loop.spec_decr_nat (fun (p : Array (Array U64 W) 256#usize × Usize) => h.val - p.2.val)
    (fun p => TabRep q p.1 b cf ∧ ∀ v < 2 ^ b, v < p.2.val → LRep q p.1.val[2 ^ b + v]! (b * q + q)
      fun l => ∑ k ∈ range b, (bitNat v k : ZMod q) * cf k l + cf b l)
  · rintro ⟨o, v⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold nizk_proj.double_loop.body
    split
    · have hv : v.val < 2 ^ b := by scalar_tac
      step with aidx_spec as ⟨x, hx⟩
      have h3 := h1 _ hv
      rw [← hx] at h3
      step with pj_lanes_add _ _ h3 hc hbq as ⟨y, hy⟩
      step as ⟨i, hi⟩
      step with aupd_spec as ⟨o1, ho⟩
      step as ⟨v1, hv1⟩
      have hl : i.val < o.val.length := by simp; omega
      refine ⟨fun u hu => ?_, fun u hu hu' => ?_, by omega⟩
      · rw [ho, pj_get_set _ _ hl, if_neg (by omega)]; exact h1 u hu
      · rw [ho, pj_get_set _ _ hl]
        split_ifs with a
        · obtain rfl : u = v.val := by omega
          exact hy
        · exact h2 u hu (by omega)
    · simp only [WP.spec_ok]
      intro u hu
      by_cases a : u < 2 ^ b
      · exact (h1 u a).mono (by rw [Nat.succ_mul]; omega) fun l _ => by
          rw [sum_range_succ, pj_bit_low a]; simp
      · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
        have hw : w < 2 ^ b := by rw [pow_succ] at hu; omega
        refine (h2 w hw (by scalar_tac)).mono (by rw [Nat.succ_mul]) fun l _ => ?_
        rw [sum_range_succ, pj_bit_top hw, Nat.cast_one, one_mul]
        congr 1
        exact sum_congr rfl fun k hk => by rw [pj_bit_keep (mem_range.1 hk)]
  · exact ⟨ht, fun v _ h => by simp at h⟩

/-- The four signed terms that byte `v` selects. -/
def pjSel (q : ℕ) (g : ℕ → ZMod q) (v : ℕ) : ZMod q :=
  ∑ t ∈ range 4, g t * ((bitNat v (2 * t) : ZMod q) - bitNat v (2 * t + 1))

theorem pj_table (hq : q < 2 ^ 48) (Q : U64) (hQ : Q.val = q) (gam : Slice VecU) (i : Usize) {e N G}
    (hg : IsMat q e N gam.val G) (he : e ≤ W.val) (hi : i.val + 4 ≤ N) (hN : i.val + 4 ≤ Usize.max) :
    nizk_proj.table W Q gam i ⦃ o => ∀ v < 256, LRep q o.val[v]! (8 * q)
      fun l => if l < e then pjSel q (fun t => G l (i.val + t)) v else 0 ⦄ := by
  unfold nizk_proj.table nizk_proj.table_loop
  let g : ℕ → ℕ → ZMod q := fun t l => if l < e then G l (i.val + t) else 0
  let cf : ℕ → ℕ → ZMod q := fun k l => if k % 2 = 0 then g (k / 2) l else -g (k / 2) l
  apply loop.spec_decr_nat (fun (p : Array (Array U64 W) 256#usize × Usize × Usize) => 4 - p.2.2.val)
    (fun p => p.2.2.val ≤ 4 ∧ p.2.1.val = 2 ^ (2 * p.2.2.val) ∧ TabRep q p.1 (2 * p.2.2.val) cf)
  · rintro ⟨o, h, t⟩ ⟨h0, h1, h2⟩
    dsimp only at h0 h1 h2 ⊢
    unfold nizk_proj.table_loop.body
    split
    · have ht : t.val < 4 := by scalar_tac
      have h64 : 2 ^ (2 * t.val) ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 * t.val ≤ 6 by omega)
      step as ⟨i1, hi1⟩
      step with pj_lanes_at gam i1 hg he (by omega) as ⟨c, hc⟩
      have hc0 : LRep q c q (cf (2 * t.val)) := hc.mono le_rfl fun l _ => by simp [cf, g, hi1]
      step with pj_double hq o h c (by omega) h1 h2 hc0 as ⟨o1, ho1⟩
      step as ⟨i2, hi2⟩
      step with pj_lanes_neg Q hQ c hc as ⟨a, ha⟩
      have hc1 : LRep q a q (cf (2 * t.val + 1)) := ha.mono le_rfl fun l _ => by
        have : (2 * t.val + 1) / 2 = t.val := by omega
        simp [cf, g, hi1, this]
      step with pj_double hq o1 i2 a (by omega) (by rw [hi2, h1, pow_succ]; ring) ho1 hc1 as ⟨o2, ho2⟩
      step as ⟨h', hh'⟩
      step as ⟨t1, ht1⟩
      refine ⟨by omega, by rw [hh', h1, ht1]; ring, by rw [ht1]; exact ho2, by omega⟩
    · simp only [WP.spec_ok]
      have : t.val = 4 := by scalar_tac
      rw [this] at h2
      intro v hv
      refine (h2 v hv).mono le_rfl fun l _ => ?_
      by_cases hl : l < e
      · simp [pjSel, sum_range_succ, cf, g, hl]; ring
      · simp [cf, g, hl]
  · refine ⟨by simp, by simp, fun v hv => ?_⟩
    obtain rfl : v = 0 := by simpa using hv
    dsimp only
    rw [rep_get _ _ (by simp)]
    exact (pj_zero q).mono (by simp) fun l _ => by simp

end Sylvanite.Impl
