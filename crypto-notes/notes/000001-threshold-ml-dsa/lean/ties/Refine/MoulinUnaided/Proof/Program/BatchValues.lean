import Refine.MoulinUnaided.Proof.Program.BatchBase
import Refine.MoulinUnaided.Proof.Extension
/-! # A batch: the values that its own steps carry, in the model's terms -/
noncomputable section
namespace Refine.MoulinUnaided.Prog.Bat
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.MoulinUnaided.Box (nth)
variable {V : View} {nb a : ℕ}

/-- The transform of each polynomial of a vector of 2,816 values, as the code's map gives it. -/
theorem ntt_row (X : ℕ → Lin) {i : ℕ} (hi : i < 2816) :
    ∑ j ∈ range 2816, mat .Ntt i j • X j = ∑ e : Fin 256, psi ^ ((2 * (i % 256) + 1) * e.val) • X (256 * (i / 256) + e) := by
  rw [← Finset.sum_range fun e => psi ^ ((2 * (i % 256) + 1) * e) • X (256 * (i / 256) + e)]
  symm
  refine Finset.sum_bij_ne_zero (fun e _ _ => 256 * (i / 256) + e) (fun e he _ => ?_) (fun e _ _ e' _ _ h => by omega)
    (fun j _ hj => ?_) fun e he _ => ?_
  · have := mem_range.1 he; exact mem_range.2 (by omega)
  · have e : i / 256 = j / 256 := by
      by_contra ne
      exact hj (by rw [mat, if_neg ne, zero_smul])
    have back : 256 * (i / 256) + j % 256 = j := by omega
    refine ⟨j % 256, mem_range.2 (by omega), ?_, back⟩
    rw [back]; rwa [mat, if_pos e] at hj
  · have := mem_range.1 he
    rw [mat, if_pos (by omega), show (256 * (i / 256) + e) % 256 = e by omega]
theorem ntts_at {n : ℕ} (v : Vec n Lin) (c : Fin (n * 256)) : Moulin.Proof.ntts v c =
    ∑ e : Fin 256, psi ^ ((2 * (c.val % 256) + 1) * e.val) • v (finProdFinEquiv (c.divNat, e)) := rfl
theorem ntts_nth {n : ℕ} (v : Vec n Lin) {i : ℕ} (hi : i < n * 256) : nth (Moulin.Proof.ntts v) i =
    ∑ e : Fin 256, psi ^ ((2 * (i % 256) + 1) * e.val) • nth v (256 * (i / 256) + e) := by
  rw [nth, dif_pos hi, ntts_at]
  refine sum_congr rfl fun e _ => ?_
  have := e.isLt
  rw [nth, dif_pos (show 256 * (i / 256) + e.val < n * 256 by omega)]
  exact congrArg (fun k => _ • v k) (Fin.ext (Nat.add_comm _ _))
theorem whole_slots (x : Moulin.Proof.Both Lin) (X : ℕ → Lin) (hx : ∀ j < 2816, MoulinUnaided.Layout.whole x j = X j) {i : ℕ} (hi : i < 2816) :
    MoulinUnaided.Layout.whole (MoulinUnaided.Layout.slots x) i = ∑ j ∈ range 2816, mat .Ntt i j • X j := by
  rw [ntt_row X hi]
  unfold MoulinUnaided.Layout.whole MoulinUnaided.Layout.slots at *
  by_cases lt : i < 1280
  · rw [if_pos lt, ntts_nth x.1 (by omega)]
    refine sum_congr rfl fun e _ => ?_
    have := e.isLt
    rw [← hx _ (by omega), if_pos (by omega)]
  · rw [if_neg lt, ntts_nth x.2 (by omega)]
    refine sum_congr rfl fun e _ => ?_
    have := e.isLt
    have e1 : (i - 1280) % 256 = i % 256 := by omega
    have e2 : 256 * ((i - 1280) / 256) + e.val = 256 * (i / 256) + e.val - 1280 := by omega
    rw [← hx _ (by omega), if_neg (by omega), e1, e2]
theorem turned_at {n : ℕ} (v : Vec n Lin) {i j : ℕ} (hi : i < n * 256) (hj : j < n * 256)
    (e : j = 256 * (i / 256) + 255 - i % 256) : nth (MoulinUnaided.Box.turned v) i = nth v j := by
  rw [nth, nth, dif_pos hi, dif_pos hj]
  refine congrArg v (Fin.ext ?_)
  show 256 - (i % 256 + 1) + 256 * (i / 256) = j
  omega
theorem whole_turned (x : Moulin.Proof.Both Lin) {i : ℕ} (hi : i < 2816) :
    MoulinUnaided.Layout.whole (MoulinUnaided.Box.turned x.1, MoulinUnaided.Box.turned x.2) i = MoulinUnaided.Layout.whole x (256 * (i / 256) + 256 - 1 - i % 256) := by
  unfold MoulinUnaided.Layout.whole
  by_cases lt : i < 1280
  · rw [if_pos lt, if_pos (by omega)]; exact turned_at x.1 (by omega) (by omega) (by omega)
  · rw [if_neg lt, if_neg (by omega)]; exact turned_at x.2 (by omega) (by omega) (by omega)
/-- The name of value i of m. -/
abbrev mName (i : ℕ) : Name := .mask (maskAt (.key (.ofNat _ (i / 3))) (i % 3))
theorem masks_at {i : ℕ} (hi : i < 2946) : masks.at i = atom (.cell (mName i)) := by
  have lt : i / 3 < 982 := by omega
  rw [MoulinUnaided.Box.KeyVec.at, nth, dif_pos lt, masks, MoulinUnaided.Layout.cell, mName, maskAt,
    show (Fin.ofNat 982 (i / 3)) = ⟨i / 3, lt⟩ from Fin.ext (Nat.mod_eq_of_lt lt)]
  exact congrArg (fun x => atom (.cell (.mask (.mask _ x)))) (Fin.ext (Nat.mod_eq_of_lt (by show i % 3 < 9; omega)).symm)
theorem whole_masks {i : ℕ} (hi : i < 2816) : MoulinUnaided.Layout.whole masks.s i = atom (.cell (mName i)) := by
  rw [← masks_at (by omega)]
  by_cases lt : i < 1280
  · rw [MoulinUnaided.Layout.whole, if_pos lt, nth, dif_pos lt]; rfl
  · rw [MoulinUnaided.Layout.whole, if_neg lt, nth, dif_pos (show i - 1280 < 6 * 256 by omega)]
    exact congrArg masks.at (by show 1280 + (i - 1280) = i; omega)
theorem copy_tied (σ : Fin 12) (x : Fin 2816) : V.tiedTo (.copy σ x) =
    ∑ j ∈ range 2816, mat .Ntt (256 * (x.val / 256) + 256 - 1 - x.val % 256) j • atom (.cell (mName j)) :=
  by
  rw [← whole_slots masks.s _ (fun _ => whole_masks) (by have := x.isLt; omega), ← whole_turned _ x.isLt, View.tiedTo,
    MoulinUnaided.Layout.slots]
theorem gram_masked (t : Tn) {i : ℕ} (hi : i < 128) : V.masked (.gate t) (3072 + i) = atom (.cell (mName (2816 + i))) := by
  rw [View.masked, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, nth, dif_pos hi,
    ← masks_at (by omega)]
  rfl
theorem nonce_masked (ha : a < 32) {i : ℕ} (hi : i < 2816) : V.masked (.gate (tn a)) (0 + i) =
    ∑ j ∈ range 2816, mat .Ntt i j • V.nx (.ofNat _ (a / 4)) (.ofNat _ (2816 * (a % 4) + j)) := by
  rw [Nat.zero_add, View.masked, if_pos hi]
  refine whole_slots _ _ (fun j hj => ?_) hi
  have : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  by_cases lt : j < 1280
  · rw [MoulinUnaided.Layout.whole, if_pos lt, nth, dif_pos lt]
    exact congrArg (V.nx _) (Fin.ext (by simp [tn]; omega))
  · rw [MoulinUnaided.Layout.whole, if_neg lt, nth, dif_pos (show j - 1280 < 6 * 256 by omega)]
    exact congrArg (V.nx _) (Fin.ext (by simp [tn]; omega))
/-- The product of mask i of the test row with its copy. -/
abbrev crossAt (V : View) (t : Tn) (i : ℕ) : Lin :=
  V.twins (.mask (.gate t) (.ofNat 3201 i)) (.copy (Tn.slot t) (.ofNat 2816 i)) (.cross t (.ofNat 2816 i))
theorem cross_masked (t : Tn) {i : ℕ} (hi : i < 256) : V.masked (.gate t) (2816 + i) =
    ∑ b ∈ range 11, (if b < 5 then (V.r.sc1 : Fp) else V.r.sc2) • crossAt V t (256 * b + i) := by
  rw [View.masked, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, nth, dif_pos hi, View.cross, MoulinUnaided.Layout.paired,
    show 11 = 5 + 6 from rfl, Finset.sum_range_add, Finset.sum_range, Finset.sum_range]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_sum]
  refine congrArg₂ _ (sum_congr rfl fun b _ => ?_) (sum_congr rfl fun b _ => ?_)
  · rw [if_pos b.isLt]
    exact congrArg (_ • crossAt V t ·) (show i + 256 * b.val = 256 * b.val + i by omega)
  · rw [if_neg (by omega)]
    exact congrArg (_ • crossAt V t ·) (show 1280 + (i + 256 * b.val) = 256 * (5 + b.val) + i by omega)
theorem cover_masked (t : Tn) {i : ℕ} (hi : i < 426) : V.masked (.cover t (.ofNat _ (3 + i))) 0 =
    ∑ b ∈ range 3, ((extW (4 + i : ℕ) (.ofNat 3 b) : ℤ) : Fp) • atom (.cell (.mask (maskAt (.cover t (.ofNat _ b)) 0))) := by
  obtain ⟨w0, w1, w2⟩ := extW_cast (4 + i)
  have u0 : univ.erase (0 : Fin 3) = {1, 2} := by decide
  have u1 : univ.erase (1 : Fin 3) = {0, 2} := by decide
  have u2 : univ.erase (2 : Fin 3) = {0, 1} := by decide
  have x : MoulinUnaided.Box.spot (Fin.ofNat 429 (3 + i)).val = ((4 + i : ℕ) : Fp) :=
    congrArg Nat.cast (by show (3 + i) % 429 + 1 = 4 + i; omega)
  have h2 := two_ne
  rw [View.masked, x, MoulinUnaided.Box.ext, Fin.sum_univ_three, u0, u1, u2, sum_range_succ, sum_range_succ, sum_range_one]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ rfl) (congrArg₂ _ ?_ rfl)) (congrArg₂ _ ?_ rfl)
  · refine Eq.trans ?_ w0.symm
    rw [prod_pair (by decide)]; simp only [MoulinUnaided.Box.spot, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; field_simp
  · refine Eq.trans ?_ w1.symm
    rw [prod_pair (by decide)]; simp only [MoulinUnaided.Box.spot, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  · refine Eq.trans ?_ w2.symm
    rw [prod_pair (by decide)]; simp only [MoulinUnaided.Box.spot, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; field_simp

/-! ## The tests -/
theorem tn_onto {t : Tn} (h : (Kind.batch nb).Block t.1) : ∃ a < 4 * nb, tn a = t := by
  obtain ⟨_, e, lt⟩ := h
  cases e
  exact ⟨Tn.no t, by have := t.2.isLt; unfold Tn.no; omega, Ord.tn_of t⟩
/-- The squares that block b and attempt a read. -/
def BlockSq (V : View) (b : ℕ) : Prop := ∀ g, Sq (V.sq (.sg (.ofNat _ b) g)) ∧ (∀ j, Sq (V.sq (.e (.ofNat _ b) g j))) ∧
  ∀ j, Sq (V.sq (.lc (.ofNat _ b) g j))
def NoiseSq (V : View) (a : ℕ) : Prop := (∀ u < 14, ∀ e j, Sq (V.sq (.bit (numOf a u) e j))) ∧ ∀ j, Sq (V.sq (.nb (tn a) j))
theorem squares_iff (hV : V.k = .batch nb) (h8 : nb ≤ 8) : V.Squares ↔ (∀ b < nb, BlockSq V b) ∧ ∀ a < 4 * nb, NoiseSq V a := by
  have blk {b : ℕ} (hb : b < nb) : V.k.Block (.ofNat _ b) := ⟨nb, hV, (Nat.mod_le _ _).trans_lt hb⟩
  constructor
  · refine fun h => ⟨fun b hb g => ⟨h _ (blk hb), fun j => h _ (blk hb), fun j => h _ (blk hb)⟩, fun a ha => ?_⟩
    have t : V.k.Block (tn a).1 := hV ▸ Ord.tn_block h8 ha
    refine ⟨fun u _ e j => h _ ?_, fun j => h _ t⟩
    show (numOf a u).Uses V.k
    unfold numOf
    split_ifs <;> exact t
  · rintro ⟨hb, hn⟩ s hs
    have one {b : Fin 8} (h : V.k.Block b) : BlockSq V b := by
      obtain ⟨_, e, lt⟩ := h
      rw [hV] at e; cases e; exact hb b lt
    rw [hV] at hs
    cases s with
    | qm => cases hs
    | e b g j => simpa only [Ord.ofNat_val, Sq] using (one (hV ▸ hs) g).2.1 j
    | lc b g j => simpa only [Ord.ofNat_val, Sq] using (one (hV ▸ hs) g).2.2 j
    | sg b g => simpa only [Ord.ofNat_val, Sq] using (one (hV ▸ hs) g).1
    | nb t j => obtain ⟨a, ha, rfl⟩ := tn_onto hs; exact (hn a ha).2 j
    | bit x e j =>
      have key : ∃ a < 4 * nb, ∃ u < 14, numOf a u = x := by
        rcases x with ⟨t, u⟩ | ⟨t, u⟩ | u
        · obtain ⟨a, ha, rfl⟩ := tn_onto hs
          exact ⟨a, ha, u, by omega, by rw [numOf, if_pos u.isLt, Ord.ofNat_val]⟩
        · obtain ⟨a, ha, rfl⟩ := tn_onto hs
          exact ⟨a, ha, 12 + u, by omega, by rw [numOf, if_neg (by omega), Nat.add_sub_cancel_left, Ord.ofNat_val]⟩
        · cases hs
      obtain ⟨a, ha, u, hu, rfl⟩ := key
      exact (hn a ha).1 u hu e j
theorem goods_iff (hV : V.k = .batch nb) (h8 : nb ≤ 8) :
    V.Goods ↔ ∀ a < 4 * nb, ∀ j, V.sh (.good (.try (tn a) j)) = 0 ∨ V.sh (.good (.try (tn a) j)) = 1 := by
  refine ⟨fun h a ha j => h.1 _ (hV ▸ Ord.tn_block h8 ha), fun h => ⟨fun x hx => ?_, fun e => by rw [hV] at e; cases e⟩⟩
  rw [hV] at hx
  rcases x with ⟨t, j⟩ | u
  · obtain ⟨a, ha, rfl⟩ := tn_onto hx; exact h a ha j
  · cases hx
end Refine.MoulinUnaided.Prog.Bat
