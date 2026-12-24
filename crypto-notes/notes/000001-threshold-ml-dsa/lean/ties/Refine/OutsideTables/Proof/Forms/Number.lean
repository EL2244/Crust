import Refine.OutsideTables.Proof.Values.Vectors
import Refine.OutsideTables.Statement.Forms
import Refine.Frazil.Proof.Profile
import Common.Tools.RingConj
/-! # T(c), and the product with the challenge -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open Finset
open _root_.MoulinCores (Chal)

theorem ints_at {n : ℕ} {l : List I64} {c : Fin n → ℤ} (h : IntsAre l c) (i : Fin n) : (l[i.val]!).val = c i := by
  have hl : i.val < l.length := h.length ▸ i.isLt
  have := congrArg (·[i.val]?) h
  simp only [ints, List.getElem?_map, List.getElem?_ofFn, i.isLt, dif_pos, List.getElem?_eq_getElem hl, Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos l i.val hl]; exact this
theorem twice_le {c : Chal} (h1 : ∀ i, |c i| ≤ 1) (h : ∑ i, |c i| ≤ 49) (k : Fin 256) :
    |Common.Negacyclic.mul c (Common.Negacyclic.conj c) k| ≤ 49 := by
  rw [Common.Negacyclic.mul_comm', Common.Negacyclic.mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun e _ => ?_).trans h)
  have b : |Common.Negacyclic.conj c (k - e)| ≤ 1 := by unfold Common.Negacyclic.conj; split <;> simp [h1]
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  split <;> simpa using b
/-- The weight of term i of T(c). -/
def weightOf (r : moulin_core.pick.Pick) (i : ℕ) : ℤ :=
  if i < 256 then (r.c.val[i]!).val else (r.cc.val[i - 256]!).val * if i = 256 then 1 else 2
theorem weights_le {r x} (hr : Picked r x) : (∀ i < 256, |(r.cc.val[i]!).val| ≤ 49) ∧ ∑ i ∈ range 384, (weightOf r i).natAbs ≤ 49 + 128 * 98 := by
  obtain ⟨⟨-, -, -, hc, hcc⟩, -, h1, h49⟩ := hr
  have cc49 : ∀ i < 256, |(r.cc.val[i]!).val| ≤ 49 := fun i hi => by rw [ints_at hcc ⟨i, hi⟩]; exact twice_le h1 h49 _
  refine ⟨cc49, ?_⟩
  rw [show 384 = 256 + 128 from rfl, sum_range_add]
  refine add_le_add ?_ ((sum_le_card_nsmul _ _ 98 fun i hi => ?_).trans (by simp))
  · rw [sum_range]
    have : ((∑ i : Fin 256, (weightOf r i.val).natAbs : ℕ) : ℤ) ≤ 49 := by
      push_cast; exact (sum_congr rfl fun i _ => by rw [weightOf, if_pos i.isLt, ints_at hc i]).trans_le h49
    exact_mod_cast this
  · have := abs_le.1 (cc49 i (by have := mem_range.1 hi; omega))
    rw [weightOf, if_neg (by omega), Nat.add_sub_cancel_left]; split <;> omega
theorem number_at (W : Words64) {r x} (hr : Picked r x) (u g : Slice U64) (a w : Usize) {û ĝ : ℕ → Fp} {n m} (hu : Holds n u.val û) (hg : Holds m g.val ĝ)
    (ha : a.val < w.val) (hw : w.val ≤ 4) (hn : 256 * w.val ≤ n) (hm : 128 * w.val ≤ m) :
    forms.number r u g (a, w) ⦃ z => IsP z (tested x.pick.c û ĝ w.val a.val) ⦄ := by
  have M := umax W; obtain ⟨cc49, top⟩ := weights_le hr
  have hu := holdsP.1 hu; have hg := holdsP.1 hg; have lu := hu.1; have lg := hg.1
  let v (i : ℕ) : Fp := if i < 256 then û (w.val * i + a.val) else ĝ (w.val * (i - 256) + a.val)
  unfold forms.number forms.number_loop
  step as ⟨e, ee⟩
  · simp; omega
  have ee : e.val = 384 := by simpa using ee
  refine spec_bind (index_loop _ (fun k (s : U64) => s.val ≤ (∑ i ∈ range k, (weightOf r i).natAbs) * P ∧ (s.val : Fp) = ∑ i ∈ range k, (weightOf r i : Fp) * v i)
    (fun s : U64 => (s.val : Fp) = ∑ i ∈ range 384, (weightOf r i : Fp) * v i) _ _ _ (by simp) (by simp) ?_ ?_) fun s hs => ?_
  · rintro i it it' s hi en ⟨h1, h2⟩
    rw [ee] at hi
    have mono : ∑ j ∈ range (i.val + 1), (weightOf r j).natAbs ≤ ∑ j ∈ range 384, (weightOf r j).natAbs := sum_le_sum_of_subset (range_subset_range.2 hi)
    have room := Nat.mul_le_mul_right P (mono.trans top)
    rw [sum_range_succ, Nat.add_mul] at room
    simp only [forms.number_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Pₘ := fun y : Span × U64 × I64 => y.1 = it' ∧ IsP y.2.1 (v i.val) ∧ y.2.2.val = weightOf r i.val) ?_ ?_
    · split <;> rename_i c
      · have c : i.val < 256 := by scalar_tac
        have := Nat.mul_le_mul_left w.val (show i.val + 1 ≤ 256 from c)
        rw [Nat.mul_succ] at this
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨y, ey⟩
        step as ⟨b, eb⟩
        refine ⟨?_, by rw [weightOf, if_pos c, eb, getElem!_pos]⟩
        simp only [v, if_pos c, ← e1, ← e2, ey]; exact hu.2 _ _
      · have c : ¬ i.val < 256 := by scalar_tac
        have := Nat.mul_le_mul_left w.val (show i.val - 256 + 1 ≤ 128 by omega)
        rw [Nat.mul_succ] at this
        step as ⟨i0, e0⟩
        rw [← e0] at this
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨y, ey⟩
        step as ⟨i3, e3⟩
        step as ⟨b, eb⟩
        have bb := abs_le.1 (cc49 i3.val (by omega))
        rw [getElem!_pos r.cc.val i3.val (by simp; omega), ← eb] at bb
        refine spec_bind (Pₘ := fun t : I64 => t.val = if i.val = 256 then 1 else 2) ?_ fun t et => ?_
        · split
          · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
          · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; rfl)
        have : t.val = 1 ∨ t.val = 2 := by rw [et]; split <;> simp
        step as ⟨z, ez⟩
        refine ⟨?_, by rw [weightOf, if_neg c, ez, et, eb, ← e3, getElem!_pos]⟩
        simp only [v, if_neg c, ← e0, ← e1, ← e2, ey]; exact hg.2 _ _
    rintro ⟨_, y, b⟩ ⟨rfl, hy, hb⟩
    dsimp only at hy hb
    simp only [uncurry_apply_pair]
    refine spec_bind (Pₘ := fun t : U64 => t.val ≤ P ∧ (t.val : Fp) * (b.val.natAbs : ℕ) = (b.val : Fp) * v i.val) ?_ fun t ⟨t1, t2⟩ => ?_
    · have lt := hy.1
      split <;> rename_i c
      · have neg : b.val < 0 := by scalar_tac
        step as ⟨q, eq⟩
        have ev : (core.num.U64.wrapping_sub q y).val = P - y.val := by
          have := P_eq
          simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, Refine.Mldsa.size64, eq]; omega
        refine ⟨by omega, ?_⟩
        rw [ev, Nat.cast_sub lt.le, ZMod.natCast_self, ← Int.cast_natCast (R := Fp) (Int.natAbs _), Int.ofNat_natAbs_of_nonpos neg.le, ← hy.2, resP]
        push_cast; ring
      · have pos : 0 ≤ b.val := by scalar_tac
        refine (spec_ok _).2 ⟨lt.le, ?_⟩
        rw [← Int.cast_natCast (R := Fp) (Int.natAbs _), Int.natAbs_of_nonneg pos, mul_comm, ← hy.2, resP]
    have ab : (⟨BitVec.ofNat 64 b.val.natAbs⟩ : U64).val = b.val.natAbs := by
      show (BitVec.ofNat 64 _).toNat = _
      have := b.hBounds
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simp only [IScalarTy.numBits] at this; omega)
    simp only [core.num.I64.unsigned_abs, lift, bind_tc_ok, spec_ok]
    have le : t.val * b.val.natAbs ≤ b.val.natAbs * P := by rw [mul_comm]; exact Nat.mul_le_mul_left _ t1
    have es : (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul t ⟨BitVec.ofNat 64 b.val.natAbs⟩)).val = s.val + t.val * b.val.natAbs := by
      have := P_eq
      simp only [core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, core.num.U64.wrapping_mul, UScalar.wrapping_mul_val_eq, ab,
        Refine.Mldsa.size64]
      rw [← hb] at room
      omega
    refine ⟨_, rfl, ?_⟩
    rw [es, sum_range_succ, sum_range_succ, Nat.add_mul, ← hb]
    exact ⟨by omega, by push_cast; rw [h2, ← t2]⟩
  · rintro it it' s en h
    simp only [forms.number_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ee ▸ h.2⟩
  simp only [lift, bind_tc_ok]
  have hs' := s.hBounds
  refine spec_mono (reduceP _ (by rw [U64.cast_U128_val_eq]; simp only [UScalarTy.numBits] at hs'; omega)) fun z hz => ?_
  rw [U64.cast_U128_val_eq, hs, show 384 = 256 + 128 from rfl, sum_range_add, sum_range, sum_range] at hz
  obtain ⟨⟨-, -, -, hc, hcc⟩, -⟩ := hr
  refine ⟨hz.1, hz.2.trans (congrArg₂ (· + ·) ?_ ?_).symm⟩
  · exact sum_congr rfl fun i _ => by simp only [weightOf, v, if_pos i.isLt, ints_at hc i]
  · refine sum_congr rfl fun i _ => ?_
    simp only [weightOf, v, if_neg (show ¬ 256 + i.val < 256 by omega), Nat.add_sub_cancel_left, MoulinTables.Two.weight]
    rw [show (r.cc.val[i.val]!).val = _ from ints_at hcc (i.castLE (by norm_num)), mul_comm _ (ite _ _ _)]
    simp only [Fin.ext_iff, Fin.val_zero, Nat.add_eq_left]

/-- The part of c s₁ from coefficient k of c. -/
def turned (c : ℕ → ℤ) (s : ℕ → Fq) (k i : ℕ) : Fq := (if k ≤ i % 256 then (c k : Fq) else -c k) * s ((i + 256 - k) % 256 + i / 256 * 256)
theorem scaledBy_eq (c : Chal) (c' : ℕ → ℤ) (hc : ∀ k : Fin 256, c' k = c k) (s : ℕ → Fq) {i : ℕ} (hi : i < 1280) :
    scaledBy c s i = ∑ k ∈ range 256, turned c' s k i := by
  rw [scaledBy, dif_pos hi, Common.scale, Common.Negacyclic.ringMul_eq, Common.Negacyclic.mul_comm', Common.Negacyclic.mul, sum_range]
  refine sum_congr rfl fun k _ => ?_
  have e : (finProdFinEquiv ((⟨i, hi⟩ : Fin (5 * 256)).divNat, (⟨i, hi⟩ : Fin (5 * 256)).modNat - k)).val = (i + 256 - k) % 256 + i / 256 * 256 := by
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.sub_def, Fin.coe_modNat, Fin.coe_divNat]; omega
  simp only [turned, Common.Negacyclic.elt, e, hc, Fin.le_def, Fin.coe_modNat]
  split <;> ring
theorem respond_at (W : Words64) {r x} (hr : Picked r x) (s z : Slice U32) {s₁ v} (hs : Holds 1280 s.val s₁) (hz : Holds 1280 z.val v) :
    forms.respond r s z ⦃ y => Holds 1280 y.val (v + scaledBy x.pick.c s₁) ⦄ := by
  have M := umax W
  obtain ⟨⟨-, -, -, hc, -⟩, -, h1, -⟩ := hr
  let c (k : ℕ) : ℤ := (r.c.val[k]!).val
  have hs := holdsQ.1 hs; have ls := hs.1
  unfold forms.respond forms.respond_loop0
  refine index_loop _ (fun k (y : Slice U32) => Each IsQ 1280 y.val fun i => v i + ∑ k ∈ range k, turned c s₁ k i) _ _ _ _ (by simp)
    (by simpa using holdsQ.1 hz) ?_ ?_
  · intro k it it' y hk e hI
    have hk : k.val < 256 := by simpa using hk
    simp only [forms.respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair, forms.respond_loop0_loop0]
    step as ⟨b, eb⟩
    have cb : c k.val = b.val := by simp only [c]; rw [eb, getElem!_pos]
    have sm : |b.val| ≤ 1 := by rw [← cb]; simpa only [c, ints_at hc ⟨_, hk⟩] using h1 ⟨_, hk⟩
    refine spec_bind (Pₘ := fun n : Usize => n.val = if b.val = 0 then 0 else 1280) ?_ fun n en => ?_
    · split
      · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; rfl)
      · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)]; simpa using hI.1)
    refine spec_bind (write_loop (ρ := IsQ) (fun y : Slice U32 => y.val) (fun _ _ => True) 0 _ (fun i => v i + ∑ k ∈ range (k.val + 1), turned c s₁ k i) _
      (fun y : Slice U32 => Each IsQ 1280 y.val fun i => v i + ∑ k ∈ range (k.val + 1), turned c s₁ k i) _ _ (by rw [en]; split <;> simp) hI trivial ?_ ?_)
      fun y h => (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro i jt jt' y hi hb en' - ly hy
      simp only [Nat.zero_add] at hi hy ⊢
      have nz : b.val ≠ 0 := fun c => by rw [en, if_pos c] at hb; omega
      simp only [forms.respond_loop0_loop0.body, en', bind_tc_ok, uncurry_apply_pair]
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨f, ef⟩
      step as ⟨i6, e6⟩
      step as ⟨b', eb'⟩
      have ef : f.val = (i.val + 256 - k.val) % 256 + i.val / 256 * 256 := by omega
      have hf := hs.2 f.val (by omega)
      refine spec_bind (Pₘ := fun t => IsQ t (v i.val + ∑ k ∈ range (k.val + 1), turned c s₁ k i.val)) ?_ fun t ht => ?_
      · rw [sum_range_succ, ← add_assoc, turned, cb, ← ef, ← e6]
        have two : b.val = 1 ∨ b.val = -1 := by have := abs_le.1 sm; omega
        rw [← eb] at eb'; subst eb'
        split <;> rename_i d
        · step as ⟨t, et⟩
          step as ⟨u, eu⟩
          refine spec_mono (addQ_spec t u (et ▸ hy) (eu ▸ hf)) fun _ a => ?_
          rcases two with g | g
          · rwa [if_pos (by scalar_tac), g, Int.cast_one, one_mul]
          · rw [if_neg (by scalar_tac), g]; simpa using a
        · step as ⟨t, et⟩
          step as ⟨u, eu⟩
          refine spec_mono (subQ_spec t u (et ▸ hy) (eu ▸ hf)) fun _ a => ?_
          rcases two with g | g
          · rw [if_neg (by scalar_tac), g]; simpa [sub_eq_add_neg] using a
          · rw [if_pos (by scalar_tac), g]; simpa [sub_eq_add_neg] using a
      step as ⟨y', ey⟩
      exact ⟨y', t, rfl, by simp [ey], ht⟩
    · rintro jt jt' y en' - hy
      simp only [forms.respond_loop0_loop0.body, en', bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, hy.congr fun i hi => ?_⟩
      unfold patch
      split
      · rfl
      · have : b.val = 0 := by by_contra c; rw [if_neg c] at en; omega
        simp [sum_range_succ, turned, cb, this]
  · intro it it' y e hI
    simp only [forms.respond_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holdsQ.2 (hI.congr fun i hi => by rw [Pi.add_apply, scaledBy_eq _ c (ints_at hc) _ hi]; rfl)⟩

end Refine.OutsideTables.Proof
