import Refine.MoulinHelped.Proof.Prepare.Program
import Refine.MoulinHelped.Proof.Rounding.Base
import Refine.MoulinHelped.Proof.Rounding.Math
open Refine.Moulin Moulin.Proof MoulinHelped
/-! # Rounding and subset sums -/
noncomputable section
namespace Refine.Helped.Audit
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinHelped.Task G}

theorem lifted_spec {c : params.Params} {k : Moulin.Proof.Class} (hc : ClassReads c k) (x : field.Fp) {v : Moulin.Fp} (hx : IsP x v) (g : Usize)
    {β : Type} (go : field.Fp → Result β) (P : β → Prop) (h : ∀ y, IsP y (v * liftAt k.row g.val) → go y ⦃ P ⦄) :
    (do let i ← params.Params.lift c g; let f1 ← field.Fp.reduce i; let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul x f1; go f2) ⦃ P ⦄ :=
  spec_bind (lift_reads hc g) fun i ei => spec_bind (fpLaws.reduce i) fun f ef => spec_bind (fpLaws.mul x f hx.1 ef.1) fun y ey =>
    h y ⟨ey.1, by rw [ey.2, hx.2, ef.2, ei]; rfl⟩
/-- The rounded values of one candidate. -/
theorem rounded_spec {c : params.Params} {k : Moulin.Proof.Class} (hc : ClassReads c k) {x : Slice field.Fp} {d : Slice I64} {f e}
    (hx : Tab IsP x.val 2816 f) (hd : Tab IsZ d.val 2816 e) (he : ∀ g < 2816, |e g| < 2 ^ 62) :
    rounding.rounded c x d ⦃ y => Tab IsQ (show alloc.vec.Vec field.Fq from y).val 2816 (roundedAt k.row f e) ⦄ := by
  unfold rounding.rounded rounding.rounded_loop
  have co := coordinates_val
  step with alloc.vec.from_elem_spec field.Fq.Insts.CoreCloneClone field.Fq.ZERO dist.COORDINATES rfl as ⟨v, ev, lv⟩
  erw [secret_new, bind_tc_ok]
  refine index_loop _ (fun p (y : alloc.vec.Vec field.Fq) => y.val.length = 2816 ∧ ∀ i (h : i < y.val.length), i < p → IsQ y.val[i] (roundedAt k.row f e i))
    _ _ _ _ (by simp) ⟨by scalar_tac, fun _ _ h => absurd h (by simp)⟩ ?_ ?_
  · rintro p it it' y hp n ⟨l, J⟩
    rw [co] at hp
    simp only [rounding.rounded_loop.body, n, bind_tc_ok]
    refine spec_bind (tab_slice x p hx hp) fun a ha => lifted_spec hc a ha p _ _ fun b hb => spec_bind (tab_slice d p hd hp) fun z hz => ?_
    have cz : (IScalar.cast .I128 z).val = e p.val := by
      rw [← hz]; simpa only [Std.lift, spec_ok] using IScalar.cast_inBounds_spec .I128 z (by scalar_tac)
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (spread_spec b _ hb.1 (cz ▸ he _ hp)) fun w hw => ?_
    erw [secret_deref_mut, bind_tc_ok]
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by simp [eb, l], fun i hi h => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · subst_vars; exact ⟨hw.1, hw.2.trans (by rw [cz, show fpOf b = _ from hb.2]; rfl)⟩
    · exact J i _ (by omega)
  · rintro it it' y n ⟨l, J⟩
    simp only [rounding.rounded_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun i hi => J i hi (by omega)⟩
theorem less_spec (out : alloc.vec.Vec field.Fq) {r m : Slice field.Fq} {w : field.Fq} {n f a b v} (ho : Tab IsQ out.val n f) (hn : n < 2 ^ 24)
    (hr : Tab IsQ r.val 2816 a) (hw : IsQ w v) (hm : Tab IsQ m.val 2816 b) (e : ∀ g < 2816, f (n + g) = a g - v * b g) :
    rounding.less out r w m ⦃ y => Tab IsQ (show alloc.vec.Vec field.Fq from y).val (n + 2816) f ⦄ := by
  unfold rounding.less rounding.less_loop
  have co := coordinates_val
  refine index_loop _ (fun p (y : alloc.vec.Vec field.Fq) => Tab IsQ y.val (n + p) f) _ _ _ _ (by simp) ho ?_ ?_
  · intro p it it' y hp k J
    rw [co] at hp
    simp only [rounding.less_loop.body, k, bind_tc_ok]
    refine spec_bind (tab_slice r p hr hp) fun x hx => spec_bind (tab_slice m p hm hp) fun z hz =>
      spec_bind (fqLaws.mul w z hw.1 hz.1) fun u hu => spec_bind (fqLaws.sub x u hx.1 hu.1) fun s hs =>
      spec_bind (secret_push _ y s (by rw [J.1]; scalar_tac)) fun y' ey => (spec_ok _).2 ⟨_, rfl, ?_⟩
    exact ey ▸ J.push ⟨hs.1, by rw [hs.2, hu.2, hx.2, hw.2, hz.2, e _ hp]⟩
  · intro it it' y k J
    simp only [rounding.less_loop.body, k, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, co ▸ J⟩

theorem masked (x y : U64) (b : U8) (i : ℕ) (hy : y.val = (b.val >>> i) % 2) :
    (x &&& core.num.U64.wrapping_sub 0#u64 y).val = if b.val.testBit i then x.val else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, ← hy]
  have : y = 0#u64 ∨ y = 1#u64 := by
    have : y.val = 0 ∨ y.val = 1 := by omega
    exact this.imp (fun h => UScalar.eq_of_val_eq h) fun h => UScalar.eq_of_val_eq h
  rcases this with rfl | rfl
  · rw [UScalar.val_and, show (core.num.U64.wrapping_sub 0#u64 0#u64).val = 0 by decide]; simp
  · rw [UScalar.val_and, show (core.num.U64.wrapping_sub 0#u64 1#u64).val = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (a := x.val) x.bv.isLt]; simp
/-- One value is added to the rows that hold it. -/
theorem add_rows (rows : alloc.vec.Vec U8) (sums : alloc.vec.Vec U64) (w n : Usize) (x : U64) {K : ℕ} {s : ℕ → ℕ} {bit : ℕ → Bool}
    (hK : K ≤ 32) (hl : rows.val.length = 40 * 352 * K) (hw : w.val = 352 * K) (hn : n.val < 2816 * K)
    (hb : ∀ g < 40, bit g = ((bytes rows.val).getD (352 * K * g + n.val / 8) 0).val.testBit (n.val % 8))
    (hs : Tab (fun (y : U64) v => y.val = v) sums.val 40 s) (small : ∀ g < 40, s g + x.val < 2 ^ 64) :
    rounding.Audit.sums_loop0_loop0 ⟨0#usize, rounding.ROWS⟩ rows sums w n x ⦃ r =>
      Tab (fun (y : U64) v => y.val = v) (show alloc.vec.Vec U64 from r).val 40 fun g => s g + if bit g then x.val else 0 ⦄ := by
  unfold rounding.Audit.sums_loop0_loop0
  have r40 := rows_val
  refine index_loop _ (fun p (y : alloc.vec.Vec U64) => Tab (fun (y : U64) v => y.val = v) y.val 40
    fun g => s g + if g < p ∧ bit g then x.val else 0) _ _ _ _ (by simp) (hs.congr (by simp)) ?_ ?_
  · intro p it it' y hp k J
    rw [r40] at hp
    have := J.1
    have m : w.val * p.val ≤ 352 * K * 39 := hw ▸ Nat.mul_le_mul_left _ (by omega)
    simp only [rounding.Audit.sums_loop0_loop0.body, k, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨b, eb⟩
    step as ⟨i4, e4⟩
    step as ⟨a, ea, _⟩
    simp only [Std.lift, bind_tc_ok]
    erw [secret_deref, bind_tc_ok]
    refine spec_bind (tab_vec y p J hp) fun z hz => ?_
    erw [secret_deref_mut, bind_tc_ok]
    step as ⟨_, back, _, ek⟩
    refine ⟨_, rfl, ?_⟩
    rw [ek, alloc.vec.Vec.set_val_eq]
    refine J.set ?_ fun j _ c => by simp only [show j < p.val + 1 ↔ j < p.val by omega]
    have mk := masked x (UScalar.cast .U64 (a &&& 1#u8)) b i4.val (by
      rw [UScalar.cast_val_eq, UScalar.val_and, ea]
      show (_ &&& 2 ^ 1 - 1) % 2 ^ 64 = _
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega)
    have tb : bit p.val = b.val.testBit i4.val := by
      rw [hb _ hp, ← hw, ← ei, ← e1, ← e2, ← e4, List.getD_eq_getElem _ _ (by simp; omega), eb]; simp [bytes]
    have := small _ hp
    rw [core.num.U64.wrapping_add_val_eq, mk, hz, ← tb]
    simp only [lt_irrefl, false_and, if_false, Nat.lt_succ_self, true_and, add_zero]
    exact Nat.mod_eq_of_lt (by simp only [UScalar.size, UScalarTy.numBits]; split <;> omega)
  · intro it it' y k J
    simp only [rounding.Audit.sums_loop0_loop0.body, k, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun g hg => by simp [r40, hg]⟩
/-- The subset sums over the candidates that stand at places. -/
theorem sums_spec {F : Type} {I : field.Scalar F} {m : ℕ} [NeZero m] (L : Laws I m) (hm : m ≤ 2 ^ 44) {a : rounding.Audit} {r : Broadcast G}
    (ha : AuditIs a t r) (hK : t.audits ≤ 32) {all : Slice F} {places : Slice Usize} {n f} (h : Tab (Is L) all.val n f) {pl : ℕ → ℕ}
    (hp : Tab (fun (x : Usize) v => x.val = v) places.val t.audits pl) (hn : ∀ k < t.audits, 2816 * (pl k + 1) ≤ n) :
    rounding.Audit.sums I a all places ⦃ v => Tab (Is L) (show alloc.vec.Vec F from v).val 40
      fun g => onRow t.audits r.rows g fun j => f (2816 * pl (j / 2816) + j % 2816) ⦄ := by
  unfold rounding.Audit.sums
  have r40 := rows_val; have co := coordinates_val; have ls := ha.size; have lp := hp.1; have la := h.1; have := all.property
  step as ⟨v, ev, lv⟩
  erw [secret_new, bind_tc_ok]
  step as ⟨w, ew⟩
  have ew : w.val = 352 * t.audits := by rw [ew, r40]; simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ls]; omega
  step as ⟨c, ec⟩
  have ec : c.val = 2816 * t.audits := by scalar_tac
  set u : ℕ → ℕ := fun j => (f (2816 * pl (j / 2816) + j % 2816)).val
  have bound (g p) : ∑ j ∈ range p with r.rows g j, u j ≤ p * 2 ^ 44 :=
    (sum_le_card_nsmul _ _ (2 ^ 44) fun j _ => ((ZMod.val_lt _).trans_le hm).le).trans
      (Nat.mul_le_mul_right _ ((card_filter_le ..).trans (by simp)))
  have first : rounding.Audit.sums_loop0 I ⟨0#usize, c⟩ a.rows all places v w ⦃ s => Tab (fun (y : U64) v => y.val = v)
      (show alloc.vec.Vec U64 from s).val 40 fun g => ∑ j ∈ range (2816 * t.audits) with r.rows g j, u j ⦄ := by
    unfold rounding.Audit.sums_loop0
    refine index_loop _ (fun p (y : alloc.vec.Vec U64) => Tab (fun (y : U64) v => y.val = v) y.val 40
      fun g => ∑ j ∈ range p with r.rows g j, u j) _ _ _ _ (by simp) (by rw [ev, r40]; exact Tab.replicate (by simp)) ?_ ?_
    · intro p it it' y hp' k J
      rw [ec] at hp'
      simp only [rounding.Audit.sums_loop0.body, k, bind_tc_ok]
      step as ⟨i, ei⟩
      rw [co] at ei
      refine spec_bind (tab_slice places i hp (by omega)) fun x hx => ?_
      have := hn i.val (by omega)
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      rw [co] at e2 e3
      refine spec_bind (tab_slice all i4 h (by omega)) fun z hz => spec_bind (L.value z hz.1) fun y' ey => ?_
      have ey : y'.val = u p.val := by rw [ey, hz.2, e4, e2, e3, hx, ei]
      refine spec_bind (add_rows a.rows y w p y' hK ls ew hp' (bit := (r.rows · p.val)) (fun g hg => ha.rows g hg _ hp') J fun g _ => ?_)
        fun s hs => (spec_ok _).2 ⟨_, rfl, hs.congr fun g _ => ?_⟩
      · have := bound g p.val; have : u p.val < 2 ^ 44 := (ZMod.val_lt _).trans_le hm; omega
      · rw [sum_filter, sum_filter, sum_range_succ, ey]
    · intro it it' y k J
      simp only [rounding.Audit.sums_loop0.body, k, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ec ▸ J⟩
  refine spec_bind first fun s hs => ?_
  erw [secret_new, bind_tc_ok]
  unfold rounding.Audit.sums_loop1
  refine index_loop _ (fun p (y : alloc.vec.Vec F) => Tab (Is L) y.val p fun g => onRow t.audits r.rows g fun j => f (2816 * pl (j / 2816) + j % 2816))
    _ _ _ _ (by simp) (Tab.nil _) ?_ ?_
  · intro p it it' y hp' k J
    rw [r40] at hp'
    simp only [rounding.Audit.sums_loop1.body, k, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (tab_vec s p hs hp') fun x hx => spec_bind (L.reduce x) fun z hz =>
      spec_bind (secret_push _ y z (by rw [J.1]; scalar_tac)) fun y' ey => (spec_ok _).2 ⟨_, rfl, ey ▸ J.push ⟨hz.1, ?_⟩⟩
    rw [hz.2, hx, onRow, Nat.cast_sum]
    exact sum_congr rfl fun j _ => ZMod.natCast_zmod_val _
  · intro it it' y k J
    simp only [rounding.Audit.sums_loop1.body, k, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r40 ▸ J⟩
theorem audited_tab {a : rounding.Audit} {r : Broadcast G} (ha : AuditIs a t r) :
    Tab (fun (x : Usize) v => x.val = v) a.audited.val t.audits fun k => (r.audited.sort (· ≤ ·)).getD k 0 := by
  have l : a.audited.val.length = t.audits := by simpa [nats, ha.card.1] using congrArg List.length ha.audited
  exact ⟨l, fun i hi => by dsimp only; rw [← ha.audited, List.getD_eq_getElem _ _ (by simpa [nats] using hi)]; simp [nats]⟩
theorem audited_lt {a : rounding.Audit} {r : Broadcast G} (ha : AuditIs a t r) {k : ℕ} (hk : k < t.audits) :
    (r.audited.sort (· ≤ ·)).getD k 0 < t.candidates := by
  rw [List.getD_eq_getElem _ _ (by simpa [ha.card.1] using hk)]
  exact mem_range.1 (ha.card.2 ((mem_sort _).1 (List.getElem_mem _)))
end Refine.Helped.Audit
