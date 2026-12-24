import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Fips.Out
open Common Refine.Moulin.Fips
/-! # Rounding and hints (Algorithms 35, 36 and 40) -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core
variable {n : ℕ}

theorem hcast_small {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 62) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
theorem split_spec {r : U32} {x : Fq} (h : r.val = x.val) (m : I64) (h0 : 0 < m.val) (h1 : m.val ≤ 1000000) :
    fips.split r m ⦃ p => p.2.val = modpm x.val m.val ∧ p.1.val = (x.val - modpm x.val m.val) / m.val ⦄ := by
  have hx : x.val < 8380417 := x.val_lt
  have hm := Int.emod_nonneg (x.val : ℤ) h0.ne'
  have hm' := Int.emod_lt_of_pos (x.val : ℤ) h0
  have hle : (x.val : ℤ) % m.val ≤ x.val := by
    have := Int.emod_add_mul_ediv (x.val : ℤ) m.val
    have := Int.mul_nonneg h0.le (Int.ediv_nonneg (Int.natCast_nonneg x.val) h0.le)
    omega
  unfold fips.split field.Fq.value
  simp only [bind_tc_ok, Std.lift]
  generalize hr : UScalar.hcast .I64 r = r1
  have e1 : r1.val = x.val := by
    rw [← hr, hcast_small r (by omega), h]
  have rem : r1 % m ⦃ z => z.val = x.val % m.val ⦄ :=
    spec_mono (IScalar.rem_spec r1 h0.ne') fun z e => by rw [e, e1, Int.tmod_eq_emod_of_nonneg (by omega)]
  refine spec_bind rem fun i1 e2 => ?_
  step as ⟨i2, e3⟩
  rw [Int.tdiv_eq_ediv_of_nonneg h0.le] at e3
  refine spec_bind (Pₘ := fun low => low.val = modpm x.val m.val) ?_ fun low e4 => ?_
  · rw [modpm]
    split_ifs with c1 c2 c2
    · scalar_tac
    · refine spec_bind rem fun i3 e5 => ?_
      step as ⟨i4, e6⟩
      rw [e6, e5]
    · exact rem
    · scalar_tac
  · have b : -1000000 ≤ low.val ∧ low.val ≤ x.val := by rw [e4, modpm]; split_ifs <;> omega
    step as ⟨i3, e5⟩
    step as ⟨i4, e6⟩
    rw [e6, e5, e1, Int.tdiv_eq_ediv_of_nonneg (by omega), e4]
    exact ⟨rfl, rfl⟩

theorem hint_eq (h : Bool) (x : Fq) : ((x.val - modpm x.val 523776) / 523776 +
    (if 0 < modpm x.val 523776 then 1 else -1) * h.toInt) % 16 = (useHint h x).val := by
  have hx : x.val < 8380417 := x.val_lt
  have e (a : ℤ) : ((a : ZMod 16).val : ℤ) = a % 16 := ZMod.val_intCast a
  have up (a : ℤ) : (a : ZMod 16) + 1 = (a + 1 : ℤ) := by push_cast; rfl
  have down (a : ℤ) : (a : ZMod 16) - 1 = (a - 1 : ℤ) := by push_cast; rfl
  have eq : ((q : ℕ) : ℤ) = 8380417 := rfl
  (rewrite [useHint_fun]; beta_reduce; rewrite [decompose_fun]; beta_reduce; unfold modpm)
  generalize x.val = a at hx
  cases h <;> simp only [Bool.toInt, Bool.false_eq_true, if_true, if_false, cond_true, cond_false, eq] <;> split_ifs <;>
    simp only [up, down, e] <;> omega
/-- use_hint is UseHint. -/
theorem use_hint_spec (h : Bool) {r : U32} {x : Fq} (hr : r.val = x.val) :
    fips.use_hint h r ⦃ y => y.val = (useHint h x).val ⦄ := by
  have hx : x.val < 8380417 := x.val_lt
  unfold fips.use_hint
  refine spec_bind gamma2_spec fun g eg => ?_
  step as ⟨m, em⟩
  have em : m.val = 523776 := by omega
  refine spec_bind (split_spec hr m (by omega) (by omega)) ?_
  rintro ⟨high, low⟩ ⟨e1, e2⟩
  rw [em] at e1 e2
  dsimp only at e1 e2
  have b : 0 ≤ high.val ∧ high.val ≤ 16 := by rw [e2, modpm]; split_ifs <;> omega
  refine spec_bind (Pₘ := fun s => s.val = if 0 < modpm x.val 523776 then 1 else -1) ?_ fun s es => ?_
  · rw [← e1]
    split_ifs <;> first | exact (spec_ok _).2 rfl | scalar_tac
  have bs : -1 ≤ s.val * h.toInt ∧ s.val * h.toInt ≤ 1 := by rw [es]; cases h <;> split_ifs <;> decide
  simp only [Std.lift, bind_tc_ok]
  have ec := IScalar.cast_fromBool_val_eq .I64 h
  step as ⟨i3, e3⟩
  rw [ec] at e3
  step as ⟨i4, e4⟩
  refine spec_mono (rem_euclid_spec _ _ (by decide)) fun y ey => ?_
  rw [ey, e4, e3, e2, es, ← hint_eq]
  rfl

theorem high_val (x : Fq) : ((x.val - modpm x.val 8192) / 8192 % 2 ^ 64).toNat =
    (Fin.ofNat 1024 (((x.val : ℤ) - modpm x.val 8192) / 8192).toNat).val := by
  have hx : x.val < 8380417 := x.val_lt
  rw [Fin.val_ofNat, modpm]
  split_ifs <;> omega
/-- The high parts of Power2Round. -/
theorem high_parts_spec {t : Slice U32} {T : Vec 6 Fq} (h : Below q t.val T) :
    fips.high_parts t ⦃ r => nats r.val = List.ofFn fun i => (high T i).val ⦄ := by
  unfold fips.high_parts fips.high_parts_loop
  have hl : t.len.val = 6 * 256 := h.length
  refine spec_mono (push_loop _ (fun i y => y.val = wide (fun i => (high T i).val) i) _ _ (fun k => do
    let f ← t.index_usize k; let i ← 1#i64 <<< 13#i32; let p ← fips.split f i; Std.lift (IScalar.hcast .U64 p.1))
    (fun i it it' v e => by simp [fips.high_parts_loop.body, e]; rfl) (fun it v e => by simp [fips.high_parts_loop.body, e]) ?_)
    fun r hr => nats_eq (hr.1.trans hl) hr.2
  intro k hk
  rw [hl] at hk
  refine spec_bind (map_read h k hk) fun f ef => ?_
  rw [show (1#i64 <<< 13#i32 : Result I64) = ok 8192#i64 from rfl, bind_tc_ok]
  refine spec_bind (split_spec ef _ (by decide) (by decide)) ?_
  rintro ⟨i1, _⟩ ⟨-, e⟩
  refine (spec_ok _).2 ?_
  rw [IScalar.hcast_val_eq, wide_lt _ hk, show i1.val = _ from e, high_form]
  exact high_val _

theorem residues_spec {z : Slice I64} {x : Fin n → ℤ} (h : IntsAre z.val x) :
    fips.residues z ⦃ r => Below q r.val fun i => (x i : Fq) ⦄ := by
  unfold fips.residues fips.residues_loop
  have hl : z.len.val = n := h.length
  refine spec_mono (push_loop _ (fun i y => y.val = wide (fun i => (x i : Fq).val) i) _ _ (fun k => do
    let i ← z.index_usize k; field.Fq.from_i64 i)
    (fun i it it' v e => by simp [fips.residues_loop.body, e]) (fun it v e => by simp [fips.residues_loop.body, e]) ?_)
    fun r hr => nats_eq (hr.1.trans hl) hr.2
  intro k hk
  rw [hl] at hk
  exact spec_bind (map_read h k hk) fun f ef => spec_mono (from_spec f) fun y e => by rw [e, wide_lt _ hk, ← ef]

theorem raised_spec {t : Slice U64} {x : Fin n → ℕ} (h : nats t.val = List.ofFn x) (hx : ∀ i, x i < 2 ^ 10) :
    fips.raised t ⦃ r => Below q r.val fun i => (x i * 2 ^ 13 : Fq) ⦄ := by
  unfold fips.raised fips.raised_loop
  have hl : t.len.val = n := by simpa using congrArg List.length h
  refine spec_mono (push_loop _ (fun i y => y.val = wide (fun i => (x i * 2 ^ 13 : Fq).val) i) _ _ (fun k => do
    let i ← t.index_usize k; let i1 ← i <<< 13#i32; field.Fq.reduce i1)
    (fun i it it' v e => by simp [fips.raised_loop.body, e]) (fun it v e => by simp [fips.raised_loop.body, e]) ?_)
    fun r hr => nats_eq (hr.1.trans hl) hr.2
  intro k hk
  rw [hl] at hk
  refine spec_bind (map_read h k hk) fun f ef => ?_
  have := hx ⟨k, hk⟩
  step as ⟨i1, e1⟩
  refine spec_mono (reduce_spec i1) fun y e => ?_
  rw [e, wide_lt _ hk, e1, show f.val = _ from ef, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)]
  simp

theorem centred_spec {p : Slice U64} {x : Fin n → ℕ} (h : nats p.val = List.ofFn x) (hx : ∀ i, x i < 2 ^ 20) :
    fips.centred p ⦃ r => IntsAre r.val fun i => 524288 - (x i : ℤ) ⦄ := by
  unfold fips.centred fips.centred_loop
  have hl : p.len.val = n := by simpa using congrArg List.length h
  refine spec_mono (push_loop _ (fun i y => y.val = wide (fun i => 524288 - (x i : ℤ)) i) _ _ (fun k => do
    let i ← p.index_usize k; let i1 ← Std.lift (UScalar.hcast .I64 i); let i2 ← fips.GAMMA1; i2 - i1)
    (fun i it it' v e => by simp [fips.centred_loop.body, e]) (fun it v e => by simp [fips.centred_loop.body, e]) ?_)
    fun r hr => ints_eq (hr.1.trans hl) hr.2
  intro k hk
  rw [hl] at hk
  refine spec_bind (map_read h k hk) fun f ef => ?_
  have := hx ⟨k, hk⟩
  have e1 : (UScalar.hcast .I64 f).val = x ⟨k, hk⟩ := by
    have ef : f.val = _ := ef
    rw [hcast_small f (by omega), ef]
  simp only [gamma1_eq, Std.lift, bind_tc_ok]
  step as ⟨y, e⟩
  rw [e, e1, wide_lt _ hk]

theorem hinted_spec {w : Slice U32} {hints : Slice Bool} {x : Fin n → Fq} {h : Fin n → Bool} (hw : Below q w.val x)
    (hh : hints.val = List.ofFn h) : fips.hinted w hints ⦃ r => IntsAre r.val fun i => (useHint (h i) (x i)).val ⦄ := by
  unfold fips.hinted fips.hinted_loop
  have hl : w.len.val = n := hw.length
  refine spec_mono (push_loop _ (fun i y => y.val = wide (fun i => ((useHint (h i) (x i)).val : ℤ)) i) _ _ (fun k => do
    let b ← hints.index_usize k; let f ← w.index_usize k; fips.use_hint b f)
    (fun i it it' v e => by simp [fips.hinted_loop.body, e]) (fun it v e => by simp [fips.hinted_loop.body, e]) ?_)
    fun r hr => ints_eq (hr.1.trans hl) hr.2
  intro k hk
  rw [hl] at hk
  refine spec_bind (map_read (g := id) ((List.map_id _).trans hh) k hk) fun b eb => spec_bind (map_read hw k hk) fun f ef => ?_
  exact spec_mono (use_hint_spec b ef) fun y e => by rw [e, wide_lt _ hk, show b = _ from eb]

end Refine.Helped.Fips
