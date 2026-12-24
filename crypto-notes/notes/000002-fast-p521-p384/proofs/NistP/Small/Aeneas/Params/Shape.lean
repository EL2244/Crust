import NistP.Small.Aeneas.Params.Hex
import NistP.Small.Aeneas.Fields
/-! # Field::choose and Shape::new -/
namespace NistP.Small.Aeneas.Param
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

theorem one_eq : machine.ONE = ok 10#usize := by
  have : machine.ONE ⦃ r => r = 10#usize ⦄ := by unfold machine.ONE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem zero_eq : machine.ZERO = ok 11#usize := by
  have : machine.ZERO ⦃ r => r = 11#usize ⦄ := by unfold machine.ZERO; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem half_y_eq : machine.HALF_Y = ok 12#usize := by
  have : machine.HALF_Y ⦃ r => r = 12#usize ⦄ := by unfold machine.HALF_Y; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem rr_eq : machine.RR = ok 9#usize := by
  have : machine.RR ⦃ r => r = 9#usize ⦄ := by unfold machine.RR; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem offset_eq : machine.OFFSET = ok 13#usize := by
  have : machine.OFFSET ⦃ r => r = 13#usize ⦄ := by unfold machine.OFFSET; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem bare_eq : machine.BARE = ok 16#usize := by
  have : machine.BARE ⦃ r => r = 16#usize ⦄ := by unfold machine.BARE; rw [offset_eq]; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem cpu_eq : machine.CPU = ok 109#usize := by
  have : machine.CPU ⦃ r => r = 109#usize ⦄ := by unfold machine.CPU machine.ONE machine.SLOT; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem mode_eq : machine.MODE = ok 129#usize := by
  have : machine.MODE ⦃ r => r = 129#usize ⦄ := by unfold machine.MODE machine.SLOT; rw [half_y_eq]; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem pace_eq : machine.PACE = ok 119#usize := by
  have : machine.PACE ⦃ r => r = 119#usize ⦄ := by unfold machine.PACE machine.ZERO machine.SLOT; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem once_eq : comb.ONCE = ok 2#usize := by
  have : comb.ONCE ⦃ r => r = 2#usize ⦄ := by unfold comb.ONCE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem secret_eq : comb.SECRET = ok 1#usize := by
  have : comb.SECRET ⦃ r => r = 1#usize ⦄ := by unfold comb.SECRET; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem step_eq : machine.STEP = ok 22#u64 := by
  have : machine.STEP ⦃ r => r = 22#u64 ⦄ := by unfold machine.STEP; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem twice_eq : machine.TWICE = ok 21#u64 := by
  have : machine.TWICE ⦃ r => r = 21#u64 ⦄ := by unfold machine.TWICE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem chordby_eq : machine.CHORDBY = ok 24#u64 := by
  have : machine.CHORDBY ⦃ r => r = 24#u64 ⦄ := by unfold machine.CHORDBY; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem plus_eq : machine.PLUS = ok 28#u64 := by
  have : machine.PLUS ⦃ r => r = 28#u64 ⦄ := by unfold machine.PLUS machine.CHORDBY; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem minus_eq : machine.MINUS = ok 29#u64 := by
  have : machine.MINUS ⦃ r => r = 29#u64 ⦄ := by unfold machine.MINUS machine.CHORDBY; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem less_eq : machine.LESS = ok 30#u64 := by
  have : machine.LESS ⦃ r => r = 30#u64 ⦄ := by unfold machine.LESS machine.CHORDBY; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem base_eq : machine.BASE = ok 31#u64 := by
  have : machine.BASE ⦃ r => r = 31#u64 ⦄ := by unfold machine.BASE machine.CHORDBY; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem top_eq : comb.FROM_TOP = ok 1#usize := by
  have : comb.FROM_TOP ⦃ r => r = 1#usize ⦄ := by unfold comb.FROM_TOP; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem sums_eq : comb.TWO_SUMS = ok 2#usize := by
  have : comb.TWO_SUMS ⦃ r => r = 2#usize ⦄ := by unfold comb.TWO_SUMS; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e

theorem bit (x : U32) (k : ℕ) (c : U32) (h : c.val = 2 ^ k) : ((x &&& c) != 0#u32) = x.val.testBit k := by
  have : (x &&& c).val = x.val &&& 2 ^ k := by rw [UScalar.val_and, h]
  rw [Nat.and_two_pow] at this
  cases e : x.val.testBit k <;> simp only [e] at this
  · simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by simpa using this)
  · simp only [bne_iff_ne]; intro z; rw [z] at this; simp at this

theorem bits (x : U32) : ((x &&& system.Cpu.IFMA) != 0#u32) = x.val.testBit 0 ∧ ((x &&& system.Cpu.MULX) != 0#u32) = x.val.testBit 1 ∧ ((x &&& system.Cpu.A64) != 0#u32) = x.val.testBit 2 ∧
    ((x &&& system.Cpu.AVX2) != 0#u32) = x.val.testBit 5 ∧ ((x &&& system.Cpu.SVE2) != 0#u32) = x.val.testBit 11 ∧ ((x &&& system.Cpu.PAIRS) != 0#u32) = x.val.testBit 8 :=
  ⟨bit _ _ _ (by simp [system.Cpu.IFMA]), bit _ _ _ (by simp [system.Cpu.MULX]), bit _ _ _ (by simp [system.Cpu.A64]), bit _ _ _ (by simp [system.Cpu.AVX2]), bit _ _ _ (by simp [system.Cpu.SVE2]), bit _ _ _ (by simp [system.Cpu.PAIRS])⟩

theorem set1_eq : routines.NEOVERSE_N3 = ok 1#usize := by
  have : routines.NEOVERSE_N3 ⦃ r => r = 1#usize ⦄ := by unfold routines.NEOVERSE_N3; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set2_eq : routines.NEOVERSE_V2 = ok 2#usize := by
  have : routines.NEOVERSE_V2 ⦃ r => r = 2#usize ⦄ := by unfold routines.NEOVERSE_V2; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set3_eq : routines.APPLE = ok 3#usize := by
  have : routines.APPLE ⦃ r => r = 3#usize ⦄ := by unfold routines.APPLE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set4_eq : routines.EMERALD = ok 4#usize := by
  have : routines.EMERALD ⦃ r => r = 4#usize ⦄ := by unfold routines.EMERALD; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set5_eq : routines.ZEN4 = ok 5#usize := by
  have : routines.ZEN4 ⦃ r => r = 5#usize ⦄ := by unfold routines.ZEN4; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set6_eq : routines.ZEN5 = ok 6#usize := by
  have : routines.ZEN5 ⦃ r => r = 6#usize ⦄ := by unfold routines.ZEN5; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set7_eq : routines.NEOVERSE_V1 = ok 7#usize := by
  have : routines.NEOVERSE_V1 ⦃ r => r = 7#usize ⦄ := by unfold routines.NEOVERSE_V1; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set8_eq : routines.SKYLAKE = ok 8#usize := by
  have : routines.SKYLAKE ⦃ r => r = 8#usize ⦄ := by unfold routines.SKYLAKE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set9_eq : routines.ZEN3 = ok 9#usize := by
  have : routines.ZEN3 ⦃ r => r = 9#usize ⦄ := by unfold routines.ZEN3; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set10_eq : routines.ICE_LAKE = ok 10#usize := by
  have : routines.ICE_LAKE ⦃ r => r = 10#usize ⦄ := by unfold routines.ICE_LAKE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set11_eq : routines.ZEN2 = ok 11#usize := by
  have : routines.ZEN2 ⦃ r => r = 11#usize ⦄ := by unfold routines.ZEN2; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set12_eq : routines.GRANITE = ok 12#usize := by
  have : routines.GRANITE ⦃ r => r = 12#usize ⦄ := by unfold routines.GRANITE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set13_eq : routines.SAPPHIRE = ok 13#usize := by
  have : routines.SAPPHIRE ⦃ r => r = 13#usize ⦄ := by unfold routines.SAPPHIRE; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem set14_eq : routines.APPLE_M2 = ok 14#usize := by
  have : routines.APPLE_M2 ⦃ r => r = 14#usize ⦄ := by unfold routines.APPLE_M2; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e
theorem choice_eq : machine.CHOICE = ok 169#usize := by
  have : machine.CHOICE ⦃ r => r = 169#usize ⦄ := by unfold machine.CHOICE machine.SLOT; rw [bare_eq]; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists this; exact e

theorem usize_eq {x : Usize} {s} (h : x.val = s) : x = ⟨.ofNat _ s⟩ := by subst h; exact congrArg UScalar.mk (BitVec.ofNat_toNat .. |>.trans (BitVec.setWidth_eq _)).symm
theorem zero (x c : U32) (k) (h : c.val = 2 ^ k) : (x &&& c = 0#u32) = (!x.val.testBit k) := by rw [← bit x k c h]; simp
theorem set_spec (k) (x : U32) : field.choose_set k x ⦃ s => s = ⟨.ofNat _ (setOf k x.val)⟩ ⦄ := by
  refine spec_mono (P₀ := fun s => s.val = setOf k x.val) ?_ fun _ => usize_eq
  have b (c k) (h : c.val = 2 ^ k) := bit x k c h
  have pick (a c : Usize) (q) : (Std.Array.make 2#usize [a, c]).index_usize (UScalar.cast_fromBool .Usize q) = ok (if q then c else a) := by
    cases q <;> simp [Std.Array.index_usize, Std.Array.make_val]
  unfold field.choose_set setOf
  simp only [lift, bind_tc_ok, pick, set1_eq, set2_eq, set3_eq, set4_eq, set5_eq, set6_eq, set7_eq, set8_eq, set9_eq, set10_eq, set11_eq, set12_eq, set13_eq, set14_eq, zero x _ 16 (show system.Cpu.TUNED.val = _ by simp [system.Cpu.TUNED]), zero x _ 8 (show system.Cpu.PAIRS.val = _ by simp [system.Cpu.PAIRS]),
    b _ 18 (show system.Cpu.LANES.val = _ by simp [system.Cpu.LANES]), b _ 5 (show system.Cpu.AVX2.val = _ by simp [system.Cpu.AVX2]), b _ 7 (show system.Cpu.WIDE.val = _ by simp [system.Cpu.WIDE]),
    b _ 6 (show system.Cpu.PACED.val = _ by simp [system.Cpu.PACED]), b _ 9 (show system.Cpu.SPACED.val = _ by simp [system.Cpu.SPACED]), b _ 8 (show system.Cpu.PAIRS.val = _ by simp [system.Cpu.PAIRS]),
    b _ 10 (show system.Cpu.SHORT.val = _ by simp [system.Cpu.SHORT]), b _ 13 (show system.Cpu.MIXED.val = _ by simp [system.Cpu.MIXED]), routines.PLAIN]
  cases k <;> dsimp only <;> cases x.val.testBit 16 <;> cases x.val.testBit 8 <;> cases x.val.testBit 9 <;> cases x.val.testBit 6 <;> cases x.val.testBit 13 <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false] <;> (try split_ifs) <;> exact (spec_ok _).2 rfl

theorem choose384 (cpu) : field.Field.choose 384#usize cpu ⦃ f => f = (at384 cpu).f ⦄ := by
  unfold field.Field.choose at384 kind384 chosen
  simp only [arch.assembly.ASSEMBLY, lift, bind_tc_ok, step_eq, twice_eq, chordby_eq, less_eq, bits, bit _ 14 system.Cpu.NARROW (by simp [system.Cpu.NARROW]), UScalar.val_and, show (384#usize).val = 384 from rfl, if_false, Bool.false_eq_true]
  split_ifs <;> simp only [bind_tc_ok, kit384] <;> step* <;> refine spec_bind (set_spec ..) ?_ <;> rintro _ rfl <;> refine (spec_ok _).2 ?_ <;> congr <;> scalar_tac

theorem choose521 (cpu) : field.Field.choose 521#usize cpu ⦃ f => f = (at521 cpu).f ⦄ := by
  unfold field.Field.choose at521 kind521 chosen
  simp only [arch.assembly.ASSEMBLY, lift, bind_tc_ok, step_eq, twice_eq, chordby_eq, minus_eq, bits, bit _ 14 system.Cpu.NARROW (by simp [system.Cpu.NARROW]), UScalar.val_and, show (521#usize).val = 521 from rfl, if_true]
  split_ifs <;> simp only [bind_tc_ok, kit521] <;> step* <;> refine spec_bind (set_spec ..) ?_ <;> rintro _ rfl <;> refine (spec_ok _).2 ?_ <;> congr <;> scalar_tac

/-- Where table m begins. -/
def place (entry teeth count : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => place entry teeth count m + entry * 2 ^ ((m + 1) * teeth / count - m * teeth / count - 1)

def places (entry teeth count : ℕ) : List ℕ := (List.range 18).map fun j => if j ≤ count then place entry teeth count j else 0
/-- Each table has from one to eleven teeth. -/
def Fine (teeth count : ℕ) : Prop := ∀ m < count, m * teeth / count + 1 ≤ (m + 1) * teeth / count ∧ (m + 1) * teeth / count - m * teeth / count - 1 ≤ 10
instance (t c) : Decidable (Fine t c) := by unfold Fine; infer_instance

theorem first_spec (s : comb.Shape) (m : Usize) (T) (e : T = s.teeth.val + if s.shift.val = 0 then 0 else 1) (ht : T ≤ 100) (hm : m.val ≤ 17) (h0 : 0 < s.count.val) :
    comb.Shape.first s m ⦃ r => r.val = m.val * T / s.count.val ⦄ := by
  unfold comb.Shape.first
  have c : (UScalar.cast_fromBool .Usize (decide (s.shift > 0#usize))).val = if s.shift.val = 0 then 0 else 1 := by
    by_cases z : s.shift.val = 0
    · simp [z, show ¬ s.shift > 0#usize by scalar_tac]
    · simp [z, show s.shift > 0#usize by scalar_tac]
  simp only [lift, bind_tc_ok]
  generalize UScalar.cast_fromBool _ _ = i at c
  step as ⟨i1, e1⟩
  have : m.val * i1.val ≤ 17 * 100 := Nat.mul_le_mul hm (by omega)
  step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
  rw [e3, e2, e1, c, e]

theorem places_spec (entry columns count shift t off w j : Usize) (b b1) (teeth : ℕ) (et : teeth = t.val + if shift.val = 0 then 0 else 1) (he : entry.val ≤ 22) (h0 : 0 < count.val) (hc : count.val ≤ 16) (ht : teeth ≤ 100)
    (hf : Fine teeth count.val) :
    curve.Shape.new_loop ⟨0#usize, count⟩ entry columns count shift t b w b1 off (Std.Array.repeat 18#usize 0#usize) j ⦃ a =>
      a.val.map (·.val) = places entry.val teeth count.val ⦄ := by
  unfold curve.Shape.new_loop
  apply loop.spec_decr_nat (fun x => count.val - x.1.start.val) (fun x => x.1.end = count ∧ x.1.start.val ≤ count.val ∧
    place entry.val teeth count.val x.1.start.val ≤ x.1.start.val * 30000 ∧
    ∀ j < 18, (x.2.val[j]!).val = if j ≤ x.1.start.val then place entry.val teeth count.val j else 0)
  · rintro ⟨r, a⟩ ⟨he', hs, hb, ha⟩
    simp only at he' hs hb ha
    unfold curve.Shape.new_loop.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have lt : r.start.val < count.val := by scalar_tac
      obtain ⟨f1, f2⟩ := hf _ lt
      have b1 : (r.start.val + 1) * teeth ≤ 17 * 100 := Nat.mul_le_mul (by omega) ht
      have b0 : r.start.val * teeth ≤ 17 * 100 := Nat.mul_le_mul (by omega) ht
      simp only
      step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
      apply spec_bind (first_spec _ _ teeth et ht (by omega) h0); intro i6 e6
      apply spec_bind (first_spec _ _ teeth et ht (by omega) h0); intro i7 e7
      simp only [e5] at e6 e7
      step as ⟨i8, e8⟩; step as ⟨i9, e9⟩
      have k9 : i9.val = (r.start.val + 1) * teeth / count.val - r.start.val * teeth / count.val - 1 := by rw [e9, e8, e6, e7]
      have nb : i9.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
      step as ⟨i10, e10⟩
      have p10 : 2 ^ i9.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
      have k10 : i10.val = 2 ^ i9.val := by rw [e10, Nat.one_shiftLeft, Nat.mod_eq_of_lt]; scalar_tac
      have b11 : entry.val * i10.val ≤ 22 * 1024 := Nat.mul_le_mul he (by omega)
      have k4 : i4.val = place entry.val teeth count.val r.start.val := by
        have := ha r.start.val (by omega)
        rw [if_pos le_rfl] at this
        rw [e4, ← this]; simp [List.getElem?_eq_getElem (show r.start.val < a.val.length by simp; omega)]
      step as ⟨i12, e12⟩; step as ⟨i13, e13⟩; step as ⟨a1, ea⟩
      have k13 : i13.val = place entry.val teeth count.val (r.start.val + 1) := by rw [place, e13, e12, k10, k4, k9]
      refine ⟨h2.trans he', by omega, by rw [h1, ← k13]; omega, fun j hj => ?_, by omega⟩
      rw [h1, ea]
      by_cases c : j = r.start.val + 1
      · subst c; simp [e5, k13, show r.start.val + 1 < 18 by omega]
      · have := ha j hj
        simp only [Std.Array.set_val_eq, e5, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
        rw [this]; congr 1; simp; omega
    · obtain ⟨rfl, h1⟩ := h1
      have : r.start.val = count.val := by scalar_tac
      simp only [spec_ok]
      refine List.ext_getElem (by simp [places]) fun j u b => ?_
      have lt : j < 18 := by simpa using u
      have := ha j lt
      simpa [places, *, List.getElem?_eq_getElem (show j < a.val.length by simpa using lt)] using this
  · refine ⟨rfl, by simp, by simp [place], fun j hj => ?_⟩
    rw [Std.Array.repeat_val, getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]
    cases j <;> simp [place]

def putN (l : List ℕ) (a : ℕ) (x : List ℕ) : List ℕ := l.take a ++ x ++ l.drop (a + x.length)
theorem put_nl (w x : Slice U64) (a : Usize) (h : a.val + x.length ≤ w.length) : modulus.put w a x ⦃ r => r.length = w.length ∧ nl r.val = putN (nl w.val) a.val (nl x.val) ⦄ := by
  apply spec_mono (put_spec w x a h); intro r e
  refine ⟨by simp [Slice.length, e] at h ⊢; omega, by simp [e, nl, putN, List.map_take, List.map_drop]⟩

def sizes (bits : ℕ) (lanes : Bool) (i : ℕ) : ℕ × ℕ :=
  ((if bits = 384 then if lanes then [(8, 6), (8, 8), (64, 1)] else [(6, 8), (4, 16), (64, 1)] else if lanes then [(8, 8), (8, 11), (87, 1)] else [(8, 8), (6, 16), (87, 1)]) : List _).getD i (0, 0)
/-- Columns, tables, join and shift of shape i, where the secret one has the layout l. -/
def row (bits : ℕ) (lanes : Bool) (l : ℕ × ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ × ℕ := if i = 1 then l else ((sizes bits lanes i).1, (sizes bits lanes i).2, 0, 0)
/-- The layout l is given, or there is none and the secret comb has its start. -/
def Gives (bits : ℕ) (lanes top : Bool) (l : ℕ × ℕ × ℕ × ℕ) (o : Option (Std.Array Usize 4#usize)) : Prop :=
  if top then ∃ a, o = some a ∧ a.val.map (·.val) = [l.1, l.2.1, l.2.2.1, l.2.2.2] else o = none ∧ l = ((sizes bits lanes 1).1, (sizes bits lanes 1).2, 0, 0)
/-- With the room for the start. -/
def placed (entry least teeth count join i : ℕ) : List ℕ :=
  if i = 2 then places entry teeth count else (places entry teeth count).set (count + 1) (place entry teeth count count + (if join = 0 then entry else 0) * if i = 0 then 1 else least)
/-- The constants with the offsets of shape i. -/
def offsets (k : List ℕ) (bits n i : ℕ) (r : ℕ × ℕ × ℕ × ℕ) (windows : Bool) : List ℕ :=
  let (A, T) := (r.1, (bits + r.1 - 1) / r.1)
  let bare := (2 ^ (A * T) - n) / 2
  let k := putN k (10 * (13 + i)) (nine (if r.2.2.2 ≠ 0 then bare + 2 ^ (A * T + A - 1) - 2 ^ (r.2.2.2 - 1) else if r.2.2.1 = 0 ∧ !windows then bare - 2 ^ A else bare))
  if i = 0 then putN k 160 (nine bare) else k
/-- The sizes with which the arithmetic of Shape::new stays in range. -/
def Sound (bits n : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (A, T) := (r.1, (bits + r.1 - 1) / r.1)
  0 < A ∧ A < 100 ∧ 0 < r.2.1 ∧ r.2.1 ≤ 16 ∧ T < 100 ∧ Fine (T + if r.2.2.2 = 0 then 0 else 1) r.2.1 ∧ A * T < 576 ∧ (r.2.2.2 ≠ 0 → A * T + A < 576) ∧ r.2.2.2 ≤ A ∧ n + 2 ^ (A + 1) ≤ 2 ^ (A * T)
instance (b n r) : Decidable (Sound b n r) := by unfold Sound; infer_instance

set_option exponentiation.threshold 600 in
@[step] theorem power_spec (k : Usize) (h : k.val < 576) : curve.power k ⦃ r => num r.val = 2 ^ k.val ⦄ := by
  unfold curve.power
  step as ⟨i8, e8⟩; step as ⟨i7, e7⟩; step as ⟨i9, e9⟩; step as ⟨pw, ep⟩
  have all : ∀ e < 576, value ((List.replicate 9 0).set (e / 64) (1 <<< (e % 64) % 2 ^ 64)) = 2 ^ e := by decide +kernel
  rw [num_eq, ← all _ h, ep]
  simp [nl, List.map_set, e9, e8, e7, U64.size, U64.numBits]

theorem place_le (entry teeth count : ℕ) (he : entry ≤ 22) (hf : Fine teeth count) : ∀ m ≤ count, place entry teeth count m ≤ m * 30000
  | 0, _ => le_rfl
  | m + 1, h => by
    have := place_le entry teeth count he hf m (by omega)
    have := Nat.mul_le_mul he (Nat.pow_le_pow_right two_pos (hf m h).2)
    rw [place]; omega

set_option exponentiation.threshold 600 in
set_option maxHeartbeats 1000000 in
theorem shape_spec (f : field.Field) (i : Usize) (n : Nine) (k : Slice U64) (hb : f.bits.val = 384 ∨ f.bits.val = 521) (he : f.entry.val ≤ 22) (hl : f.least.val ≤ 8) (hi : i.val < 3)
    {l lad way top} (lay : layouts.layout f way ⦃ Gives f.bits.val (f.unit.val == 1) top l ⦄) (kn : lad = false)
    {r} (er : r = row f.bits.val (f.unit.val == 1) l i.val) (so : Sound f.bits.val (num n.val) r) (hk : k.length = 170) : curve.Shape.new f way i n k ⦃ y =>
      let T := (f.bits.val + r.1 - 1) / r.1
      let w := i.val == 2 && lad
      y.1.columns.val = (if w then 1 else r.1) ∧ y.1.count.val = r.2.1 ∧ y.1.teeth.val = T ∧ y.1.secret = (i.val != 0) ∧ y.1.sides.val = (if i.val = 0 then 2 else 1) ∧ y.1.once = (i.val == 2) ∧ y.1.offset.val = 13 + i.val ∧
      y.1.at.val.map (·.val) = placed f.entry.val f.least.val (T + if r.2.2.2 = 0 then 0 else 1) r.2.1 r.2.2.1 i.val ∧
      y.1.join.val = (if i.val = 0 ∧ top ∧ f.bits.val - 1 ≤ r.1 * (T - 1) then 1 else r.2.2.1) ∧ y.1.shift.val = r.2.2.2 ∧ y.2.length = 170 ∧ nl y.2.val = offsets (nl k.val) f.bits.val (num n.val) i.val r w ⦄ := by
  subst kn
  unfold curve.Shape.new
  simp only [once_eq, offset_eq, bare_eq, secret_eq, top_eq, Bool.and_false, Bool.false_eq_true, if_false, bind_tc_ok, machine.SLOT, comb.PUBLIC, comb.FROM_START, lift]
  step as ⟨i1, e1⟩
  have l1 : i1.val < 2 := by omega
  have ne (a c : Usize) : a = c ↔ a.val = c.val := ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
  have e2 : (UScalar.cast_fromBool .Usize (decide (f.unit = 1#usize))).val = (f.unit.val == 1).toNat := by by_cases c : f.unit.val = 1 <;> simp [ne, c]
  generalize UScalar.cast_fromBool .Usize (decide (f.unit = 1#usize)) = i2 at e2
  have l2 : i2.val < 2 := by have := Bool.toNat_le (f.unit.val == 1); omega
  step as ⟨a, ea⟩; step as ⟨a0, ea0⟩; step as ⟨a1, ea1⟩
  generalize (f.unit.val == 1) = lanes at *
  have sz : a1.val.map (·.val) = [(sizes f.bits.val lanes i.val).1, (sizes f.bits.val lanes i.val).2] := by
    subst ea1 ea0 ea
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hb with h | h <;> rw [h] at e1 <;> cases lanes <;> rcases this with c | c | c <;> simp [e1, e2, c, h, curve.SHAPES, sizes]
  apply spec_bind lay; intro o eo
  have so' : o.isSome = top := by cases top <;> [obtain ⟨rfl, -⟩ := eo; obtain ⟨_, rfl, -⟩ := eo] <;> rfl
  apply spec_bind (show _ ⦃ (x : Std.Array Usize 4#usize) => x.val.map (·.val) = [r.1, r.2.1, r.2.2.1, r.2.2.2] ⦄ by
    cases top
    · obtain ⟨rfl, rfl⟩ := eo
      step as ⟨u, eu⟩; step as ⟨v, ev⟩
      have a := congrArg (·[0]?) sz; have b := congrArg (·[1]?) sz
      simp [eu, ev] at a b
      by_cases c : i.val = 1 <;> simp [er, row, c, eu, ev, a, b]
    obtain ⟨o, rfl, eo⟩ := eo
    by_cases c : i.val = 1
    · simp only [if_pos ((ne i 1#usize).2 c), spec_ok, eo, er, row, if_pos c]
    · simp only [if_neg (mt (ne i 1#usize).1 c)]
      step as ⟨u, eu⟩; step as ⟨v, ev⟩
      have a := congrArg (·[0]?) sz; have b := congrArg (·[1]?) sz
      simp [eu, ev] at a b
      simp [er, row, c, eu, ev, a, b])
  intro x ex
  step as ⟨columns, ec⟩; step as ⟨count, en⟩; step as ⟨join, ej⟩; step as ⟨shift, es⟩
  obtain ⟨A, B, J, H⟩ := r
  obtain ⟨rfl, rfl, rfl, rfl⟩ : A = columns.val ∧ B = count.val ∧ J = join.val ∧ H = shift.val := by
    have a := congrArg (·[0]?) ex; have b := congrArg (·[1]?) ex; have c := congrArg (·[2]?) ex; have d := congrArg (·[3]?) ex
    simp at a b c d
    simp [ec, en, ej, es, a, b, c, d]
  clear ex ec en ej es er sz eo ea ea0 ea1
  obtain ⟨x1, x6, x2, x3, x4, x5, x7, x8, x9, hn⟩ := so
  dsimp only at x1 x6 x2 x3 x4 x5 x7 x8 x9 hn ⊢
  step as ⟨t, et⟩
  have t0 : 0 < t.val := by rw [et]; exact Nat.div_pos (by omega) x1
  have b1 : 1 ≤ f.bits.val := by omega
  simp only [← et] at x4 x5 x7 x8 hn ⊢
  step as ⟨j4, f4⟩
  have : columns.val * j4.val ≤ columns.val * t.val := Nat.mul_le_mul_left _ (by omega)
  step as ⟨j5, f5⟩; step as ⟨j6, f6⟩
  apply spec_bind (show _ ⦃ (s : Usize) => s.val = if i.val = 0 then 2 else 1 ⦄ by by_cases c : i.val = 0 <;> simp [ne, c]); intro i4 e4
  step as ⟨i5, e5⟩
  apply spec_bind (show _ ⦃ (s : Usize) => s.val = if i.val = 0 ∧ top ∧ f.bits.val - 1 ≤ columns.val * (t.val - 1) then 1 else join.val ⦄ by
    rw [← f4, ← f5, ← f6]
    cases top <;> by_cases c : i.val = 0 <;> by_cases d : j6.val ≤ j5.val <;> simp [ne, c, d, so']); intro jn ejn
  have eon : decide (i = 2#usize) = (i.val == 2) := by by_cases c : i.val = 2 <;> simp [ne, c]
  apply spec_bind (places_spec _ _ _ _ _ _ _ _ _ _ _ rfl he x2 x3 (by split <;> omega) x5); intro a3 e3
  generalize (t.val + if shift.val = 0 then 0 else 1) = T at *
  apply spec_bind (show _ ⦃ (y : Bool × Std.Array Usize 18#usize) => y.1 = (i.val != 0) ∧ y.2.val.map (·.val) = placed f.entry.val f.least.val T count.val join.val i.val ⦄ by
    have pl := place_le _ _ _ he x5 _ le_rfl
    unfold placed
    by_cases c : i.val = 2
    · simp [ne, c, e3, bne]
    rw [if_neg (by simpa [ne] using c), if_neg c]
    step as ⟨j8, f8⟩
    have k8 : j8.val = place f.entry.val T count.val count.val := by
      have := congrArg (·[count.val]?) e3
      simpa [places, f8, show count.val < 18 by omega] using this
    have z : (UScalar.cast_fromBool .Usize (decide (join = 0#usize))).val = if join.val = 0 then 1 else 0 := by by_cases c : join.val = 0 <;> simp [ne, c]
    generalize UScalar.cast_fromBool .Usize (decide (join = 0#usize)) = q at z
    have qe : q.val * f.entry.val = if join.val = 0 then f.entry.val else 0 := by rw [z]; split <;> simp
    have : q.val * f.entry.val ≤ 22 := by rw [qe]; split <;> omega
    step as ⟨j7, f7⟩
    apply spec_bind (show _ ⦃ (s : Usize) => s.val = if i.val = 0 then 1 else f.least.val ⦄ by by_cases c : i.val = 0 <;> simp [ne, c, bne]); intro j9 f9
    have : j7.val * j9.val ≤ 22 * 8 := Nat.mul_le_mul (by omega) (by rw [f9]; split <;> omega)
    step as ⟨j10, f10⟩; step as ⟨j11, f11⟩; step as ⟨j12, f12⟩; step as ⟨a6, f6⟩
    exact ⟨by simp [bne, ne], by rw [f6, ← e3, ← k8, ← f9, ← qe, ← f7, ← f10, ← f11, ← f12]; simp [List.map_set]⟩)
  rintro ⟨b, a5⟩ ⟨eb, e5'⟩
  have um : 576 ≤ Usize.max := by scalar_tac
  step as ⟨i6, e6⟩; step as ⟨pw, kp⟩; step as ⟨a4, bw, s1, s2⟩
  rw [← e6] at x7 x8
  rw [← e6, pow_succ] at hn
  rw [kp, if_neg (by omega)] at s1
  rw [kp, s1] at s2
  step as ⟨bare, eb'⟩
  have vb : num bare.val = (2 ^ i6.val - num n.val) / 2 := by rw [eb', Nat.pow_one]; congr 1; omega
  apply spec_bind (show _ ⦃ (z : Nine) => num z.val = if shift.val ≠ 0 then num bare.val + 2 ^ (i6.val + columns.val - 1) - 2 ^ (shift.val - 1) else if join.val = 0 then num bare.val - 2 ^ columns.val else num bare.val ⦄ by
    by_cases c : shift.val = 0
    · rw [if_neg (by scalar_tac), if_neg (not_not.2 c)]
      by_cases d : join.val = 0; swap
      · rw [if_neg (mt (ne ..).1 d), if_neg d]; exact (spec_ok _).2 rfl
      rw [if_pos ((ne ..).2 d), if_pos d]
      step as ⟨pc, kc⟩; step as ⟨a9, cw, t1, t2⟩
      rw [kc, if_neg (by omega)] at t1
      rw [kc, t1] at t2
      omega
    · rw [if_pos (by scalar_tac), if_pos c]
      have x8 := x8 c
      step as ⟨u1, g1⟩; step as ⟨u2, g2⟩; step as ⟨u3, g3⟩; step as ⟨u4, g4⟩; step as ⟨u5, g5⟩; step as ⟨u6, g6⟩; step as ⟨u7, cw, t1, t2⟩
      have p1 : 2 ^ i6.val ≤ 2 ^ u2.val := Nat.pow_le_pow_right two_pos (by omega)
      have p2 : 2 ^ u2.val ≤ 2 ^ 574 := Nat.pow_le_pow_right two_pos (by omega)
      have p0 : columns.val ≤ i6.val := by rw [e6]; exact Nat.le_mul_of_pos_right _ t0
      have p3 : 2 ^ u5.val ≤ 2 ^ u2.val := Nat.pow_le_pow_right two_pos (by omega)
      rw [g3, Nat.mod_eq_of_lt (by omega)] at g4
      have e15 : shift.val - 1 = u5.val := by omega
      have e16 : i6.val + columns.val - 1 = u2.val := by omega
      rw [g6, g4, if_neg (by omega)] at t1
      rw [g6, g4, t1] at t2
      rw [e15, e16]; omega)
  intro a9 e9
  step as ⟨i10, e10⟩
  apply spec_bind (put_nl _ _ _ (by scalar_tac)); intro k1 ⟨l1, ek⟩
  rw [e10, e5, Std.Array.val_to_slice, nl_nine, e9] at ek
  unfold offsets
  simp only [Bool.not_false, and_true, ← et, ← e6, ← vb, ← ek]
  by_cases c : i.val = 0
  · rw [if_pos (by simpa [ne] using c), if_pos c]
    step as ⟨i11, e11⟩
    apply spec_bind (put_nl _ _ _ (by scalar_tac)); intro k2 ⟨l2, ek2⟩
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, eb, e4.trans (if_pos c), eon, e5, e5', ejn, rfl, l2.trans (l1.trans hk), by rw [ek2, e11, Std.Array.val_to_slice, nl_nine, if_pos c]⟩
  · rw [if_neg (by simpa [ne] using c), if_neg c]
    exact (spec_ok _).2 ⟨rfl, rfl, rfl, eb, e4.trans (if_neg c), eon, e5, e5', ejn, rfl, l1.trans hk, (if_neg c).symm⟩

end NistP.Small.Aeneas.Param
