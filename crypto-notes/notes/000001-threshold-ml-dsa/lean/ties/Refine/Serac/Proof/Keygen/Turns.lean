import Refine.Serac.Statement.Keygen
import Refine.Serac.Proof.Programs.Items
/-! # The calls of a program whose places take their panels in turn -/
noncomputable section
namespace Refine.Serac.Proof.Scripts.OnKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item lists weight Gate.xor Gate.and Gate.flip Gate.keep Gate.add Gate.addFrom)
open Refine.NunatakCores.Proof (bind_ok run_bind run_pure run_map run_bind_ok item_ok vec_val add_runs)
open Refine.NunatakCores.Proof.Lay
open Refine.NunatakCores.Proof.Sim (single_vec)
open seed_engine.program (Plan Program Wire Public Form Family)
open Refine.SeedEngine.Batch (Ring)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open Refine.NunatakCores (word32 Serves)
open Refine.Serac.Keygen
open serac.keygen (program.Turns)
variable {α β : Type} {p : profile.Profile} {c c' : Program × ℕ}

/-- The state of the code. -/
def tr (p : profile.Profile) (c : Program × ℕ) : program.Turns := ⟨c.1, p.cores.n, p.cores.f, word c.2⟩
theorem call_ok' {g : Program → Result (α × Program)} {a} (h : call g c = ok (a, c')) : g c.1 = ok (a, c'.1) ∧ c'.2 = c.2 := by
  obtain ⟨⟨b, x⟩, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ : b = a ∧ (x, c.2) = c' := by simpa using h2
  exact ⟨h1, rfl⟩
theorem tr_with (h : c'.2 = c.2) : { tr p c with program := c'.1 } = tr p c' := by simp [tr, h]
theorem source_eq {y ring n a} (count : Usize) (hn : count.val = n) (h : source y ring n c = ok (a, c')) :
    Program.source (tr p c).program y ring count = ok (a, c'.1) ∧ c'.2 = c.2 := by
  rw [word_eq hn]; exact call_ok' h
theorem given_eq {ring n r a} (count ready : Usize) (hn : count.val = n) (hr : ready.val = r) (h : given ring n r c = ok (a, c')) :
    Program.given (tr p c).program ring count ready 0#u32 = ok (a, c'.1) ∧ c'.2 = c.2 := by
  rw [word_eq hn, word_eq hr]; exact call_ok' h
theorem givenP_eq {n r a} (count ready : Usize) (hn : count.val = n) (hr : ready.val = r) (h : given .P n r c = ok (a, c')) :
    program.Turns.given (tr p c) count ready = ok (a, tr p c') ∧ c'.2 = c.2 := by
  obtain ⟨e, k⟩ := given_eq (p := p) count ready hn hr h
  exact ⟨by simp only [program.Turns.given, e, bind_tc_ok, unc, tr_with k], k⟩
theorem product_eq' (a b : Wire) (e : Option Wire) : Form.product a b e = ok (product a b e) := product_eq a b e
theorem plus_eq (a b c : Usize) (h : a.val + b.val = c.val) : (a + b : Result Usize) = ok c := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (show (a + b : Result Usize) ⦃ y => y = c ⦄ by step as ⟨y, hy⟩; scalar_tac)
  rw [e, hy]
theorem candidates_eq : keygen.program.after.CANDIDATES = ok 5#usize := by
  unfold keygen.program.after.CANDIDATES keygen.program.after.SQUARES; exact plus_eq _ _ _ rfl
theorem under_eq : keygen.program.after.UNDER = ok 6#usize := by
  unfold keygen.program.after.UNDER; rw [candidates_eq, bind_tc_ok]; exact plus_eq _ _ _ rfl
theorem sums_eq : keygen.program.after.SUMS = ok 7#usize := by unfold keygen.program.after.SUMS; rw [under_eq, bind_tc_ok]; exact plus_eq _ _ _ rfl
theorem masks_eq : keygen.program.after.MASKS = ok 13#usize := by unfold keygen.program.after.MASKS; rw [sums_eq, bind_tc_ok]; exact plus_eq _ _ _ rfl
theorem test_eq : keygen.program.after.TEST = ok 14#usize := by unfold keygen.program.after.TEST; rw [masks_eq, bind_tc_ok]; exact plus_eq _ _ _ rfl
theorem rho_eq : keygen.program.after.RHO = ok 15#usize := by unfold keygen.program.after.RHO; rw [test_eq, bind_tc_ok]; exact plus_eq _ _ _ rfl
theorem bits_spec : keygen.program.BITS ⦃ r => r.val = 188 ⦄ := by
  unfold keygen.program.BITS keygen.program.TOP_DIGITS keygen.program.CANDIDATES keygen.program.DIGITS
  step*
theorem cycle : ∀ n ≤ 25, ∀ size ≤ n, ∀ first < n, let low := (2 ^ size - 1) * 2 ^ first
    (low ||| low / 2 ^ n) &&& (2 ^ n - 1) = ∑ i ∈ Finset.range size, 2 ^ ((first + i) % n) := by decide +kernel
theorem shl64 (x : U64) (k : Usize) (hk : k.val < 64) (h : x.val * 2 ^ k.val < 2 ^ 64) : (x <<< k : Result U64) ⦃ r => r.val = x.val * 2 ^ k.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, U64.size_eq]
  exact Nat.mod_eq_of_lt h

variable (W : Words64) (hp : Row p) (hc : c.2 ≤ 1000)
include W hp hc
theorem panel_eq {x U} (h : panel p x c = ok (U, c')) : program.Turns.panel (tr p c) x = ok (U, tr p c') ∧ c'.1 = c.1 ∧ c'.2 = c.2 + 1 := by
  have z := hp.fields
  have mx := NunatakCores.Proof.Sim.max_eq W
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  refine ⟨pair_eq ?_, rfl, rfl⟩
  have v : (word c.2).val = c.2 := word_val (by omega)
  unfold program.Turns.panel
  simp only [tr]
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun w : Bool => w = decide ¬ (x.products.val = [] ∧ x.star = none)) ?_ ?_
  · split <;> cases hs : x.star <;> simp_all [core.option.Option.is_some]
  rintro w hw
  step as ⟨first, hf⟩
  have hf' : first.val < p.cores.n.val := by rw [hf]; exact Nat.mod_lt _ (by omega)
  simp only [lift, bind_tc_ok]
  have e : (UScalar.cast_fromBool .Usize w).val + 1 = if x.products.val = [] ∧ x.star = none then 1 else 2 := by
    rw [UScalar.cast_fromBool_val_eq, hw]; split <;> simp [*]
  have : (UScalar.cast_fromBool .Usize w).val ≤ 1 := by split at e <;> omega
  step as ⟨i1, h1⟩
  have : i1.val * p.cores.f.val ≤ 2 * p.cores.f.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i2, h2⟩
  step as ⟨size, hs⟩
  have p1 : 2 ^ size.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ first.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p3 : 2 ^ p.cores.n.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have o1 := Nat.one_le_two_pow (n := size.val)
  have o3 := Nat.one_le_two_pow (n := p.cores.n.val)
  step with shl64 1#u64 size (by omega) (by simp; omega) as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have h5 : i5.val = 2 ^ size.val - 1 := by rw [h5, h4]; simp
  step with shl64 i5 first (by omega) (by
    have := Nat.mul_le_mul (show i5.val ≤ 2 ^ 25 by omega) p2
    omega) as ⟨low, hl⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step with shl64 1#u64 p.cores.n (by omega) (by simp; omega) as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  have h10 : i10.val = 2 ^ p.cores.n.val - 1 := by rw [h10, h9]; simp
  have key := cycle p.cores.n.val (by omega) size.val (by omega) first.val hf'
  have lt : ((low ||| i7) &&& i10).val < 2 ^ 32 := by rw [UScalar.val_and]; exact Nat.and_le_right.trans_lt (by omega)
  refine ⟨set_eq ?_, by rw [word_eq (x := i6) (by rw [h6, v])]⟩
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (show _ < 2 ^ UScalarTy.U32.numBits from lt), UScalar.val_and, UScalar.val_or, h7, Nat.shiftRight_eq_div_pow, h10, hl, h5, key, hs, h2, h1,
    Nat.add_comm 1 (UScalar.cast_fromBool .Usize w).val, e, hf, v]
  simp only [Nat.mod_add_mod]
theorem keep_eq {x n a} (after : Usize) (ha : after.val = n) (h : keep p x n c = ok (a, c')) :
    program.Turns.keep (tr p c) x after = ok (a, tr p c') ∧ c'.2 = c.2 + 1 := by
  replace h := run_bind_ok h
  obtain ⟨U, d, u, h⟩ := h
  obtain ⟨e1, e2, e3⟩ := panel_eq W hp hc u
  obtain ⟨e4, e5⟩ := call_ok' h
  rw [← word_eq ha] at e4
  exact ⟨by simp only [program.Turns.keep, e1, bind_tc_ok, unc, show (tr p d).program = d.1 from rfl, e4, tr_with e5], by omega⟩
theorem open_eq {x n a} (after : Usize) (ha : after.val = n) (h : «open» p x n c = ok (a, c')) :
    program.Turns.open (tr p c) x after = ok (a, tr p c') ∧ c'.2 = c.2 + 1 := by
  replace h := run_bind_ok h
  obtain ⟨U, d, u, h⟩ := h
  obtain ⟨e1, e2, e3⟩ := panel_eq W hp hc u
  obtain ⟨e4, e5⟩ := call_ok' h
  rw [← word_eq ha] at e4
  exact ⟨by simp only [program.Turns.open, e1, bind_tc_ok, unc, show (tr p d).program = d.1 from rfl, e4, tr_with e5], by omega⟩
theorem star_eq {x y a} (h : star p x y c = ok (a, c')) : program.Turns.star (tr p c) x y = ok (a, tr p c') ∧ c'.2 = c.2 + 1 := by
  simpa only [program.Turns.star, new_vec] using keep_eq W hp hc 0#usize rfl h
theorem shows_eq {ring n r a} (count ready : Usize) (hn : count.val = n) (hr : ready.val = r) (h : shows p ring n r c = ok (a, c')) :
    program.Turns.shown (tr p c) ring count ready = ok (a, tr p c') ∧ c'.2 = c.2 + 1 := by
  replace h := run_bind_ok h
  obtain ⟨w, d, u1, h⟩ := h
  replace h := run_bind_ok h
  obtain ⟨o, d', u2, h⟩ := h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨e1, e2⟩ := given_eq (p := p) count ready hn hr u1
  obtain ⟨e3, e4⟩ := open_eq W hp (c := d) (by omega) 0#usize rfl u2
  exact ⟨by simp only [program.Turns.shown, e1, bind_tc_ok, unc, linear_eq, tr_with e2, e3], by omega⟩
omit hc in
theorem run_spec (count k : Usize) (hk : k.val < N p) (hn : count.val ≤ 4000) :
    program.Turns.run (tr p c) count k ⦃ r => r.val = (k.val + 1) * count.val / N p - k.val * count.val / N p ⦄ := by
  have z := hp.fields
  have mx := NunatakCores.Proof.Sim.max_eq W
  have nn : N p = p.cores.n.val := rfl
  have a : (k.val + 1) * count.val ≤ 25 * 4000 := Nat.mul_le_mul (by omega) hn
  have b : k.val * count.val ≤ (k.val + 1) * count.val := Nat.mul_le_mul_right _ (by omega)
  unfold program.Turns.run
  simp only [tr]
  step as ⟨i, h0⟩
  rw [← h0] at a b
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have : i4.val ≤ i2.val := by rw [h2, h4, h1, h3]; exact Nat.div_le_div_right b
  step as ⟨r, hr⟩
  rw [hr, h2, h4, h1, h3, h0]

end Refine.Serac.Proof.Scripts.OnKeys
