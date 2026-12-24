import Refine.Yedoma.Statement.Profile
import Refine.Yedoma.Proof.Basics
import Refine.SeedEngine.Proof.Pads.Short
import Refine.SeedEngine.Proof.Wire
import Refine.SeedEngine.Proof.Hash
/-! # Residues modulo p -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar Refine.SeedEngine Refine.SeedEngine.Proof
open _root_.seed_engine (fp.MOD fp.add fp.sub)
open Refine.Mldsa (Gives read squeeze_spec array_zeroize_returns)
open Pads (good good_succ good_le)

theorem short_mod : fp.MOD.val = 1021 := Pads.mod_val
@[step] theorem fp_reduce_spec (x : U32) : seed_engine.fp.reduce x ⦃ r => r.val = x.val % 1021 ⦄ := by
  unfold seed_engine.fp.reduce
  have hx : x.val < 2 ^ 32 := x.hBounds
  have hm := Pads.mod_val
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2, _⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have ei' : i.val = x.val := by rw [ei]; simp
  have e1' : i1.val = x.val * 2153793590 := by
    rw [e1, core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, ei']
    exact Nat.mod_eq_of_lt (by show _ * 2153793590 < _; omega)
  have e2' : i2.val = x.val * 2153793590 / 2 ^ 41 := by rw [e2, e1', Nat.shiftRight_eq_div_pow]
  have e3' : i3.val = i2.val := by rw [e3, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  have e4' : i4.val = i2.val * 1021 := by
    rw [e4, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32, e3', hm]; omega
  have e5' : i5.val = x.val - i2.val * 1021 := by
    rw [e5, core.num.U32.wrapping_sub_val_eq, Refine.Mldsa.size32, e4']; omega
  exact spec_mono (Pads.once_spec i5 (by omega)) fun r hr => by omega
@[step] theorem fp_add_spec (a b : U32) (ha : a.val < 1021) (hb : b.val < 1021) : fp.add a b ⦃ r => r.val = (a.val + b.val) % 1021 ⦄ :=
  Pads.fp_add a b ha hb
@[step] theorem fp_sub_spec (a b : U32) (ha : a.val < 1021) (hb : b.val < 1021) :
    fp.sub a b ⦃ r => r.val = (a.val + 1021 - b.val) % 1021 ⦄ :=
  spec_mono (Pads.fp_sub a b ha hb) fun r hr => by rw [hr, Nat.add_sub_assoc hb.le]; rfl
@[step] theorem fp_mul_spec (a b : U32) (ha : a.val < 1021) (hb : b.val < 1021) :
    seed_engine.fp.mul a b ⦃ r => r.val = a.val * b.val % 1021 ⦄ := by
  unfold seed_engine.fp.mul
  step as ⟨i, ei⟩
  have p : a.val * b.val ≤ 1021 * 1021 := Nat.mul_le_mul ha.le hb.le
  have e : i.val = a.val * b.val := by rw [ei, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32]; omega
  exact spec_mono (fp_reduce_spec i) fun r hr => by rw [hr, e]

theorem press_short (X : ℕ → ℕ) (out : Slice U32) (b : Array U8 272#usize) (a c : Usize) (hc : c.val ≤ 136)
    (ha : a.val + c.val ≤ out.val.length) (hb : ∀ k < c.val, X k = (b.val[2 * k]!).val + (b.val[2 * k + 1]!).val % 4 * 2 ^ 8) :
    seed_engine.fp.residues_loop0_loop0 ⟨0#usize, c⟩ out b a ⦃ r a' => r.val.length = out.val.length ∧ a'.val = a.val + (good 1021 X c.val).length ∧
      nats (r.val.take a'.val) = nats (out.val.take a.val) ++ good 1021 X c.val ⦄ := by
  unfold seed_engine.fp.residues_loop0_loop0
  refine index_loop _ (fun n (x : Slice U32 × Usize) => x.1.val.length = out.val.length ∧ x.2.val = a.val + (good 1021 X n).length ∧
      nats (x.1.val.take x.2.val) = nats (out.val.take a.val) ++ good 1021 X n) _ _ _ _ (by simp) ⟨rfl, rfl, by simp [good]⟩ ?_ ?_
  · rintro i it it' ⟨o, w⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [seed_engine.fp.residues_loop0_loop0.body, e, bind_tc_ok]
    have hq := Pads.mod_val
    have hk := good_le 1021 X i.val
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8, _⟩
    step as ⟨i9, hi9, _⟩
    step as ⟨x, hx, _⟩
    step as ⟨s, hs⟩
    step as ⟨i10, hi10⟩
    step as ⟨i11, hi11, _⟩
    step as ⟨i12, hi12⟩
    step as ⟨i13, hi13⟩
    have b0 : i3.val = (b.val[2 * i.val]!).val := by rw [hi3, U8.cast_U32_val_eq, hi2, ← hi1, getElem!_pos]
    have b1 : i7.val = (b.val[2 * i.val + 1]!).val := by rw [hi7, U8.cast_U32_val_eq, hi6, ← hi4, ← hi5, getElem!_pos]
    have l0 : (b.val[2 * i.val]!).val < 2 ^ 8 := UScalar.hBounds _
    have e8 : i8.val = i7.val % 2 ^ 2 := by rw [hi8]; exact and_low rfl
    have e9 : i9.val = i8.val * 2 ^ 8 := by rw [hi9, Nat.shiftLeft_eq, U32.size_eq]; omega
    have ex : x.val = X i.val := by rw [hx, or_high (k := 8) (by omega) e9, hb _ hi]; omega
    have xl : x.val < 2 ^ 10 := by rw [ex, hb _ hi]; omega
    have e5 : i13.val = if x.val < 1021 then 1 else 0 := by
      have : i11.val = if x.val < 1021 then 1 else 0 := by
        rw [hi11, hi10, ← hq]; exact top_of_sub (ty := .U32) (k := 31) rfl (by omega) (by omega)
      rw [hi13, hi12, U32.cast_Usize_val_eq, this]
    have l5 : i13.val ≤ 1 := by rw [e5]; split <;> omega
    have := out.property
    step as ⟨a1, ha1⟩
    have wl : w.val < o.val.length := by omega
    refine ⟨_, rfl, by simp [hs, h1], ?_, ?_⟩
    · dsimp only
      rw [ha1, e5, good_succ, ← ex, h2]
      split <;> simp [Nat.add_assoc]
    · dsimp only
      rw [ha1, e5, good_succ, ← ex, hs, Slice.set_val_eq, ← List.append_assoc, ← h3]
      split
      · rw [List.take_succ_eq_append_getElem (by simpa using wl), List.take_set_of_le le_rfl]
        simp [nats]
      · rw [Nat.add_zero, List.take_set_of_le le_rfl, List.append_nil]
  · rintro it it' ⟨o, w⟩ e h
    simp only [seed_engine.fp.residues_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem fp_residues_spec {st t i} (out : Slice U32) {l j} (h : Gives st t i)
    (e : manyBelowP t out.val.length i = some (l, j)) : seed_engine.fp.residues st out ⦃ st' r => nats r.val = l ∧ Gives st' t j ⦄ := by
  have key : seed_engine.fp.residues_loop0 st out (Array.repeat 272#usize 0#u8) 0#usize ⦃ st' r _ => nats r.val = l ∧ Gives st' t j ⦄ := by
    unfold seed_engine.fp.residues_loop0
    refine ghost_loop _ (fun m (x : mldsa.keccak.Stream × Slice U32 × Array U8 272#usize × Usize) => ∃ p l', m = j - p ∧ Gives x.1 t p ∧
      x.2.1.val.length = out.val.length ∧ x.2.2.2.val ≤ out.val.length ∧ l = nats (x.2.1.val.take x.2.2.2.val) ++ l' ∧
      manyBelowP t (out.val.length - x.2.2.2.val) p = some (l', j)) _ ?_ _ _ ⟨i, l, rfl, h, rfl, by simp, by simp [nats], by simpa using e⟩
    rintro m ⟨s, o, b, a⟩ ⟨p, l', rfl, h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold seed_engine.fp.residues_loop0.body
    dsimp only
    split
    · rename_i ha
      have ha : a.val < out.val.length := by scalar_tac
      step as ⟨i2, hi2⟩
      apply spec_bind (Pₘ := fun c : Usize => 0 < c.val ∧ c.val ≤ 136 ∧ a.val + c.val ≤ out.val.length)
      · split
        · step as ⟨c, hc⟩
          scalar_tac
        · rw [spec_ok]; scalar_tac
      rintro c ⟨c0, c1, c2⟩
      step as ⟨i3, hi3⟩
      step as ⟨s1, back, hs1, hs2, hs3⟩
      step with squeeze_spec s s1 h1 as ⟨s2, s3, g1, g2, g3⟩
      have l1 : s1.val.length = 2 * c.val := by rw [← hi3, ← hs2]
      rw [l1] at g1 g2 g3
      have rd : ∀ n < 2 * c.val, ((back s3).val[n]!).val = (t (p + n)).val := fun n hn => by
        have : (back s3).val[n]! = s3.val[n]! := by rw [hs3]; simp_lists
        have e := congrArg (fun y => (y.getD n 0).val) g2
        rw [bytes_getD (by omega)] at e
        rw [this, getElem!_pos s3.val n (by omega), e]
        simp [Refine.Mldsa.read, List.getD_eq_getElem?_getD, hn]
      step with press_short (fun k => double t (p + 2 * k)) o (back s3) a c c1 (by omega) (fun k hk => by
        rw [Pads.double_eq, rd _ (by omega), rd _ (by omega), Nat.add_assoc p]) as ⟨o2, a1, u1, u2, u3⟩
      obtain ⟨l'', m1, m2⟩ := Pads.short_pass h5 c.val (by omega)
      have far := (Pads.manyBelowP_facts h5).2.2
      have kl := good_le 1021 (fun k => double t (p + 2 * k)) c.val
      refine .inl ⟨_, _, rfl, ?_, p + 2 * c.val, l'', rfl, g3, u1.trans h2, by dsimp only; omega, ?_, ?_⟩
      · omega
      · dsimp only
        rw [h4, m1, u3, List.append_assoc]
      · dsimp only
        rwa [u2, ← Nat.sub_sub]
    · rename_i ha
      have ha : a.val = out.val.length := by scalar_tac
      rw [ha, Nat.sub_self] at h5
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h5)
      rw [ha, ← h2, List.take_length, List.append_nil] at h4
      exact (spec_ok _).2 (.inr ⟨_, rfl, h4.symm, h1⟩)
  unfold seed_engine.fp.residues
  step with key as ⟨u, r, b, h1, h2⟩
  obtain ⟨y, hy⟩ := array_zeroize_returns (yedoma.zeroize.Zeroize.Blanket yedoma.U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b
  rw [hy, bind_tc_ok, spec_ok]
  exact ⟨h1, h2⟩

theorem Proof.onShort : OnShort := ⟨fp_reduce_spec, fun a b ha hb => ⟨fp_add_spec a b ha hb, fp_sub_spec a b ha hb, fp_mul_spec a b ha hb⟩,
  fun _ _ _ out _ _ h e => fp_residues_spec out h e⟩

end Refine.Yedoma
