import Refine.SeedEngine.Proof.Bundle.Field
import Refine.SeedEngine.Statement.CoversShort
import Refine.SeedEngine.Proof.Short
/-! # Sums and products of residues modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof
open Finset Residue
theorem isS_get {l : List U32} (h : RedS l) (i : ℕ) : IsS l[i]! (resS l[i]!) := isS_self (redS_get h i)
theorem resS_past {l : List U32} {i : ℕ} (h : l.length ≤ i) : resS l[i]! = 0 := by
  rw [getElem!_neg l i (by omega)]; rfl
theorem mul_add_short {x y z} (a b c : U32) (ha : IsS a x) (hb : IsS b y) (hc : IsS c z) :
    fp.reduce (core.num.U32.wrapping_add (core.num.U32.wrapping_mul a b) c) ⦃ r => IsS r (z + x * y) ⦄ := by
  refine spec_mono (fp.reduce_spec _) fun r hr => ?_
  have p := short_prod ha.1 hb.1
  have := hc.1
  rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, Refine.Mldsa.size32, Nat.mod_eq_of_lt (a := a.val * b.val) (by omega),
    Nat.mod_eq_of_lt (a := a.val * b.val + c.val) (by omega)] at hr
  have := isS_mod hr
  rwa [Nat.cast_add, Nat.cast_mul, ← resS, ← resS, ← resS, ha.2, hb.2, hc.2, add_comm] at this
theorem field_scaledS_spec {y : Fs} (sum x : Slice U32) (a : U32) (ha : IsS a y) (hs : RedS sum.val) (hx : RedS x.val)
    (hl : x.val.length ≤ sum.val.length) :
    bundle.Field.add_scaled ⟨true⟩ sum x a ⦃ r => r.val.length = sum.val.length ∧ RedS r.val ∧
      ∀ i : ℕ, resS r.val[i]! = resS sum.val[i]! + y * resS x.val[i]! ⦄ := by
  simp only [bundle.Field.add_scaled, if_true]
  unfold bundle.Field.add_scaled_loop0
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = sum.val.length ∧ RedS r.val ∧
    ∀ i : ℕ, resS r.val[i]! = resS sum.val[i]! + if i < k then y * resS x.val[i]! else 0) _ _ _ _ (by simp) ⟨rfl, hs, by simp⟩ ?_ ?_
  · rintro i it it' s hi n ⟨l, hr, p⟩
    have hi : i.val < x.val.length := by simpa using hi
    simp only [bundle.Field.add_scaled_loop0.body, n, bind_tc_ok]
    refine spec_bind (slice_at_spec x i hi) ?_
    rintro _ rfl
    simp only [lift, bind_tc_ok]
    refine spec_bind (slice_at_spec s i (by omega)) ?_
    rintro _ rfl
    refine spec_bind (mul_add_short _ _ _ ha (isS_get hx _) (isS_get hr _)) fun v hv => ?_
    step as ⟨s', hs'⟩
    have e : s'.val = s.val.set i.val v := by rw [hs']; simp
    refine ⟨_, rfl, by simp [e, l], fun z hz => ?_, fun j => ?_⟩
    · rcases List.mem_or_eq_of_mem_set (e ▸ hz) with c | rfl
      exacts [hr z c, hv.1]
    · by_cases c : j = i.val
      · subst c
        have := p i.val
        rw [if_neg (by omega), add_zero] at this
        rw [if_pos (by omega), ← this, ← hv.2, e]; congr 1; simp_lists
      · have : s'.val[j]! = s.val[j]! := by rw [e]; simp_lists
        rw [this, p j]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' s n ⟨l, hr, p⟩
    simp only [bundle.Field.add_scaled_loop0.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, hr, fun i => ?_⟩
    rw [p i]; congr 1
    split
    · rfl
    · rename_i c
      rw [resS_past (by simpa using Nat.le_of_not_lt c), mul_zero]
theorem zerosS_spec {y : Fs} (t : keys.Terms) (x : U32) (but : Usize) (crew : U32) (h : Valid t) (hx : IsS x y) :
    bundle.Field.zeros ⟨true⟩ t x but crew ⦃ r => IsS r ((∏ s ∈ (Finset.range t.slots.val).erase but.val, (y - slotS s)) *
      ∏ l ∈ Finset.range t.n.val \ members crew.val, (y - pointS l)) ⦄ := by
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  unfold bundle.Field.zeros
  refine spec_bind (Pₘ := fun o => IsS o (∏ s ∈ (range t.slots.val).erase but.val, (y - slotS s))) ?_ fun o0 h0 => ?_
  · unfold bundle.Field.zeros_loop0
    refine index_loop _ (fun k (o : U32) => IsS o (∏ s ∈ (range k).erase but.val, (y - slotS s))) _ _ _ _ (by simp)
      (by simpa using isS_one) ?_ ?_
    · intro u it it' o hu n ho
      simp only [bundle.Field.zeros_loop0.body, n, bind_tc_ok, bundle.Field.add, bundle.Field.mul, if_true, lift]
      show (if _ then _ else _) ⦃ _ ⦄
      split
      · have ne : u.val ≠ but.val := by scalar_tac
        refine spec_bind (fp.add_spec _ _ hx (isS_of_val (cast_word (by omega)) (by omega))) fun a ha => ?_
        refine spec_bind (fp.mul_spec _ _ ho ha) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [prod_erase_succ, if_pos ne, slotS, sub_neg_eq_add]
      · have ne : ¬ u.val ≠ but.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rwa [prod_erase_succ, if_neg ne, mul_one]⟩
    · intro it it' o n ho
      simp only [bundle.Field.zeros_loop0.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · unfold bundle.Field.zeros_loop1
    refine index_loop _ (fun k (o : U32) => IsS o ((∏ s ∈ (range t.slots.val).erase but.val, (y - slotS s)) *
      ∏ l ∈ range k \ members crew.val, (y - pointS l))) _ _ _ _ (by simp) (by simpa using h0) ?_ ?_
    · intro l it it' o hl n ho
      simp only [bundle.Field.zeros_loop1.body, n, bind_tc_ok, prod_outside_succ _ _ _ (show l.val < 32 by omega), bundle.Field.sub,
        bundle.Field.mul, if_true]
      step as ⟨i, ei⟩
      step as ⟨b, eb⟩
      have hb := zero_bit ei (eb.trans (UScalar.val_and ..))
      split
      · have c : ¬ crew.val.testBit l.val := hb.1 (by scalar_tac)
        simp only [lift, bind_tc_ok]
        have cl := cast_word (j := l) (by omega)
        step as ⟨z, ez⟩
        have hz : IsS z (pointS l.val) := isS_of_val (n := l.val + 1) (by omega) (by omega)
        refine spec_bind (fp.sub_spec _ _ hx hz) fun a ha => spec_bind (fp.mul_spec _ _ ho ha) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rwa [if_neg c, ← mul_assoc]
      · have c : crew.val.testBit l.val := by by_contra c; have := hb.2 c; scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rwa [if_pos c, mul_one]⟩
    · intro it it' o n ho
      simp only [bundle.Field.zeros_loop1.body, n, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩

end Refine.SeedEngine.Batch.Proof
