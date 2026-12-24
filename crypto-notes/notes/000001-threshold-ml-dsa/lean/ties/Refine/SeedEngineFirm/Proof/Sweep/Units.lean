import Refine.SeedEngineFirm.Statement.Sweep
import Refine.SeedEngine.Proof.Draw.Weights
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.Short
import Refine.SeedEngine.Proof.Large
import Refine.SeedEngine.Proof.ImageWeights
import Refine.SeedEngine.Proof.Images
/-! # Units in all rings, classes and rows -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {m : ℕ} {e : small.Small} {a b : Units} {x y : Weights}

theorem root_zeta (hm : Degree m) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 64) : Gr.Root m (zetaL m n) := ⟨two_pow_L hn, (zetaL_spec hm h1).1⟩
theorem elZ_eq (m n : ℕ) (a : Array U64 8#usize) : elZ m n a = Gr.el m (zetaL m n) a.val := Gr.along_el ..
/-- The words hold the weight in the Galois ring. -/
def IsZ (m : ℕ) (a : Array U64 8#usize) (w : (n : ℕ) → Lam n) : Prop :=
  (∀ c, m ≤ c → (nats a.val)[c]! = 0) ∧ ∀ n, 1 ≤ n → n ≤ 64 → elZ m n a = w n
theorem isZ_of {f : Result (Array U64 8#usize)} {w : (n : ℕ) → Lam n}
    (h : ∀ n, 1 ≤ n ∧ n ≤ 64 → f ⦃ r => Gr.Tail m r.val ∧ Gr.el m (zetaL m n) r.val = w n ⦄) : f ⦃ r => IsZ m r w ⦄ :=
  spec_mono (Gr.spec_all 1 (by omega) h) fun r hr => ⟨fun c hc => by rw [Gr.nats_at]; exact (hr 1 (by omega)).1 c hc,
    fun n h1 hn => by rw [elZ_eq]; exact (hr n ⟨h1, hn⟩).2⟩
theorem isZ_one (hm : Degree m) : IsZ m gr.ONE 1 :=
  ⟨fun c hc => by rw [Gr.nats_at]; exact (Gr.one_spec (z := (1 : ℤ)) (by have := hm.bounds; omega)).1 c hc,
    fun n _ _ => by rw [elZ_eq]; exact (Gr.one_spec (by have := hm.bounds; omega)).2⟩
theorem mulZ (he : IsSmall e m) {a b : Array U64 8#usize} {x y} (ha : IsZ m a x) (hb : IsZ m b y) :
    gr.mul e a b ⦃ r => IsZ m r fun n => x n * y n ⦄ :=
  isZ_of fun n h => spec_mono (Gr.mul_spec (root_zeta he.1 h.1 h.2) he a b) fun r hr =>
    ⟨hr.1, by rw [hr.2, ← elZ_eq, ← elZ_eq, ha.2 n h.1 h.2, hb.2 n h.1 h.2]⟩
theorem subZ (hm : Degree m) {a b : Array U64 8#usize} {x y} (ha : IsZ m a x) (hb : IsZ m b y) :
    gr.sub a b ⦃ r => IsZ m r fun n => x n - y n ⦄ := by
  refine isZ_of fun n h => spec_mono (Gr.spec_and (Gr.sub_words a b) (Gr.sub_spec (m := m) (z := zetaL m n) (two_pow_L h.2) hm.bounds.2.1 a b))
    fun r hr => ⟨fun c hc => ?_, by rw [hr.2, ← elZ_eq, ← elZ_eq, ha.2 n h.1 h.2, hb.2 n h.1 h.2]⟩
  by_cases h8 : c < 8
  · have e1 := ha.1 c hc; have e2 := hb.1 c hc
    rw [Gr.nats_at] at e1 e2
    rw [hr.1 c h8, core.num.U64.wrapping_sub_val_eq, e1, e2]; simp
  · exact Gr.past r (by simp; omega)
theorem embed_inverse (hm : Degree m) {n : ℕ} (h : 1 ≤ n) (y : GR m n) : embedL hm h (Ring.inverse y) = Ring.inverse (embedL hm h y) := by
  by_cases u : IsUnit y
  · exact map_unit_inverse _ u
  · rw [Ring.inverse_non_unit _ u, Ring.inverse_non_unit, map_zero]
    rwa [unit_L h, red_embedL, ← unit_G]
theorem embed_el (hm : Degree m) {n : ℕ} (h : 1 ≤ n) (l : List U64) : embedL hm h (Gr.el m (genG m n) l) = Gr.el m (zetaL m n) l := by
  rw [← Gr.along_el, embedL_along, Gr.along_el]
theorem inverseZ (he : IsSmall e m) {a : Array U64 8#usize} {x} (ha : IsZ m a x) :
    gr.inverse e a ⦃ r => IsZ m r fun n => Ring.inverse (x n) ⦄ :=
  isZ_of fun n h => spec_mono (Gr.inverse_spec h.2 he a) fun r hr =>
    ⟨hr.1, by rw [← embed_el he.1 h.1, hr.2, embed_inverse, embed_el, ← elZ_eq, ha.2 n h.1 h.2]⟩
theorem liftZ (hm : Degree m) (a : U8) (h : a.val < 2 ^ m) : gr.lift a ⦃ r => IsZ m r fun n => digits (zetaL m n) a.val ⦄ :=
  isZ_of fun _ _ => Gr.lift_spec a h hm.bounds.2.1

theorem one_spec (hm : Degree m) : IsUnits m Units.ONE 1 := by
  unfold Units.ONE
  exact ⟨isE_one hm, Residue.isQ_one, isS_one, isZ_one hm, Large.isP_one⟩
theorem times_spec (he : IsSmall e m) (ha : IsUnits m a x) (hb : IsUnits m b y) : Units.times a e b ⦃ r => IsUnits m r (x * y) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨g1, g2, g3, g4, g5⟩ := hb
  unfold Units.times
  refine spec_bind (mulZ he h4 g4) fun r4 e4 => spec_bind (Large.mulP _ _ h5 g5) fun r5 e5 => spec_bind (mulE_spec e _ _ he h1 g1) fun r1 e1 =>
    spec_bind (mulQ_spec _ _ h2 g2) fun r2 e2 => spec_bind (fp.mul_spec _ _ h3 g3) fun r3 e3 => (spec_ok _).2 ⟨e1, e2, e3, e4, e5⟩
theorem minus_spec (hm : Degree m) (ha : IsUnits m a x) (hb : IsUnits m b y) : Units.minus a b ⦃ r => IsUnits m r (x - y) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨g1, g2, g3, g4, g5⟩ := hb
  unfold Units.minus
  refine spec_bind (subZ hm h4 g4) fun r4 e4 => spec_bind (Large.subP _ _ h5 g5) fun r5 e5 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (subQ_spec _ _ h2 g2) fun r2 e2 => spec_bind (fp.sub_spec _ _ h3 g3) fun r3 e3 => (spec_ok _).2 ⟨?_, e2, e3, e4, e5⟩
  have := h1.xor g1
  rwa [← CharTwo.sub_eq_add] at this
theorem inverse_spec (he : IsSmall e m) (ha : IsUnits m a x) : Units.inverse a e ⦃ r => IsUnits m r x⁻¹ ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  unfold Units.inverse
  refine spec_bind (inverseZ he h4) fun r4 e4 => spec_bind (Large.inverseP_spec _ h5.1) fun r5 e5 => spec_bind (inverseE_spec e _ he h1) fun r1 e1 =>
    spec_bind (inverseQ_spec _ h2.1) fun r2 e2 => spec_bind (fp.inverse_spec _ h3) fun r3 e3 => (spec_ok _).2 ⟨e1, ?_, e3, e4, ?_⟩
  · rwa [h2.2] at e2
  · rwa [h5.2] at e5
theorem holder_spec (hm : Degree m) (j : Usize) (h : j.val + 1 < 2 ^ m) : Units.holder j ⦃ r => IsUnits m r (holderAt m j.val) ⦄ := by
  have m8 : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm.bounds.2.1
  unfold Units.holder
  step as ⟨i, hi⟩
  have hi : i.val = j.val := by rw [hi]; scalar_tac
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have h2 : i2.val = j.val := by rw [h2]; scalar_tac
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  have h4 : i4.val = j.val := by rw [h4]; scalar_tac
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have h6 : i6.val = j.val := by rw [h6]; scalar_tac
  step as ⟨i7, h7⟩
  refine spec_bind (liftZ hm i7 (by omega)) fun a ha => ?_
  step as ⟨i8, h8⟩
  have h8 : i8.val = j.val := by rw [h8]; scalar_tac
  step as ⟨i9, h9⟩
  rw [h7, h6] at ha
  exact ⟨⟨by show i1.val < _; omega, by show inE m i1.val = _; rw [h1, hi]; rfl⟩, Residue.isQ_of_val (h3.trans (by rw [h2])) (by unfold q; omega),
    isS_of_val (h5.trans (by rw [h4])) (by omega), ha, ⟨by show i9.val < _; unfold Large.P q; omega, by show ((i9.val : ℕ) : Large.Fp) = _; rw [h9, h8]; rfl⟩⟩
theorem slot_units {k : keys.Keys} (h : Valid k.terms) (s : Usize) (hs : s.val < k.terms.slots.val) :
    Units.slot k s ⦃ r => IsUnits (degreeOf k.terms) r (slotAt k.terms s.val) ⦄ := by
  obtain ⟨hm, hd⟩ := degree_of h
  have s16 : s.val < 32 := by obtain ⟨_, _, _, _, _, _, _⟩ := h; omega
  unfold Units.slot
  refine spec_bind (slot_spec k.terms s h hs) fun x hx => ?_
  step as ⟨i, hi⟩
  have hi : i.val = s.val := by rw [hi]; scalar_tac
  refine spec_bind (Large.subP _ i Large.isP_zero (y := s.val) ⟨by unfold Large.P q; omega, by rw [Large.resP, hi]⟩) fun r5 e5 => ?_
  step as ⟨i1, h1⟩
  have h1 : i1.val = s.val := by rw [h1]; scalar_tac
  refine spec_bind (subQ_spec _ i1 (Residue.isQ_of_val (n := 0) rfl (by decide)) (Residue.isQ_of_val h1 (by unfold q; omega))) fun r2 e2 => ?_
  step as ⟨i3, h3⟩
  have h3 : i3.val = s.val := by rw [h3]; scalar_tac
  refine spec_bind (fp.sub_spec _ i3 isS_zero (isS_of_val h3 (by omega))) fun r3 e3 => spec_bind (liftZ hm x hx.1) fun a ha => ?_
  have ex : x.val = if s.val = 0 then 0 else k.terms.n.val + s.val := inE_inj hm hx.1 (by split; exact Nat.two_pow_pos _; omega) (by
    rw [hx.2, slotE]; split <;> simp [inE])
  refine (spec_ok _).2 ⟨hx, by simpa [slotAt] using e2, by simpa [slotAt] using e3, ⟨ha.1, fun n p q => ?_⟩, by simpa [slotAt] using e5⟩
  rw [ha.2 n p q, ex]
  show _ = slotZ _ _ _
  rw [slotZ]; split <;> simp

theorem class_spec (ring : Ring) : firm.sweep.class ring ⦃ a b => a.val = unitClass ring ∧ b.val = perBlock (unitClass ring) ⦄ := by
  cases ring <;> simp [firm.sweep.class, unitClass, perBlock]
theorem row_spec (W : Words64) (he : IsSmall e m) (ring : Ring) (count : Usize) (wide : Bool) (h : count.val < 2 ^ 48) :
    firm.sweep.row e ring count wide ⦃ r => r.val = rowUnits m ring count.val wide ⦄ := by
  have := umax W
  have m8 := he.1.bounds.2.1
  have em := he.2.1
  have d1 := Residue.degree_val
  have d2 := degreeP_val
  have : e.m.val * count.val ≤ 8 * count.val := Nat.mul_le_mul_right _ (by omega)
  have : e.m.val * ((count.val + 7) / 8) ≤ 8 * ((count.val + 7) / 8) := Nat.mul_le_mul_right _ (by omega)
  cases ring <;> cases wide <;> simp only [firm.sweep.row, rowUnits, Bool.false_eq_true, if_false, if_true, spec_ok] <;> step*
theorem range_spec (W : Words64) : firm.sweep.RANGE ⦃ r => r.val = classRange ⦄ := by
  have w : System.Platform.numBits = 64 := W
  unfold firm.sweep.RANGE
  step as ⟨r, hr⟩
  rw [hr, page_val, Usize.size, Usize.numBits, UScalarTy.numBits, W]; rfl
theorem each_val : nats firm.sweep.EACH.val = [2, 4, 12, 4, 2] := by unfold firm.sweep.EACH; rfl
theorem rowSizes : RowSizes := fun W => ⟨range_spec W, each_val, fun ring => ⟨class_spec ring, fun _ _ count wide he h => row_spec W he ring count wide h⟩⟩

end Refine.SeedEngineFirm.Proof.Pass
