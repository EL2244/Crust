import Refine.FrazilLarge.Statement.Stock
import Refine.FrazilLarge.Proof.Facts
import Refine.FrazilLarge.Proof.Keys.Seen
import Refine.FrazilLarge.Proof.View.Traces
import Refine.LargeEngine.Proof.Matrices.Cells
import Refine.SeedEngine.Proof.K.Pack
import Refine.Mldsa.Proof.Scalar
/-! # Kits and loads -/
noncomputable section
namespace Refine.FrazilLarge.Stock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open frazil_large.items (Order Nonces Kits)
open frazil_large.stock (Attempt Kit Load Held)
open large_engine.base (Planes)
open Refine.LargeEngine.Proof Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Gauss Finset

theorem wipe_parts {N : Usize} (v : Array seed_engine.k.K N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨z, e, -⟩ := spec_imp_exists defaultK_spec
  obtain ⟨m, e'⟩ := each_ok (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨z, e⟩) v.val
  rw [Array.Insts.ZeroizeZeroize.zeroize, e']; simp
theorem powers_E : seed_engine.k.K.powers stock.E ⦃ ArePowers 8 ⦄ := powers_spec _ (by unfold stock.E; exact ⟨eight, rfl, rfl⟩)
/-- The sum along the powers of ζ. -/
theorem dot_powers {z : Array seed_engine.k.K 8#usize} (hz : ArePowers 8 z) (x : Array seed_engine.k.K 8#usize) :
    seed_engine.k.K.dot z.to_slice x.to_slice ⦃ r => elK r = ∑ c ∈ range 8, zeta 8 ^ c * elK x.val[c]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, to_slice_val, to_slice_val, dot_range _ _ (by simp [elsK]), show (elsK z.val).length = 8 by simp [elsK]]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  rw [elsK_getD _ (by simpa using hc), elsK_getD _ (by simpa using hc), power_at hz hc, if_pos hc]
theorem elK_lanes (x : seed_engine.k.K) : elK x = ∑ a ∈ range 256, (LargeEngine.lane .Bit x.val a : K) * gen ^ a := by
  simp only [elK_bits, LargeEngine.lane, nats_getD!]
/-- An element whose lanes from n on are zero. -/
theorem elK_short (x : seed_engine.k.K) {n : ℕ} (hn : n ≤ 256) (f : ℕ → ℕ) (h : ∀ a < 256, LargeEngine.lane .Bit x.val a = if a < n then f a else 0) :
    elK x = ∑ a ∈ range n, (f a : K) * gen ^ a := by
  rw [elK_lanes, ← sum_subset (range_subset_range.2 hn) fun a ha ha' => by rw [h a (mem_range.1 ha), if_neg (by simpa using ha')]; simp]
  exact sum_congr rfl fun a ha => by rw [h a ((mem_range.1 ha).trans_le hn), if_pos (mem_range.1 ha)]
theorem zero_val : seed_engine.k.K.ZERO.val = List.replicate 4 0#u64 := by simp [seed_engine.k.K.ZERO]

@[step] theorem bit_spec (y : Kit) (j : Usize) (hj : j.val < 128) : Kit.bit y j ⦃ r => elK r = verdict y j.val ⦄ := by
  unfold Kit.bit stock.Kit.bit_loop
  refine spec_bind (fill_loop _ (fun c v => elK v = kitBit y c j.val) _ _ _ (by simp) (by simp) ?_ ?_) fun x hx => ?_
  · intro c it it' o _ hc e _ h
    have hc : c.val < 8 := hc
    have z := h c.val (.inr le_rfl)
    rw [Array.repeat_val, bang_replicate _ (show c.val < (8#usize).val from hc)] at z
    simp only [stock.Kit.bit_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨i, hi⟩
    rw [aget y.bits i (show _ < 16 by omega), bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨w, hw⟩
    step as ⟨u, back, hu, hback⟩
    rw [aput u 0#usize _ (by simp), bind_tc_ok, hback]
    refine (spec_ok _).2 ⟨_, ?_, rfl⟩
    rw [elK_short _ (n := 1) (by omega) fun _ => kitBit y c.val j.val]
    · simp
    · intro l hl
      rw [Array.set_val_eq, lane_set, hu, ← bang (by simpa using hc), z, zero_val, lane_zeros rfl]
      have bit : (w &&& 1#u64).val = kitBit y c.val j.val := by
        rw [UScalar.val_and, hw, kitBit, LargeEngine.lane, nats_getD!, show (128 * c.val + j.val) / 64 = i.val by omega,
          show (128 * c.val + j.val) % 64 = k.val by omega, Nat.testBit]
        show _ &&& 1 = _
        rw [Nat.and_comm, Nat.one_and_eq_mod_two]
        rcases Nat.mod_two_eq_zero_or_one ((y.bits.val[i.val]!).val >>> k.val) with t | t <;> rw [t] <;> rfl
      have lt : kitBit y c.val j.val < 2 := lane_bit_lt _ _
      rw [bit]
      by_cases c0 : l = 0
      · subst c0
        rcases (by omega : kitBit y c.val j.val = 0 ∨ kitBit y c.val j.val = 1) with t | t <;> rw [t] <;> simp [per, pick]
      · rw [if_neg (show ¬ l < 1 by omega)]
        split
        · rename_i t
          have : 2 ≤ 2 ^ (l % per .Bit) := Nat.one_lt_two_pow (by simp [per] at t ⊢; omega)
          rw [pick, Nat.testBit_lt_two_pow (by omega)]; rfl
        · rfl
  · intro it it' o e
    simp only [stock.Kit.bit_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
  · refine spec_bind powers_E fun z hz => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (dot_powers hz x) fun r hr => spec_bind (wipe_parts x) fun _ _ => (spec_ok _).2 ?_
    rw [hr, verdict]
    exact sum_congr rfl fun c hc => by rw [hx.1 c (by simp) (mem_range.1 hc)]

theorem kit_unique {p x sets i} {y y' : Kit} (h : IsKit p x sets i y) (h' : IsKit p x sets i y') : y = y' := by
  have point {a b : Element} (e : pointIn a = pointIn b) : a = b :=
    Aeneas.Std.Array.ext _ _ (IsRow.unique (View.pointIn_elem a) (by rw [e]; exact View.pointIn_elem b) (a.property.trans b.property.symm))
  have bits : y.bits = y'.bits := Aeneas.Std.Array.ext _ _ <| lane_ext (ρ := .Bit) rfl (y.bits.property.trans y'.bits.property.symm) fun l hl => by
    have hl : l < 64 * 16 := by simpa [per] using hl
    have := (h.bits (l / 128) (by omega) (l % 128) (by omega)).trans (h'.bits (l / 128) (by omega) (l % 128) (by omega)).symm
    rwa [Int.natCast_inj, kitBit, kitBit, Nat.div_add_mod] at this
  have := UScalar.eq_of_val_eq (h.lane.trans h'.lane.symm)
  have := point (h.rho.trans h'.rho.symm)
  have := point (h.cover.trans h'.cover.symm)
  cases y; cases y'; simp_all
/-- The set of item i is under the sets. -/
theorem set_lt {p : Profile} (hp : Seated p) {o : Order} {i : ℕ} (hi : i < o.count.val) : i / valuesOf p < setsOf p o :=
  (Nat.div_lt_iff_lt_mul (by have := hp.values; omega)).2 (by have := hp.sets_room o; omega)

/-- Plane c as words. -/
theorem plane_words {Self : Type} {ty : UScalarTy} (B : large_engine.base.Base Self (UScalar ty)) {ρ : Ring} [Laws B ρ]
    {x : Planes Self (UScalar ty)} {a n : ℕ} (h : Shaped ρ x a n) (c : Usize) (hc : c.val < a) :
    Planes.plane B x c ⦃ r => r.val.length = wordsFor ρ n ∧ ∀ i, (seen ρ x).val c.val i = LargeEngine.lane ρ r.val i ⦄ := by
  refine spec_mono (LargeEngine.Calls.Planes.plane_words B x c (by rw [h.length, h.planes, h.count]) (h.planes ▸ hc)) fun r hr => ⟨?_, fun i => by rw [hr, seen_val]⟩
  have := succ_mul_le (n := wordsFor ρ n) hc
  rw [hr, h.count]; simp [h.length]; omega
variable [W : Fact Words64]
@[step] theorem kit_spec (p : Profile) (x : Kits) (sets i : Usize) (o : Order) (hx : FitKits p o x) (hp : Seated p) (ho : Bounded o)
    (hs : sets.val = setsOf p o) (hi : i.val < o.count.val) : Kit.of p x sets i ⦃ IsKit p x sets.val i.val ⦄ := by
  have big := usize_big
  have hv := hp.values
  have hs' := hp.sets_le ho
  have lt := set_lt hp hi
  unfold Kit.of
  refine spec_bind (Calls.Profile.values_spec p hp) fun n hn => ?_
  step as ⟨v, ev⟩
  refine spec_bind (Calls.Profile.values_spec p hp) fun n' hn' => ?_
  step as ⟨t, et⟩
  step as ⟨l, el⟩
  rw [hn] at ev; rw [hn'] at et
  have vlt : v.val < valuesOf p := ev ▸ Nat.mod_lt _ (by omega)
  have r1 : v.val / 4 * sets.val + t.val < p.terms.slots.val * sets.val := index_lt (by unfold valuesOf at vlt; omega) (by omega)
  have r2 : v.val * sets.val + t.val < valuesOf p * sets.val := index_lt vlt (by omega)
  have r3 : valuesOf p * sets.val ≤ 68 * 144 := Nat.mul_le_mul hv.2 (by omega)
  have r4 : v.val / 4 * sets.val ≤ v.val * sets.val := Nat.mul_le_mul_right _ (by omega)
  have h : stock.Kit.of_loop ⟨0#usize, 8#usize⟩ x sets i v t (Array.repeat 8#usize 0#u64) (Array.repeat 8#usize 0#u64) (Array.repeat 16#usize 0#u64)
      ⦃ a b d => ∀ c < 8, ((a.val[c]!).val : ℤ) = (seen .Wide x.rho).val c (v.val / 4 * sets.val + t.val) ∧
        ((b.val[c]!).val : ℤ) = (seen .Wide x.cover).val c i.val ∧
        ∀ j < 128, (LargeEngine.lane .Bit d.val (128 * c + j) : ℤ) = (seen .Bit x.bits).val c (128 * (sets.val * v.val + t.val) + j) ⦄ := by
    unfold stock.Kit.of_loop
    refine index_loop _ (fun k (s : Element × Element × Array U64 16#usize) => ∀ c < k,
      ((s.1.val[c]!).val : ℤ) = (seen .Wide x.rho).val c (v.val / 4 * sets.val + t.val) ∧
        ((s.2.1.val[c]!).val : ℤ) = (seen .Wide x.cover).val c i.val ∧
        ∀ j < 128, (LargeEngine.lane .Bit s.2.2.val (128 * c + j) : ℤ) = (seen .Bit x.bits).val c (128 * (sets.val * v.val + t.val) + j))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro c it it' ⟨a, b, d⟩ hc e h
      have hc : c.val < 8 := hc
      have ld : d.val.length = 16 := d.property
      simp only [stock.Kit.of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (plane_words _ hx.rho c hc) fun s ⟨ls, es⟩ => ?_
      rw [wordsFor_of_ne (ρ := .Wide) nofun, ← hs] at ls
      step as ⟨i0, e0⟩
      rw [← e0] at r1 r4
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      rw [sget s i2 (by omega), bind_tc_ok]
      refine spec_bind (plane_words _ hx.cover c hc) fun s1 ⟨ls1, es1⟩ => ?_
      rw [wordsFor_of_ne (ρ := .Wide) nofun] at ls1
      rw [sget s1 i (by omega), bind_tc_ok, aput a c _ hc, bind_tc_ok, aput b c _ hc, bind_tc_ok]
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨i7, e7⟩
      step as ⟨s2, back, _, l2, hback⟩
      refine spec_bind (plane_words _ hx.bits c hc) fun s3 ⟨ls3, es3⟩ => ?_
      rw [wordsFor_bit, ← hs, Nat.mul_assoc, Nat.mul_comm sets.val] at ls3
      have cells := Calls.CELLS_val
      step as ⟨i8, e8⟩
      have e8 : i8.val = 2 := by omega
      rw [Nat.mul_comm v.val] at r2 r4
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      rw [e8] at e11
      have room : i11.val + 2 ≤ s3.val.length := by omega
      step as ⟨s4, e4, l4⟩
      have room' : 2 ≤ s4.val.length := by rw [e4, List.length_drop]; omega
      step as ⟨s5, e5', l5⟩
      step as ⟨s6, e6'⟩
      have l5 : s5.val.length = 2 := l5
      refine ⟨_, rfl, fun k hk => ?_⟩
      simp only [Array.set_val_eq, bang_set _ (show c.val < a.val.length by simpa using hc), bang_set _ (show c.val < b.val.length by simpa using hc),
        hback, e6', lane_setSlice _ _ (show i5.val + s5.val.length ≤ d.val.length by omega), per, l5]
      by_cases u : k = c.val
      · subst u
        refine ⟨by rw [if_pos rfl, es, lane_of_ne (ρ := .Wide) nofun, nats_getD!, e2, e1, e0],
          by rw [if_pos rfl, es1, lane_of_ne (ρ := .Wide) nofun, nats_getD!], fun j hj => ?_⟩
        rw [if_pos (by omega), es3, e5', e4, lane_slice, if_pos (by simp [per]; omega), lane_drop]
        congr 2; simp [per]; omega
      · rw [if_neg u, if_neg u]
        exact ⟨(h k (by omega)).1, (h k (by omega)).2.1, fun j hj => by rw [if_neg (by omega)]; exact (h k (by omega)).2.2 j hj⟩
    · rintro it it' ⟨a, b, d⟩ e h
      simp only [stock.Kit.of_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind h ?_
  rintro ⟨a, b, d⟩ h
  rw [ev, et] at h
  refine (spec_ok _).2 ⟨by rw [el, ev], elem_congr fun c hc => ?_, elem_congr fun c hc => ?_, fun c hc => (h c hc).2.2⟩
  · rw [nats_getD!, (h c hc).1, Nat.zero_mul, Nat.zero_add]
  · rw [nats_getD!, (h c hc).2.1, Nat.zero_mul, Nat.zero_add]

end Refine.FrazilLarge.Stock
