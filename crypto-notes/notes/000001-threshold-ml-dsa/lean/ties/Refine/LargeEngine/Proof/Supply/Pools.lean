import Refine.LargeEngine.Proof.Supply.Kit
import Refine.SeedEngine.Proof.Hash
/-! The numbers of a pool, parts, first dealers and streams. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls

/-! ## Rounding up -/
theorem upTo_le {a b c : ℕ} (hb : 0 < b) : upTo a b ≤ c ↔ a ≤ c * b := by
  rw [upTo, Nat.div_le_iff_le_mul_add_pred hb, Nat.mul_comm]; omega
theorem lt_upTo {a b c : ℕ} (hb : 0 < b) : c < upTo a b ↔ c * b < a := by rw [← not_le, upTo_le hb, not_le]
theorem le_upTo_mul {a b : ℕ} (hb : 0 < b) : a ≤ upTo a b * b := (upTo_le hb).1 le_rfl
theorem upTo_mul_lt {a b : ℕ} (hb : 0 < b) : upTo a b * b < a + b := by
  have := Nat.div_mul_le_self (a + b - 1) b
  rw [upTo]; omega
theorem upTo_upTo {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) : upTo (upTo a b) c = upTo a (b * c) :=
  eq_of_forall_ge_iff fun k => by rw [upTo_le hc, upTo_le hb, upTo_le (Nat.mul_pos hb hc), Nat.mul_assoc, Nat.mul_comm c]

/-- The numbers of groups and dealers. -/
theorem counts {t : Terms} (ht : Valid t) (ρ : Ring) {count : ℕ} (h : 1 ≤ count) : 1 ≤ groupCount t ρ count ∧ groupCount t ρ count ≤ count ∧
    t.f.val < dealersOf t ρ count ∧ dealersOf t ρ count ≤ t.n.val ∧
    t.n.val * coords ρ * groupCount t ρ count ≤ 2 * count + 4096 := by
  have s := sizes ht
  have w := coords_pos ρ
  have w' := coords_le ρ
  have N : 0 < (t.n.val - t.f.val) * coords ρ := Nat.mul_pos (by omega) w
  have g : 1 ≤ groupCount t ρ count := (lt_upTo N).2 (by omega)
  have up : count ≤ groupCount t ρ count * ((t.n.val - t.f.val) * coords ρ) := le_upTo_mul N
  have down : groupCount t ρ count * ((t.n.val - t.f.val) * coords ρ) < count + (t.n.val - t.f.val) * coords ρ := upTo_mul_lt N
  have G := Nat.mul_pos g w
  have a : 0 < upTo count (groupCount t ρ count * coords ρ) := (lt_upTo G).2 (by omega)
  have b : upTo count (groupCount t ρ count * coords ρ) ≤ t.n.val - t.f.val := (upTo_le G).2 (up.trans_eq (by ring))
  refine ⟨g, (upTo_le N).2 (Nat.le_mul_of_pos_right _ N), by unfold dealersOf; omega, by unfold dealersOf; omega, ?_⟩
  have c : (t.n.val - t.f.val) * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) w'
  have d : t.n.val * coords ρ * groupCount t ρ count ≤ 2 * (t.n.val - t.f.val) * coords ρ * groupCount t ρ count :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have e : 2 * (t.n.val - t.f.val) * coords ρ * groupCount t ρ count = 2 * (groupCount t ρ count * ((t.n.val - t.f.val) * coords ρ)) := by ring
  omega
/-- The same for a pool. -/
structure Sized (p : Pool) : Prop where
  groups : 1 ≤ p.groups ∧ p.groups ≤ p.count
  rows : 1 ≤ p.rows ∧ p.rows + p.t.f.val = p.dealers ∧ p.dealers ≤ p.t.n.val
  head : upTo p.count p.groups ≤ coords p.ρ * p.rows ∧ upTo (upTo p.count p.groups) (coords p.ρ) = p.rows
  all : p.t.n.val * coords p.ρ * p.groups ≤ 2 * p.count + 4096
  words : p.words < 2 ^ 40
theorem sized {p : Pool} (h : p.Ok) : Sized p := by
  obtain ⟨a, b, c, d, e⟩ := counts h.1 p.ρ h.2.1
  have w := coords_pos p.ρ
  have r : p.rows = upTo p.count (p.groups * coords p.ρ) := by simp only [Pool.rows, Pool.dealers, dealersOf, Pool.groups]; omega
  have u := upTo_upTo (a := p.count) (b := p.groups) a w
  refine ⟨⟨a, b⟩, by simp only [Pool.rows, Pool.dealers]; omega, ⟨?_, by rw [u, r]⟩, e, ?_⟩
  · rw [r, ← u, Nat.mul_comm]; exact le_upTo_mul w
  · have := Nat.mul_le_mul (coords_le p.ρ) b
    have := h.2.2.1
    simp only [Pool.words, Pool.groups] at *; omega

variable [W : Fact Words64]
@[step] theorem groups_spec (t : Terms) (ht : Valid t) (ρ : Ring) (count : Usize) :
    supply.groups t ρ count ⦃ r => r.val = groupCount t ρ count.val ⦄ := by
  have s := sizes ht
  have w := coords_pos ρ
  have c : (t.n.val - t.f.val) * coords ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (coords_le ρ)
  have N : 0 < (t.n.val - t.f.val) * coords ρ := Nat.mul_pos (by omega) w
  have := Calls.wide
  unfold supply.groups
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have : a.val * b.val ≤ 256 * 8 := by rw [ha, hb]; omega
  step as ⟨c, hc⟩
  rw [ha, hb] at hc
  step as ⟨d, hd⟩
  rw [hd, hc]; rfl
@[step] theorem dealers_spec (t : Terms) (ht : Valid t) (ρ : Ring) (count : Usize) (h : 1 ≤ count.val) (h' : count.val < 2 ^ 37) :
    supply.dealers t ρ count ⦃ r => r.val = dealersOf t ρ count.val ⦄ := by
  obtain ⟨a, b, c, d, -⟩ := counts ht ρ h
  have := Nat.mul_pos a (coords_pos ρ)
  have := Nat.mul_le_mul b (coords_le ρ)
  have := Calls.wide
  have := sizes ht
  unfold supply.dealers
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have : x.val * y.val ≤ 2 ^ 40 := by rw [hx, hy]; omega
  step as ⟨z, hz⟩
  rw [hx, hy] at hz
  step as ⟨u, hu⟩
  rw [hz] at hu
  have e : u.val + t.f.val = dealersOf t ρ count.val := by rw [hu]; rfl
  step as ⟨v, hv⟩
  omega
omit W in
theorem parts_spec (code : Code) : supply.parts code ⦃ r => r.val = partsOf code ⦄ := by
  cases code <;> simp [supply.parts, partsOf, lift, Array.to_slice, Array.make, alloc.slice.Slice.into_vec, alloc.vec.Vec.val]
omit W in
theorem ring_eq (code : Code) : supply.ring code = .ok (ringOf code) := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (parts_spec code)
  obtain ⟨x, e', hx⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v 0#usize (by cases code <;> simp [hv, partsOf]))
  simp only [supply.ring, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, e', hx]
  cases code <;> simp [hv, partsOf, ringOf]
theorem first_spec (t : Terms) (ht : Valid t) (rid : Array U8 64#usize) (pools : Slice (Code × Usize)) (k : Usize) (hk : k.val < pools.val.length)
    (hl : pools.val.length < 2 ^ 40) (hp : ∀ x ∈ pools.val, 1 ≤ x.2.val ∧ x.2.val < 2 ^ 37) :
    supply.first t rid pools k ⦃ r => r.val = firstOf t (bytes rid.val) pools.val k.val ⦄ := by
  have := Calls.wide
  have s := sizes ht
  unfold supply.first
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have b0 : b.val = ((bytes rid.val).getD 0 0).val := by
    rw [hb, UScalar.cast_val_eq, Nat.mod_eq_of_lt (a.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by cases System.Platform.numBits_eq <;> simp [*]))), ha]
    simp [bytes, List.getD_eq_getElem?_getD]
  have lt : b.val < 256 := b0 ▸ Fin.isLt _
  let d (x : Code × Usize) : ℕ := if ringOf x.1 = ringOf (pools.val.getD k.val (.Gate .Bit, 0#usize)).1 then dealersOf t (ringOf x.1) x.2.val else 0
  refine spec_bind (Pₘ := fun r : Usize => r.val = b.val + ((pools.val.take k.val).map d).sum) ?_ fun r hr => ?_
  · unfold supply.first_loop
    refine index_loop _ (fun i (r : Usize) => r.val = b.val + ((pools.val.take i).map d).sum ∧ r.val ≤ 256 * (i + 1)) _ _ _ _ (by simp)
      ⟨by simp, by omega⟩ ?_ ?_
    · rintro i it it' r hi nx ⟨e, le⟩
      have hi' : i.val < pools.val.length := by omega
      obtain ⟨x, ex, rfl⟩ := spec_imp_exists (Slice.index_usize_spec pools i hi')
      obtain ⟨y, ey, rfl⟩ := spec_imp_exists (Slice.index_usize_spec pools k hk)
      have m := hp _ (List.getElem_mem hi')
      have c := counts ht (ringOf pools.val[i.val].1) m.1
      simp only [supply.first_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, ex, ey, ring_eq, Ring.eq_eq, decide_eq_true_eq,
        List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton, d,
        List.getD_eq_getElem _ _ hk]
      simp only [d, List.getD_eq_getElem _ _ hk] at e
      generalize pools.val[i.val] = x at *
      generalize pools.val[k.val] = y at *
      obtain ⟨x, x'⟩ := x
      obtain ⟨y, y'⟩ := y
      simp only [Std.uncurry_apply_pair] at *
      split
      · step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        exact ⟨_, rfl, by omega, by omega⟩
      · exact (spec_ok _).2 ⟨_, rfl, by omega, by omega⟩
    · rintro it it' r nx ⟨e, -⟩
      simp only [supply.first_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, e⟩
  · step as ⟨u, hu⟩
    rw [hu, hr, b0]; rfl
theorem streams_spec (t : Terms) (me : Usize) (pairs : Slice (Array U8 32#usize)) (own : Array U8 32#usize) (rid : Array U8 64#usize) :
    supply.Streams.new (t, me) pairs own rid ⦃ r =>
      IsStreams r (tapsOf t me.val (pairs.val.map fun k => bytes k.val) (bytes own.val) (bytes rid.val)) ⦄ := by
  let each (names : ℕ → Common.Bytes) (k : ℕ) : List Source := ((pairs.val.map fun k => bytes k.val).zipIdx.take k).map fun x =>
    (prf (if x.2 = me.val then bytes own.val else x.1) "large-engine/deal" (bytes rid.val ++ names x.2), 0)
  unfold supply.Streams.new
  simp only [supply.Streams.new_loop]
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec _ × alloc.vec.Vec _) => List.Forall₂ From s.1.val (each (ends t me.val) k) ∧
      List.Forall₂ From s.2.val (each (ends t · me.val) k))
    (fun s => List.Forall₂ From s.1.val (each (ends t me.val) pairs.val.length) ∧ List.Forall₂ From s.2.val (each (ends t · me.val) pairs.val.length))
    _ _ _ (by simp) ⟨by simp [each], by simp [each]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨a, b⟩ hi nx ⟨ha, hb⟩
    have hi : i.val < pairs.val.length := by simpa using hi
    have la := ha.length_eq
    have lb := hb.length_eq
    have := pairs.property
    simp only [each, List.length_map, List.length_take, List.length_zipIdx] at la lb
    have next (names) : each names (i.val + 1) = each names i.val ++
        [(prf (if i.val = me.val then bytes own.val else bytes pairs.val[i.val].val) "large-engine/deal" (bytes rid.val ++ names i.val), 0)] := by
      simp only [each]
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
    simp only [supply.Streams.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, next]
    refine spec_bind (Pₘ := fun k : Array U8 32#usize => bytes k.val = if i.val = me.val then bytes own.val else bytes pairs.val[i.val].val) ?_
      fun key hk => ?_
    · split
      · subst_vars; simp
      · rename_i c
        step as ⟨k, hk⟩
        rw [if_neg fun e => c (UScalar.eq_of_val_eq e), hk]
    simp only [lift, bind_tc_ok]
    step as ⟨e1, h1⟩
    refine spec_bind (SeedEngine.Proof.prf_spec key _ _ (by constructor <;> decide +kernel)) fun s1 g1 => ?_
    step as ⟨a1, ha1⟩
    step as ⟨e2, h2⟩
    refine spec_bind (SeedEngine.Proof.prf_spec key _ _ (by constructor <;> decide +kernel)) fun s2 g2 => ?_
    step as ⟨b1, hb1⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [ha1]; refine List.rel_append ha (.cons ?_ .nil)
      simpa [From, joined, parts, Array.to_slice, Array.make, h1, hk] using g1
    · rw [hb1]; refine List.rel_append hb (.cons ?_ .nil)
      simpa [From, joined, parts, Array.to_slice, Array.make, h2, hk] using g2
  · rintro it it' ⟨a, b⟩ nx h
    simp only [supply.Streams.new_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [each, List.take_of_length_le (show ((pairs.val.map fun k => bytes k.val).zipIdx).length ≤ pairs.val.length by simp)] at ha hb
    exact (spec_ok _).2 ⟨ha, hb, by simp [tapsOf]⟩

end Refine.LargeEngine.Proof.Supply
