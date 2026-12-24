import Refine.NunatakCores.Proof.Sign.Base
/-! # The bits of one slot as elements of K -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
variable [X : nunatak_cores.Ext]

/-- What count and gather_bits do on one plane, for runs that list these places and end at place n or before it. -/
structure Gathers (runs : alloc.vec.Vec (Usize × Usize)) (places : List ℕ) (n : ℕ) : Prop where
  count : values.count runs ⦃ r => r.val = places.length ⦄
  short : places.length ≤ n
  gather : ∀ (part all : Slice U64) (i j : Usize), part.val.length < 2 ^ 32 → all.val.length < 2 ^ 32 →
    i.val + places.length ≤ 64 * part.val.length → j.val + n ≤ 64 * all.val.length →
    (∀ k < places.length, bit part.val (i.val + k) = false) →
    values.gather_bits part i all j 1#usize runs ⦃ r => r.val.length = part.val.length ∧ ∀ k < 64 * part.val.length, bit r.val k =
      if i.val ≤ k ∧ k < i.val + places.length then bit all.val (j.val + places[k - i.val]!) else bit part.val k ⦄

/-- The places of the first b blocks. -/
def upTo (places : List ℕ) (block b : ℕ) : List ℕ := (List.range b).flatMap fun x => places.map (x * block + ·)
omit X in
theorem upTo_succ (places : List ℕ) (block b : ℕ) : upTo places block (b + 1) = upTo places block b ++ places.map (b * block + ·) := by
  simp [upTo, List.range_succ, List.flatMap_append]
omit X in
theorem upTo_length (places : List ℕ) (block b : ℕ) : (upTo places block b).length = b * places.length := by
  induction b with
  | zero => simp [upTo]
  | succ b ih => rw [upTo_succ, List.length_append, ih, List.length_map]; ring

omit X in
theorem elim_cast (o : Option ℕ) (f : ℕ → Bool) : ((o.elim false f).toNat : K) = o.elim 0 fun i => ((f i).toNat : K) := by
  cases o with
  | none => simp only [Option.elim, Bool.toNat_false, Nat.cast_zero]
  | some y => rfl
omit X in
theorem element_spec (words : Slice U64) (i : Usize) (h : 4 * i.val + 4 ≤ words.val.length) :
    sign.element words i ⦃ r => elK r = ∑ a ∈ Finset.range 256, ((bit words.val (256 * i.val + a)).toNat : K) * gen ^ a ⦄ := by
  unfold sign.element
  have := words.property
  step as ⟨i1, e1⟩
  step with Residue.slice_at_spec words i1 (by omega) as ⟨x0, h0⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step with Residue.slice_at_spec words i4 (by omega) as ⟨x1, h1⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step with Residue.slice_at_spec words i7 (by omega) as ⟨x2, h2⟩
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step with Residue.slice_at_spec words i10 (by omega) as ⟨x3, h3⟩
  rw [elK, digits_eq gen (w := 256) (wide_four _)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha : a < 256 := Finset.mem_range.1 ha
  congr 3
  show bit [x0, x1, x2, x3] a = _
  rw [bit_eq, bit_eq, show (256 * i.val + a) % 64 = a % 64 by omega, show (256 * i.val + a) / 64 = 4 * i.val + a / 64 by omega,
    h0, h1, h2, h3, e1, e4, e3, e7, e6, e10, e9]
  have : a / 64 = 0 ∨ a / 64 = 1 ∨ a / 64 = 2 ∨ a / 64 = 3 := by omega
  rcases this with c | c | c | c <;> rw [c] <;> rfl

omit X in
theorem gather_loop (top : Slice U64) (runs : alloc.vec.Vec (Usize × Usize)) (blocks block count : Usize) (part : alloc.vec.Vec U64)
    {places : List ℕ} {N : ℕ} (ht : top.val.length = 96) (hb : blocks.val * block.val = 6144) (hr : Gathers runs places block.val)
    (hc : count.val = places.length) (hN : blocks.val * places.length ≤ 256 * N) (hN' : N ≤ 24) (hp : part.val = List.replicate (4 * N) 0#u64) :
    sign.pack_slot_loop0 ⟨0#usize, blocks⟩ top runs block count part ⦃ r => r.val.length = 4 * N ∧
      ∀ k < 256 * N, bit r.val k = (upTo places block.val blocks.val)[k]?.elim false (bit top.val) ⦄ := by
  unfold sign.pack_slot_loop0
  have big := @usize_big
  refine index_loop _ (fun b v => v.val.length = 4 * N ∧ ∀ k < 256 * N, bit v.val k = (upTo places block.val b)[k]?.elim false (bit top.val))
    _ _ _ _ (by simp) ⟨by simp [hp], fun k hk => ?_⟩ ?_ ?_
  · rw [bit_eq, hp]
    have : k / 64 < 4 * N := by omega
    simp [upTo, this]
  · rintro b it it' v hi e ⟨h1, h2⟩
    simp only [sign.pack_slot_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    have m1 : (b.val + 1) * places.length ≤ blocks.val * places.length := Nat.mul_le_mul_right _ hi
    have m2 : (b.val + 1) * block.val ≤ blocks.val * block.val := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at m1 m2
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    rw [hc] at ei
    have len := upTo_length places block.val b.val
    refine spec_bind (hr.gather _ top i j (by show v.val.length < _; omega) (by omega) (by show _ ≤ 64 * v.val.length; omega) (by omega) fun k hk => ?_) ?_
    · show bit v.val _ = _
      rw [h2 _ (by omega), List.getElem?_eq_none (by omega)]; rfl
    · rintro s ⟨s1, s2⟩
      have s1 : s.val.length = v.val.length := s1
      refine (spec_ok _).2 ⟨_, rfl, s1.trans h1, fun k hk => ?_⟩
      show bit s.val k = _
      rw [s2 k (by show _ < 64 * v.val.length; omega), upTo_succ]
      split
      · rename_i c
        rw [List.getElem?_append_right (by omega), len, ← ei, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          getElem!_pos places _ (by omega), ej]
        rfl
      · rename_i c
        show bit v.val k = _
        rw [h2 k hk]
        by_cases c' : k < i.val
        · rw [List.getElem?_append_left (by omega)]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_append, List.length_map]; omega)]
  · intro it it' v e h
    simp only [sign.pack_slot_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h⟩

omit X in
theorem push_loop (part : alloc.vec.Vec U64) (n : Usize) (out : alloc.vec.Vec k.K) (hp : part.val.length = 4 * n.val) (hn : n.val ≤ 24)
    (ho : out.val.length < 2 ^ 31) :
    sign.pack_slot_loop1 ⟨0#usize, n⟩ out part ⦃ r => elsK r.val = elsK out.val ++
      (List.range n.val).map fun i => ∑ a ∈ Finset.range 256, ((bit part.val (256 * i + a)).toNat : K) * gen ^ a ⦄ := by
  unfold sign.pack_slot_loop1
  have big := @usize_big
  refine index_loop _ (fun i v => v.val.length = out.val.length + i ∧ elsK v.val = elsK out.val ++
    (List.range i).map fun i => ∑ a ∈ Finset.range 256, ((bit part.val (256 * i + a)).toNat : K) * gen ^ a) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' v hi e ⟨h1, h2⟩
    simp only [sign.pack_slot_loop1.body, e, bind_tc_ok]
    refine spec_bind (element_spec _ i (by simp only [deref_val]; omega)) fun x hx => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by rw [hw, List.length_append, h1]; rfl, ?_⟩
    rw [hw, List.range_succ, List.map_append, ← List.append_assoc, ← h2]
    simp only [deref_val] at hx
    simp [elsK, hx]
  · intro it it' v e h
    simp only [sign.pack_slot_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h.2⟩

omit X in
/-- The elements that the bits of one slot fill. -/
theorem pack_slot_spec (top : Slice U64) (runs : alloc.vec.Vec (Usize × Usize)) (blocks block : Usize)
    (out : alloc.vec.Vec k.K) {places : List ℕ} (ht : top.val.length = 96) (hb : blocks.val * block.val = 6144)
    (hr : Gathers runs places block.val) (ho : out.val.length < 2 ^ 31) :
    sign.pack_slot top runs blocks block out ⦃ r => elsK r.val = elsK out.val ++
      bar ((List.range blocks.val).flatMap fun b => places.map (b * block.val + ·)) fun i => ((bit top.val i).toNat : K) ⦄ := by
  unfold sign.pack_slot
  have big := @usize_big
  have m : blocks.val * places.length ≤ blocks.val * block.val := Nat.mul_le_mul_left _ hr.short
  refine spec_bind hr.count fun count hc => ?_
  have m' : blocks.val * count.val ≤ 6144 := by rw [hc]; omega
  step as ⟨i, ei⟩
  step as ⟨N, eN⟩
  rw [ei, hc] at eN
  have eN : N.val = (blocks.val * places.length + 255) / 256 := by rw [eN]; rfl
  step as ⟨w, ew⟩
  step as ⟨part, hp⟩
  refine spec_bind (gather_loop top runs blocks block count part (N := N.val) ht hb hr hc (by omega) (by omega) (by rw [hp, ew])) ?_
  rintro part1 ⟨p1, p2⟩
  step as ⟨n, en⟩
  have en : n.val = N.val := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, p1] at en; omega
  refine spec_mono (push_loop part1 n out (by omega) (by omega) ho) fun r hr' => ?_
  rw [hr', bar]
  show _ = _ ++ List.map _ (List.range (((upTo places block.val blocks.val).length + 255) / 256))
  rw [upTo_length, ← eN, en]
  refine congrArg (elsK out.val ++ ·) (List.map_congr_left fun x hx => Finset.sum_congr rfl fun a ha => ?_)
  have := List.mem_range.1 hx
  have := Finset.mem_range.1 ha
  rw [p2 _ (by omega)]
  rw [elim_cast, upTo]

end Refine.NunatakCores.Proof.Sign
