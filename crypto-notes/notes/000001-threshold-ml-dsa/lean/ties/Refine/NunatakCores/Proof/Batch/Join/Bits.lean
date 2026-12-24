import Refine.NunatakCores.Proof.Batch.Join.Fit
/-! # The copies of carried bits -/
noncomputable section
namespace Refine.NunatakCores.Prep.Join
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open Refine.SeedEngine.Proof (bit_eq)

/-- Plane c of vector e of the items G, at some places of n. -/
def laneBits (G : List items.Item) (e c n : ℕ) (places : List ℕ) : List Bool :=
  G.flatMap fun y => places.map fun j => plane (y.bits.val[e]!).val (n / 64) c j
/-- m planes of a words hold these bits, and zeros after them. -/
def Filled (m a : ℕ) (w : List U64) (bits : ℕ → List Bool) : Prop :=
  w.length = m * a ∧ ∀ c < m, ∀ k < 64 * a, plane w a c k = (bits c).getD k false
theorem laneBits_length (G e c n places) : (laneBits G e c n places).length = G.length * places.length :=
  blocks_length _ _ fun _ _ => List.length_map _
theorem Filled.zero (m a : ℕ) (bits : ℕ → List Bool) (h : ∀ c, bits c = []) : Filled m a (List.replicate (m * a) 0#u64) bits := by
  refine ⟨by simp, fun c hc k hk => ?_⟩
  have : (64 * (c * a) + k) / 64 < m * a := by
    have : (c + 1) * a ≤ m * a := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul] at this; omega
  rw [h, plane, bit_eq, bang _ (by simpa using this)]
  simp
/-- The planes read as points. -/
theorem Filled.planes {m n s : ℕ} {p : Profile} {G : List items.Item} {e : ℕ} {w : List U64} (hn : 64 ∣ n ∧ 0 < n)
    (hG : ∀ y ∈ G, e < y.bits.val.length)
    (h : Filled m ((G.length * (inSlot p n s).length + 63) / 64) w fun c => laneBits G e c n (inSlot p n s)) :
    let y := G.flatMap fun y => toSlot p n s (planesOf m n y.bits.val)[e]!
    y.length = G.length * (inSlot p n s).length ∧ Planes m m y.length w y := by
  have one : ∀ y ∈ G, toSlot p n s (planesOf m n y.bits.val)[e]! = (inSlot p n s).map fun j =>
      ∑ c ∈ Finset.range m, bitK (plane (y.bits.val[e]!).val (n / 64) c j) * zeta m ^ c := by
    intro y hy
    have e1 : (planesOf m n y.bits.val)[e]! = lanesOf m m n (y.bits.val[e]!).val :=
      bang_of (by rw [planesOf, List.getElem?_map, List.getElem?_eq_getElem (hG y hy), bang _ (hG y hy)]; rfl)
    have e2 : (n + 63) / 64 = n / 64 := by omega
    rw [e1, toSlot, gathered, show (lanesOf m m n (y.bits.val[e]!).val).length = n by simp [lanesOf], Nat.div_self hn.2]
    simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_mul, Nat.zero_add]
    refine List.map_congr_left fun j hj => bang_of ?_
    rw [lanesOf, List.getElem?_map, List.getElem?_range (mem_inSlot.1 hj).1, e2]; rfl
  intro y
  have ly : y.length = G.length * (inSlot p n s).length := blocks_length _ _ fun a ha => by rw [one a ha, List.length_map]
  refine ⟨ly, ?_⟩
  rw [ly]
  refine ⟨h.1, fun c hc i h1 h2 => ?_, List.ext_getElem? fun i => ?_⟩
  · have := h.2 c hc i h2
    rwa [plane, List.getD_eq_default _ _ (by rwa [laneBits_length])] at this
  · by_cases hi : i < G.length * (inSlot p n s).length
    · have pos : 0 < (inSlot p n s).length := Nat.pos_of_ne_zero (by intro z; rw [z] at hi; omega)
      have d : i / (inSlot p n s).length < G.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have r := Nat.mod_lt i pos
      have g := List.getElem?_eq_getElem d
      rw [blocks_get _ _ (fun a ha => by rw [one a ha, List.length_map]) i g pos, one _ (List.getElem_mem d), List.getElem?_map,
        List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem r, Option.map_some, Option.map_some]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have := h.2 c (Finset.mem_range.1 hc) i (by omega)
      simp only [laneBits] at this
      rw [plane, List.getD_eq_getElem?_getD, blocks_get _ _ (fun _ _ => List.length_map _) i g pos, List.getElem?_map,
        List.getElem?_eq_getElem r] at this
      rw [this]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hi)]

theorem room_spec (W : Words64) (P : Plan) (wires : Slice Usize) (m : Usize) (c : ℕ) (hm : m.val ≤ 8) (hc : c < 2 ^ 32)
    (hw : ∀ w ∈ wires.val, IsWire P w.val .Bit c) : batch.room P wires m ⦃ z => z.val.val.length = wires.val.length ∧
      ∀ v ∈ z.val.val, v.val = List.replicate (m.val * ((c + 63) / 64)) 0#u64 ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have b : m.val * ((c + 63) / 64) ≤ 8 * 2 ^ 32 := Nat.mul_le_mul hm (by omega)
  have lw := wires.property
  unfold batch.room batch.room_loop
  step as ⟨z, hz⟩
  refine index_loop _ (fun i (z : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U64))) => z.val.val.length = i ∧
    ∀ v ∈ z.val.val, v.val = List.replicate (m.val * ((c + 63) / 64)) 0#u64) _ _ _ _ (by simp) (by simp [hz]) ?_ ?_
  · rintro i it it' z hi e ⟨h1, h2⟩
    have hi' : i.val < wires.val.length := by simpa using hi
    simp only [batch.room_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨w, ew⟩
    obtain ⟨w1, -, w3⟩ := hw w (ew ▸ List.getElem_mem hi')
    step as ⟨a, ha⟩
    step as ⟨d, hd⟩
    rw [ha, w3, show c + 64 - 1 = c + 63 from rfl] at hd
    have : m.val * d.val ≤ Usize.max := by rw [hd]; omega
    step as ⟨n, hn⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl n) fun v hv => ?_
    step as ⟨u, hu⟩
    refine ⟨_, rfl, by simp [hu, h1], fun y hy => ?_⟩
    rcases List.mem_append.1 (hu ▸ hy) with y1 | y1
    · exact h2 y y1
    · rw [List.mem_singleton.1 y1, hv, hn, hd]
  · rintro it it' z e hI
    simp only [batch.room_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa using hI⟩
/-- One more item in each vector. -/
theorem gathered_spec (W : Words64) (parts : Slice (alloc.vec.Vec U64)) (t m : Usize) (y : items.Item) (v : alloc.vec.Vec (Usize × Usize))
    {G : List items.Item} {n a : ℕ} (hm : 0 < m.val ∧ m.val ≤ 8) (hn : 64 ∣ n ∧ n ≤ 1536) (ha : a < 2 ^ 24) (hw : Within (pairs v) n)
    (hl : parts.val.length = y.bits.val.length) (hb : ∀ u ∈ y.bits.val, u.val.length = m.val * n / 64)
    (ht : t.val = G.length * (spread (pairs v)).length) (hi : parts.val ≠ [] → t.val + (spread (pairs v)).length ≤ 64 * a)
    (hf : ∀ e (h : e < parts.val.length), Filled m.val a parts.val[e].val fun c => laneBits G e c n (spread (pairs v))) :
    batch.gathered parts t y.bits.deref m v ⦃ r => r.val.length = parts.val.length ∧
      ∀ e (h : e < r.val.length), Filled m.val a r.val[e].val fun c => laneBits (G ++ [y]) e c n (spread (pairs v)) ⦄ := by
  have b1 : m.val * a ≤ 8 * 2 ^ 24 := Nat.mul_le_mul hm.2 ha.le
  have b2 : m.val * (n / 64) ≤ 8 * 24 := Nat.mul_le_mul hm.2 (by omega)
  unfold batch.gathered batch.gathered_loop
  refine index_loop _ (fun i (r : Slice (alloc.vec.Vec U64)) => r.val.length = parts.val.length ∧ ∀ e (h : e < r.val.length),
    Filled m.val a r.val[e].val fun c => laneBits (if e < i then G ++ [y] else G) e c n (spread (pairs v))) _ _ _ _ (by simp)
    ⟨rfl, by simpa using hf⟩ ?_ ?_
  · rintro i it it' r hi' e ⟨h1, h2⟩
    have i1 : i.val < y.bits.val.length := by simpa using hi'
    have i2 : i.val < r.val.length := by omega
    have hi := hi (List.ne_nil_of_length_pos (by omega))
    obtain ⟨f1, f2⟩ := h2 _ i2
    rw [if_neg (lt_irrefl _)] at f2
    simp only [batch.gathered_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨u, back, hu, hback⟩
    have i3 : i.val < y.bits.deref.length := by simpa using i1
    step as ⟨w, hw'⟩
    have ew : w = y.bits.val[i.val]! := by rw [hw', bang _ i1]; simp
    have lw : w.val.length = m.val * (n / 64) := by
      rw [hb w (by rw [ew, bang _ i1]; exact List.getElem_mem _), Nat.mul_div_assoc _ hn.1]
    subst hu
    refine spec_bind (gather_bits_spec W a (n / 64) _ t _ 0#usize m v hm.1 f1 (by simpa using lw) (by omega) (by omega) hi
      (fun x hx => by have := hw x hx; simp only [UScalar.ofNatCore_val_eq]; omega) fun c hc k hk => ?_) fun s ⟨s1, s2⟩ => ?_
    · have := f2 c hc (t.val + k) (by omega)
      rw [List.getD_eq_default _ _ (by rw [laneBits_length]; omega)] at this
      exact this
    · refine spec_ok _ |>.2 ⟨_, rfl, by simp [hback, h1], fun j hj => ?_⟩
      simp only [hback, Slice.set_val_eq, List.getElem_set]
      split
      · rename_i ej
        subst ej
        refine ⟨s1.trans f1, fun c hc k hk => ?_⟩
        have s3 := s2 c hc k hk
        have f3 := f2 c hc k hk
        have len := laneBits_length G i.val c n (spread (pairs v))
        simp only [Nat.lt_add_one, if_true, laneBits, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at f3 len ⊢
        refine s3.trans ?_
        split
        · rename_i c1
          rw [List.getD_append_right _ _ _ _ (by omega), len, ← ht, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
            bang _ (by omega), ew]
          simp
        · rename_i c1
          by_cases c2 : k < t.val
          · rw [List.getD_append _ _ _ _ (by omega)]; exact f3
          · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_map]; omega)]
            rw [List.getD_eq_default _ _ (by omega)] at f3
            exact f3
      · rename_i ej
        have := h2 j (by simpa [hback] using hj)
        rwa [if_congr (show j < i.val ↔ j < i.val + 1 by omega) rfl rfl] at this
  · rintro it it' r e ⟨h1, h2⟩
    simp only [batch.gathered_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, fun j hj => ?_⟩
    have := h2 j hj
    rwa [if_pos (by simp; omega)] at this

end Refine.NunatakCores.Prep.Join
