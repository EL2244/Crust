import Refine.Frazil.Proof.Draw.Kernels
import Refine.Frazil.Proof.Draw.Bits
/-! # New sums, and the planes at the end -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
variable {σ : Source} {p : Profile}

theorem nth_zeros {ty : UScalarTy} {z : UScalar ty} (hz : z.val = 0) (n i : ℕ) : nth (List.replicate n z) i = 0 := by
  rw [nth, SeedEngine.Proof.Gr.nats_at]
  by_cases h : i < n <;> simp [h, hz]
theorem along_zero {R : Type} [CommRing R] (z : R) (d : ℕ) : along z d (fun _ => 0) = 0 := by simp [along]
theorem near_zero {M : ℕ} (B : ℕ) : Near (M := M) 0 0 B := ⟨Nat.cast_zero, Nat.zero_le _⟩

theorem sums_new (G : Good σ p) (τ y : Usize) (hτ : τ.val < 2 ^ 20) (hy : y.val < 2 ^ 20) :
    draw.Sums.new p τ y ⦃ Summed σ p τ.val y.val 0 0 ⦄ := by
  obtain ⟨-, -, -, -, f8, -, -, -, -, -, d, hd, -, -, -, -, -, gar⟩ := G.sizes
  have big := usize_big
  have m8 := hd.bounds.2.1
  have n256 : draw.N.val = 256 := by simp [draw.N]
  unfold draw.Sums.new
  refine spec_bind (Proof.two_spec p) fun b hb => ?_
  step as ⟨two, e2⟩
  have e2 : ∀ n, two.val * n = ifTwo p n := fun n => by
    rw [e2, ifTwo]
    cases b
    · rw [if_pos (not_not.1 (mt hb.2 (by simp)))]; simp
    · rw [if_neg (hb.1 rfl)]; simp
  have le : two.val ≤ 1 := by have := e2 1; unfold ifTwo at this; split at this <;> omega
  refine spec_bind (attempt_spec G.words y hy) fun first ef => ?_
  refine spec_bind (Pₘ := fun (v : alloc.vec.Vec Usize) => nats v.val = owners p τ.val y.val) ?_ fun g eg => ?_
  · have := e2 1
    unfold ifTwo at this
    split
    · have : ¬ Three p := fun h => by rw [if_pos h] at this; scalar_tac
      refine spec_bind (G.garblers τ y hτ hy) fun U eU => spec_mono (members_spec U) fun r hr => ?_
      rw [hr, eU, owners, if_neg this]
    · have : Three p := by by_contra h; rw [if_neg h] at this; scalar_tac
      exact (spec_ok _).2 (by rw [owners, if_pos this]; rfl)
  have eo : (owners p τ.val y.val).length = ifTwo p (late p + 1) := by
    unfold owners ifTwo; split
    · rfl
    · exact (gar _ _).1
  refine spec_bind (Proof.places_spec 0#usize (by simp)) fun n1 e1 => spec_bind (fromElem_spec _ _ rfl n1) fun v1 h1 => ?_
  refine spec_bind (Proof.bundles_on G.listed) fun n2 e2' => spec_bind (fromElem_spec _ _ rfl n2) fun v2 h2 => ?_
  refine spec_bind (Proof.small_on G.listed) fun e he => ?_
  have em : e.m.val = σ.deg := d ▸ he.2.1
  step as ⟨n3, e3⟩
  refine spec_bind (fromElem_spec _ _ rfl n3) fun v3 h3 => spec_bind (fromElem_spec _ _ rfl _) fun v4 h4 =>
    spec_bind (fromElem_spec _ _ rfl _) fun v5 h5 => ?_
  have g128 := Proof.GAMMA_val
  have l52 := Proof.LABEL_val
  have b1 : two.val * profile.GAMMA.val ≤ Usize.max := by rw [g128]; omega
  step as ⟨n4, e4⟩
  refine spec_bind (fromElem_spec _ _ rfl n4) fun v6 h6 => ?_
  step as ⟨n5, e5⟩
  refine spec_bind (fromElem_spec _ _ rfl n5) fun v7 h7 => ?_
  have b2 : two.val * items.LABEL.val ≤ 52 := by rw [l52]; omega
  step as ⟨n6, e6⟩
  refine spec_bind (Proof.late_all p) fun lt elt => ?_
  step as ⟨n7, e7⟩
  rw [elt] at e7
  have b3 : n6.val * n7.val ≤ 52 * 11 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨n8, e8⟩
  refine spec_bind (fromElem_spec _ _ rfl n8) fun v8 h8 => ?_
  step as ⟨n9, e9⟩
  refine spec_bind (fromElem_spec _ _ rfl n9) fun v9 h9 => (spec_ok _).2 ?_
  have z64 : (0#u64).val = 0 := rfl
  have z128 : (0#u128).val = 0 := rfl
  refine ⟨⟨ef, eg⟩, ⟨⟨?_, fun k _ => ?_⟩, ?_, fun t _ => ?_⟩, ⟨⟨?_, fun i _ => ?_⟩, ?_, ?_, fun i _ => ?_⟩,
    ⟨⟨?_, fun i _ => ?_⟩, ?_, fun i _ => ?_⟩, ⟨?_, fun g _ c _ => ?_⟩, ?_, fun g _ _ c _ => ?_⟩ <;> dsimp only
  · rw [h1, List.length_replicate, e1]; rfl
  · rw [h1, nth_zeros z64, formTo_zero]; exact near_zero _
  · rw [h2, List.length_replicate, e2']
  · rw [h2, nth_zeros z64]; simpa using near_zero _
  · rw [h3, List.length_replicate, e3, em, n256]
  · simp only [h3, nth_zeros (show (0#u32).val = 0 from rfl), along_zero]
    exact (formTo_zero ..).symm
  · rw [h4, List.length_replicate, n256]
  · rw [h5, List.length_replicate, n256]
  · simp [h4, h5, nth_zeros z64]
  · rw [h6, List.length_replicate, e4, g128, e2]
  · rw [h6, nth_zeros z128, formTo_zero]; exact near_zero _
  · rw [h7, List.length_replicate, e5, g128, e2]
  · rw [h7, nth_zeros z128, formTo_zero]; exact near_zero _
  · rw [h8, List.length_replicate, e8, e6, e7, l52, eo, ← e2]; ring
  · rw [h8, nth_zeros z128, formTo_zero]; exact near_zero _
  · rw [h9, List.length_replicate, e9, l52, e2]
  · rw [h9, nth_zeros z128, totalTo_zero]; exact near_zero _

theorem kits_new (G : Good σ p) (s n : Usize) (hs : s.val < p.slots.val) (hn : n.val ≤ 512) :
    draw.Kits.new p s n ⦃ Kitted σ p s.val n.val fun _ => 0 ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, s9, -⟩ := G.sizes
  have big := usize_big
  unfold draw.Kits.new
  refine spec_bind (Pₘ := fun (v : alloc.vec.Vec Usize) => nats v.val = (List.range n.val).map fun i => kitAt (p.slots.val * i + s.val)) ?_
    fun f hf => ?_
  · unfold draw.Kits.new_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).map fun i => kitAt (p.slots.val * i + s.val)) _ _ _ _
      (by simp) (by simp [nats]) ?_ ?_
    · intro i it it' v hi nx h
      have l : v.val.length = i.val := by simpa using congrArg List.length h
      have b : p.slots.val * i.val ≤ 9 * 512 := Nat.mul_le_mul s9 (by omega)
      simp only [draw.Kits.new_loop.body, nx, bind_tc_ok]
      step as ⟨a, ea⟩
      step as ⟨c, ec⟩
      refine spec_bind (kit_spec G.words c (by omega)) fun x ex => spec_bind (alloc.vec.Vec.push_spec v x (by omega)) fun v' ev =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ev, nats_append, h, List.range_succ, List.map_append, List.map_singleton, ← ea, ← ec, ← ex]; rfl
    · intro it it' v nx h
      simp only [draw.Kits.new_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (fromElem_spec _ _ rfl n) fun v hv => ?_
  refine spec_bind (fromElem_spec _ _ (cloneArray core.clone.CloneU32 (fun _ => rfl) _) n) fun w hw => (spec_ok _).2 ?_
  refine ⟨hf, ⟨by simp [hv], fun i _ => ?_⟩, by simp [hw], fun i hi => ?_⟩ <;> dsimp only
  · rw [hv, nth_zeros (show (0#u128).val = 0 from rfl), formTo_zero]; exact near_zero _
  · rw [hw, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate, Array.repeat_val]
    exact (congrArg _ (funext (nth_zeros rfl _))).trans ((along_zero ..).trans (formTo_zero ..).symm)

/-- Words of 32 bits are the coordinates of the element that they sum to. -/
theorem coords_of {m : ℕ} (hm : Degree m) {l : List U32} {f : ℕ → ℕ} {y : GR m 32} (h : along (genG m 32) m (fun d => nth l (f d)) = y)
    {c : ℕ} (hc : c < m) : nth l (f c) = (coordsG m 32 y)[c]! := by
  rw [← h, coordsG, genG, SeedEngine.Proof.coordsOn_get (SeedEngine.Proof.monic_G hm 32) (SeedEngine.Proof.degree_G hm (by norm_num)) _ hc,
    Nat.mod_eq_of_lt]
  rw [nth, SeedEngine.Proof.Gr.nats_at]
  exact (l[f c]!).hBounds

theorem slot_planes_spec (G : Good σ p) (o : Order) (ho : Admits p o) (s : ℕ) (hs : s < p.slots.val) (x : draw.Slot)
    (hx : InSlot σ p o s σ.keys.sets.val.length x) (m : Usize) (hm : m.val = σ.deg) : draw.Slot.planes x m ⦃ r => nats r.val =
      planes (256 * inSlot p o.attempts.val s) fun k => σ.overG 32 s (σ.r (p.slots.val * (k / 256) + s) (k % 256)) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := G.sizes
  have le := Proof.inSlot_le G.listed o.attempts.val s
  have := ho.1
  obtain ⟨l, h⟩ := hx.sums
  refine spec_mono (slot_planes_words G.words x m (hm ▸ hd.bounds.2.1) (by omega) fun y hy => ?_) fun r hr => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact hm ▸ (h i hi).r.ring.1
  rw [hr, planes, hm, l]
  refine List.flatMap_congr fun c hc => List.map_congr_left fun k hk => ?_
  have hk : k / 256 < x.sums.val.length := by have := List.mem_range.1 hk; omega
  have e := (h _ hk).r.ring.2 (k % 256) (Nat.mod_lt _ (by norm_num))
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs] at e
  rw [getElem!_pos _ _ (by simpa using hk), List.getElem_map]
  exact coords_of hd (f := fun d => 256 * d + k % 256) (by exact e) (List.mem_range.1 hc)

theorem kit_planes_spec (G : Good σ p) (s n : ℕ) (hs : s < p.slots.val) (hn : n ≤ 512) (k : draw.Kits)
    (hk : Kitted σ p s n (fun _ => σ.keys.sets.val.length) k) (m : Usize) (hm : m.val = σ.deg) :
    draw.Kits.planes k m ⦃ r => nats r.val = planes n fun i => σ.kitTurn p (p.slots.val * i + s) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := G.sizes
  obtain ⟨l, h⟩ := hk.scaled
  refine spec_mono (kit_planes_words G.words k m (hm ▸ hd.bounds.2.1) (by omega)) fun r hr => ?_
  rw [hr, planes, hm, l]
  refine List.flatMap_congr fun c hc => List.map_congr_left fun i hi => ?_
  have e := h i (List.mem_range.1 hi)
  rw [Source.kitTurn, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  exact coords_of hd (f := id) (by exact e) (List.mem_range.1 hc)

end Refine.Frazil.Draw
