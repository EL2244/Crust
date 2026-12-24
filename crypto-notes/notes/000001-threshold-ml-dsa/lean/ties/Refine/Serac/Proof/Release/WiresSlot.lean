import Refine.Serac.Proof.Release.Base
import Refine.NunatakCores.Proof.Sign.CheckPack
import Refine.NunatakCores.Proof.Values.Lanes
/-! # The wire on the top in one slot -/
noncomputable section
namespace Refine.Serac.Proof.Release
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.NunatakCores (block deg slotE inSlot bar keyBytes Cores)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
set_option linter.unusedSectionVars false
variable [X : serac.Ext]
open NunatakCores.Proof.Sign (wipe_vec upTo_succ upTo_length)
open Refine.NunatakCores (pairs spread runs plane Within)
open Refine.NunatakCores.Proof (small_spec' block_spec' count_spec gather_bits_spec)

omit X in
theorem bind_some {α β : Type} {a : Draws α} {g : α → Draws β} {i y} (e : (a >>= g) i = some y) : ∃ b k, a i = some (b, k) ∧ g b k = some y := by
  obtain ⟨⟨b, k⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  exact ⟨b, k, e1, e2⟩
omit X in
theorem map_some {α β : Type} {a : Draws α} {g : α → β} {i y j} (e : (g <$> a) i = some (y, j)) : ∃ b, a i = some (b, j) ∧ y = g b := by
  obtain ⟨⟨b, k⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e2)
  exact ⟨b, e1, rfl⟩

theorem gather_loop (W : Words64) {c : nunatak_cores.profile.Profile} (hc : Cores c) (rs : alloc.vec.Vec (Usize × Usize)) (all : Slice U64)
    (m count n : Usize) (part : alloc.vec.Vec U64) {N : ℕ} (hm : 0 < m.val ∧ m.val ≤ 8) (ha : all.val.length = m.val * 96)
    (hn : n.val = 4 * c.stages.val) (hw : Within (pairs rs) (block c)) (hk : count.val = (spread (pairs rs)).length)
    (hN : n.val * count.val ≤ 256 * N) (hN' : N ≤ 24) (hp : part.val = List.replicate (m.val * (4 * N)) 0#u64) :
    release.on_top_loop0 ⟨0#usize, n⟩ c.form c.n c.f c.stages c.nonce_digits c.block_digits c.middle c.cell_bits c.masks c.slots c.approvers c.sealed
      rs all m count part ⦃ r => r.val.length = m.val * (4 * N) ∧ ∀ e < m.val, ∀ k < 256 * N,
        plane r.val (4 * N) e k = (NunatakCores.Proof.Sign.upTo (spread (pairs rs)) (block c) n.val)[k]?.elim false (plane all.val 96 e) ⦄ := by
  unfold release.on_top_loop0
  have big := @usize_big
  obtain ⟨b1, -, -, b4, -⟩ := hc.block_eq
  have mN : m.val * (4 * N) ≤ 8 * 96 := Nat.mul_le_mul hm.2 (by omega)
  generalize hP : spread (pairs rs) = places at *
  refine index_loop _ (fun b (v : alloc.vec.Vec U64) => v.val.length = m.val * (4 * N) ∧ ∀ e < m.val, ∀ k < 256 * N,
    plane v.val (4 * N) e k = (NunatakCores.Proof.Sign.upTo places (block c) b)[k]?.elim false (plane all.val 96 e)) _ _ _ _ (by simp) ⟨by simp [hp], fun e he k hk => ?_⟩ ?_ ?_
  · rw [plane, bit_eq, hp]
    by_cases c : (64 * (e * (4 * N)) + k) / 64 < m.val * (4 * N) <;> simp [NunatakCores.Proof.Sign.upTo, c]
  · rintro b it it' v hi e ⟨h1, h2⟩
    simp only [release.on_top_loop0.body, e, bind_tc_ok, alloc.vec.Vec.deref_mut, lift]
    have m1 : (b.val + 1) * count.val ≤ n.val * count.val := Nat.mul_le_mul_right _ hi
    have m2 : (b.val + 1) * block c ≤ n.val * block c := Nat.mul_le_mul_right _ hi
    have m3 : n.val * block c = 4 * 1536 := by rw [hn, mul_assoc, b1]
    rw [add_mul, one_mul] at m1 m2
    step as ⟨i, ei⟩
    refine spec_bind (block_spec' hc) fun k ek => ?_
    have ek : k.val = block c := ek
    have m4 : b.val * k.val ≤ 6144 := by rw [ek]; omega
    step as ⟨j, ej⟩
    rw [ek] at ej
    rw [hk] at ei m1 hN
    have len := upTo_length places (block c) b.val
    refine spec_bind (gather_bits_spec W (4 * N) 96 _ i all j m rs hm.1 h1 ha (by omega) (by omega) (by rw [hP]; omega)
      (fun x hx => by have := hw x hx; omega) fun e he k hk => ?_) ?_
    · rw [hP] at hk
      show plane v.val _ _ _ = _
      rw [h2 _ he _ (by omega), List.getElem?_eq_none (by omega)]; rfl
    · rintro s ⟨s1, s2⟩
      have s1 : s.val.length = v.val.length := s1
      refine (spec_ok _).2 ⟨_, rfl, s1.trans h1, fun e he k hk => ?_⟩
      show plane s.val _ _ k = _
      rw [s2 e he k (by omega), upTo_succ, hP]
      split
      · rename_i c
        rw [List.getElem?_append_right (by omega), len, ← ei, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          getElem!_pos places _ (by omega), ej]
        rfl
      · rename_i c
        show plane v.val _ _ k = _
        rw [h2 e he k hk]
        by_cases c' : k < i.val
        · rw [List.getElem?_append_left (by omega)]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_append, List.length_map]; omega)]
  · intro it it' v e h
    simp only [release.on_top_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, h⟩

theorem weigh_loop (z : Array seed_engine.k.K 8#usize) (s : mldsa.keccak.Stream) (m len n : Usize) (part : alloc.vec.Vec U64) {g : List K}
    {t i y j} (hm : Degree m.val) (hz : ArePowers m.val z) (hl : len.val = 4 * n.val) (hn : n.val ≤ 24) (hp : part.val.length = m.val * len.val)
    (hg : g = (List.range n.val).map fun i => ∑ a ∈ Finset.range 256, lane m.val len.val part.val (256 * i + a) * gen ^ a)
    (hs : Gives s t i) (e : g.foldlM (fun sum x => (sum + x * ·) <$> nextK t) 0 i = some (y, j)) :
    release.on_top_loop1 ⟨0#usize, n⟩ z s m seed_engine.k.K.ZERO len part ⦃ s' r => elK r = y ∧ Gives s' t j ⦄ := by
  unfold release.on_top_loop1
  have big := @usize_big
  have lg : g.length = n.val := by simp [hg]
  refine index_loop _ (fun k (w : mldsa.keccak.Stream × seed_engine.k.K) => ∃ i, Gives w.1 t i ∧
    (g.drop k).foldlM (fun sum x => (sum + x * ·) <$> nextK t) (elK w.2) i = some (y, j)) _ _ _ _ (by simp) ⟨i, hs, by simpa using e⟩ ?_ ?_
  · rintro k it it' ⟨s, sum⟩ hk e ⟨i, h1, h2⟩
    rw [List.drop_eq_getElem_cons (by omega), List.foldlM_cons] at h2
    obtain ⟨b, i', e1, e2⟩ := bind_some h2
    obtain ⟨π, e0, rfl⟩ := map_some e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e0)
    simp only [release.on_top_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    refine spec_bind (pack_spec z m part.deref len a hm hz (by rcases hm with h | h | h <;> omega) le_rfl (by rw [deref_val, hp]) (by omega)) fun x hx => spec_bind (drawK_spec s h1) fun ⟨p, s1⟩ ⟨q1, g1⟩ => ?_
    refine spec_bind (timesK_spec x p) fun u hu => spec_bind (plusK_spec sum u) fun v hv => (spec_ok _).2 ⟨_, rfl, _, g1, ?_⟩
    have : elK x = g[k.val]'(by omega) := by
      simp only [hg, List.getElem_map, List.getElem_range]
      rw [hx, Finset.filter_true_of_mem fun a ha => by have := Finset.mem_range.1 ha; omega]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm, lane, ea, show 64 * (4 * k.val) + b = 256 * k.val + b by omega, deref_val]
    dsimp only at e2 q1 ⊢
    rw [hv, hu, this, q1, e2]
  · rintro it it' ⟨s, sum⟩ e' ⟨i, h1, h2⟩
    rw [List.drop_eq_nil_of_le lg.le] at h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
    simp only [release.on_top_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1⟩

theorem on_top_spec (W : Words64) {c : nunatak_cores.profile.Profile} (hc : Cores c) (z : Array seed_engine.k.K 8#usize)
    (rs : alloc.vec.Vec (Usize × Usize)) (all : Slice U64) (s : mldsa.keccak.Stream) {slot t i y j} {w : ℕ → K} (hz : ArePowers (deg c) z)
    (hslot : slot < c.slots.val) (hr : pairs rs = runs c (block c) slot) (ha : all.val.length = deg c * 96)
    (hw : ∀ l < 6144, lane (deg c) 96 all.val l = w l) (hs : Gives s t i)
    (e : (bar (NunatakCores.Proof.Sign.upTo (inSlot c (block c) slot) (block c) (4 * c.stages.val)) w).foldlM (fun sum x => (sum + x * ·) <$> nextK t) 0 i = some (y, j)) :
    release.on_top c z rs all s ⦃ r s' => elK r = y ∧ Gives s' t j ⦄ := by
  have big := @usize_big
  obtain ⟨b1, -, -, b4, -, b6⟩ := hc.block_eq
  have hd := hc.degree.1
  have hm8 : 2 ≤ deg c ∧ deg c ≤ 8 := by rcases hd with h | h | h <;> omega
  have hP : spread (pairs rs) = inSlot c (block c) slot := hr ▸ hc.spread_runs (.inr rfl) hslot
  have short : (inSlot c (block c) slot).length ≤ block c := (List.length_filter_le ..).trans (by simp)
  have inside : ∀ l ∈ inSlot c (block c) slot, l < block c := fun l hl => List.mem_range.1 (List.mem_of_mem_filter hl)
  unfold release.on_top
  refine spec_bind (small_spec' hc) fun sm hsm => spec_bind (count_spec W rs (by rw [hP]; omega)) fun count hk => ?_
  have em : sm.m.val = deg c := hsm.2.1
  step as ⟨n, en⟩
  have m1 : n.val * count.val ≤ 6144 := by
    rw [en, hk, hP, show 6144 = 4 * c.stages.val * block c by rw [mul_assoc, b1]; rfl]; exact Nat.mul_le_mul_left _ short
  step as ⟨a, ea⟩
  step as ⟨N, eN⟩
  have eN : N.val = (n.val * count.val + 255) / 256 := by rw [eN, ea]; rfl
  step as ⟨len, el⟩
  have m2 : sm.m.val * len.val ≤ 8 * 96 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨b, eb⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 b rfl as ⟨part, hp, _⟩
  step as ⟨n', en'⟩
  obtain rfl : n' = n := UScalar.eq_of_val_eq (by omega)
  refine spec_bind (gather_loop W hc rs all sm.m count n' part (N := N.val) (by omega) (em ▸ ha) en (hr ▸ hc.within (.inr rfl) hslot) hk
    (by omega) (by omega) (by rw [hp, eb, el])) fun part1 ⟨p1, p2⟩ => ?_
  step as ⟨k, ek⟩
  have ek : k.val = N.val := by omega
  refine spec_bind (weigh_loop z s sm.m len k part1 (em ▸ hd) (em ▸ hz) (by omega) (by omega) (by rw [p1, el]) ?_ hs e) fun ⟨s', r⟩ h =>
    spec_bind (wipe_vec _ (fun _ => ⟨_, rfl⟩) _) fun _ _ => (spec_ok _).2 h
  rw [bar, upTo_length, ← en, ← hP, ← hk, ← eN, ek]
  refine List.map_congr_left fun x hx => Finset.sum_congr rfl fun a ha => ?_
  have := List.mem_range.1 hx
  have := Finset.mem_range.1 ha
  have e1 : lane sm.m.val len.val part1.val (256 * x + a) = ∑ e ∈ Finset.range sm.m.val,
      (((NunatakCores.Proof.Sign.upTo (spread (pairs rs)) (block c) n'.val)[256 * x + a]?.elim false (plane all.val 96 e)).toNat : K) * zeta sm.m.val ^ e :=
    Finset.sum_congr rfl fun e he => by rw [← p2 e (Finset.mem_range.1 he) _ (by omega), el]; rfl
  rw [e1]
  cases h : (NunatakCores.Proof.Sign.upTo (spread (pairs rs)) (block c) n'.val)[256 * x + a]? with
  | none => simp
  | some l =>
    obtain ⟨b, hb, hl⟩ := List.mem_flatMap.1 (List.mem_of_getElem? h)
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    have := inside l' (hP ▸ hl')
    have : (b + 1) * block c ≤ n'.val * block c := Nat.mul_le_mul_right _ (List.mem_range.1 hb)
    rw [add_mul, one_mul, en, mul_assoc, b1] at this
    simp only [Option.elim]
    rw [← hw _ (by omega), em]; rfl

end Refine.Serac.Proof.Release
