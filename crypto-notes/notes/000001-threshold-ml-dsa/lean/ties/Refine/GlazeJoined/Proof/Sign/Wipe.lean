import Refine.GlazeJoined.Proof.Sign.Base
/-! # The wipe of a block -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

variable [Ext]
theorem closed_spec (p : sign.Pool) (b : Usize) : p.closed b ⦃ r => r = true ↔ (poolOf p).Closed b.val ⦄ := by
  unfold sign.Pool.closed Pool.Closed
  dsimp only
  split
  · rw [getElem!_neg _ _ (by simp [poolOf]; scalar_tac)]
    exact (spec_ok _).2 (by simp; trivial)
  · have h : b.val < p.state.val.length := by scalar_tac
    refine spec_bind (vec_at _ _ h) fun x ex => ?_
    rw [state_at p h, ← ex]
    cases x <;> exact (spec_ok _).2 (by simp [phaseOf])
theorem fp_default (x : Fp) : zeroize.Zeroize.Blanket.zeroize glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes x = ok 0#u64 := rfl
theorem fp_zero : fp 0#u64 = 0 ∧ Canon 0#u64 := ⟨by simp [fp], by simp [Canon, Moulin.P]⟩
/-- The quartet q goes. -/
def Gone (P : Pool) (per q : ℕ) : Prop := ∀ o, 4 * q / per ≤ o → o ≤ (4 * q + 3) / per → P.Closed o
/-- The shares after the quartets from lo to k were seen. -/
def Seen (P : Pool) (per lo k : ℕ) (e : List Fp) (mu : List Fours) (s : Vec Fp × Vec Fours) : Prop :=
  s.1.val.length = e.length ∧ s.2.val.length = mu.length ∧
  (∀ i (h : i < e.length), s.1.val[i]? = some (if lo ≤ i / 4 ∧ i / 4 < k ∧ Gone P per (i / 4) then 0#u64 else e[i])) ∧
  ∀ i (h : i < mu.length), ∃ x, s.2.val[i]? = some x ∧ x.val = if lo ≤ i ∧ i < k ∧ Gone P per i then .replicate 4 0#u64 else mu[i].val

theorem wipe_loop_spec (w : Usize.max = 2 ^ 64 - 1) (p : sign.Pool) (seeds caps) (per lo hi : Usize) (hp : 0 < per.val) (hl : lo.val ≤ hi.val)
    (hh : 4 * hi.val ≤ p.ready.e.val.length ∧ hi.val ≤ p.ready.mu.val.length ∧ hi.val < 2 ^ 32) :
    sign.Pool.wipe_loop0 ⟨lo, hi⟩ p.ready.sid p.ready.last p.ready.toss p.ready.set p.ready.party p.ready.group p.ready.name p.ready.blocks
      p.ready.per_block p.ready.e p.ready.mu p.ready.own_links p.ready.links p.ready.nodes p.ready.ties seeds caps p.ready.leaves p.ready.nu
      p.ready.early p.ready.roots p.ready.halves p.place p.state per ⦃ r => Seen (poolOf p) per.val lo.val hi.val p.ready.e.val p.ready.mu.val r ⦄ := by
  unfold sign.Pool.wipe_loop0
  refine span_loop stepsSize _ (fun k s => Seen (poolOf p) per.val lo.val k p.ready.e.val p.ready.mu.val s) _ lo hi _
    ⟨rfl, rfl, fun i h => by rw [if_neg (by omega)]; simp, fun i h => ⟨_, List.getElem?_eq_getElem h, by rw [if_neg (by omega)]⟩⟩ ?_ ?_
  · rintro q it it' ⟨e, mu⟩ h1 h2 nx ⟨l1, l2, s1, s2⟩
    dsimp only at l1 l2 s1 s2
    simp only [sign.Pool.wipe_loop0.body, nx, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    step as ⟨d, ed⟩
    step as ⟨f, ef⟩
    have : f.val ≤ d.val := ef ▸ Nat.div_le_self _ _
    step as ⟨t, et⟩
    have bt : b.val ≤ t.val := by rw [eb, et, ef]; exact (Nat.div_le_div_right (by omega)).trans (Nat.le_succ _)
    refine spec_bind (?_ : WP.spec _ fun r : Bool => r = true ↔ Gone (poolOf p) per.val q.val) fun all ha => ?_
    · unfold sign.Pool.wipe_loop0_loop0
      refine spec_mono (all_loop _ (fun o => (poolOf p).Closed o) b t true bt ?_ ?_) fun r hr => hr.trans ?_
      · intro o it it' x _ _ nx
        simp only [sign.Pool.wipe_loop0_loop0.body, nx, bind_tc_ok]
        refine spec_bind (closed_spec _ o) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [Bool.and_eq_true, hy]; rfl
      · intro it it' x nx
        simp only [sign.Pool.wipe_loop0_loop0.body, nx, bind_tc_ok]
        exact (spec_ok _).2 rfl
      · simp only [true_and, Gone, eb, et, ef, ed, ea, ec]
        exact ⟨fun h o a b => h o a (by omega), fun h o a b => h o a (by omega)⟩
    split
    · rename_i c
      have gn := ha.1 c
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      step as ⟨c, ec⟩
      refine spec_bind (vec_range_mut e a c (by omega)) ?_
      rintro ⟨s, back⟩ ⟨ls, hb⟩
      simp only [uncurry_apply_pair, Slice.Insts.ZeroizeZeroize.zeroize, each_ok _ _ fp_default, bind_tc_ok]
      refine spec_bind (vec_mut' mu q (by omega)) ?_
      rintro ⟨x, back'⟩ ⟨-, hb'⟩
      refine spec_bind (array_zero _ 0#u64 fp_default x) fun z ez => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_, fun i h => ?_, fun i h => ?_⟩)
      · simp [hb, l1]
      · simp [hb', l2]
      · have l4 : s.val.length = 4 := by omega
        simp only [hb, Slice.from_val, l4, List.setSlice!, List.length_replicate, show min 4 (e.val.length - a.val) = 4 by omega]
        by_cases c1 : i / 4 = q.val
        · rw [if_pos ⟨by omega, by omega, c1 ▸ gn⟩, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
          have m : min a.val e.val.length = a.val := by omega
          rw [List.length_take, m, List.take_of_length_le (by simp), List.getElem?_replicate, if_pos (by omega)]
        · rw [show (if lo.val ≤ i / 4 ∧ i / 4 < q.val + 1 ∧ Gone (poolOf p) per.val (i / 4) then 0#u64 else p.ready.e.val[i]) =
            if lo.val ≤ i / 4 ∧ i / 4 < q.val ∧ Gone (poolOf p) per.val (i / 4) then 0#u64 else p.ready.e.val[i] from
            if_congr ⟨fun x => ⟨x.1, by omega, x.2.2⟩, fun x => ⟨x.1, by omega, x.2.2⟩⟩ rfl rfl, ← s1 i h]
          by_cases c2 : i < a.val
          · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt c2]
          · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 1; simp; omega
      · simp only [hb', List.getElem?_set]
        by_cases c1 : q.val = i
        · exact ⟨z, by rw [if_pos c1, if_pos (by omega)], by rw [if_pos ⟨by omega, by omega, c1 ▸ gn⟩, ez]; rfl⟩
        · obtain ⟨x, e1, e2⟩ := s2 i h
          exact ⟨x, by rw [if_neg c1, e1], e2.trans (if_congr ⟨fun x => ⟨x.1, by omega, x.2.2⟩, fun x => ⟨x.1, by omega, x.2.2⟩⟩ rfl rfl)⟩
    · rename_i c
      have gn : ¬ Gone (poolOf p) per.val q.val := fun x => c (ha.2 x)
      refine (spec_ok _).2 (.inl ⟨_, rfl, l1, l2, fun i h => ?_, fun i h => ?_⟩)
      · rw [s1 i h]; congr 1
        refine if_congr ⟨fun x => ⟨x.1, by omega, x.2.2⟩, fun x => ⟨x.1, ?_, x.2.2⟩⟩ rfl rfl
        by_contra n; exact gn ((show i / 4 = q.val by omega) ▸ x.2.2)
      · obtain ⟨x, e1, e2⟩ := s2 i h
        refine ⟨x, e1, e2.trans (if_congr ⟨fun x => ⟨x.1, by omega, x.2.2⟩, fun x => ⟨x.1, ?_, x.2.2⟩⟩ rfl rfl)⟩
        by_contra n; exact gn ((show i = q.val by omega) ▸ x.2.2)
  · rintro it it' ⟨e, mu⟩ nx h
    simp only [sign.Pool.wipe_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [max_eq_right hl] at h⟩

theorem wipe_spec {g A Φ K p} (E : Env g A Φ K) (G : Good (setting g A Φ) K p) (b : Usize) (hb : b.val < p.state.val.length) :
    p.wipe g b ⦃ r => poolOf r = (poolOf p).wipe (setting g A Φ) b.val ∧ Good (setting g A Φ) K r ∧ r.state = p.state ⦄ := by
  have w := E.max
  obtain ⟨b1, b2⟩ := G.lt hb
  obtain ⟨p1, p2⟩ := E.sizes.per
  obtain ⟨⟨k0, k1, k2, k3⟩, k4, ⟨q1, q2, q3, q4⟩, k5, k6⟩ := G.shaped
  simp only [per_eq, alloc.vec.Vec.length] at k1 k2 k3 q1 q2 q3 q4
  unfold sign.Pool.wipe
  simp only [gd, bind_tc_ok]
  refine spec_bind (vec_mut _ b (by omega)) ?_
  rintro ⟨x, back⟩ ⟨-, hs⟩
  refine spec_bind (array_zero _ 0#u8 (fun _ => rfl) x) fun z ez => spec_bind (vec_mut _ b (by omega)) ?_
  rintro ⟨y, back'⟩ ⟨-, hc⟩
  simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, zero_u8]
  have m1 : b.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul b2.le p2
  have m2 : (b.val + 1) * g.row.core.per_block.val ≤ p.ready.blocks.val * g.row.core.per_block.val := Nat.mul_le_mul_right _ b1
  have m3 : p.ready.blocks.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul k0 p2
  have m4 : (b.val + 1) * g.row.core.per_block.val = b.val * g.row.core.per_block.val + g.row.core.per_block.val := by ring
  step as ⟨i, ei⟩
  step as ⟨lo, el⟩
  step as ⟨j, ej⟩
  have : j.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := by rw [ej]; omega
  step as ⟨k, ek⟩
  step as ⟨hi, eh⟩
  rw [ek, ej] at eh; rw [ei] at el
  refine spec_bind (wipe_loop_spec w p _ _ _ lo hi (by omega) (by omega) (by omega)) ?_
  rintro ⟨e, mu⟩ ⟨l1, l2, s1, s2⟩
  dsimp only at l1 l2 s1 s2
  have gone (q : ℕ) : (lo.val ≤ q ∧ q < hi.val ∧ Gone (poolOf p) g.row.core.per_block.val q) ↔
      (b.val * (setting g A Φ).per / 4 ≤ q ∧ q < ((b.val + 1) * (setting g A Φ).per + 3) / 4 ∧
        ∀ o, 4 * q / (setting g A Φ).per ≤ o → o ≤ (4 * q + 3) / (setting g A Φ).per → (poolOf p).Closed o) := by
    rw [el, eh, per_eq]; rfl
  refine (spec_ok _).2 ⟨?_, ⟨⟨⟨k0, by simp [hs, k1], by simp [hc, k2], k3⟩, k4, ⟨l1.trans q1, l2.trans q2, q3, q4⟩, k5, ?_⟩, G.len, G.set,
    G.party, G.place, G.state⟩, rfl⟩
  · simp only [poolOf, readyOf, Pool.wipe, hs, hc, strs, owned, List.map_set, ez, Pool.mk.injEq, Ready.mk.injEq, true_and, and_true]
    refine ⟨List.ext_getElem? fun i => ?_, List.ext_getElem? fun i => ?_, rfl, rfl⟩
    · by_cases h : i < p.ready.e.val.length
      · simp only [List.getElem?_map, s1 i h, List.getElem?_mapIdx, List.getElem?_eq_getElem h, Option.map_some, apply_ite fp, fp_zero.1]
        exact congrArg some (if_congr (gone _) rfl rfl)
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · by_cases h : i < p.ready.mu.val.length
      · obtain ⟨x, e1, e2⟩ := s2 i h
        simp only [List.getElem?_map, e1, List.getElem?_mapIdx, List.getElem?_eq_getElem h, Option.map_some, fourOf, e2]
        refine congrArg some ?_
        by_cases c : lo.val ≤ i ∧ i < hi.val ∧ Gone (poolOf p) g.row.core.per_block.val i
        · rw [if_pos c]; refine .trans ?_ (if_pos ((gone i).1 c)).symm; funext j; fin_cases j <;> exact fp_zero.1
        · rw [if_neg c]; exact (if_neg fun x => c ((gone i).2 x)).symm
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · intro w hw
    simp only [List.mem_append, List.flatMap_append, List.flatMap_cons, List.cons_append, List.append_assoc, Words] at hw k6
    rcases hw with h | h | h | h
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      have := s1 i (by omega)
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at this
      rw [this]; split
      · exact fp_zero.2
      · exact k6 _ (.inl (List.getElem_mem _))
    · exact k6 _ (.inr (.inl h))
    · obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨x, e1, e2⟩ := s2 i (by omega)
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at e1
      rw [e1, e2] at hw
      split at hw
      · rw [List.eq_of_mem_replicate hw]; exact fp_zero.2
      · exact k6 _ (.inr (.inr (.inl (List.mem_flatMap.2 ⟨_, List.getElem_mem _, hw⟩))))
    · exact k6 _ (.inr (.inr (.inr h)))

end Refine.GlazeJoined.Sign
