import Refine.NunatakCores.Proof.Batch.Deal.Dealt
import Refine.NunatakCores.Proof.Batch.Deal.Summed
/-! # New and carried items -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}

namespace Items
abbrev Held := zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U64))
theorem two_lt {α : Type} (a : Array α 2#usize) {i : ℕ} (h : i < 2) : i < a.val.length := by have := a.property; scalar_tac
theorem bang {α : Type} [Inhabited α] (l : List α) {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem zeros (n : ℕ) : HoldsQ (List.replicate n 0#u32) (List.replicate n 0) :=
  ⟨fun a ha => by rw [List.eq_of_mem_replicate ha]; decide, by simp [res]⟩
theorem lend (v : alloc.vec.Vec U32) : lift (alloc.vec.Vec.deref_mut v) ⦃ s back => s.val = v.val ∧ ∀ u, (back u).val = u.val ⦄ := by
  simp only [lift, alloc.vec.Vec.deref_mut, spec_ok]
  exact ⟨rfl, fun _ => rfl⟩
theorem new_items_spec (l : Slot) (side : Usize) : layout.Slot.new_items l side ⦃ o => o = fresh l side.val ⦄ := by
  unfold layout.Slot.new_items fresh
  by_cases h : side = 0#usize
  · subst h; simp
  · have : side.val ≠ 0 := fun t => h (by scalar_tac)
    simp [h, this]
theorem fresh_facts {P p o r s l} (h : Lower P p o r s l) {side : ℕ} (hs : side < 2) :
    (fresh l side = none → tally o side false = 0) ∧ ∀ F ∈ fresh l side, 0 < tally o side false ∧ Makes P p r side s (tally o side false) F := by
  rcases show side = 0 ∨ side = 1 by omega with rfl | rfl
  · exact ⟨fun e => by have := h.nonces.1; simp_all [fresh], fun F e => ⟨h.nonces.1.1 (Option.isSome_of_mem e), h.nonces.2 F e⟩⟩
  · exact ⟨fun e => by have := h.blocks.1; simp_all [fresh], fun F e => ⟨h.blocks.1.1 (Option.isSome_of_mem e), h.blocks.2 F e⟩⟩
theorem sizes {p : Profile} (hp : Row p) {side s : ℕ} (hs : s < p.slots.val) : 0 < placesIn p side s ∧ groupsIn p side s ≤ 1536 := by
  have l := hp.lines_le
  have m : (runs p (size p side) s)[0]! ∈ runs p (size p side) s := by
    rw [getElem!_pos _ 0 (by rw [Proof.runs_length]; omega)]; exact List.getElem_mem _
  have a := hp.within (sized_size p side) hs _ m
  have b := size_pos hp side
  have c := (groupsIn_fit (.inl hp) (side := side) hs).1
  have d := List.le_sum_of_mem (List.mem_map_of_mem (f := (·.2)) m)
  rw [placesIn, ← hp.spread_runs (sized_size p side) hs, spread_length]
  unfold groupsIn at c ⊢
  omega
theorem given_at (a : Array (alloc.vec.Vec Usize) 2#usize) {side : ℕ} (hs : side < a.val.length) : (lists a.val)[side]! = a.val[side].val := by
  rw [getElem!_pos _ _ (by simpa [lists] using hs)]; simp [lists]

/-- Gives the carried bits of one slot and side, and leaves empty vectors. -/
theorem give_loop (L : Live r x) (v : alloc.vec.Vec (Array Held 2#usize)) (side s n : Usize) (a : Array (alloc.vec.Vec Usize) 2#usize)
    {held : List (List K)} {z : Held} (hs : s.val < v.val.length) (hd : side.val < 2) (hz : v.val[s.val].val[side.val]? = some z)
    (hh : HoldPlanes (Batch.deg x.plan) z.val.val held) (hn : n.val = (nats (lists a.val)[side.val]!).length) (hl : held.length = n.val)
    (e : each n.val x (fun x i => give x (nats (lists a.val)[side.val]!)[i]! .Bit held[i]!.length (.k held[i]!)) = .ok x') :
    batch.Batch.items_loop0_loop0 ⟨0#usize, n⟩ r v side s a ⦃ r' v' => Live r' x' ∧ Still x x' ∧
      ∃ z' : Held, v'.val = v.val.set s.val (v.val[s.val].set side z') ∧ z'.val.val = held.map fun _ => alloc.vec.Vec.new U64 ⦄ := by
  have la : side.val < a.val.length := two_lt _ hd
  have lz := hh.length_eq
  have lb : ∀ u : Array Held 2#usize, side.val < u.val.length := fun u => two_lt u hd
  rw [given_at a la] at hn e
  have hn' : n.val = a.val[side.val].val.length := by simpa [nats] using hn
  have z0 : v.val[s.val].set side z = v.val[s.val] := by
    refine Std.Array.ext _ _ ?_
    rw [Std.Array.set_val_eq, ← (List.getElem?_eq_some_iff.1 hz).2, List.set_getElem_self]
  unfold batch.Batch.items_loop0_loop0
  refine each_loop _ (fun i (t : seed_engine.run.Run × alloc.vec.Vec (Array Held 2#usize)) c => Live t.1 c ∧ Still x c ∧
    ∃ z' : Held, t.2.val = v.val.set s.val (v.val[s.val].set side z') ∧ z'.val.val.length = z.val.val.length ∧
      ∀ k (h : k < z'.val.val.length), z'.val.val[k]? = if k < i then some (alloc.vec.Vec.new U64) else z.val.val[k]?) _ n _ e
    ⟨L, .refl _, z, by rw [z0, List.set_getElem_self], rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨t, u⟩ c c' hi nx ⟨h1, h2, z', h3, h4, h5⟩ ec
    dsimp only at h1 h3
    have lu : s.val < u.val.length := by rw [h3]; simpa using hs
    have eu : u.val[s.val] = v.val[s.val].set side z' := by simp [h3]
    simp only [batch.Batch.items_loop0_loop0.body, nx, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default]
    step as ⟨w1, ew1⟩
    subst ew1
    step as ⟨w, ew⟩
    step as ⟨a1, back1, ea1, eb1⟩
    have := lb a1
    step as ⟨z1, back2, ez1, eb2⟩
    have ez : z1 = z' := by rw [ez1]; simp [ea1, eu]
    subst ez
    have hi' : i.val < z1.val.val.length := by omega
    step as ⟨q, back3, eq, eb3⟩
    have hq : Planes (Batch.deg c.plan) (Batch.deg c.plan) held[i.val]!.length q.val held[i.val]! := by
      have k := h5 i.val hi'
      rw [if_neg (lt_irrefl _), List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega)] at k
      rw [h2.1, eq, Option.some.inj k, getElem!_pos held _ (by omega)]
      exact List.forall₂_iff_get.1 hh |>.2 i.val (by omega) (by omega)
    rw [nats_at _ _ (by omega), ← ew] at ec
    step with give_bits_spec h1 w q ec hq as ⟨t', ht'⟩
    refine ⟨_, rfl, ht', h2.trans (give_still ec), ⟨back3 (alloc.vec.Vec.new U64)⟩, ?_, by simp [eb3, h4], fun k hk => ?_⟩
    · simp only [eb1, eb2, alloc.vec.Vec.set_val_eq, h3, List.set_set, ea1]
      congr 1
      refine Std.Array.ext _ _ ?_
      simp
    · have hk' : k < z1.val.val.length := by simpa [eb3] using hk
      simp only [eb3, alloc.vec.Vec.set_val_eq, List.getElem?_set]
      by_cases c1 : i.val = k
      · rw [if_pos c1, if_pos hi', if_pos (by omega)]
      · rw [if_neg c1, h5 k hk']
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨t, u⟩ nx ⟨h1, h2, z', h3, h4, h5⟩
    simp only [batch.Batch.items_loop0_loop0.body, nx, bind_tc_ok]
    refine ⟨_, rfl, h1, h2, z', h3, List.ext_getElem? fun k => ?_⟩
    by_cases c1 : k < z'.val.val.length
    · rw [h5 k c1, if_pos (by omega), List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
theorem planes_empty (m : ℕ) (held : List (List K)) : HoldPlanes m (held.map fun _ => alloc.vec.Vec.new U64) (held.map fun _ => []) := by
  induction held with
  | nil => exact .nil
  | cons a l ih => exact .cons ⟨by simp, by simp, by simp⟩ ih
end Items
open Items

theorem items_spec (W : Words64) (h : Prepares sh b y) (side places : Usize) (hs : side.val < 2) (hp : places.val = size sh.group.profile side.val)
    {v : List Fq} (e : newItems sh.group.profile y side.val = .ok (y', v)) :
    batch.Batch.items b sh.group.profile side places ⦃ z b' => Prepares sh b' y' ∧ Keeps y y' ∧ HoldsQ z.val.val v ∧
      v.length = tally y.order side.val false * places.val ∧ y' = { y with x := y'.x, carried := y'.carried } ⦄ := by
  have M := SeedEngine.Proof.Copy.usize_max W
  have lay := h.layout.2
  have row := lay.row
  have sl := row.slots_le
  have sz := size_pos row side.val
  have hn : tally y.order side.val false ≤ 64 * 6 := by
    obtain ⟨-, a, -, c, -⟩ := lay.side hs
    have := lay.from_length
    have := row.block_eq
    have : attempts y.order * (if side.val = 0 then 1 else sh.group.profile.stages.val) ≤ 64 * 6 :=
      Nat.mul_le_mul (by omega) (by split <;> omega)
    omega
  have hN : tally y.order side.val false * size sh.group.profile side.val ≤ 64 * 6 * 1536 := Nat.mul_le_mul hn sz.2
  unfold batch.Batch.items batch.Batch.items_loop0
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine each_loop _ (fun i (t : batch.Batch × zeroize.Zeroizing (alloc.vec.Vec U32)) (a : State × List Fq) => Prepares sh t.1 a.1 ∧ Keeps y a.1 ∧
    a.1 = { y with x := a.1.x, carried := a.1.carried } ∧ a.2.length = tally y.order side.val false * size sh.group.profile side.val ∧
    (i = 0 → a.2 = List.replicate a.2.length 0) ∧ (0 < i ∨ tally y.order side.val false = 0 → HoldsQ t.2.val.val a.2)) _ _ _ e
    ⟨h, .refl _, rfl, by simp, by simp, fun z => by rw [z.resolve_left (lt_irrefl _)]; exact ⟨by simp [Red], by simp⟩⟩ ?_ ?_
  · rintro s it it' ⟨c, z⟩ ⟨a, u⟩ a' hi nx ⟨h1, h2, h3, h4, h5, h6⟩ ea
    dsimp only at h1 h2 h3 h4 h5 h6
    obtain ⟨x1, u1, x2, e1, e2, rfl⟩ : ∃ x1 u1 x2, (fresh (slot y.layout s.val) side.val = none ∧ x1 = a.x ∧ u1 = u ∨
        ∃ F ξ, fresh (slot y.layout s.val) side.val = some F ∧ deal F a.x = .ok x1 ∧
          (nats F.xi.val).mapM (points x1 · (tally y.order side.val false * groupsIn sh.group.profile side.val s.val)) = .ok ξ ∧
          u1 = fromSlot sh.group.profile (size sh.group.profile side.val) s.val (lineSums sh.group.profile
            (runs sh.group.profile (size sh.group.profile side.val) s.val) (tally y.order side.val false) (groupsIn sh.group.profile side.val s.val) ξ) u) ∧
        each (givenIn (slot y.layout s.val) side.val).length x1 (fun x i => give x (givenIn (slot y.layout s.val) side.val)[i]! .Bit
          (a.carried (s.val, side.val))[i]!.length (.k (a.carried (s.val, side.val))[i]!)) = .ok x2 ∧
        a' = ({ a with x := x2, carried := Function.update a.carried (s.val, side.val) ((a.carried (s.val, side.val)).map fun _ => []) }, u1) := by
      cases ef : fresh (slot y.layout s.val) side.val <;> simp only [ef, bind_ok, pure_ok] at ea
      · obtain ⟨_, rfl, x2, e2, rfl⟩ := ea
        exact ⟨_, _, x2, .inl ⟨rfl, rfl, rfl⟩, e2, rfl⟩
      · obtain ⟨x1, e1, ξ, e3, _, rfl, x2, e2, rfl⟩ := ea
        exact ⟨x1, _, x2, .inr ⟨_, ξ, rfl, e1, e3, rfl⟩, e2, rfl⟩
    clear ea
    have el : c.layout = y.layout := h1.layout.1.trans h2.2.1
    have low := lay.lower hi
    have lsl : s.val < c.layout.slots.val.length := by rw [el, lay.slots.1]; exact hi
    obtain ⟨f1, f2⟩ := fresh_facts low hs
    obtain ⟨r1, r2⟩ := Lower.runs_at low hs
    obtain ⟨p1, p2⟩ := sizes row (side := side.val) hi
    have L := h1.live W
    simp only [batch.Batch.items_loop0.body, nx, bind_tc_ok]
    step as ⟨l, hl⟩
    have el' : l = slot y.layout s.val := by rw [hl, slot, ← el, bang _ lsl]
    clear hl
    subst el'
    refine spec_bind (new_items_spec _ side) fun o eo => ?_
    subst eo
    have lr : side.val < (slot y.layout s.val).runs.val.length := two_lt _ hs
    refine spec_bind (show spec _ (fun q : seed_engine.run.Run × zeroize.Zeroizing (alloc.vec.Vec U32) × Span × Slot => q.2.2 = (it', slot y.layout s.val) ∧
      Live q.1 x1 ∧ Still a.x x1 ∧ HoldsQ q.2.1.val.val u1 ∧ u1.length = u.length) from ?_) ?_
    · rcases e1 with ⟨ef, rfl, rfl⟩ | ⟨F, ξ, ef, e3, e4, rfl⟩ <;> rw [ef]
      · simp only [spec_ok]
        exact ⟨trivial, L, .refl _, h6 (.inr (f1 ef)), trivial⟩
      · obtain ⟨n0, mk⟩ := f2 F ef
        obtain ⟨s1, s2, s3, s4⟩ := mk.sizes
        have dg := row.digits
        have hG : tally y.order side.val false * groupsIn sh.group.profile side.val s.val ≤ 64 * 6 * 1536 := Nat.mul_le_mul hn p2
        dsimp only
        refine spec_bind (deal_spec L F e3 (fun w hw => ?_) ⟨by omega, by rw [s3, below]; split <;> omega⟩ (fun w hw => ?_) fun lt => ?_)
          fun r2 ⟨L2, st⟩ => ?_
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
          exact ⟨_, by omega, h2.2.2.1 ▸ (mk.xi.2 i hi).1.1⟩
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
          rw [(mk.inputs.2 i hi).1]; omega
        · rw [mk.inputs.1, mk.xi.1, dealers] at lt
          rw [mk.set.1, s3, s4]
          split at lt
          · rw [if_pos ‹_›]
          · omega
        step as ⟨rv, erv⟩
        have erv' : pairs rv = runs sh.group.profile (size sh.group.profile side.val) s.val := by rw [erv, ← r1, bang _ lr]
        refine spec_bind (summed_spec L2 sh.group.profile F rv (.inl row) ⟨hs, hi⟩ ⟨n0, hn⟩ erv' ⟨s1, s2, mk.xi.1⟩ e4) fun part ⟨q1, q2⟩ => ?_
        refine spec_bind (show spec _ (fun w : zeroize.Zeroizing (alloc.vec.Vec U32) => HoldsQ w.val.val u) from ?_) fun w hw => ?_
        · split
          · rename_i s0
            have s0' : s.val = 0 := by rw [s0]; rfl
            simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, bind_tc_ok]
            step as ⟨k, hk⟩
            have ek : k.val = tally y.order side.val false := by rw [hk, vec_len_val, q2, s1, Nat.mul_div_cancel _ p1]
            step as ⟨k2, hk2⟩
            step as ⟨w, hw⟩
            rw [hw, h5 s0', h4, hk2, ek, hp]
            exact zeros _
          · rename_i s0
            have : s.val ≠ 0 := fun t => s0 (UScalar.eq_of_val_eq t)
            simp only [spec_ok]
            exact h6 (.inl (by omega))
        have lw : w.val.val.length = u.length := by rw [← hw.2, List.length_map]
        simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
        step with lend as ⟨sw, back, es, eb⟩
        step as ⟨rv2, erv2⟩
        refine spec_bind (scatter_slot W row hi _ _ places rv2 hp (by rw [erv2, ← r1, bang _ lr]) (by rw [es]; omega)
          (by rw [es, deref_val, lw, h4, Nat.mul_div_cancel _ sz.1, q2])) fun o eo => ?_
        simp only [spec_ok]
        rw [es, deref_val] at eo
        refine ⟨trivial, L2, st, ⟨?_, ?_⟩, fromSlot_length ..⟩
        · rw [eb, eo]; exact fromSlot_all (P := fun a : U32 => a.val < q) (by decide) hw.1 q1.1
        · rw [eb, eo, ← q1.2, ← hw.2]; exact scattered_map res rfl ..
    rintro ⟨r1, z1, it1, l1⟩ ⟨q0, L1, st1, q1, q2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj q0
    dsimp only at L1 q1 e2 ⊢
    have lc : side.val < (slot y.layout s.val).carried.val.length := two_lt _ hs
    step as ⟨g, eg⟩
    have lcs : s.val < c.carried.val.length := by rw [h1.carried.1]; exact hi
    have lz : side.val < c.carried.val[s.val].val.length := two_lt _ hs
    obtain ⟨c1, c2⟩ := h1.carried.2 s.val lcs side.val _ (List.getElem?_eq_getElem lz)
    rw [h2.2.1] at c2
    have eg' : g.len.val = (givenIn (slot y.layout s.val) side.val).length := by rw [givenIn, given_at _ lc, eg]; simp [nats]
    have dg : Batch.deg x1.plan = deg sh.group.profile := by rw [st1.1, h2.2.2.1]; exact lay.deg_eq
    refine spec_bind (give_loop L1 c.carried side s g.len _ lcs hs (List.getElem?_eq_getElem lz) (dg ▸ c1) eg' (c2.trans eg'.symm)
      (eg' ▸ e2)) ?_
    rintro ⟨r2, v2⟩ ⟨L2, st2, z', ev, ez⟩
    have st := st1.trans st2
    have pw := h1.with L2 st
    refine ⟨_, rfl, ⟨pw.run, pw.layout, pw.rank, pw.nonce, pw.core, ⟨by simp [ev, h1.carried.1], fun s' hs' side' w hw => ?_⟩, pw.g, pw.own,
      pw.masks, pw.joint, pw.difference⟩, ⟨h2.1, h2.2.1, h2.2.2.trans st⟩, by rw [h3], q2.trans h4, by omega, fun _ => q1⟩
    dsimp only at hs' hw ⊢
    have hs'' : s' < c.carried.val.length := by simpa [ev] using hs'
    by_cases k : (s', side') = (s.val, side.val)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      simp only [ev, List.getElem_set_self, Std.Array.set_val_eq, Option.mem_def, List.getElem?_set_self lz, Option.some.injEq] at hw
      subst hw
      rw [Function.update_self, ez, List.length_map, h2.2.1]
      exact ⟨planes_empty .., c2⟩
    · rw [Function.update_of_ne k]
      refine h1.carried.2 s' hs'' side' w ?_
      by_cases k1 : s.val = s'
      · subst k1
        simp only [ev, List.getElem_set_self, Std.Array.set_val_eq, Option.mem_def] at hw
        rwa [List.getElem?_set_ne (fun t => k (by rw [t]))] at hw
      · simpa only [ev, List.getElem_set_ne k1] using hw
  · rintro it it' ⟨c, z⟩ nx ⟨h1, h2, h3, h4, -, h6⟩
    simp only [batch.Batch.items_loop0.body, nx, bind_tc_ok]
    exact ⟨_, rfl, h1, h2, h6 (.inl (by omega)), hp ▸ h4, h3⟩

end Refine.NunatakCores.Prep
