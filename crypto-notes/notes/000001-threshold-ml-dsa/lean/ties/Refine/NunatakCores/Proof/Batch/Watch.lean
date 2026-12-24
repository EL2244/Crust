import Refine.NunatakCores.Proof.Batch.Join.Copy
import Refine.NunatakCores.Proof.Batch.Terms.Round
import Refine.NunatakCores.Statement.Coordinator
import Refine.SeedEngine.Proof.Name
/-! # The coordinator's part of a batch -/
noncomputable section
namespace Refine.NunatakCores.Prep.Join
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan}
theorem first_part (h : Lays p o A l P) {k : ℕ} (hk : k < attempts o) :
    k * (1 + p.stages.val) + (1 + p.stages.val) ≤ attempts o * (1 + p.stages.val) ∧ (sideOf o 0)[k]! = ((origins o)[k]!)[0]! := by
  obtain ⟨f1, -, -, f2⟩ := h.from_length
  refine ⟨by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk, ?_⟩
  have hk' : k < l.from.val.length := f1 ▸ hk
  have lv := f2 _ (List.getElem_mem hk')
  have e : (origins o)[k]? = some l.from.val[k].val := by rw [← h.from, lists, List.getElem?_map, List.getElem?_eq_getElem hk']; rfl
  have := blocks_get (fun a : List Origin => if 0 = 0 then a.take 1 else a.drop 1) (n := 1) (origins o) (fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (h.from ▸ ha : a ∈ lists l.from.val)
    have := f2 b hb
    simp; omega) k (by rwa [Nat.div_one]) one_pos
  rw [bang_of e, bang l.from.val[k].val (by omega)]
  exact bang_of (this.trans (by simp [Nat.mod_one]))
/-- The count of carried nonces before the next attempt. -/
theorem seen_next (h : Lays p o A l P) {k : ℕ} (hk : k < attempts o) : match (sideOf o 0)[k]! with
    | .New _ => seenOf o 0 ((k + 1) * (1 + p.stages.val)) = seenOf o 0 (k * (1 + p.stages.val))
    | .Carried x _ => x.val = seenOf o 0 (k * (1 + p.stages.val)) ∧ seenOf o 0 ((k + 1) * (1 + p.stages.val)) = x.val + 1 := by
  obtain ⟨b, e⟩ := first_part h hk
  have rest : ∀ j, 1 ≤ j → j ≤ 1 + p.stages.val → seenOf o 0 (k * (1 + p.stages.val) + j) = seenOf o 0 (k * (1 + p.stages.val) + 1) := by
    intro j h1 h2
    induction j, h1 using Nat.le_induction with
    | base => rfl
    | succ j h1 ih =>
      rw [← Nat.add_assoc, (h.even.succ (by omega) 0).1, ih (by omega), if_neg, Nat.add_zero]
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  have og := h.even.origin (i := k * (1 + p.stages.val)) (by omega)
  have s := (h.even.succ (i := k * (1 + p.stages.val)) (by omega) 0).1
  rw [Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left] at og
  rw [Nat.mul_mod_left] at s
  rw [e, Nat.succ_mul, rest _ (by omega) le_rfl, s]
  split at og
  · obtain ⟨x, a, og, hx, -⟩ := og
    rw [og]; simp [*]
  · obtain ⟨x, og⟩ := og
    rw [og]; simp [*]
theorem nonce_at (h : Lays p o A l P) {β : Type} (k : Usize) (hk : k.val < attempts o) {f : Origin → Result β} {post : β → Prop}
    (hf : f (sideOf o 0)[k.val]! ⦃ post ⦄) :
    (do let v ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Origin)) l.from k
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Origin) v 0#usize
        f x) ⦃ post ⦄ := by
  obtain ⟨b, e⟩ := first_part h hk
  exact origin_at h k 0#usize (i := k.val * (1 + p.stages.val)) (by omega) (by rw [Nat.mul_div_cancel _ (by omega)]) (by simp) (e ▸ hf)
/-- g of attempt k at place j. -/
def gAt (o : items.Order) (g : List (alloc.vec.Vec U8)) (k j : ℕ) : U8 := match (sideOf o 0)[k]! with
  | .New _ => 0#u8
  | .Carried x _ => (g[x.val]!).val[j]!
theorem copy_spec (h : Lays p o A l P) (g : Slice (alloc.vec.Vec U8)) (all : alloc.vec.Vec U8) (n : Usize) (hn : n.val = attempts o)
    (ha : all.val = List.replicate (attempts o * 1280) 0#u8) :
    batch.Watch.new_loop ⟨0#usize, n⟩ g l all true ⦃ r => r.1 = l ∧ r.2.1.val.length = attempts o * 1280 ∧
      (r.2.2 = true ↔ ∀ x < tally o 0 true, ∃ y ∈ g.val[x]?, y.val.length = 1280) ∧
      (r.2.2 = true → ∀ j < attempts o * 1280, r.2.1.val[j]! = gAt o g.val (j / 1280) (j % 1280)) ⦄ := by
  have N : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  have f2 := h.from_length.2.2.1
  unfold batch.Watch.new_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Bool) => s.1.val.length = attempts o * 1280 ∧
    (s.2 = true ↔ ∀ x < seenOf o 0 (k * (1 + p.stages.val)), ∃ y ∈ g.val[x]?, y.val.length = 1280) ∧
    (s.2 = true → ∀ j < attempts o * 1280, s.1.val[j]! = if j / 1280 < k then gAt o g.val (j / 1280) (j % 1280) else 0#u8)) _ _ _ _ (by simp)
    ⟨by simp [ha], by simp [seenOf], fun _ j hj => by rw [ha]; exact bang_of (by simp [hj])⟩ ?_ ?_
  · rintro k it it' ⟨all, good⟩ hk e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    rw [hn] at hk
    simp only [batch.Watch.new_loop.body, e, bind_tc_ok]
    refine nonce_at h k hk ?_
    have sn := seen_next h hk
    cases og : (sideOf o 0)[k.val]! with
    | New x =>
      rw [og] at sn
      refine spec_ok _ |>.2 ⟨_, rfl, h1, by rw [sn]; exact h2, fun c j hj => (h3 c j hj).trans ?_⟩
      by_cases z : j / 1280 = k.val
      · rw [if_neg (by omega), if_pos (by omega), z, gAt, og]
      · exact if_congr (by omega) rfl rfl
    | Carried x a =>
      rw [og] at sn
      obtain ⟨s1, s2⟩ := sn
      dsimp only
      refine spec_bind (Pₘ := fun r => r.1 = it' ∧ (r.2 = true ↔ good = true ∧ ∃ y ∈ g.val[x.val]?, y.val.length = 1280)) ?_ ?_
      · split
        · rename_i c
          split
          · rename_i d
            have d' : x.val < g.val.length := by simpa using d
            step as ⟨v, hv⟩
            simp [c, d', ← hv, UScalar.eq_equiv, N]
          · rename_i d
            have d' : ¬ x.val < g.val.length := by simpa using d
            simp [List.getElem?_eq_none (show g.val.length ≤ x.val by omega)]
        · simp [*]
      rintro ⟨it2, good1⟩ ⟨rfl, hg⟩
      dsimp only at hg ⊢
      have iff : good1 = true ↔ ∀ x < seenOf o 0 ((k.val + 1) * (1 + p.stages.val)), ∃ y ∈ g.val[x]?, y.val.length = 1280 := by
        rw [hg, h2, s2, Nat.forall_lt_succ_right, s1]
      show (if good1 = true then _ else _) ⦃ _ ⦄
      split
      · rename_i c
        obtain ⟨c1, y, hy, ly⟩ := hg.1 c
        obtain ⟨lx, ey⟩ := List.getElem?_eq_some_iff.1 hy
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        rw [N] at hi hi2
        step as ⟨s, back, t1, t2, t3⟩
        step as ⟨v, hv⟩
        have : s.length = v.deref.length := by rw [t2]; simp [hv, ey, ly]; omega
        step as ⟨u, hu⟩
        have eb : (back u).val = all.val.setSlice! i.val y.val := by rw [t3, hu, deref_val, hv, ey]; simp [alloc.vec.Vec.setSlice!]; rfl
        refine ⟨_, rfl, by simp [eb, h1], ⟨fun _ => iff.1 c, fun _ => rfl⟩, fun _ j hj => ?_⟩
        dsimp only
        rw [eb]
        by_cases z : j / 1280 = k.val
        · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), if_pos (by omega), z, gAt, og]
          dsimp only
          rw [bang_of hy]; congr 1; omega
        · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega), h3 c1 j hj]
          exact if_congr (by omega) rfl rfl
      · rename_i c
        exact spec_ok _ |>.2 ⟨_, rfl, h1, ⟨nofun, fun z => absurd (iff.2 z) c⟩, nofun⟩
  · rintro it it' ⟨all, good⟩ e ⟨h1, h2, h3⟩
    simp only [batch.Watch.new_loop.body, e, bind_tc_ok]
    rw [hn, (h.even.last 0).1] at h2
    exact spec_ok _ |>.2 ⟨_, rfl, rfl, h1, h2, fun c j hj => (h3 c j hj).trans (if_pos (by omega))⟩

/-- Watch::new, given what Layout::new returns. -/
theorem _root_.Refine.NunatakCores.Prep.watch_new_spec (W : Words64) (group : key.Group) (terms request o) (names : Slice (Array U8 64#usize))
    (g : Slice (alloc.vec.Vec U8)) (hb : request.body.val.length < 2 ^ 32) (hs : request.salts.val.length < 2 ^ 32)
    (hn : names.val.length < 2 ^ 16) (hg : g.val.length < 2 ^ 16) (hv : ∀ v ∈ g.val, v.val.length < 2 ^ 16 ∧ ∀ a ∈ v.val, a.val < 8)
    (l : core.result.Result (Layout × Plan) Abort) (hl : layout.Layout.new group.profile terms request.preparers o = .ok l)
    (hL : ∀ a P, l = .Ok (a, P) → Lays group.profile o request.preparers a P ∧ RunOk P) :
    batch.Watch.new group terms request o names g ⦃ r =>
      Matches (Watches group.profile) r (watch request o (names.val.map (bytes ·.val)) (g.val.map (nats ·.val)) l) ⦄ := by
  unfold batch.Watch.new
  rw [hl]
  rcases l with ⟨a, P⟩ | err
  swap
  · simp [watch, Matches, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨h, ok⟩ := hL a P rfl
  have f2 := h.from_length.2.2.1
  have N : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  have la : o.attempts.len.val = attempts o := by simp [attempts]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have : profile.NONCE.val * o.attempts.len.val ≤ Usize.max := by rw [la, N]; scalar_tac
  step as ⟨i, hi⟩
  refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl i) fun all ha => ?_
  refine spec_bind (copy_spec h g all _ la (by rw [ha, hi, la, N, Nat.mul_comm])) ?_
  rintro ⟨a', all, good⟩ ⟨rfl, h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  have iff : good = true ↔ tally o 0 true ≤ (g.val.map (nats ·.val)).length ∧ ∀ y ∈ (g.val.map (nats ·.val)).take (tally o 0 true), y.length = 1280 := by
    rw [h2, List.length_map, ← List.map_take, List.forall_mem_map]
    refine ⟨fun z => ⟨by_contra fun c => ?_, fun y hy => ?_⟩, fun z x hx => ⟨g.val[x]'(by omega), List.getElem?_eq_getElem _, ?_⟩⟩
    · obtain ⟨y, hy, -⟩ := z g.val.length (by omega)
      simp at hy
    · obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨y, hy, ly⟩ := z x (by simp at hx; omega)
      rw [List.getElem_take, (List.getElem?_eq_some_iff.1 hy).2]; simpa [nats] using ly
    · simpa [nats] using z.2 _ (List.mem_take_iff_getElem.2 ⟨x, by omega, rfl⟩)
  simp only [watch]
  show (if good = true then _ else _) ⦃ _ ⦄
  split
  swap
  · rename_i c
    rw [if_neg (iff.not.1 c)]; simp [Matches]
  rename_i c
  rw [if_pos (iff.1 c)]
  refine spec_bind (held_spec W _ _ hn hg hv) fun v ev => spec_bind ((SeedEngine.Proof.requests_holds W).1 request _ hb hs).2 fun d hd => ?_
  rw [deref_val, ev, show _ ++ _ = heldBytes (names.val.map (bytes ·.val)) (g.val.map (nats ·.val)) by
    rw [heldBytes, List.flatMap_map, List.flatMap_def]] at hd
  refine spec_mono (spec_bind ((relays W P ok.plain).1 d) fun r hr => (spec_ok _).2 ?_) fun _ h => h
  have s0 := h.side (side := 0) (by omega)
  have len : ∀ x ∈ sideOf o 0, (match x with
      | .New _ => List.replicate 1280 0
      | .Carried x _ => (g.val.map fun v : alloc.vec.Vec U8 => nats v.val)[x.val]!).length = 1280 := by
    rintro (x | ⟨x, y⟩) hx
    · exact List.length_replicate
    · obtain ⟨y, hy, ly⟩ := h2.1 c x.val (s0.2.2.2.2.2 _ _ hx).1
      dsimp only
      rw [bang_of (a := nats y.val) (by rw [List.getElem?_map, hy]; rfl), nats_length, ly]
  have ls : (sideOf o 0).length = attempts o := by simpa using s0.2.1
  have lb := blocks_length _ _ len
  rw [ls] at lb
  refine ⟨⟨hd ▸ hr, ok⟩, ⟨rfl, h.roles.2.2 ▸ h⟩, hd, rfl, List.ext_getElem? fun j => ?_, lb⟩
  by_cases z : j < attempts o * 1280
  · have k : j / 1280 < (sideOf o 0).length := by omega
    have r := Nat.mod_lt j (show 0 < 1280 by omega)
    refine .trans ?_ (blocks_get _ _ len j (List.getElem?_eq_getElem k) (by omega)).symm
    dsimp only
    rw [nats, List.getElem?_map, List.getElem?_eq_getElem (by omega), ← bang,
      h3 c j z, gAt, bang _ k]
    cases og : (sideOf o 0)[j / 1280] with
    | New x => exact (List.getElem?_replicate.trans (if_pos r)).symm
    | Carried x y =>
      obtain ⟨y, hy, ly⟩ := h2.1 c x.val (s0.2.2.2.2.2 _ _ (og ▸ List.getElem_mem k)).1
      dsimp only
      rw [bang_of (a := nats y.val) (by rw [List.getElem?_map, hy]; rfl), bang_of hy, nats, List.getElem?_map,
        List.getElem?_eq_getElem (by omega), bang _ (by omega)]
  · exact (List.getElem?_eq_none (((nats_length _).trans h1).trans_le (by omega))).trans (List.getElem?_eq_none (lb.trans_le (by omega))).symm

variable {w : batch.Watch} {y : Watching}
theorem _root_.Refine.NunatakCores.Prep.watch_rid_spec (h : Watches p w y) : batch.Watch.impl.rid w ⦃ r => bytes r.val = y.rid ⦄ :=
  (spec_ok _).2 h.rest.1
theorem _root_.Refine.NunatakCores.Prep.watch_round_spec (W : Words64) (h : Watches p w y) (m : Slice (alloc.vec.Vec U8)) :
    batch.Watch.round w m ⦃ r w' => Matches (fun a c => owned a.val = c) r (y.round (owned m.val)).1 ∧ Watches p w' (y.round (owned m.val)).2 ⦄ := by
  unfold batch.Watch.round
  refine spec_bind (((relays W _ h.relay.2.plain).2 _ _ h.relay.1).1 m) ?_
  rintro ⟨e, c⟩ ⟨h1, h2⟩
  have : core.result.Result.is_err e = ok (!(coordinate y.plan y.x (owned m.val)).1.isOk) := by
    generalize (coordinate y.plan y.x (owned m.val)).1 = a at h1
    cases e <;> cases a <;> first | rfl | exact h1.elim
  simp only [uncurry_apply_pair, this, bind_tc_ok]
  exact (spec_ok _).2 ⟨h1, ⟨h2, h.relay.2⟩, h.layout, h.rest.1, by rw [h.rest.2.1]; rfl, h.rest.2.2⟩
theorem chunk_nats {α : Type} (f : α → ℕ) (v : List α) (n k : ℕ) : (v.slice (n * k) (n * (k + 1))).map f = chunk (v.map f) n k := by
  rw [chunk, List.slice, List.map_take, List.map_drop, Nat.mul_succ, Nat.add_sub_cancel_left]
theorem lists_spec {m : ℕ} (h : Lays p o A l P) (g : alloc.vec.Vec U8) (all : alloc.vec.Vec U32) (listed : Slice U64) (n : Usize) {v : List ℕ}
    (hn : n.val = attempts o) (hg : g.val.length = attempts o * 1280) (ha : all.val.length = attempts o * 1536) (hv : HoldsBits m listed.val v)
    (hl : v = [] ∨ v.length = attempts o * T p) :
    batch.Watch.seen_loop1 ⟨0#usize, n⟩ l.from p g n all listed (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) ⦃ a b =>
      a.val.map (fun a => (a.1.val, nats a.2.val)) = ((List.range (attempts o)).filter fun k => IsNew (sideOf o 0)[k]!).map
        (fun k => (k * (1 + p.stages.val), chunk (nats g.val) 1280 k)) ∧
      List.Forall₂ (fun a c => (a.1 = true ↔ c.1) ∧ nats a.2.val = c.2) b.val
        ((List.range (attempts o)).map fun k => (Void v (T p) (attempts o) k, chunk (nats all.val) 1536 k)) ⦄ := by
  have N : profile.NONCE.val = 1280 := by simp [profile.NONCE]
  have C : profile.CORE.val = 1536 := by simp [profile.CORE]
  have f2 := h.from_length.2.2.1
  have := h.even.2.1; have := h.row.f_le
  unfold batch.Watch.seen_loop1
  refine index_loop _ (fun k (s : Profile × alloc.vec.Vec (Usize × alloc.vec.Vec U8) × alloc.vec.Vec (Bool × alloc.vec.Vec U32)) => s.1 = p ∧
    s.2.1.val.map (fun a => (a.1.val, nats a.2.val)) = ((List.range k).filter fun k => IsNew (sideOf o 0)[k]!).map
      (fun k => (k * (1 + p.stages.val), chunk (nats g.val) 1280 k)) ∧
    List.Forall₂ (fun a c => (a.1 = true ↔ c.1) ∧ nats a.2.val = c.2) s.2.2.val
      ((List.range k).map fun k => (Void v (T p) (attempts o) k, chunk (nats all.val) 1536 k))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨p', a, b⟩ hk e ⟨ep, h1, h2⟩
    obtain rfl : p = p' := ep.symm
    dsimp only at h1 h2
    rw [hn] at hk
    have l1 : a.val.length ≤ k.val := by
      have := congrArg List.length h1
      rw [List.length_map, List.length_map] at this
      exact this ▸ (List.length_filter_le ..).trans (by simp)
    have l2 : b.val.length = k.val := by simpa using h2.length_eq
    simp only [batch.Watch.seen_loop1.body, e, bind_tc_ok]
    refine nonce_at h k hk (spec_bind (Pₘ := fun r => r.1 = p ∧ r.2.val.map (fun a => (a.1.val, nats a.2.val)) =
      ((List.range (k.val + 1)).filter fun k => IsNew (sideOf o 0)[k]!).map (fun k => (k * (1 + p.stages.val), chunk (nats g.val) 1280 k))) ?_ ?_)
    · rw [List.range_succ, List.filter_append, List.map_append, ← h1, List.filter_singleton]
      cases (sideOf o 0)[k.val]! with
      | Carried x y => simp [IsNew]
      | New x =>
        dsimp only
        step as ⟨i, hi⟩
        have : k.val * i.val ≤ 64 * 7 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        rw [N] at hi2 hi4
        step as ⟨s, s1, s2⟩
        step as ⟨u, hu⟩
        step as ⟨z, hz⟩
        simp only [hz, List.map_append, IsNew, cond_true, List.map_cons, List.map_nil, hi1, hi, hu, s1, hi2, hi4, hi3, nats, chunk_nats]
    · rintro ⟨p', a'⟩ ⟨ep, h3⟩
      obtain rfl : p = p' := ep.symm
      simp only [uncurry_apply_pair]
      refine spec_bind (t_spec h.row) fun t ht => spec_bind (void_spec listed t n k hv (by rwa [hn, ht]) (by unfold T at ht; omega) (by omega)
        (by omega)) fun c hc => ?_
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      rw [C] at hi2 hi4
      step as ⟨s, s1, s2⟩
      refine spec_bind (SeedEngine.Batch.Proof.toVec_spec _ (fun _ => rfl) s) fun u hu => ?_
      step as ⟨z, hz⟩
      refine ⟨_, rfl, rfl, h3, ?_⟩
      rw [List.range_succ, List.map_append, hz]
      refine List.rel_append h2 (.cons ⟨by rw [hc, ht, hn], ?_⟩ .nil)
      simp only [hu, s1, hi2, hi4, hi3, nats, chunk_nats]
  · rintro it it' ⟨p', a, b⟩ e ⟨-, h1, h2⟩
    simp only [batch.Watch.seen_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h1, hn ▸ h2⟩
theorem differences_length (p : Profile) (A : Mat) (reply : List Fq) (g : List ℕ) {n : ℕ} (h1 : reply.length = n * 1536) (h2 : g.length = n * 1280) :
    (differences p A reply g).length = n * 1536 := by
  unfold differences
  split
  · simpa using h1
  · rw [List.length_mapIdx, plus, List.length_zipWith, h1, rounding, times, ranged_length (n := 1536) _ fun _ _ => by simp [flat]]
    simp [h2]
theorem _root_.Refine.NunatakCores.Prep.watch_seen_spec (W : Words64) {group : key.Group} (hf : FitGroup group) (h : Watches group.profile w y) {a}
    (e : y.seen group.profile (matrix group) = .ok a) : batch.Watch.seen w group ⦃ r => Option.Rel IsSeen r a ⦄ := by
  have L := h.layout.2
  obtain ⟨-, r1, -, r2, r3⟩ := (relays W _ h.relay.2.plain).2 _ _ h.relay.1
  have bits : ∀ (u : Usize) c d, shownBits y.plan y.x.publics u.val c = .ok d →
      seed_engine.relay.Relay.public_bits w.relay u ⦃ s => HoldsBits (Batch.deg y.plan) s.val d ∧ d.length = c ⦄ := by
    intro u c d h
    simp only [shownBits, bind_ok, pure_ok, need_ok] at h
    obtain ⟨_, ⟨⟨h1, h2, h3⟩, t⟩, rfl⟩ := h
    refine spec_mono (r3 u h1).2.1 fun s e => ?_
    rw [if_pos ⟨h2, t⟩, h3.1] at e
    exact holdsBits_of e
  unfold batch.Watch.seen
  unfold Watching.seen at e
  rw [h.rest.2.1]
  split
  · rename_i c
    rw [if_pos (.inl c), pure_ok] at e
    exact (spec_ok _).2 (e ▸ .none)
  rename_i c
  refine spec_bind r1 fun b hb => ?_
  split
  swap
  · rename_i d
    rw [if_pos (.inr (hb.not.1 d)), pure_ok] at e
    exact (spec_ok _).2 (e ▸ .none)
  rename_i d
  rw [if_neg (by simp [c, hb.1 d])] at e
  simp only [bind_ok, pure_ok] at e
  obtain ⟨g, eg, reply, er, listed, el, rfl⟩ := e
  obtain ⟨new, en, rfl⟩ := rounded_iff.1 eg
  have hs := L.slots.1
  obtain ⟨f1, -, f2, -⟩ := L.from_length
  have := @usize_big
  have := nonce_val
  have lg : w.g.val.length = attempts y.order * 1280 := by rw [← nats_length, h.rest.2.2.1, h.rest.2.2.2]
  simp only [vec_clone, bind_tc_ok, h.layout.1]
  refine spec_bind (new_count L) fun count ⟨hc, hc'⟩ => ?_
  step as ⟨i, hi⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl i) fun all ha => ?_
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U8 => nats z.val = new) ?_ fun all1 h1 => ?_
  · unfold batch.Watch.seen_loop0
    rw [← hs, ← vec_len_val] at en
    refine each_loop _ (fun _ (z : alloc.vec.Vec U8) a => nats z.val = a ∧ a.length = tally y.order 0 false * 1280) _ _ _ en
      ⟨by rw [ha, hi, hc, nonce_val]; simp [nats], by simp⟩ ?_ ?_
    · rintro s it it' z a a' hs' e ⟨rfl, ha⟩ ea
      rw [vec_len_val] at hs'
      have es : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Slot) y.layout.slots s = ok (slot y.layout s.val) := by
        obtain ⟨_, e, rfl⟩ := spec_imp_exists (slot_at L s (hs ▸ hs')); rwa [alloc.vec.Vec.index_slice_index]
      unfold batch.Watch.seen_loop0.body
      simp only [e, es, bind_tc_ok, uncurry_apply_pair]
      have len : a'.length = tally y.order 0 false * 1280 := by
        unfold roundedIn at ea
        split at ea
        · exact pure_ok.1 ea ▸ ha
        · simp only [bind_ok, pure_ok] at ea; obtain ⟨_, _, rfl⟩ := ea; simpa using ha
      split
      · rename_i c
        simp only [roundedIn, c, pure_ok] at ea
        exact (spec_ok _).2 ⟨_, rfl, ea, len⟩
      · rename_i F c
        simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
        refine rounding_slot W L (seed_engine.relay.Relay.public_bits w.relay) bits (by omega) c count hc
          z.slice ((nats_length _).symm.trans ha) ea (f := fun s => ok (ControlFlow.cont (it', (⟨s⟩ : alloc.vec.Vec U8)))) fun z' hz' => ?_
        exact (spec_ok _).2 ⟨_, rfl, hz', len⟩
    · rintro it it' z e ⟨hz, -⟩
      unfold batch.Watch.seen_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hz⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (place_nonces L all1.deref w.g.slice (by rw [deref_val, ← nats_length, h1, (rounded_new L en).1]) lg) fun z hz => ?_
  rw [deref_val, h1, show nats w.g.slice.val = y.g from h.rest.2.2.1] at hz
  have lz : z.val.length = attempts y.order * 1280 := by rw [← nats_length, hz, placed, List.length_mapIdx, h.rest.2.2.2]
  simp only [shownQ, bind_ok, pure_ok, need_ok] at er
  obtain ⟨_, ⟨⟨p1, p2, p3⟩, t⟩, rfl⟩ := er
  refine spec_bind (r3 _ p1).1 fun s hs => ?_
  obtain ⟨s1, s2⟩ := (h.relay.1.publics.at p1 p3.2).asQ p2 hs
  have ls := (h.relay.1.publics.at p1 p3.2).qs_length p2 t
  rw [← s2, List.length_map, p3.1] at ls
  refine spec_bind (differences_spec W group s _ _ hf f2 ls s1 (by rw [deref_val]; exact lz)) fun D ⟨hD, _⟩ => ?_
  rw [deref_val, s2, show nats (⟨z⟩ : alloc.vec.Vec U8).val = _ from hz] at hD
  refine spec_bind (Pₘ := fun u : Slice U64 => HoldsBits (Batch.deg y.plan) u.val listed ∧
    (listed = [] ∨ listed.length = attempts y.order * T group.profile)) ?_ fun u ⟨u1, u2⟩ => spec_bind r2 fun dg hdg => ?_
  · unfold voids at el
    cases ev : y.layout.voids with
    | none =>
      rw [ev, Option.elim_none, pure_ok] at el
      subst el
      exact (spec_ok _).2 ⟨⟨[], ⟨rfl, fun _ _ _ _ h => by simp at h, rfl⟩, rfl⟩, .inl rfl⟩
    | some v =>
      rw [ev] at el
      exact spec_mono (bits v _ _ el) fun s h => ⟨h.1, .inr h.2⟩
  refine spec_bind (lists_spec L ⟨z⟩ D u _ (by rw [vec_len_val, f1]) lz
    (by rw [← nats_length, hD]; exact differences_length _ _ _ _ (by rw [← s2, List.length_map, ls]) (by rw [← hz, nats_length, lz])) u1 u2) ?_
  rintro ⟨a, b⟩ ⟨a1, b1⟩
  exact (spec_ok _).2 (.some ⟨hdg, by rw [a1, ← hz]; rfl, by rw [← hD]; exact b1⟩)
/-- What seen gives has the form that the coordinator needs. -/
theorem _root_.Refine.NunatakCores.Prep.seen_fits {M : Mat} (h : Watches p w y) {a} (e : y.seen p M = .ok (some a)) {s : items.Seen} (hs : IsSeen s a) :
    FitSeen y.order s := by
  unfold Watching.seen at e
  split at e
  · cases e
  simp only [bind_ok, pure_ok] at e
  obtain ⟨g, eg, reply, er, listed, el, e⟩ := e
  obtain rfl := Option.some.inj e
  obtain ⟨new, en, rfl⟩ := rounded_iff.1 eg
  simp only [shownQ, bind_ok, pure_ok, need_ok] at er
  obtain ⟨_, ⟨⟨p1, p2, p3⟩, t⟩, rfl⟩ := er
  have ls := (h.relay.1.publics.at p1 p3.2).qs_length p2 t
  have lD := differences_length p M _ (placed (sideOf y.order 0) 1280 new y.g) (ls.trans p3.1) (by rw [placed, List.length_mapIdx, h.rest.2.2.2])
  obtain ⟨-, s1, s2⟩ := hs
  refine ⟨by simpa [named, attempts] using s2.length_eq, fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' : i < attempts y.order := by have := s2.length_eq; simp only [List.length_map, List.length_range] at this; omega
    have := ((List.forall₂_iff_get.1 s2).2 i hi (by simpa using hi')).2
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at this
    rw [← nats_length, this, chunk, List.length_take, List.length_drop, lD]; omega
  · refine List.Nodup.of_map (fun i : Usize => i.val) ?_
    have := congrArg (List.map Prod.fst) s1
    simp only [List.map_map, Function.comp_def] at this ⊢
    rw [this]
    exact (List.nodup_range.filter _).map fun a b e => Nat.eq_of_mul_eq_mul_right (by omega) e

end Refine.NunatakCores.Prep.Join
