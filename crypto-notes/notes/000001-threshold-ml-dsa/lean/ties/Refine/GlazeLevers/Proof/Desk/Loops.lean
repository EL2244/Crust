import Rust.GlazeLeversPool.Funs
import Refine.GlazeLevers.Statement.Desk
import Refine.GlazeSamples.Statement.Beside
import Refine.GlazeLasting.Proof.Desk
import Refine.GlazeSamples.Proof.Desk
/-! # The loops over replies and over handed messages -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical Finset
open Common (Bytes)
open Glaze (F Words64 Holds Canon Vec cshake fp text strs two)
open glaze_proof.field (Fp)
open GlazeJoined GlazeJoined.Coord
open GlazeSamples (Beside.Laws frame spanned)
open GlazeSamples.Desk (Small Square rows spanned_eq)
open GlazeLasting.Desk (Summed link_val owned_get text_length erase_succ)

/-! ## The functions that stand as in the lasting key -/
theorem sized_eq : @coordinator.sized = @glaze_lasting.coordinator.sized := by with_unfolding_all rfl
theorem add_parts_eq : @coordinator.add_parts = @glaze_lasting.coordinator.add_parts := by with_unfolding_all rfl
theorem add_checks_eq : @coordinator.add_checks = @glaze_lasting.coordinator.add_checks := by with_unfolding_all rfl
theorem totals_eq : @coordinator.totals = @glaze_lasting.coordinator.totals := by with_unfolding_all rfl
theorem summed_eq : @coordinator.summed = @glaze_lasting.coordinator.summed := by with_unfolding_all rfl
theorem first_least_eq : @coordinator.first_least = @glaze_lasting.coordinator.first_least := by with_unfolding_all rfl

variable [B : Beside.Laws] (w64 : Words64)
include w64
/-! ## Handed messages -/
theorem add_beside_spec (out : Vec U8) (row : Slice (Vec U8)) (j : Usize) (hr : row.val.length ≤ 32 ∧ ∀ m ∈ owned row.val, m.length < 2 ^ 32)
    (ho : out.val.length ≤ 2 ^ 62) : coordinator.add_beside out row j ⦃ r s =>
      text r = text out ++ ((List.range row.val.length).erase j.val).flatMap (frame (owned row.val)[·]!) ∧
        owned s.val = (owned row.val).mapIdx fun i m => if i = j.val then m else [] ⦄ := by
  have big := w64.max
  unfold coordinator.add_beside coordinator.add_beside_loop
  refine index_loop _ (fun k (s : Vec U8 × Slice (Vec U8)) => text s.1 = text out ++ ((List.range k).erase j.val).flatMap (frame (owned row.val)[·]!) ∧
    s.1.val.length ≤ out.val.length + 2 ^ 33 * k ∧ owned s.2.val = (owned row.val).mapIdx fun i m => if i = j.val ∨ k ≤ i then m else []) _ _ _ _ (by simp)
    ⟨by simp, by simp, List.ext_getElem (by simp) fun i _ _ => by simp⟩ ?_ ?_
  · rintro l it it' ⟨v, s⟩ hl e ⟨k1, k2, k3⟩
    have hl : l.val < row.val.length := by simpa using hl
    have ls : s.val.length = row.val.length := by simpa [owned] using congrArg List.length k3
    dsimp only at k1 k2 k3
    simp only [coordinator.add_beside_loop.body, e, bind_tc_ok]
    rw [erase_succ]
    show WP.spec (if _ then _ else _) _
    by_cases ne : l.val = j.val
    · rw [if_neg (by scalar_tac)]
      refine (spec_ok _).2 ⟨_, rfl, by rw [if_pos ne, List.append_nil, k1], by dsimp only; omega, k3.trans (List.ext_getElem (by simp) fun i _ _ => ?_)⟩
      simp only [List.getElem_mapIdx]
      exact if_congr (by omega) rfl rfl
    rw [if_pos (by scalar_tac)]
    step as ⟨y, back, ey, eb⟩
    have ety : text y = (owned row.val)[l.val]! := by
      have := List.getElem_of_eq k3 (i := l.val) (by simp [owned]; omega)
      rw [List.getElem_mapIdx, if_pos (.inr le_rfl)] at this
      rw [getElem!_pos _ _ (by simpa [owned] using hl), ← this, ey]; simp [owned, text]
    have ly : y.val.length < 2 ^ 32 := by
      rw [← text_length, ety, getElem!_pos _ _ (by simpa [owned] using hl)]; exact hr.2 _ (List.getElem_mem _)
    have : 2 ^ 33 * l.val ≤ 2 ^ 33 * 32 := Nat.mul_le_mul_left _ (by omega)
    simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
    refine spec_bind (B.put y.deref v (by simp; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [if_neg ne, List.flatMap_append, List.flatMap_singleton, ← ety, ← List.append_assoc, ← k1, text, hu, frame, text_length]
      simp [text]
    · have := congrArg List.length hu
      simp [two] at this; dsimp only; omega
    · rw [eb]
      refine List.ext_getElem (by simp [owned, ls]) fun i h1 h2 => ?_
      have hi : i < row.val.length := by simpa [owned] using h2
      have := List.getElem_of_eq k3 (i := i) (by simp [owned]; omega)
      simp only [List.getElem_mapIdx, owned, List.getElem_map, Slice.set_val_eq, List.getElem_set] at this ⊢
      by_cases c : l.val = i
      · rw [if_pos c, if_neg (by omega)]; rfl
      · rw [if_neg c, this]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨v, s⟩ e ⟨k1, _, k3⟩
    simp only [coordinator.add_beside_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using k1, k3.trans (List.ext_getElem (by simp) fun i h _ => ?_)⟩
    have : i < row.val.length := by simpa [owned] using h
    simp only [List.getElem_mapIdx]
    exact if_congr (by simp; omega) rfl rfl
omit B in
theorem keep_frames_spec (s : Slice (Vec (Vec U8))) (j : Usize) (b : Slice U8) (x : Slice (Usize × Usize)) {n} (hs : Square n (rows s.val))
    (hj : x.val ≠ [] → j.val < n ∧ x.val.length < n) (hb : b.val.length < 2 ^ 32) (hx : ∀ y ∈ x.val, y.1.val ≤ y.2.val ∧ y.2.val ≤ b.val.length) :
    coordinator.keep_frames s j b x ⦃ r => Square n (rows r.val) ∧ rows r.val = (x.val.map (spanned (bytes b.val))).zipIdx.foldl
      (fun B (m, k) => B.modify (if k < j.val then k else k + 1) (·.set j.val m)) (rows s.val) ⦄ := by
  have big := w64.max
  unfold coordinator.keep_frames coordinator.keep_frames_loop
  refine index_loop _ (fun k (r : Slice (Vec (Vec U8))) => Square n (rows r.val) ∧ rows r.val = ((x.val.take k).map (spanned (bytes b.val))).zipIdx.foldl
      (fun B (m, k) => B.modify (if k < j.val then k else k + 1) (·.set j.val m)) (rows s.val)) _ _ _ _ (by simp) ⟨hs, by simp⟩ ?_ ?_
  · intro k it it' r hk e ⟨k1, k2⟩
    have hk : k.val < x.val.length := by simpa using hk
    obtain ⟨jn, xn⟩ := hj (List.ne_nil_of_length_pos (by omega))
    have lr : r.val.length = n := by simpa [rows] using k1.1
    have sp := hx _ (List.getElem_mem hk)
    have := r.property
    simp only [coordinator.keep_frames_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, MoulinUnaided.Wire.slice_at x hk, getElem!_pos x.val k.val hk]
    generalize ey : x.val[k.val] = y at sp ⊢
    obtain ⟨y1, y2⟩ := y
    simp only [Std.uncurry_apply_pair]
    dsimp only at sp
    step as ⟨t, t1, t2⟩; step as ⟨v, ev⟩
    have tv : text v = spanned (bytes b.val) (y1, y2) := by rw [text, ev]; exact spanned_eq t1
    refine spec_bind (Pₘ := fun i : Usize => i.val = if k.val < j.val then 0 else 1) ?_ fun i hi => ?_
    · step as ⟨i, hi⟩
      by_cases c : k.val < j.val <;> simp [hi, c, show j.val ≤ k.val ↔ ¬ k.val < j.val by omega]
    step as ⟨i1, e1⟩
    · split at hi <;> omega
    have e1' : i1.val = if k.val < j.val then k.val else k.val + 1 := by split at hi <;> rename_i c <;> simp [c] <;> omega
    have lt : i1.val < r.val.length := by split at e1' <;> omega
    step as ⟨row, back, er, eb⟩
    have sq := k1.2 (owned row.val) (List.mem_map.2 ⟨row, er ▸ List.getElem_mem _, rfl⟩)
    rw [owned_length] at sq
    step as ⟨_, back1, _, eb1⟩
    have now : rows (back (back1 v)).val = (rows r.val).modify i1.val (·.set j.val (text v)) := by
      rw [eb, eb1]
      refine List.ext_getElem (by simp [rows]) fun i h1 h2 => ?_
      simp only [rows, Slice.set_val_eq, List.getElem_map, List.getElem_set, List.getElem_modify]
      split <;> rename_i c
      · subst c; rw [er]; simp [owned, text, List.map_set]
      · rfl
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [now]
      refine ⟨by simpa using k1.1, fun u hu => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have old := k1.2 _ (List.getElem_mem (show i < (rows r.val).length by simpa using hi))
      rw [List.getElem_modify]
      split
      · refine ⟨by simpa using old.1, fun m hm => (List.mem_or_eq_of_mem_set hm).elim (old.2 m) fun z => ?_⟩
        rw [z, tv, spanned]; simp; omega
      · exact old
    · rw [now, k2, List.take_succ_eq_append_getElem hk, List.map_append, List.zipIdx_append, List.foldl_append, tv, e1', ey]
      simp [Nat.min_eq_left hk.le]
  · intro it it' r e hr
    simp only [coordinator.keep_frames_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩

/-! ## Proofs -/
def partsOf (x : coordinator.Parts) : Bytes × List Bytes := (text x.listed, owned x.handed.val)
theorem parts_spec (y : Slice U8) (a c n : Usize) (hy : y.val.length < 2 ^ 32) (h : a.val ≤ c.val ∧ c.val ≤ y.val.length) : coordinator.parts y a c n ⦃ r =>
    r.map partsOf = (GlazeJoined.Pool.framed n.val ((bytes y.val).drop c.val)).map (((bytes y.val).drop a.val).take (c.val - a.val), ·) ∧ ∀ p ∈ r, Small n.val (partsOf p) ⦄ := by
  have big := w64.max
  unfold coordinator.parts
  step as ⟨s, s1, s2⟩
  refine spec_bind (B.spans s n (by scalar_tac)) fun o ⟨o1, o2⟩ => ?_
  rw [show (bytes y.val).drop c.val = bytes s.val by rw [s1, bytes_drop], ← o1]
  cases o with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 ⟨rfl, nofun⟩
  | some v =>
    obtain ⟨lv, sp⟩ := o2 v rfl
    have := v.property
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (Pₘ := fun u : Vec (Vec U8) => owned u.val = v.val.map (spanned (bytes s.val))) ?_ fun u hu => ?_
    · unfold coordinator.parts_loop
      refine index_loop _ (fun k (u : Vec (Vec U8)) => owned u.val = (v.val.take k).map (spanned (bytes s.val))) _ _ _ _ (by simp) (by simp [owned]) ?_ ?_
      · intro k it it' u hk e k1
        have hk : k.val < v.val.length := by simpa using hk
        have lu : u.val.length = k.val := by have := congrArg List.length k1; simp [owned] at this; omega
        have q := sp _ (List.getElem_mem hk)
        simp only [coordinator.parts_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, MoulinUnaided.Wire.vec_at v hk, getElem!_pos v.val k.val hk]
        generalize ez : v.val[k.val] = z at q ⊢
        obtain ⟨z1, z2⟩ := z
        have ls : s.val.length = y.val.length - c.val := s2
        simp only [Std.uncurry_apply_pair]
        dsimp only at q
        step as ⟨i, ei⟩; step as ⟨i', ei'⟩; step as ⟨t, t1, t2⟩; step as ⟨m, em⟩; step as ⟨w, ew⟩
        refine ⟨_, rfl, ?_⟩
        rw [List.take_succ_eq_append_getElem hk, List.map_append, ← k1, ew, ez]
        simp [owned, em, t1, spanned, s1, List.slice, bytes_take, bytes_drop, ei, ei', Nat.add_sub_add_left]
      · intro it it' u e k1
        simp only [coordinator.parts_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa using k1⟩
    step as ⟨t, t1, t2⟩; step as ⟨l, el⟩
    have tl : text l = ((bytes y.val).drop a.val).take (c.val - a.val) := by rw [text, el, t1]; simp [List.slice, bytes_take, bytes_drop]
    refine ⟨by simp [partsOf, tl, hu], ?_⟩
    rintro _ ⟨⟩
    refine ⟨by simp [partsOf, tl]; omega, by simp [partsOf, hu, lv], fun m hm => ?_⟩
    rw [partsOf, hu] at hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
    have := sp z hz; have : s.val.length ≤ y.val.length := by rw [s1]; simp
    simp [spanned]; omega
theorem proofs_spec (x : Replies) (a c n : Usize) (hx : ∀ y ∈ x.val, y.val.length < 2 ^ 32) (h : a.val ≤ c.val ∧ ∀ y ∈ owned x.val, c.val ≤ y.length) :
    coordinator.proofs x a c n ⦃ r => r.map (·.val.map partsOf) = ((owned x.val).mapM fun y =>
      (GlazeJoined.Pool.framed n.val (y.drop c.val)).map ((y.drop a.val).take (c.val - a.val), ·)) ∧ ∀ v ∈ r, ∀ p ∈ v.val, Small n.val (partsOf p) ⦄ := by
  have := x.property
  generalize hf : (fun y : Bytes => (GlazeJoined.Pool.framed n.val (y.drop c.val)).map ((y.drop a.val).take (c.val - a.val), ·)) = f
  unfold coordinator.proofs coordinator.proofs_loop
  refine Held.exit_loop _ (fun k (v : Vec coordinator.Parts) => ((owned x.val).take k).mapM f = some (v.val.map partsOf) ∧ v.val.length = k ∧
    ∀ p ∈ v.val, Small n.val (partsOf p)) _ _ _ (by simp) ?_ ?_
  · intro l it it' v hl e ⟨k1, k2, k3⟩
    have hl : l.val < x.val.length := by simpa using hl
    simp only [coordinator.proofs_loop.body, e, bind_tc_ok]
    step as ⟨y, ey⟩
    have m : y ∈ x.val := ey ▸ List.getElem_mem hl
    refine spec_bind (parts_spec w64 y.deref a c n (by simpa using hx y m) ⟨h.1, by simpa using h.2 _ (List.mem_map_of_mem m)⟩) fun o ⟨o1, o2⟩ => ?_
    have nx : ((owned x.val).take (l.val + 1)).mapM f = (o.map partsOf).map (v.val.map partsOf ++ [·]) := by
      rw [owned_take _ hl, mapM_snoc, k1, ← ey, o1, ← hf, deref_val]; rfl
    cases o with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [← List.take_append_drop (l.val + 1) (owned x.val), List.mapM_append, nx]; rfl, nofun⟩)
    | some p =>
      simp only [branch_some, bind_tc_ok]
      step as ⟨u, eu⟩
      exact .inl ⟨_, rfl, by rw [nx, eu]; simp, by simp [eu, k2], by rw [eu]; exact List.forall_mem_append.2 ⟨k3, by simpa using o2 p rfl⟩⟩
  · intro it it' v e ⟨k1, _, k3⟩
    simp only [coordinator.proofs_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [owned])] at k1
    exact (spec_ok _).2 ⟨_, rfl, k1.symm, by rintro _ ⟨⟩; exact k3⟩
theorem add_proofs_spec (out : Vec U8) (x : Slice coordinator.Parts) (pl : Slice Usize) {n} (hp : pl.val.length ≤ n ∧ n ≤ 32 ∧ ∀ l ∈ pl.val, l.val < x.val.length)
    (hx : ∀ p ∈ x.val, Small n (partsOf p)) (ho : out.val.length ≤ 2 ^ 32) : let P := x.val.map partsOf
    coordinator.add_proofs out x pl ⦃ r => text r = text out ++ (nats pl.val).flatMap (P[·]!.1) ++ (nats pl.val).zipIdx.flatMap fun (l, i) => frame P[l]!.2[i]! ⦄ := by
  intro P
  have big := w64.max
  have nx (i) (hi : i < pl.val.length) : nats (pl.val.take (i + 1)) = nats (pl.val.take i) ++ [pl.val[i].val] := by
    rw [List.take_succ_eq_append_getElem hi, nats_append]; rfl
  unfold coordinator.add_proofs
  refine spec_bind (Pₘ := fun v : Vec U8 => text v = text out ++ (nats pl.val).flatMap (P[·]!.1) ∧ v.val.length ≤ 2 ^ 40) ?_ fun o ⟨o1, o2⟩ => ?_
  · unfold coordinator.add_proofs_loop0
    refine index_loop _ (fun i (v : Vec U8) => text v = text out ++ (nats (pl.val.take i)).flatMap (P[·]!.1) ∧ v.val.length ≤ 2 ^ 32 * (i + 1)) _ _ _ _ (by simp)
      ⟨by simp [nats], by simpa using ho⟩ ?_ ?_
    · intro i it it' v hi e ⟨k1, k2⟩
      have hi : i.val < pl.val.length := by simpa using hi
      simp only [coordinator.add_proofs_loop0.body, e, bind_tc_ok]
      step as ⟨l, el⟩
      have hl := hp.2.2 l (el ▸ List.getElem_mem hi)
      step as ⟨p, ep⟩
      have sm := (hx p (ep ▸ List.getElem_mem hl)).1
      rw [partsOf, text_length] at sm
      have : v.val.length + p.listed.deref.val.length ≤ Usize.max := by rw [deref_val]; omega
      step as ⟨u, eu⟩
      refine ⟨_, rfl, ?_, by rw [eu, List.length_append, deref_val]; omega⟩
      rw [nx _ hi, List.flatMap_append, List.flatMap_singleton, ← el, show P[l.val]! = _ from Base.map_at _ _ _ hl, ← ep, text, eu, bytes_append, ← text, k1]
      simp [partsOf, text]
    · intro it it' v e ⟨k1, k2⟩
      simp only [coordinator.add_proofs_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using k1, by simp at k2; omega⟩
  unfold coordinator.add_proofs_loop1
  refine index_loop _ (fun i (v : Vec U8) => text v = text o ++ ((nats (pl.val.take i)).zipIdx.flatMap fun (l, i) => frame P[l]!.2[i]!) ∧
    v.val.length ≤ 2 ^ 40 + 2 ^ 33 * i) _ _ _ _ (by simp) ⟨by simp [nats], by simpa using o2⟩ ?_ ?_
  · intro i it it' v hi e ⟨k1, k2⟩
    have hi : i.val < pl.val.length := by simpa using hi
    simp only [coordinator.add_proofs_loop1.body, e, bind_tc_ok]
    step as ⟨l, el⟩
    have hl := hp.2.2 l (el ▸ List.getElem_mem hi)
    step as ⟨p, ep⟩
    obtain ⟨-, s1, s2⟩ := hx p (ep ▸ List.getElem_mem hl)
    have lh : i.val < p.handed.val.length := by simp [partsOf, owned] at s1; omega
    step as ⟨m, em⟩
    have lm : m.val.length < 2 ^ 32 := by simpa using s2 _ (List.mem_map_of_mem (em ▸ List.getElem_mem lh))
    refine spec_bind (B.put m.deref v (by simp; omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [nx _ hi, List.zipIdx_append, List.flatMap_append, ← List.append_assoc, ← k1, ← el, text, hu]
      simp only [List.zipIdx_singleton, List.flatMap_singleton, show P[l.val]! = _ from Base.map_at _ _ _ hl, ← ep, partsOf, nats, List.length_map, List.length_take,
        Nat.min_eq_left hi.le, Nat.zero_add, owned_get _ lh, ← em, frame, text_length]
      simp [text]
    · have := congrArg List.length hu
      simp [two] at this; omega
  · intro it it' v e ⟨k1, _⟩
    simp only [coordinator.add_proofs_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [k1, o1]; simp⟩

end Refine.GlazeLevers.Desk
