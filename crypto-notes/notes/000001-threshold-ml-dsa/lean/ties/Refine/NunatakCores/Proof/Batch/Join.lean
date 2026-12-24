import Refine.NunatakCores.Proof.Batch.Join.Take
import Refine.SeedEngine.Proof.Keys
/-! # Join -/
noncomputable section
namespace Refine.NunatakCores.Prep.Join
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan} {H : List items.Item} {signs : Bool}
theorem fitting_iff (h : Lays p o A l P) : (∀ i < attempts o * (1 + p.stages.val), Fitting p o l H signs i) ↔
    ¬ ∃ a < attempts o, ∃ i ≤ p.stages.val, ¬ IsNew ((origins o)[a]!)[i]! ∧
      ¬ ∃ y ∈ served o H a i, Shaped p signs i (givenIn (slot l 0) (min i 1)).length y := by
  have one : ∀ i < attempts o * (1 + p.stages.val), Fitting p o l H signs i ↔ (¬ IsNew ((origins o)[i / (1 + p.stages.val)]!)[i % (1 + p.stages.val)]! →
      ∃ y ∈ served o H (i / (1 + p.stages.val)) (i % (1 + p.stages.val)),
        Shaped p signs (i % (1 + p.stages.val)) (givenIn (slot l 0) (min (i % (1 + p.stages.val)) 1)).length y) := by
    intro i hi
    have og := h.even.origin hi
    unfold Fitting served
    split at og
    · obtain ⟨x, a, og, -, e⟩ := og
      rw [og]; simp [IsNew, *]
    · obtain ⟨x, og⟩ := og
      rw [og]; simp [IsNew, *]
  constructor
  · rintro all ⟨a, ha, i, hi, n1, n2⟩
    have lt : a * (1 + p.stages.val) + i < attempts o * (1 + p.stages.val) := by
      have := Nat.mul_le_mul_right (1 + p.stages.val) (show a + 1 ≤ _ from ha)
      rw [Nat.add_mul] at this; omega
    have := (one _ lt).1 (all _ lt)
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact n2 (this n1)
  · intro n i hi
    refine (one i hi).2 fun n1 => by_contra fun n2 => n ⟨_, (h.even.lt hi).1, _, ?_, n1, n2⟩
    have := (h.even.lt hi).2; omega
theorem served_mem {k i : ℕ} {y} (h : served o H k i = some y) : y ∈ H := by
  unfold served at h
  split at h
  · cases h
  · exact List.mem_of_getElem? h
/-- An item that serves a part has its form. -/
theorem served_shaped (h : Lays p o A l P) (hf : ∀ i < attempts o * (1 + p.stages.val), Fitting p o l H signs i) {k i : ℕ} (hk : k < attempts o)
    (hi : i ≤ p.stages.val) {y} (e : served o H k i = some y) : Shaped p signs i (givenIn (slot l 0) (min i 1)).length y := by
  by_contra c
  refine (fitting_iff h).1 hf ⟨k, hk, i, hi, fun n => ?_, fun ⟨z, hz, s⟩ => c (by rwa [Option.some.inj (e.symm.trans hz)])⟩
  unfold served at e
  split at e <;> simp_all [IsNew]
/-- Each carried item serves a part. -/
theorem held_shaped (h : Lays p o A l P) (hf : ∀ i < attempts o * (1 + p.stages.val), Fitting p o l H signs i)
    (hl : tally o 0 true + tally o 1 true = H.length) {y} (hy : y ∈ H) :
    Shaped p signs y.part.val (givenIn (slot l 0) (min y.part.val 1)).length y := by
  have all : ∀ i ≤ attempts o * (1 + p.stages.val), ∀ y ∈ H.take (seenAll o i),
      Shaped p signs y.part.val (givenIn (slot l 0) (min y.part.val 1)).length y := by
    intro i hi
    induction i with
    | zero => simp [seenAll]
    | succ i ih =>
      intro y hy
      rw [(h.even.succ hi 0).2] at hy
      split at hy
      · rename_i c
        obtain ⟨z, hz, s⟩ := hf i hi c
        rw [List.take_add_one, hz, List.mem_append] at hy
        rcases hy with a | a
        · exact ih (by omega) y a
        · obtain rfl : y = z := by simpa using a
          rwa [s.1]
      · exact ih (by omega) y hy
  exact all _ le_rfl y (by rwa [(h.even.last 0).2, hl, List.take_length])
theorem upTo_last {k i : ℕ} (hk : k < attempts o) (hi : i ≤ p.stages.val) :
    upTo p o H (attempts o * (1 + p.stages.val)) k i = served o H k i := by
  have := Nat.mul_le_mul_right (1 + p.stages.val) (show k + 1 ≤ _ from hk)
  rw [Nat.add_mul] at this
  exact if_pos (by omega)
/-- Words that hold a field of the carried nonces, and zeros elsewhere. -/
theorem nonces_eq {α β : Type} [Inhabited α] (g : α → β) (z : α) (hz : default = z) (f : items.Item → List α) (v : List α)
    (hl : v.length = attempts o * 1280) (hv : ∀ j < attempts o * 1280, v[j]! = (served o H (j / 1280) 0).elim z fun y => (f y)[j % 1280]!) :
    v.map g = (List.range (attempts o)).flatMap fun k => ((served o H k 0).elim [] (fun y => (f y).map g) ++ List.replicate 1280 (g z)).take 1280 := by
  have len : ∀ k < attempts o, (((served o H k 0).elim [] (fun y => (f y).map g) ++ List.replicate 1280 (g z)).take 1280).length = 1280 :=
    fun k _ => by simp only [List.length_take, List.length_append, List.length_replicate]; omega
  refine List.ext_getElem? fun j => ?_
  by_cases c : j < attempts o * 1280
  · have r := Nat.mod_lt j (show 0 < 1280 by omega)
    rw [ranged_get _ len c, List.getElem?_map, List.getElem?_eq_getElem (by omega), ← bang, hv j c, List.getElem?_take_of_lt r]
    cases served o H (j / 1280) 0 with
    | none => simp only [Option.elim_none, List.nil_append, List.getElem?_replicate, r, if_true, Option.map_some]
    | some y =>
      simp only [Option.elim_some, Option.map_some]
      by_cases d : j % 1280 < (f y).length
      · rw [List.getElem?_append_left (by simpa using d), List.getElem?_map, List.getElem?_eq_getElem d, bang _ d]; rfl
      · rw [List.getElem?_append_right (by simpa using d), List.getElem?_replicate, if_pos (by omega), List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), ← hz]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [ranged_length _ len]; omega)]
theorem all_of {α : Type} [Inhabited α] {v : List α} {Q : α → Prop} (h : ∀ j < v.length, Q v[j]!) : ∀ x ∈ v, Q x := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact bang v hj ▸ h j hj
theorem bang_all {α : Type} [Inhabited α] {v : List α} {Q : α → Prop} (h : ∀ x ∈ v, Q x) (h0 : Q default) (j : ℕ) : Q v[j]! := by
  by_cases c : j < v.length
  · rw [bang v c]; exact h _ (List.getElem_mem c)
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact h0
/-- The state at Join. -/
theorem Took.prepares {sh : key.Share} {t : batch.Taken} {r x rank} {mask low joint shared : zeroize.Zeroizing (alloc.vec.Vec U32)} {masks}
    (h : Lays sh.group.profile o l.roles.preparers l x.plan) (T : Took sh.group.profile o l H (attempts o * (1 + sh.group.profile.stages.val)) t)
    (hf : ∀ i < attempts o * (1 + sh.group.profile.stages.val), Fitting sh.group.profile o l H signs i)
    (hl : tally o 0 true + tally o 1 true = H.length) (hr : ∀ y ∈ H, Red y.points.val ∧ ∀ a ∈ y.g.val, a.val < 8)
    (R : Runs r x ∧ RunOk x.plan ∧ x.me = sh.me.val) (hrank : rank.map (·.val) = rankOf o.signers.val sh.me.val)
    (hm : HoldsN mask.val.val masks.1 ∧ HoldsN low.val.val masks.2 ∧ (sh.group.profile.form = .Exact → masks.1 = []))
    (hj : joint.val.val = [] ∧ shared.val.val = []) :
    Prepares sh ⟨r, l, rank, t.nonce, t.core, t.bits, t.g, t.own, mask, low, joint, shared, alloc.vec.Vec.new U32⟩
      (atJoin sh.group.profile o l H x masks) := by
  obtain ⟨l1, l2, l3, l4⟩ := T.lengths
  have tk : H.take (seenAll o (attempts o * (1 + sh.group.profile.stages.val))) = H := by rw [(h.even.last 0).2, hl, List.take_length]
  have N := fun j (hj : j < attempts o * 1280) => by
    simpa only [upTo_last (show j / 1280 < attempts o by omega) (Nat.zero_le _)] using T.nonce j hj
  have C := fun j (hj : j < attempts o * 1536) => by
    simpa only [upTo_last (show j / 1536 < attempts o by omega) (stage_le h.row j)] using T.core j hj
  have q0 : (0#u32).val < q := by decide
  have red : ∀ k i j : ℕ, ((served o H k i).elim 0#u32 (·.points.val[j]!)).val < q := fun k i j => by
    cases e : served o H k i with
    | none => exact q0
    | some y => exact bang_all (Q := fun a : U32 => a.val < q) (hr y (served_mem e)).1 q0 j
  have e1 := nonces_eq res 0#u32 rfl (·.points.val) _ l1 fun j hj => (N j hj).1
  have e2 := nonces_eq (·.val) 0#u8 rfl (·.g.val) _ l2 fun j hj => (N j hj).2.1
  have e3 := nonces_eq (·.val) 0#u8 rfl (·.own.val) _ l3 fun j hj => (N j hj).2.2
  have z : res 0#u32 = 0 := by simp [res]
  rw [z] at e1
  have e4 : t.core.val.val.map res = (atJoin sh.group.profile o l H x masks).core := by
    obtain ⟨b1, -, b2, -⟩ := h.row.block_eq
    have inner : ∀ k < attempts o, ∀ i < sh.group.profile.stages.val,
        ((served o H k (1 + i)).elim (List.replicate (block sh.group.profile) 0) (·.points.val.map res)).length = block sh.group.profile := by
      intro k hk i hi
      cases e : served o H k (1 + i) with
      | none => simp
      | some y => simpa [size] using (served_shaped h hf hk (by omega) e).2.1
    have outer := fun k hk => (ranged_length _ (inner k hk)).trans b1
    refine List.ext_getElem? fun j => ?_
    by_cases c : j < attempts o * 1536
    · have r := Nat.mod_lt (j % 1536) (show 0 < block sh.group.profile by omega)
      have k : j / 1536 < attempts o := by omega
      have s := stage_le h.row j
      rw [atJoin, ranged_get _ outer c, ranged_get _ (inner _ k) (by omega), List.getElem?_map, List.getElem?_eq_getElem (by omega), ← bang,
        C j c]
      have := inner _ k (j % 1536 / block sh.group.profile) (by omega)
      cases e : served o H (j / 1536) (1 + j % 1536 / block sh.group.profile) with
      | none => simp only [Option.elim_none, List.getElem?_replicate, r, if_true, Option.map_some, z]
      | some y =>
        rw [e, Option.elim_some, List.length_map] at this
        rw [Option.elim_some, Option.elim_some, List.getElem?_map, List.getElem?_eq_getElem (by omega), ← bang]
    · rw [List.getElem?_eq_none (by simp; omega), atJoin, List.getElem?_eq_none (by rw [ranged_length _ outer]; omega)]
  refine ⟨R, ⟨rfl, h⟩, ⟨hrank.trans (by rw [← R.2.2]; rfl), by rw [← R.2.2]; rfl⟩, ⟨⟨all_of fun j hj => ?_, e1⟩, ?_⟩, ⟨⟨all_of fun j hj => ?_, e4⟩, ?_⟩,
    ⟨T.bits.1, fun s hs side w hw => ?_⟩, ⟨e2, ?_, ?_⟩, ⟨e3, ?_⟩, ⟨hm.1, hm.2.1, fun e a ha => ?_⟩,
    ⟨by rw [hj.1]; exact ⟨nofun, rfl⟩, by rw [hj.2]; exact ⟨nofun, rfl⟩, .inl rfl⟩, rfl⟩
  · rw [(N j (l1 ▸ hj)).1]; exact red ..
  · exact (congrArg List.length e1).symm.trans ((List.length_map _).trans l1)
  · rw [C j (l4 ▸ hj)]; exact red ..
  · rw [← e4, List.length_map]; exact l4
  · obtain ⟨w1, w2⟩ := T.bits.2 s hs side w hw
    have hd : side < 2 := by
      have := (List.getElem?_eq_some_iff.1 hw).1
      rwa [t.bits.val[s].property] at this
    have hs' : s < sh.group.profile.slots.val := T.bits.1 ▸ hs
    have cn := T.count side
    rw [tk, (h.even.last side).1] at cn
    rw [tk] at w2
    refine ⟨List.forall₂_iff_get.2 ⟨by simp only [atJoin, List.length_map, List.length_range, w1], fun e h1 h2 => ?_⟩,
      by simp only [atJoin, List.length_map, List.length_range]⟩
    simp only [atJoin, List.get_eq_getElem, List.getElem_map, List.getElem_range]
    refine (Filled.planes (G := ofSide H side) ⟨(size_le h.row side).2.1, (size_le h.row side).2.2.2⟩ (fun y hy => ?_) (by rw [cn]; exact w2 e h1)).2
    obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
    rw [(held_shaped h hf hl y1).2.2.1, of_decide_eq_true y2, ← (given_facts h hs' hd).1, ← w1]; exact h1
  · exact (congrArg List.length e2).symm.trans ((List.length_map _).trans l2)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (e2.symm ▸ ha : a ∈ t.g.val.map (·.val))
    refine all_of (Q := fun b : U8 => b.val < 8) (fun j hj => ?_) b hb
    rw [(N j (l2 ▸ hj)).2.1]
    cases e : served o H (j / 1280) 0 with
    | none => exact (by decide : (0#u8).val < 8)
    | some y => exact bang_all (Q := fun a : U8 => a.val < 8) (hr y (served_mem e)).2 (by decide) _
  · exact (congrArg List.length e3).symm.trans ((List.length_map _).trans l3)
  · rw [show (atJoin _ o l H x masks).mask = [] from hm.2.2 e] at ha; cases ha
theorem firsts_le {α : Type} (l : List α) : (firsts l).length ≤ l.length := by
  suffices ∀ out : List α, (l.foldl (fun out x => if x ∈ out then out else out ++ [x]) out).length ≤ out.length + l.length by
    simpa [firsts] using this []
  induction l with
  | nil => simp
  | cons x l ih =>
    intro out
    refine (ih _).trans ?_
    dsimp only
    split <;> simp; omega
theorem ok_bind {α β : Type} (a : α) (f : α → Except Abort β) : (Except.ok a >>= f) = f a := rfl
theorem rankOf_isSome (S j : ℕ) : (rankOf S j).isSome = S.testBit j := by unfold rankOf; split <;> simp_all

/-- begin on held items, given what Layout::new returns. -/
theorem _root_.Refine.NunatakCores.Prep.begin_spec (W : Words64) (sh : key.Share) (k salt request o) (held : Slice pool.Held)
    (places : Slice Usize) (fresh : Array U8 48#usize) (rules : U64) (hk : Either k) (hb : request.body.val.length < 2 ^ 32) (hp : ∀ i ∈ places.val, i.val < held.val.length)
    (hr : ∀ y ∈ places.val.filterMap fun i => held.val[i.val]?.map (·.item), Red y.points.val ∧ ∀ a ∈ y.g.val, a.val < 8)
    (l : core.result.Result (Layout × Plan) Abort) (hl : layout.Layout.new sh.group.profile k.terms request.preparers o = .ok l)
    (hL : ∀ a P, l = .Ok (a, P) → P.terms = k.terms ∧ Lays sh.group.profile o request.preparers a P ∧ RunOk P) :
    batch.Batch.begin pool.Held.Insts.Nunatak_coresItemsHolds sh k salt request o held places fresh rules ⦃ r =>
      Matches (fun a c => Prepares sh a.1 c.1 ∧ Same a.2 c.2) r
        (start sh k salt request o (places.val.filterMap fun i => held.val[i.val]?.map (·.item)) (bytes fresh.val) l) ⦄ := by
  unfold batch.Batch.begin
  refine spec_bind (SeedEngine.Proof.small_spec k.terms hk.fit.valid) fun e he => ?_
  rw [hl]
  rcases l with ⟨a, P⟩ | err
  swap
  · simp [start, Matches, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨h1, h, ok⟩ := hL a P rfl
  have hm : e.m.val = deg sh.group.profile := by rw [he.2.1, ← h.deg_eq, ← h1]; rfl
  obtain ⟨g1, -⟩ := heldAt_get hp
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind (rank_of_spec _ _) fun rank hrank => spec_bind (carried_spec h held places _ rank hp hm) fun u ⟨u1, u2⟩ => ?_
  have sg : rank.isSome = o.signers.val.testBit sh.me.val := by rw [← rankOf_isSome, ← hrank, Option.isSome_map]
  change _ ⦃ r => Matches _ r (start sh k salt request o (heldAt held places) _ _) ⦄
  rw [sg] at u1
  simp only [start]
  cases u with
  | none =>
    have n := mt (fun c => u1.2 ((fitting_iff h).2 c)) (by simp)
    rw [if_pos (not_not.1 n)]
    exact (spec_ok _).2 rfl
  | some used =>
    have hf := u1.1 rfl
    have hu := u2 used rfl
    rw [if_neg ((fitting_iff h).1 hf)]
    simp only [array_ne, bind_tc_ok]
    by_cases c1 : tally o 0 true + tally o 1 true = (heldAt held places).length
    swap
    · rw [if_pos (by simp [UScalar.eq_equiv]; omega), if_pos (.inl c1)]; simp [Matches]
    rw [if_neg (by simp [UScalar.eq_equiv]; omega)]
    by_cases c2 : request.kid = sh.group.kid
    swap
    · rw [if_pos (by simpa using c2), if_pos (.inr (.inl c2))]; simp [Matches]
    rw [if_neg (by simpa using c2)]
    by_cases c3 : k.me = sh.me
    swap
    · rw [if_pos (by simpa using c3), if_pos (.inr (.inr c3))]; simp [Matches]
    rw [if_neg (by simp [c3]), if_neg (by simp [c1, c2, c3])]
    refine spec_bind (take_spec W h held places _ hp hm hf) fun t T => ?_
    have tk : (heldAt held places).take (seenAll o (attempts o * (1 + sh.group.profile.stages.val))) = heldAt held places := by
      rw [(h.even.last 0).2, c1, List.take_length]
    have t1 := T.rids
    have t2 := T.listed
    have t3 := T.count 0
    rw [tk] at t1 t2 t3
    have b0 := tally_le h 0
    have b1 := tally_le h 1
    rw [(h.even.last 0).1] at t3
    have lb : t.rids.val.length < 2 ^ 16 := by
      have e := congrArg List.length t1
      have e' : (batchesOf o).length ≤ (carried o).length := (firsts_le _).trans (by simp)
      have e'' : (carried o).length ≤ (entries (carries o)).length := by
        refine (List.length_filterMap_le ..).trans (le_of_eq ?_)
        simp [entries, carries, named, List.length_flatMap, List.length_flatten, Function.comp_def]
      have : attempts o * (1 + sh.group.profile.stages.val) ≤ 64 * 7 := Nat.mul_le_mul h.even.2.2.1 h.even.2.1
      rw [h.even.length] at e''
      rw [List.length_map, Prep.rids, List.length_map] at e
      omega
    refine spec_bind (held_spec W _ _ (by simpa using lb) (by rw [deref_val, t2, List.length_map]; omega) fun y hy => ?_) fun v hv => ?_
    · rw [deref_val, t2] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      obtain ⟨z1, z2⟩ := List.mem_filter.1 hz
      exact ⟨by rw [((held_shaped h hf c1 z1).2.2.2.2 (by have := of_decide_eq_true z2; omega)).1]; omega, (hr z z1).2⟩
    have ev : bytes v.deref.val = heldBytes (rids o (heldAt held places)) (((heldAt held places).filter (·.part.val = 0)).map (nats ·.g.val)) := by
      rw [deref_val, hv, heldBytes, ← t1, deref_val, deref_val, t2, ofSide, List.flatMap_map, List.flatMap_map, List.flatMap_def]
      simp only [show ∀ y : items.Item, min y.part.val 1 = 0 ↔ y.part.val = 0 from fun y => by omega]
    refine spec_bind (joins W k salt request _ P hk ok hb) fun s hs' => ?_
    rw [ev] at hs'
    generalize e0 : Batch.start k salt request _ P = st at hs'
    rcases s with ⟨run, out⟩ | err <;> rcases st with err' | ⟨x, out'⟩ <;> simp only [Matches] at hs'
    · have hx : x.plan = P ∧ x.me = k.me.val := by
        unfold Batch.start at e0
        split at e0
        · cases e0; exact ⟨rfl, rfl⟩
        · cases e0
      have L : Live run x := ⟨W, hx.1 ▸ ok, hs'.1⟩
      simp only [bind_tc_ok]
      refine spec_bind (rid_spec L) fun d hd => ?_
      simp only [lift, bind_tc_ok]
      refine spec_bind (own_masks_spec W sh d _ _ rank (by rw [vec_len_val]; exact h.even.2.2.1)) fun mk hmk => ?_
      rw [sg, hd, to_slice_val, vec_len_val] at hmk
      rw [ok_bind]
      dsimp only
      change Option.Rel _ mk (if _ then coarseMasks sh x.rid _ (attempts o) else _) at hmk
      generalize e1 : (if o.signers.val.testBit sh.me.val = true ∧ sh.group.profile.form = .Coarse then
        coarseMasks sh x.rid (bytes fresh.val) (attempts o) else some ([], [])) = ms at hmk
      cases hmk with
      | none => exact (spec_ok _).2 rfl
      | @some a' b' hab =>
        obtain ⟨mask, low⟩ := a'
        simp only [uncurry_apply_pair, zeroize.Zeroizing.new, bind_tc_ok, orElse, ok_bind]
        refine (spec_ok _).2 ⟨T.prepares (by rw [hx.1, h.roles.2.2]; exact h) hf c1 hr ⟨L.runs, L.ok, by rw [hx.2, c3]⟩ hrank ⟨hab.1, hab.2, fun ex => ?_⟩
          ⟨rfl, rfl⟩, hs'.2⟩
        rw [if_neg (by simp [ex])] at e1
        cases e1; rfl
    · subst hs'
      simp [Matches, Bind.bind, Except.bind, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.NunatakCores.Prep.Join
