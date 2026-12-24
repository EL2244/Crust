import Refine.FrazilRobust.Proof.Coordinator.Stock
import Refine.FrazilRobust.Proof.Items
import Refine.SeedEngine.Proof.Hash
/-! # Items and owed parts -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Bureau
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.view (Name)
open seed_engine (Abort)
open seed_engine.keys (Terms)
open seed_engine.firm.claims (Roster)
open Common (Bytes Vec)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.coordinator (Coordinator Choice Blame Job Turn)
open frazil_robust.coordinator.run (Run Signer)
open frazil_robust.coordinator.trial (Exhibit)
open Refine.SeedEngineFirm (Board)
open Refine.Frazil.Script (word vec)

variable [X : frazil_robust.Ext] {g : Group} {t : Terms} {B : Board} {R : Roster} {a : ℕ} {β : Option (Course × Got)} {C : Coordinator}
  {O : Office} {E : Tagged} {r : Run} {c : Course}

theorem active_spec (h : St g t B R a β C O E) : Coordinator.active C ⦃ r => r.val = O.active g ⦄ := by
  have G := h.ground; have := G.sizes; have f := h.fields
  unfold Coordinator.active Coordinator.active_loop
  rw [h.group]
  step with Ground.all_spec G as ⟨i, hi⟩
  simp only [Std.lift, bind_tc_ok]
  refine over_loop O.late _ (fun k (U : U32) => U.val = (O.unnamed g).ldiff (setOf k)) _ _ _ (by simp [← f.late])
    (by rw [and_not, hi, f.named]; exact bits_ext fun j => by simp [Office.unnamed]) ?_ ?_
  · intro k it it' U hk e hU
    have hk' : k.val < C.late.val.length := by simpa [← f.late] using hk
    simp only [Coordinator.active_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨j, hj⟩
    have ej : j.val = O.late[k.val] := hj ▸ map_at f.late _ hk'
    have := h.inv.queue.2.2.1 _ (List.getElem_mem hk)
    step with bit_spec j (by omega) as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [and_not, hU, hb, setOf_concat, ej]
    exact bits_ext fun i => by simp [and_assoc]
  · intro it it' U e hU
    simp only [Coordinator.active_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hU⟩
/-- The holders that are not named, as the code forms them from all. -/
theorem unnamed_val (h : St g t B R a β C O E) {all : U32} (e : all.val = everyone g.profile) : (all &&& ~~~C.named).val = O.unnamed g := by
  rw [and_not, e, h.fields.named]; rfl
omit X in
theorem unnamed_lt (g : Group) (O : Office) : O.unnamed g < 2 ^ g.profile.n.val := ldiff_lt (everyone_lt _) _

omit X in
theorem find_spec (f : batchesOf C.batches = O.batches) (x : Name) : Coordinator.find C x.batch ⦃ i =>
    O.place (ident x) = if i.val < O.batches.length then some i.val else none ⦄ := by
  have l : O.batches.length = C.batches.val.length := by simp [← f]
  have at' : ∀ j (hj : j < C.batches.val.length), (O.batches[j]'(l ▸ hj)).1 = C.batches.val[j].1 := fun j hj => by simp [← f]
  unfold Coordinator.find Coordinator.find_loop
  refine loop.spec_decr_nat (fun b => C.batches.val.length - b.val)
    (fun b => b.val ≤ C.batches.val.length ∧ ∀ j (hj : j < O.batches.length), j < b.val → bytes O.batches[j].1.digest.val ≠ (ident x).1) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro b ⟨h1, h2⟩
  unfold Coordinator.find_loop.body
  dsimp only
  split
  · have hb : b.val < C.batches.val.length := by scalar_tac
    step as ⟨s, u, v, hs⟩
    have es : s = C.batches.val[b.val].1 := by rw [← hs]
    rw [array_ne, bind_tc_ok]
    split
    · step as ⟨b', hb'⟩
      refine ⟨by omega, fun j hj lt => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (hb' ▸ lt) with c | rfl
      · exact h2 j hj c
      · rw [at' _ hb, ← es]
        exact fun u => absurd (digest_eq u) (by simpa using ‹decide _ = true›)
    · rw [spec_ok]
      dsimp only
      rw [if_pos (l ▸ hb)]
      refine List.findIdx?_eq_some_iff_getElem.2 ⟨l ▸ hb, ?_, fun j lt => by simpa using h2 j _ lt⟩
      rw [at' _ hb, ← es]; simp_all [ident]
  · have hb : b.val = O.batches.length := by scalar_tac
    rw [spec_ok]
    dsimp only
    rw [if_neg (by omega)]
    refine List.findIdx?_eq_none_iff.2 fun y m => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 m
    simpa using h2 j hj (by omega)
omit X in
theorem found_spec (f : batchesOf C.batches = O.batches) (x : Name) : Coordinator.find C x.batch ⦃ i =>
    O.stored (ident x) = (batchesOf C.batches)[i.val]? ⦄ :=
  spec_mono (find_spec f x) fun i k => by
    rw [Office.stored, k, f]
    split
    · rfl
    · exact (List.getElem?_eq_none (by omega)).symm
theorem stored_spec (h : St g t B R a β C O E) (x : Name) : Coordinator.stored C x ⦃ r => r = (O.stored (ident x)).map (·.1) ⦄ := by
  unfold Coordinator.stored
  step with found_spec h.fields.batches x as ⟨i, hi⟩
  rw [hi]
  split
  · have : i.val < C.batches.val.length := by scalar_tac
    step as ⟨s, u, v, hs⟩
    simp [this, ← hs]
  · rw [spec_ok, List.getElem?_eq_none (by simp; scalar_tac)]; rfl
theorem left_spec (h : St g t B R a β C O E) (x : Name) : Coordinator.left C x ⦃ r => r.val = O.left (ident x) ⦄ := by
  unfold Coordinator.left Office.left
  step with found_spec h.fields.batches x as ⟨i, hi⟩
  rw [hi]
  split
  · have : i.val < C.batches.val.length := by scalar_tac
    step as ⟨s, u, v, hs⟩
    simp [this, ← hs]
  · rw [spec_ok, List.getElem?_eq_none (by simp; scalar_tac)]; rfl
theorem attempt_spec (h : St g t B R a β C O E) (x : Name) (m : (0, ident x) ∈ loose O ++ (aside β ++ E)) :
    Coordinator.attempt C x ⦃ r => r = O.kept (ident x) ⦄ := by
  obtain ⟨b, -, e, k, -⟩ := h.inv.stored m
  have k : b.1.attempts.val[x.index.val]?.join.isSome := by simpa [ident] using k.2
  have : x.index.val < b.1.attempts.val.length := by
    by_contra c
    simp [List.getElem?_eq_none (Nat.le_of_not_lt c)] at k
  unfold Coordinator.attempt Office.kept
  step with stored_spec h x as ⟨o, ho⟩
  rw [ho, e]
  simp only [Option.map_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step as ⟨y, hy⟩
  cases y <;> simp [core.option.Option.as_ref, ident, this, ← hy]

omit X in
theorem mapIdx_take {α : Type} (l : List α) (f : ℕ → α → α) {k} (hk : k < l.length) :
    (l.mapIdx fun j x => if j < k then f j x else x).set k (f k l[k]) = l.mapIdx fun j x => if j < k + 1 then f j x else x := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_mapIdx]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)
omit X in
theorem mapIdx_same {α : Type} (l : List α) (f : ℕ → α → α) {k} (hk : k < l.length) (e : f k l[k] = l[k]) :
    (l.mapIdx fun j x => if j < k then f j x else x) = l.mapIdx fun j x => if j < k + 1 then f j x else x := by
  rw [← mapIdx_take l f hk, e]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_set, List.getElem_mapIdx]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)
omit X in
theorem mapIdx_none {α : Type} (l : List α) (f : ℕ → α → α) : (l.mapIdx fun j x => if j < 0 then f j x else x) = l :=
  List.ext_getElem (by simp) (by simp)
omit X in
theorem mapIdx_all {α : Type} (l : List α) (f : ℕ → α → α) : (l.mapIdx fun j x => if j < l.length then f j x else x) = l.mapIdx f :=
  List.ext_getElem (by simp) fun j h1 h2 => by simp only [List.getElem_mapIdx]; exact if_pos (by simpa using h1)
omit X in
/-- An entry that a loop has not reached. -/
theorem ahead_at {α γ : Type} {ρ : γ → α} {v : List γ} {l : List α} {f : ℕ → α → α} {k} (h : v.map ρ = l.mapIdx fun j x => if j < k then f j x else x)
    (hk : k < l.length) : ∃ hv : k < v.length, ρ v[k] = l[k] := by
  have lv : v.length = l.length := by simpa using congrArg List.length h
  exact ⟨lv ▸ hk, by simpa using map_at h k (lv ▸ hk)⟩
omit X in
theorem Inv.owe (h : Inv g t B (a + 1) β O E) (l : Light a O.owed) (U : ℕ) {kind : ℕ} {b : Bytes} (hk : kind < 128) (hb : b.length < 2 ^ 44) :
    Inv g t B (a + 1) β (O.owe U kind b) E :=
  { h with
    holders := ⟨h.holders.1, by simpa [Office.owe] using h.holders.2.1, h.holders.2.2⟩
    owed := fun _ m => by
      obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 m
      have := l _ (List.getElem_mem hj)
      split
      · exact ⟨by simp; omega, fun x k => (List.mem_append.1 k).elim (this.2 x) fun k => by cases List.mem_singleton.1 k; exact ⟨hk, hb⟩⟩
      · exact ⟨by omega, this.2⟩ }
theorem owe_spec' (h : St g t B R (a + 1) β C O E) (lo : Light a O.owed) (ha : a < 2 ^ 59) (U : U32) (kind : U8) (b : Slice U8) (hk : kind.val < 128)
    (hb : b.val.length < 2 ^ 44) :
    Coordinator.owe C U kind b ⦃ C' => St g t B R (a + 1) β C' (O.owe U.val kind.val (bytes b.val)) E ⦄ := by
  have G := h.ground; have := G.sizes; have M := G.max; have f := h.fields; have n := h.inv.holders.2.1
  unfold Coordinator.owe Coordinator.owe_loop
  refine spec_bind (Pₘ := fun v => partsOf v = (O.owe U.val kind.val (bytes b.val)).owed) ?_ fun v hv =>
    (spec_ok _).2 (h.move { f with owed := hv } (h.inv.owe lo _ hk (by simpa)))
  have l : C.owed.len.val = O.owed.length := by simp [← f.owed]
  refine index_loop _ (fun k v => partsOf v = O.owed.mapIdx fun j l => if j < k then (if U.val.testBit j then l ++ [(kind.val, bytes b.val)] else l) else l)
    _ _ _ _ (by simp) (by rw [f.owed]; exact (mapIdx_none ..).symm) ?_ ?_
  · intro i it it' v hi e hv
    obtain ⟨hi', ev⟩ := ahead_at hv (l ▸ hi)
    simp only [Coordinator.owe_loop.body, e, bind_tc_ok, Std.lift]
    step with has_spec U i (by omega) as ⟨s, hs, _⟩
    split
    · have c := hs.1 ‹_›
      step as ⟨w, back, hw, hback⟩
      step as ⟨u, hu⟩
      have lw : w.val.length < 2 ^ 60 + a := by have := (lo _ (List.getElem_mem (l ▸ hi))).1; rw [← ev] at this; simpa [hw, partsIn] using this
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [← mapIdx_take _ _ (l ▸ hi), ← hv, if_pos c, ← ev]
      simp [partsOf, List.map_set, hback, hz, hw, hu, partsIn]
    · have c := mt hs.2 ‹_›
      exact (spec_ok _).2 ⟨_, rfl, hv.trans (mapIdx_same _ _ (l ▸ hi) (if_neg c))⟩
  · intro it it' v e hv
    simp only [Coordinator.owe_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hv, l, mapIdx_all]; rfl⟩
theorem owe_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (U : U32) (kind : U8) (b : Slice U8) (hk : kind.val < 128) (hb : b.val.length < 2 ^ 44) :
    Coordinator.owe C U kind b ⦃ C' => St g t B R (a + 1) β C' (O.owe U.val kind.val (bytes b.val)) E ⦄ :=
  owe_spec' (h.mono (Nat.le_succ a)) h.inv.owed ha U kind b hk hb
omit X in
theorem holds_spec (l : Slice (U8 × alloc.vec.Vec U8)) (kind : U8) : coordinator.holds l kind ⦃ r => (r = true ↔ ∃ x ∈ l.val, x.1 = kind) ⦄ := by
  unfold coordinator.holds coordinator.holds_loop
  refine index_loop _ (fun k (out : Bool) => out = true ↔ ∃ x ∈ l.val.take k, x.1 = kind) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' out hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.holds_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, v, e0⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hi, ← e0]
    simp [h, or_and_right, exists_or]
  · intro it it' out e h
    simp only [coordinator.holds_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
theorem owe_abandon_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (U : U32) :
    Coordinator.owe_abandon C U ⦃ C' => St g t B R (a + 1) β C' (O.oweAbandon U.val) E ⦄ := by
  have lo := h.inv.owed
  replace h := h.mono (Nat.le_succ a)
  have G := h.ground; have := G.sizes; have M := G.max; have f := h.fields; have n := h.inv.holders.2.1
  have inv : Inv g t B (a + 1) β (O.oweAbandon U.val) E :=
    { h.inv with
      holders := ⟨h.inv.holders.1, by simpa [Office.oweAbandon] using n, h.inv.holders.2.2⟩
      owed := fun _ m => by
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 m
        have := lo _ (List.getElem_mem hj)
        split
        · exact ⟨by simp; omega, fun x k => (List.mem_append.1 k).elim (this.2 x) fun k => by cases List.mem_singleton.1 k; simp⟩
        · exact ⟨by omega, this.2⟩ }
  unfold Coordinator.owe_abandon Coordinator.owe_abandon_loop
  refine spec_bind (Pₘ := fun v => partsOf v = (O.oweAbandon U.val).owed) ?_ fun v hv => (spec_ok _).2 (h.move { f with owed := hv } inv)
  have l : C.owed.len.val = O.owed.length := by simp [← f.owed]
  refine index_loop _ (fun k v => partsOf v = O.owed.mapIdx fun j l =>
      if j < k then (if U.val.testBit j ∧ ∀ x ∈ l, x.1 ≠ 6 then l ++ [(6, [])] else l) else l)
    _ _ _ _ (by simp) (by rw [f.owed]; exact (mapIdx_none ..).symm) ?_ ?_
  · intro i it it' v hi e hv
    obtain ⟨hi', ev⟩ := ahead_at hv (l ▸ hi)
    simp only [Coordinator.owe_abandon_loop.body, e, bind_tc_ok, Std.lift]
    step with has_spec U i (by omega) as ⟨s, hs, _⟩
    split
    · have c := hs.1 ‹_›
      step as ⟨x, hx⟩
      step with holds_spec as ⟨b, hb⟩
      have none : b = true ↔ ¬ ∀ y ∈ O.owed[i.val]'(l ▸ hi), y.1 ≠ 6 := by
        rw [hb, ← ev, deref_val, hx]
        simp [partsIn, UScalar.eq_equiv, kind_ABANDON]
      split
      · exact (spec_ok _).2 ⟨_, rfl, hv.trans (mapIdx_same _ _ (l ▸ hi) (if_neg fun q => none.1 ‹_› q.2))⟩
      step as ⟨w, back, hw, hback⟩
      have lw : w.val.length < 2 ^ 60 + a := by have := (lo _ (List.getElem_mem (l ▸ hi))).1; rw [← ev] at this; simpa [hw, partsIn] using this
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_⟩
      rw [← mapIdx_take _ _ (l ▸ hi), ← hv, if_pos ⟨c, not_not.1 (mt none.2 ‹_›)⟩, ← ev]
      simp [partsOf, List.map_set, hback, hz, hw, partsIn, kind_ABANDON]
    · have c := mt hs.2 ‹_›
      exact (spec_ok _).2 ⟨_, rfl, hv.trans (mapIdx_same _ _ (l ▸ hi) (if_neg fun q => c q.1))⟩
  · intro it it' v e hv
    simp only [Coordinator.owe_abandon_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hv, l, mapIdx_all]; rfl⟩

omit X in
theorem Low.spend {s} (h : Low a s) (k : ℕ) : Low (a + 1) { s with spent := s.spent.modify k (· + 1) } :=
  ⟨(h.mono (Nat.le_succ a)).plain, by simpa using h.spent.1, fun c m => by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 m
    have := h.spent.2 _ (List.getElem_mem (show j < s.spent.length by simpa using hj))
    rw [List.getElem_modify]; split <;> omega⟩
omit X in
theorem middle (O : Office) (β) (y) (E : Tagged) : (loose O ++ (aside β ++ y :: E)).Perm (y :: (loose O ++ (aside β ++ E))) :=
  (List.perm_middle.append_left _).trans List.perm_middle
theorem spend_spec (kind : Usize) (x : Name) (h : St g t B R a β C O ((kind.val, ident x) :: E)) (ha : a < 2 ^ 59) :
    Coordinator.spend C kind x ⦃ C' => St g t B R (a + 1) β C' (O.spend kind.val (ident x)) E ⦄ := by
  have G := h.ground; have f := h.fields
  obtain ⟨b, hb, -, k, -⟩ := h.inv.stored (k := kind.val) (x := ident x) (by simp)
  have hk : kind.val < 3 := k.kind
  have l : O.batches.length = C.batches.val.length := by simp [← f.batches]
  unfold Coordinator.spend Office.spend
  step with find_spec f.batches x as ⟨i, hi⟩
  have lt : i.val < O.batches.length := by
    by_contra c
    exact place_none (hi.trans (if_neg c)) b hb k.1
  rw [if_pos lt] at hi
  obtain ⟨pos, st⟩ := (h.inv.stock.perm (middle ..)).spend lt (place_some hi).2
  have few := (middle O β _ E).length_eq ▸ h.inv.few
  rw [hi, if_pos (by scalar_tac), Option.bind_some, List.getElem?_eq_getElem lt, Option.map_some, Option.elim_some]
  have sp : nats C.counts.spent.val = O.score.spent := congrArg Score.spent f.score
  step as ⟨n, hn⟩
  have : n.val < 2 ^ 60 + a := h.inv.score.spent.2 _ (sp ▸ hn ▸ List.mem_map_of_mem (List.getElem_mem _))
  step as ⟨n', hn'⟩
  step as ⟨n'', back, _, hback⟩
  have sc : scoreIn { C.counts with spent := back n' } = { O.score with spent := O.score.spent.modify kind.val (· + 1) } := by
    rw [← f.score, hback]
    simp only [scoreIn, Score.mk.injEq, true_and, and_true, nats, Array.set_val_eq, List.map_set, hn', hn]
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [List.getElem_set, List.getElem_modify, List.getElem_map]
    split <;> subst_vars <;> rfl
  step as ⟨s, c, u, back', hs, hback'⟩
  have eb : O.batches[i.val] = (s, c.val, u.val) := by rw [← map_at f.batches _ (l ▸ lt), ← hs]
  rw [eb] at pos st ⊢
  dsimp only at pos st ⊢
  step as ⟨c', hc'⟩
  have lb : i.val < (back' (s, c', u)).val.length := by simpa [hback'] using l ▸ lt
  step as ⟨s1, c1, u1, h1⟩
  have e1 : (back' (s, c', u)).val[i.val] = (s, c', u) := by simp [hback']
  obtain rfl : c1 = c' := by have := h1.trans e1; simp_all
  split
  · have c1' : c.val = 1 := by scalar_tac
    rw [if_pos c1'] at st ⊢
    step with remove_spec _ i lb as ⟨s2, c2, u2, v, h2, hv⟩
    obtain rfl : s2 = s := by have := h2.trans e1; simp_all
    have ev : batchesOf v = O.batches.eraseIdx i.val := by
      rw [batchesOf, hv, hback', ← f.batches, alloc.vec.Vec.set_val_eq, List.eraseIdx_set_eq, List.eraseIdx_map]
    simp only [items.Source.preparers, Std.lift, bind_tc_ok]
    step with body_spec G.words as ⟨y, hy, ly⟩
    have h' : St g t B R (a + 1) β { C with batches := v, counts := { C.counts with spent := back n' } }
        { O with batches := O.batches.eraseIdx i.val, score.spent := O.score.spent.modify kind.val (· + 1) } E :=
      h.move { f with batches := ev, score := sc } { h.inv.mono (Nat.le_succ a) with
        stock := st, few := by have := List.length_eraseIdx_le O.batches i.val; simp only [List.length_cons] at few; dsimp only [loose] at *; omega
        score := h.inv.score.spend _ }
    rw [no_bytes] at hy ly
    refine spec_mono (owe_spec' h' h.inv.owed ha _ _ _ (by rw [kind_SPEND]; omega) (by rw [deref_val]; simp at ly; omega)) fun C' k => ?_
    rw [deref_val, hy, kind_SPEND, one_bytes] at k
    rw [show le 1 (3#u8).val = [3] by decide, bytes_nil, List.append_nil, List.append_nil] at k
    exact k
  · have c1' : c.val ≠ 1 := by scalar_tac
    rw [if_neg c1'] at st ⊢
    have ev : batchesOf (back' (s, c1, u)) = O.batches.set i.val (s, c.val - 1, u.val) := by
      rw [batchesOf, hback', ← f.batches, alloc.vec.Vec.set_val_eq, List.map_set, hc']
    exact (spec_ok _).2 (h.move { f with batches := ev, score := sc } { h.inv.mono (Nat.le_succ a) with
      stock := st, few := by simp only [List.length_cons, List.length_set] at few ⊢; dsimp only [loose] at *; omega, score := h.inv.score.spend _ })

theorem draw_spec (h : St g t B R a β C O E) (ha : a < 2 ^ 59) (x : Slice U8) :
    Coordinator.draw C x ⦃ r C' => bytes r.val = (O.draw (bytes x.val)).2 ∧ St g t B R (a + 1) β C' (O.draw (bytes x.val)).1 E ⦄ := by
  have f := h.fields; have := h.inv.numbers.1
  unfold Coordinator.draw Office.draw
  rcases e : C.coins with ⟨z, i⟩
  have e1 : bytes z.val.val = O.key := by rw [← f.key, e]
  have e2 : i.val = O.drawn := by rw [← f.drawn, e]
  dsimp only
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (SeedEngine.Proof.short_spec _ _ _ (by unfold Label; decide +kernel)) fun y hy => ?_
  refine (spec_ok _).2 ⟨?_, h.move { f with key := e1, drawn := by rw [← e2]; exact hj }
    { h.inv.mono (Nat.le_succ a) with numbers := by have := h.inv.numbers; dsimp only; omega }⟩
  rw [hy, hk, e1, ← e2, ← hj]
  simp [joined, parts, u64_to_le]

end Refine.FrazilRobust.Proof.Bureau
