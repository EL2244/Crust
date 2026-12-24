import Refine.ChainDesk.Proof.ChangesFinal
/-! # Receipts and shows -/
noncomputable section
namespace Refine.ChainDesk
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Classical
open Refine.ChainStreams Refine.ChainStreams.Spec Refine.ChainDesk.Spec
open Refine.ChainBoard (parties post places entry roots session Formed CallsAre)
open Refine.ChainBoard.Spec (Calls maxPart partOf)
open Refine.ChainBoard.Proof (deref ret)
open Refine.Seed (dig SetupOk)
open alloc.collections.btree.map
open Rust (bytes)
set_option linter.unusedSectionVars false

variable [Ext] {H : Calls} {P : Type} [LinearOrder P] {c : core.clone.Clone P} {o : core.cmp.Ord P} {B : ℕ}
  {s : desk.shelf.Shelf P}
open Refine.ChainBoard.Spec (Place Parties)

/-- The set that holds the party at place i, if the test holds. -/
theorem when_at {β : Type} (t : Bool) (i : Usize) (h : i.val < 128) (f : U128 → Result β) (Q : β → Prop)
    (hf : ∀ x, parties x = (if t then {i.val + 1} else ∅) → f x ⦃ Q ⦄) :
    (do let b ← UScalar.cast .U16 i + 1#u16; let x ← desk.shelf.when t b; f x) ⦃ Q ⦄ := by
  have e : (UScalar.cast .U16 i).val = i.val := by simp; omega
  step as ⟨b, hb⟩
  unfold desk.shelf.when
  cases t
  · simpa using hf _ (by simp)
  · exact spec_bind (ChainBoard.Proof.only_parties b (by omega) (by omega)) fun x hx => hf x (by simp [hx, hb, e])

theorem has_spec (w : Words64) (hH : CallsAre H) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st) (p : board.Post)
    (me : U16) (hm : 1 ≤ me.val) : desk.shelf.Shelf.has c o s st p me ⦃ r =>
      r.1 = ((toShelf s).head st (post p)).isSome ∧ (r.2.1 = true ↔ (toShelf s).HasPart st (H.part []) (post p) me.val) ∧
      (r.2.2 = true ↔ (toShelf s).Lacks st (H.part []) (post p) me.val) ⦄ := by
  unfold desk.shelf.Shelf.has Spec.Shelf.HasPart Spec.Shelf.Lacks
  refine spec_bind (head_spec w g hs p) fun h hh => spec_bind (part_spec w hH g hs p me hm) fun r hr => ?_
  rw [← hh, hr]
  rcases r with b | _ | n <;> simp

/-- The senders among the first posts that pass a test. -/
def among (l : List (ℕ × Place)) (q : ℕ × Place → Prop) : Parties := ((l.filter (q ·)).map (·.1)).toFinset
theorem among_nil (q) : among [] q = ∅ := rfl
theorem exists_concat {α : Type} (l : List α) (x : α) (q : α → Prop) : (∃ y ∈ l ++ [x], q y) ↔ (∃ y ∈ l, q y) ∨ q x := by
  simp [or_and_right, exists_or]
theorem among_concat (l : List (ℕ × Place)) (x) (q : ℕ × Place → Prop) [Decidable (q x)] :
    among (l ++ [x]) q = among l q ∪ if q x then {x.1} else ∅ := by
  by_cases e : q x <;> simp [among, List.filter_append, e]
theorem foldl_snoc {α β : Type} (f : List α → β) (g : β → α → β) (h : ∀ l x, f (l ++ [x]) = g (f l) x) (l : List α) :
    l.foldl g (f []) = f l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => rw [List.foldl_concat, ih, h]
theorem those_among {x : board.Session} (hx : Formed x) (q : Place → Prop) :
    (session H x).those q = among (placed (session H x).posts) (q ·.2) := by
  have n128 := ChainBoard.Proof.Formed.n128 hx
  ext j
  simp only [mem_those, among, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, a, ha, hq⟩
    have h2 : j ≤ x.setup.val.n.val := h2
    exact ⟨(j, a), ⟨List.mem_filterMap.2 ⟨j, by simp; omega, by rw [Option.mem_def.1 ha]; rfl⟩, hq⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hq⟩, rfl⟩
    obtain ⟨h1, h2⟩ := mem_placed hy
    refine ⟨⟨h2, ?_⟩, _, h1, hq⟩
    by_contra z
    have : places x.posts.val y.1 = none := ChainBoard.Proof.places_out (.inr (by
      have := hx.2.2.1; simp only [session, ChainBoard.Spec.rulesOf] at z; scalar_tac))
    simp [session, this] at h1

theorem heads_spec (w : Words64) (hH : CallsAre H) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st)
    (l : Slice (Option board.Place)) (hl : l.val.length ≤ 128) (me : U16) (hm : 1 ≤ me.val) :
    desk.shelf.Shelf.heads c o s st l me ⦃ r =>
      parties r.1 = among (placed (places l.val)) (fun x => ((toShelf s).head st x.2.post).isSome) ∧
      parties r.2.1 = among (placed (places l.val)) (fun x => (toShelf s).HasPart st (H.part []) x.2.post me.val) ∧
      (r.2.2 = true ↔ ∃ x ∈ placed (places l.val), (toShelf s).Lacks st (H.part []) x.2.post me.val) ⦄ := by
  let f (l : List (ℕ × Place)) : Parties × Parties × Prop := (among l fun x => ((toShelf s).head st x.2.post).isSome,
    among l fun x => (toShelf s).HasPart st (H.part []) x.2.post me.val, ∃ x ∈ l, (toShelf s).Lacks st (H.part []) x.2.post me.val)
  let k (a : Parties × Parties × Prop) (x : ℕ × Place) : Parties × Parties × Prop :=
    (a.1 ∪ if ((toShelf s).head st x.2.post).isSome then {x.1} else ∅,
      a.2.1 ∪ if (toShelf s).HasPart st (H.part []) x.2.post me.val then {x.1} else ∅,
      a.2.2 ∨ (toShelf s).Lacks st (H.part []) x.2.post me.val)
  have e := foldl_snoc f k (fun l x => by simp only [f, k, among_concat, exists_concat]) (placed (places l.val))
  rw [foldl_placed _ hl] at e
  unfold desk.shelf.Shelf.heads desk.shelf.Shelf.heads_loop
  refine index_fold _ (fun x : U128 × U128 × Bool => (parties x.1, parties x.2.1, x.2.2 = true))
    (fun a y => (y.1.map fun z => k a (y.2 + 1, ChainBoard.place z)).getD a) (fun _ _ => True) _ l.val _ (by simp) _ trivial ?_ ?_
  · rintro i it it' ⟨h, p, m⟩ hi e -
    simp only [desk.shelf.Shelf.heads_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    rw [← hy]
    cases y with
    | none => exact ret ⟨_, rfl, rfl⟩
    | some a =>
      refine spec_bind (has_spec w hH g hs a.post me hm) ?_
      rintro ⟨r1, r2, r3⟩ ⟨h1, h2, h3⟩
      simp only [uncurry_apply_pair]
      refine when_at r1 i (by omega) _ _ fun u hu => when_at r2 i (by omega) _ _ fun v hv => ?_
      have h1 : ((toShelf s).head st (ChainBoard.place a).post).isSome = r1 := h1.symm
      have h2 : (toShelf s).HasPart st (H.part []) (ChainBoard.place a).post me.val ↔ r2 = true := h2.symm
      have h3 : (toShelf s).Lacks st (H.part []) (ChainBoard.place a).post me.val ↔ r3 = true := h3.symm
      cases m <;> exact ret ⟨_, rfl, by simp [k, hu, hv, h1, h2, h3]⟩
  · rintro it it' ⟨h, p, m⟩ e' hx -
    simp only [desk.shelf.Shelf.heads_loop.body, e', bind_tc_ok, uncurry_apply_pair]
    have z : (parties 0#u128, parties 0#u128, false = true) = f [] := by simp [f, among_nil]
    rw [z, e] at hx
    simp only [f, Prod.mk.injEq, eq_iff_iff] at hx
    exact ret ⟨_, rfl, hx⟩

theorem mapM_concat {α β : Type} (f : α → Option β) (l : List α) (x : α) :
    (l ++ [x]).mapM f = (l.mapM f).bind fun r => (f x).map (r ++ [·]) := by
  rw [List.mapM_append]
  cases l.mapM f <;> cases e : f x <;> simp [e]

theorem owed_spec (w : Words64) (hH : CallsAre H) (g : Rises (toShelf s).pieces) {st} (hs : SetupOk st) (a : board.Place) :
    desk.shelf.Shelf.owed c o s st a ⦃ r => r.map (·.val.map (bytes ·.val)) =
      (members (parties a.owed)).mapM fun j => ((toShelf s).part st (H.part []) (post a.post) j).toOption ⦄ := by
  have := Rust.usize_big
  let p (j : ℕ) := ((toShelf s).part st (H.part []) (post a.post) j).toOption
  have e := foldl_snoc (·.mapM p) (fun r j => r.bind fun r => (p j).map (r ++ [·])) (mapM_concat p) (members (parties a.owed))
  conv at e => lhs; rw [members, List.foldl_filter]
  unfold desk.shelf.Shelf.owed desk.shelf.Shelf.owed_loop
  refine last_party _ _ fun b hb => spec_bind (Pₘ := fun r => (if r.2 then some (r.1.val.map (bytes ·.val)) else none) =
    (members (parties a.owed)).mapM p) ?_ ?_
  on_goal 2 => rintro ⟨v, whole⟩ h; cases whole <;> simpa using h
  refine party_fold _ (fun r : alloc.vec.Vec (Slice U8) × Bool => if r.2 then some (r.1.val.map (bytes ·.val)) else none)
    (fun r j => if decide (j ∈ parties a.owed) then r.bind fun r => (p j).map (r ++ [·]) else r)
    (fun n r => r.1.val.length ≤ n) _ b hb _ (by simp) ?_ ?_
  · rintro j it it' ⟨v, whole⟩ hj e hv
    simp only [desk.shelf.Shelf.owed_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    cases whole
    · exact ret ⟨_, rfl, by simp, Nat.le_succ_of_le hv⟩
    refine spec_bind (ChainBoard.Proof.only_parties j hj.1 hj.2) fun y hy => ?_
    simp only [meets _ _ hy, decide_eq_true_eq]
    by_cases q : j.val ∈ parties a.owed <;> simp only [q, if_true, if_false]
    on_goal 2 => exact ret ⟨_, rfl, rfl, Nat.le_succ_of_le hv⟩
    refine spec_bind (part_spec w hH g hs a.post j hj.1) fun r hr => ?_
    cases r with
    | Err n => exact ret ⟨_, rfl, by simp [p, hr, Except.toOption], Nat.le_succ_of_le hv⟩
    | Ok b =>
      have : v.val.length < Usize.max := by have := hj.2; dsimp only at hv; omega
      dsimp only
      step as ⟨u, hu⟩
      exact ⟨_, rfl, by simp [p, hr, hu, Except.toOption], by simpa [hu] using hv⟩
  · rintro it it' ⟨v, whole⟩ e' hx -
    simp only [desk.shelf.Shelf.owed_loop.body, e', bind_tc_ok, uncurry_apply_pair]
    exact ret ⟨_, rfl, by rw [← e]; exact hx⟩

theorem shown_key (round j : U16) (d : Digest) : toKey (round, j, d) = shown round.val j.val (dig d) := by
  simp only [toKey, shown, bytes_dig]

/-- The shelf after the test t has begun. -/
def begun (t : Spec.Shelf P) (x : Option Test) : Spec.Shelf P :=
  { t with bundles := x.toList.foldl (fun m t => put m t.key none) t.bundles }

theorem shown_spec (w : Words64) (g : Rises (toShelf s).pieces) (gb : Rises (toShelf s).bundles) {st} (hs : SetupOk st)
    (round j : U16) (a : Option board.Place) (jobs : alloc.vec.Vec desk.shelf.Unbundle) (hl : jobs.val.length < Usize.max) :
    desk.shelf.Shelf.shown c o s st (round, j) a jobs ⦃ r =>
      let x := a.bind fun a => (toShelf s).test st round.val (j.val, ChainBoard.place a)
      toShelf r.2.1 = begun (toShelf s) x ∧ r.2.2.val.map toTest = jobs.val.map toTest ++ x.toList ∧
      (r.1.1 = true ↔ ∃ y ∈ a, (toShelf s).tested round.val (j.val, ChainBoard.place y) = some true) ∧
      (r.1.2 = true ↔ ∃ y ∈ a, (ChainBoard.place y).shown.isSome ∧
        (toShelf s).tested round.val (j.val, ChainBoard.place y) = none) ⦄ := by
  unfold desk.shelf.Shelf.shown
  cases a with
  | none => simp [begun]
  | some a =>
    cases e : a.show with
    | none => simp [begun, e, Spec.Shelf.test, Spec.Shelf.tested, ChainBoard.place]
    | some y =>
      obtain ⟨size, d⟩ := y
      have e' : (ChainBoard.place a).shown = some (size.val, dig d) := by simp [ChainBoard.place, e]
      unfold desk.shelf.Shelf.bundle
      simp only [e, core.option.Option.is_some, Option.isSome_some, if_true, uncurry_apply_pair, Rust.branch_some, bind_tc_ok,
        contains_eq _ _ reads_shown (g := id) gb, shown_key, Option.bind_some, Spec.Shelf.test, Spec.Shelf.tested, e',
        Option.mem_def, Option.some.injEq, exists_eq_left', true_and]
      rw [show read toKey id s.bundles = (toShelf s).bundles from rfl]
      cases hb : look (toShelf s).bundles (shown round.val j.val (dig d)) with
      | some v =>
        obtain ⟨u, eu, hu⟩ := get_or_eq reads_shown (g := id) gb
          (core.option.Option.Insts.CoreMarkerCopy core.core.marker.CopyBool) (round, j, d) none
        rw [shown_key, show read toKey id s.bundles = (toShelf s).bundles from rfl, hb] at hu
        obtain rfl : u = v := hu
        simp only [Option.isSome_some, if_true, eu, bind_tc_ok, uncurry_apply_pair]
        rcases u with _ | _ | _ <;> simp [begun]
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, if_false, bind_assoc]
        refine spec_bind (head_spec w g hs a.post) fun h hh => ?_
        rw [show (ChainBoard.place a).post = post a.post from rfl, ← hh]
        cases h with
        | none => simp [begun]
        | some h =>
          simp only [Rust.branch_some, bind_tc_ok, bind_assoc]
          refine spec_bind (data_spec g _) fun b hb' => ?_
          rw [toName_named, kinds.2.2.1] at hb'
          rw [← hb']
          cases b with
          | none => simp [begun]
          | some b =>
            obtain ⟨m, em, hm⟩ := insert_found reads_shown (g := id) gb (round, j, d) none
            simp only [Rust.branch_some, bind_tc_ok, bind_assoc, em, uncurry_apply_pair]
            refine spec_bind (ChainBoard.Proof.max_part_spec w hs a.post.step) fun n hn => ?_
            step as ⟨u, hu⟩
            simp [begun, hu, toTest, toShelf, hm, shown_key, hn, ChainBoard.place, post]

theorem shows_spec (w : Words64) (g : (toShelf s).Good B) {st} (hs : SetupOk st) (l : Slice (Option board.Place))
    (hl : l.val.length ≤ 128) (round : U16) :
    desk.shelf.Shelf.shows c o s st l round (alloc.vec.Vec.new _) ⦃ r =>
      let tests := (placed (places l.val)).filterMap ((toShelf s).test st round.val)
      toShelf r.2.1 = { toShelf s with bundles := tests.foldl (fun m t => put m t.key none) (toShelf s).bundles } ∧
      r.2.2.val.map toTest = tests ∧
      parties r.1.1 = among (placed (places l.val)) ((toShelf s).tested round.val · = some true) ∧
      (r.1.2 = true ↔ ∃ x ∈ placed (places l.val), x.2.shown.isSome ∧ (toShelf s).tested round.val x = none) ⦄ := by
  have := Rust.usize_big
  generalize ht : toShelf s = t at g ⊢
  let f (l : List (ℕ × Place)) : Spec.Shelf P × List Test × Parties × Prop :=
    ({ t with bundles := (l.filterMap (t.test st round.val)).foldl (fun m t => put m t.key none) t.bundles },
      l.filterMap (t.test st round.val), among l (t.tested round.val · = some true),
      ∃ x ∈ l, x.2.shown.isSome ∧ t.tested round.val x = none)
  let k (a : Spec.Shelf P × List Test × Parties × Prop) (x : ℕ × Place) : Spec.Shelf P × List Test × Parties × Prop :=
    (begun a.1 (t.test st round.val x), a.2.1 ++ (t.test st round.val x).toList,
      a.2.2.1 ∪ if t.tested round.val x = some true then {x.1} else ∅,
      a.2.2.2 ∨ x.2.shown.isSome ∧ t.tested round.val x = none)
  have e := foldl_snoc f k (fun l x => by
    simp only [f, k, among_concat, exists_concat, begun, List.filterMap_append, List.foldl_append]
    cases h : t.test st round.val x <;> simp [h]) (placed (places l.val))
  rw [foldl_placed _ hl] at e
  unfold desk.shelf.Shelf.shows desk.shelf.Shelf.shows_loop
  refine spec_bind (Pₘ := fun x => (toShelf x.1, x.2.1.val.map toTest, parties x.2.2.1, x.2.2.2 = true) = f (placed (places l.val)))
    ?_ ?_
  on_goal 2 =>
    rintro ⟨a, b, u, v⟩ h
    simp only [f, Prod.mk.injEq, eq_iff_iff] at h
    exact ret h
  refine index_fold _ (fun x : desk.shelf.Shelf P × alloc.vec.Vec desk.shelf.Unbundle × U128 × Bool =>
      (toShelf x.1, x.2.1.val.map toTest, parties x.2.2.1, x.2.2.2 = true))
    (fun a y => (y.1.map fun z => k a (y.2 + 1, ChainBoard.place z)).getD a)
    (fun n x => ((toShelf x.1).pieces = t.pieces ∧ (toShelf x.1).turn = t.turn) ∧ Rises (toShelf x.1).bundles ∧ x.2.1.val.length ≤ n ∧
      ∀ j d, n < j → look (toShelf x.1).bundles (shown round.val j d) = look t.bundles (shown round.val j d))
    _ l.val _ (by simp) _ ⟨by rw [ht]; exact ⟨rfl, rfl⟩, ht ▸ g.maps.2.2, by simp, by simp [ht]⟩ ?_ ?_
  · rintro i it it' ⟨x, jobs, set, m⟩ hi e ⟨⟨h1, h0⟩, h2, h3, h4⟩
    dsimp only at h0 h1 h2 h3 h4
    simp only [desk.shelf.Shelf.shows_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have ci : (UScalar.cast .U16 i).val = i.val := by simp; omega
    step as ⟨j, hj⟩
    have hj : j.val = i.val + 1 := by omega
    step as ⟨y, hy⟩
    rw [← hy]
    clear hy
    refine spec_bind (shown_spec w (h1 ▸ g.maps.1) h2 hs round j y jobs (by omega)) ?_
    rintro ⟨⟨valid, missing⟩, x', jobs'⟩ ⟨r1, r2, r3, r4⟩
    have same : ∀ a, (toShelf x).test st round.val (i.val + 1, a) = t.test st round.val (i.val + 1, a) ∧
        (toShelf x).tested round.val (i.val + 1, a) = t.tested round.val (i.val + 1, a) := fun a => by
      simp only [Spec.Shelf.test, Spec.Shelf.tested, h4 _ _ (Nat.lt_succ_self _), Spec.Shelf.head, Spec.Shelf.bytes, h0, h1,
        and_self]
    simp only [hj, (same _).1, (same _).2] at r1 r2 r3 r4
    simp only [uncurry_apply_pair]
    refine when_at valid i (by omega) _ _ fun u hu => ?_
    refine spec_mono (P₀ := fun r => r = .cont (it', x', jobs', set ||| u, m || missing)) (by cases m <;> exact ret rfl) ?_
    rintro _ rfl
    refine ⟨_, rfl, ?_, by rw [r1]; exact h1, by rw [r1]; exact h0, ?_, ?_, ?_⟩
    · cases y with
      | none =>
        obtain rfl : valid = false := by simpa using r3
        obtain rfl : missing = false := by simpa using r4
        have r1 : toShelf x' = toShelf x := r1
        simp [r1, r2, hu]
      | some a =>
        simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.bind_some] at r1 r2 r3 r4
        simp [k, r1, r2, hu, ← r3, ← r4]
    · rw [r1, begun]
      cases y.bind fun a => t.test st round.val (i.val + 1, ChainBoard.place a)
      exacts [h2, h2.put _ _]
    · have := congrArg List.length r2
      have z := Option.length_toList_le (o := y.bind fun a => t.test st round.val (i.val + 1, ChainBoard.place a))
      simp only [List.length_map, List.length_append] at this ⊢
      omega
    · intro n d hn
      rw [r1, begun, ← h4 n d (by omega)]
      cases hz : y.bind fun a => t.test st round.val (i.val + 1, ChainBoard.place a) with
      | none => rfl
      | some z =>
        obtain ⟨a, -, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨b, -, hz⟩ := Option.bind_eq_some_iff.1 hz
        split_ifs at hz
        obtain ⟨_, -, hz⟩ := Option.bind_eq_some_iff.1 hz
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hz
        simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, look_put]
        rw [if_neg]
        simp only [shown, toLex_inj, Prod.mk.injEq]
        omega
  · rintro it it' ⟨x, jobs, set, m⟩ e' hx -
    simp only [desk.shelf.Shelf.shows_loop.body, e', bind_tc_ok, uncurry_apply_pair]
    have z : (toShelf s, (alloc.vec.Vec.new desk.shelf.Unbundle).val.map toTest, parties 0#u128, false = true) = f [] := by
      simp [f, among_nil, ht]
    rw [z, e] at hx
    exact ret ⟨_, rfl, hx⟩

theorem reply_spec (w : Words64) (hH : CallsAre H) (g : (toShelf s).Good B) (x : board.Session) (hx : Formed x) (me : U16) :
    let y := (toShelf s).reply x.setup.val (H.part []) (session H x) me.val
    desk.shelf.Shelf.reply c o s x me ⦃ r => Is B r.2 y.1 ∧ toReply r.1.1 = y.2.1 ∧ r.1.2.val.map toTest = y.2.2 ⦄ := by
  intro y
  refine spec_mono (P₀ := fun r => toShelf r.2 = _ ∧ _) ?_ fun _ h => ⟨⟨h.1, (Shelf.reply_keeps _ _ g ..).good⟩, h.2⟩
  have hs : SetupOk x.setup.val := hx.1.1
  have hl : (alloc.vec.Vec.deref x.posts).val.length ≤ 128 := by
    simpa using hx.2.2.1.trans_le (ChainBoard.Proof.Formed.n128 hx)
  have hp : places (alloc.vec.Vec.deref x.posts).val = (session H x).posts := by simp [session]
  unfold desk.shelf.Shelf.reply
  simp only [y, Spec.Shelf.reply, deref, bind_tc_ok, bytes.bytes.Bytes.new, lift]
  refine spec_bind (ChainBoard.Proof.listed_spec (H := H) hx me) fun b hb => ?_
  simp only [hb]
  by_cases q1 : (session H x).Listed me.val
  on_goal 2 => simp [q1, toReply]
  rw [if_pos q1]
  refine spec_bind (ChainBoard.Proof.done_spec (H := H)) fun d hd => ?_
  simp only [hd]
  by_cases q2 : (session H x).Done
  · simp [q2, toReply]
  rw [if_neg q2, if_neg (by simp [q1, q2]), show (session H x).stage = ChainBoard.stage x.stage from rfl]
  cases x.stage with
  | Posts => simp [ChainBoard.stage, toReply]
  | Heads =>
    refine spec_bind (heads_spec w hH g.maps.1 hs _ hl me q1.1) ?_
    rintro ⟨u, v, m⟩ ⟨h1, h2, h3⟩
    refine spec_bind (ChainBoard.Proof.bound_set (H := H) w hx) fun z hz => ret ⟨rfl, ?_, rfl⟩
    rw [hp] at h1 h2 h3
    dsimp only at h1 h2 h3
    simp only [ChainBoard.stage, toReply, entry, those_among hx, ChainBoard.Proof.parties_and, h1, h2, hz, ← h3]
    simp [session, Rust.nats]
  | Shows =>
    refine spec_bind (Pₘ := fun r => toReply r = _) ?_ fun r hr => ret ⟨?_, hr, ?_⟩
    rotate_left
    · simp only [ChainBoard.stage]; split <;> rfl
    · simp only [ChainBoard.stage]; split <;> rfl
    unfold desk.shelf.Shelf.show
    refine spec_bind (ChainBoard.Proof.post_spec (H := H) me) fun a ha => ?_
    simp only [ChainBoard.stage, ← ha]
    cases a with
    | none => exact ret rfl
    | some a =>
      have e : (ChainBoard.place a).owed = parties a.owed := rfl
      simp only [ChainBoard.Proof.eq_zero_iff, Option.map_some, Option.filter, e, deref, bind_tc_ok]
      by_cases q : parties a.owed = ∅
      · simp [q, toReply]
      simp only [q, if_false, ne_eq, not_false_eq_true, decide_true, if_true, e]
      refine spec_bind (owed_spec w hH g.maps.1 hs a) fun r hr => ?_
      rw [show (ChainBoard.place a).post = post a.post from rfl, ← hr]
      cases r <;> exact ret rfl
  | Bundles =>
    refine spec_bind (shows_spec w g hs _ hl x.round) ?_
    rintro ⟨⟨u, m⟩, t, jobs⟩ ⟨h1, h2, h3, h4⟩
    rw [hp] at h1 h2 h3 h4
    refine ret ⟨h1, ?_, h2⟩
    dsimp only at h3 h4
    have hr : (session H x).round = x.round.val := rfl
    simp only [ChainBoard.stage, toReply, entry, h3, hr, ← h4, among]
    simp only [Bool.decide_eq_true, Reply.receipt.injEq, ChainBoard.Spec.Entry.bundles.injEq, true_and, and_true]
    exact ⟨by congr; funext y; congr, rfl⟩
end Refine.ChainDesk
