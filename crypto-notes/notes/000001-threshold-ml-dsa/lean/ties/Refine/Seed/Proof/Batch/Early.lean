import Refine.Seed.Proof.Batch.Stated
import Refine.Seed.Proof.Batch.Middle

/-! # The tally of the statements, and the slices of the squares -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}
variable [varve_keys.Ext] {id : setup.Identity} {k : ext.SigningKey} {b : Slice U8} {ps : Slice log.Post}

omit [varve_keys.Ext] in
/-- The points leave the held posts. -/
theorem taken_spec (s : Slice count.Held) :
    varve_keys.batch.points_of s ⦃ y => y.1.val.map sharesV = (s.val.map heldV).filterMap (·.2.2.2.2.1) ∧
      y.2.val.map (fun x => (x.dealer.val, dig x.id)) = s.val.map fun x => (x.dealer.val, dig x.id) ⦄ := by
  have hmax : s.val.length ≤ Usize.max := s.property
  unfold varve_keys.batch.points_of varve_keys.batch.points_of_loop
  refine index_loop _ (fun n (y : Slice count.Held × alloc.vec.Vec (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)))) =>
    y.1.val.length = s.val.length ∧ y.1.val.drop n = s.val.drop n ∧ y.2.val.length ≤ n ∧
    y.2.val.map sharesV = ((s.val.take n).map heldV).filterMap (·.2.2.2.2.1) ∧
    y.1.val.map (fun x => (x.dealer.val, dig x.id)) = s.val.map fun x => (x.dealer.val, dig x.id)) _ _ _ _
    (by simp) ⟨rfl, rfl, by simp, by simp, rfl⟩ ?_ ?_
  · rintro n it it' ⟨u, pts⟩ hk e ⟨i1, i2, i3, i4, i5⟩
    have hk : n.val < s.val.length := by simpa using hk
    dsimp only at i1 i2 i3 i4 i5 ⊢
    unfold varve_keys.batch.points_of_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, back, hx, hback⟩
    have ex : x = s.val[n.val] := by
      have := List.getElem_of_eq i2 (i := 0) (by simp; omega)
      simpa [hx] using this
    have j : ∀ o, (back { x with shares := o }).val.length = s.val.length ∧
        (back { x with shares := o }).val.drop (n.val + 1) = s.val.drop (n.val + 1) ∧
        (back { x with shares := o }).val.map (fun x => (x.dealer.val, dig x.id)) =
          s.val.map fun x => (x.dealer.val, dig x.id) := fun o => by
      have v1 : (back { x with shares := o }).val = u.val.set n.val { x with shares := o } := by rw [hback]; simp
      rw [v1, List.length_set, i1, List.drop_set_of_lt (by omega), ← List.drop_drop, ← List.drop_drop, i2, List.map_set, ← i5]
      refine ⟨rfl, rfl, ?_⟩
      rw [hx]
      exact (congrArg _ (List.getElem_map (fun x : count.Held => (x.dealer.val, dig x.id))
        (h := by simp; omega)).symm).trans (List.set_getElem_self _)
    rw [List.take_add_one, List.getElem?_eq_getElem hk, ← ex, List.map_append, List.filterMap_append, ← i4]
    rcases hsh : x.shares with _ | sh
    · exact ret ⟨_, rfl, (j _).1, (j _).2.1, by dsimp only; omega, by simp [heldV, hsh], (j _).2.2⟩
    dsimp only
    step as ⟨p1, hp1⟩
    exact ⟨_, rfl, (j _).1, (j _).2.1, by rw [hp1]; simp; omega, by simp [heldV, hsh, hp1, sharesV], (j _).2.2⟩
  · rintro it it' ⟨u, pts⟩ e ⟨-, -, -, i4, i5⟩
    unfold varve_keys.batch.points_of_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at i4, i5⟩

/-- All parties of A say good on the post of dealer i with the digest d. -/
def Agreed (A : Finset F) (x : F → Option Log.Message) (i : F) (d : Dig) : Prop :=
  ∀ j ∈ A, ∃ y ∈ x j, saidV #A y.body ((rising A).idxOf i) d = 1

omit [varve_keys.Ext] in
theorem tallied_iff {A : Finset F} {x} (h : Sees st A b ps.val x) (hn : st.n.val ≤ 128) {ms : List U16}
    (hm : nats ms = numbers A) {i : F} (hi : i ∈ A) (d : Dig) (u v z) :
    let y := talliedV ms ps.val b.val (i.val, d, u, v, z, 0, [])
    (y.1 = i.val ∧ y.2.1 = d ∧ y.2.2.2.2.1 = z) ∧ (#A ≤ y.2.2.2.2.2.1 ∧ y.2.2.2.2.2.2 = [] ↔ Agreed A x i d) := by
  have lm : ms.length = #A := by rw [← numbers_length, ← hm, Rust.nats_length]
  have ix : (nats ms).idxOf? i.val = some ((rising A).idxOf i) := by
    rw [hm, ← idxOf_numbers, List.idxOf?_eq_some_iff]
    have : i.val ∈ numbers A := List.mem_map_of_mem (mem_rising.2 hi)
    exact ⟨List.idxOf_lt_length_of_mem this, List.getElem_idxOf _,
      fun j hj => List.not_of_lt_findIdx hj |> fun c => by simpa using c⟩
  obtain ⟨_, _, _, _, g⟩ := h.reads
  have mem : ∀ p ∈ ps.val, p.sender ∈ ms := fun p hp => by
    have := g.range p hp
    have a : p.sender.val ∈ nats ms := hm ▸ (mem_numbers (by omega)).2 (h.active p hp)
    exact (List.mem_map_of_injective fun _ _ => UScalar.eq_of_val_eq).1 a
  have cnt := h.count hn fun y => saidV #A y.body ((rising A).idxOf i) d = 1
  simp only [talliedV, ix, Nat.zero_add, List.nil_append, sayers, List.length_map, lm, true_and]
  rw [← List.countP_eq_length_filter, List.countP_congr (q := fun p => @decide (saidV #A (msgOf b.val p).body
    ((rising A).idxOf i) d = 1) (propDecidable _)) fun p hp => by simp [mem p hp], ← cnt]
  have key : ∀ S : Finset F, (∀ j, j ∈ S ↔ j ∈ A ∧ ∃ y ∈ x j, saidV #A y.body ((rising A).idxOf i) d = 1) →
      (#A ≤ #S ↔ Agreed A x i d) := fun S hS =>
    ⟨fun a j hj => ((hS j).1 ((eq_of_subset_of_card_le (fun u hu => ((hS u).1 hu).1) a).symm ▸ hj)).2,
      fun a => card_le_card fun j hj => (hS j).2 ⟨hj, a j hj⟩⟩
  rw [key _ fun j => by simp only [mem_filter]]
  refine and_iff_left_of_imp fun a => ?_
  · rw [List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨p, hp, -⟩ := List.mem_map.1 hj
    obtain ⟨hp, c⟩ := List.mem_filter.1 hp
    obtain ⟨y, hy, e⟩ := a _ (h.active p hp)
    rw [Option.mem_def, g.at hn hp] at hy
    obtain rfl := Option.some.inj hy
    simp [e] at c

omit [varve_keys.Ext] in
theorem agreed_iff (b : List ℕ) {i : F} (hi : i ∈ activeOf st m) (d : Dig) :
    (∀ j ∈ activeOf st m, ∃ y a, heard H st γ π c m b .state j = some (.state y, a) ∧ y i = some (true, d)) ↔
      Agreed (activeOf st m) (postOf H st π m c b (context (planOf H st γ m) m .state) .state) i d := by
  refine forall₂_congr fun j _ => ?_
  unfold heard
  cases postOf H st π m c b (context (planOf H st γ m) m .state) .state j with
  | none => simp
  | some z =>
    simp only [Option.map_some, bodyOf, Option.some.injEq, Prod.mk.injEq, Body.state.injEq, Option.mem_def, exists_eq_left',
      existsAndEq, true_and, and_assoc, saidV, hi]
    generalize z.body.getD (49 * (rising (activeOf st m)).idxOf i) 0 = a
    generalize digIn z.body (49 * (rising (activeOf st m)).idxOf i + 1) = g
    split_ifs <;> simp_all

theorem spread_step (w : World H st γ π c m t r) (hk : signer H st π = some k) (hl : m.last = some .state)
    (h : Sees st (activeOf st m) b ps.val (postOf H st π m c (nats b.val) (context (planOf H st γ m) m .state) .state)) :
    varve_keys.batch.Member.spread r st id ps b ⦃ o => Outcome H st γ π c t r id k
      (_root_.Seed.Phase.spread (planOf H st γ m) m (heard H st γ π c m (nats b.val))) .TooFew o ⦄ := by
  have hs := w.ok
  have hn := hs.2.1
  have n0 : last st m = 19 := last_some hl
  have hp : t.posted = some .state := (w.inv.posted (by rw [hl]; nofun)).trans hl
  obtain ⟨fr, efr, hf⟩ := w.frame.2 (w.inv.framed (.inr (.inl hp)))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    a25, a26⟩ := w.holds
  rw [hp, if_neg (by simp)] at a11
  rw [hp, if_pos rfl] at a12
  obtain ⟨z1, z2, -⟩ := w.many.sizes hs
  have la := w.active_length
  have hA := active_planOf (H := H) (γ := γ) m m
  have ag := fun i hi d => agreed_iff (H := H) (γ := γ) (π := π) (c := c) (m := m) (nats b.val) (i := i) hi d
  generalize postOf H st π m c (nats b.val) (context (planOf H st γ m) m .state) .state = X at h ag
  obtain ⟨V, hV⟩ : ∃ V : F → _root_.Seed.Phase.Dealing F (types st) → HeldV, V = fun i d => talliedV fr.members.val ps.val b.val
    (viewB (planOf H st γ m) (activeOf st m) (runOf (planOf H st γ m) m) (i, d, m.shares i)) := ⟨_, rfl⟩
  have tv := fun i hi d => tallied_iff h hn (ms := fr.members.val) hf.members (i := i) hi
    ((planOf H st γ m).id (runOf (planOf H st γ m) m) i d) ((parties st).map d.1)
    ((responses (activeOf st m) i d).map residues) ((m.shares i).map (sharesList st #(activeOf st m)))
  replace tv : ∀ i ∈ activeOf st m, ∀ d, ((V i d).1 = i.val ∧ (V i d).2.1 = (planOf H st γ m).id (runOf (planOf H st γ m) m) i d ∧
      (V i d).2.2.2.2.1 = (m.shares i).map (sharesList st #(activeOf st m))) ∧
      (#(activeOf st m) ≤ (V i d).2.2.2.2.2.1 ∧ (V i d).2.2.2.2.2.2 = [] ↔
        Agreed (activeOf st m) X i ((planOf H st γ m).id (runOf (planOf H st γ m) m) i d)) := hV ▸ tv
  replace a12 : r.held.val.map heldV = (present (rising (activeOf st m)) m.held).map fun y =>
    viewB (planOf H st γ m) (activeOf st m) (runOf (planOf H st γ m) m) (y.1, y.2, m.shares y.1) := a12
  obtain ⟨G, hG⟩ : ∃ G : F → Option HeldV, G = fun i => ((m.held i).filter fun d =>
    Agreed (activeOf st m) X i ((planOf H st γ m).id (runOf (planOf H st γ m) m) i d)).map (V i) := ⟨_, rfl⟩
  obtain ⟨_, _, _, _, hR⟩ := h.reads
  unfold varve_keys.batch.Member.spread
  have nd : varve_keys.batch.need r.frame = ok (.Ok fr) := by rw [efr]; rfl
  simp only [wraps, nd, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (tally_spec fr r.held.slice ps b (hR.came hn) (by
    show fr.members.val.length ≤ _
    rw [← Rust.nats_length, show nats fr.members.val = _ from hf.members, numbers_length]; omega) fun x hx => by
      obtain ⟨y, -, e⟩ := List.mem_map.1 (a12 ▸ List.mem_map_of_mem hx : heldV x ∈ List.map _ _)
      simp only [viewB, heldV, Prod.mk.injEq] at e
      have := congrArg List.length e.2.2.2.2.2.2
      simp only [Session.words, Rust.nats_length, List.length_nil] at this
      exact ⟨by omega, by show x.complaints.val.length ≤ _; omega⟩) ?_
  rintro ⟨_, s1⟩ ⟨g1, -⟩
  dsimp only at g1 ⊢
  refine spec_bind (counted_spec _ _) fun cn hc => ?_
  have vc : cn.val.map heldV = (rising (activeOf st m)).filterMap G := by
    have : cn.val.map heldV = (s1.val.map heldV).filter fun h => #(activeOf st m) ≤ h.2.2.2.2.2.1 ∧ h.2.2.2.2.2.2 = [] := by
      rw [hc, List.filter_map]
      exact congrArg _ (List.filter_congr fun y _ => decide_eq_decide.2 (by simp [heldV, Session.words, nats, la]))
    rw [this, g1, show r.held.slice.val.map heldV = _ from a12, List.map_map, present, List.map_filterMap, List.filter_filterMap, hG]
    refine List.filterMap_congr fun i hi => ?_
    cases m.held i with
    | none => rfl
    | some d =>
      have := (tv i (mem_rising.1 hi) d).2
      rw [hV] at this ⊢
      simp only [Option.map_some, Option.filter_some, Function.comp, this]
      split <;> rfl
  refine spec_bind (taken_spec _) ?_
  rintro ⟨sh, s3⟩ ⟨p1, p2⟩
  dsimp only at p1 p2 ⊢
  rw [slice_val] at p1 p2
  rw [vc, List.filterMap_filterMap] at p1
  have cond : ¬ sh.val.length < #(activeOf st m) ↔ ∀ i ∈ active (planOf H st γ m) m, (m.shares i).isSome ∧ ∃ d ∈ m.held i,
      ∀ j ∈ active (planOf H st γ m) m, ∃ y a, heard H st γ π c m (nats b.val) .state j = some (.state y, a) ∧
        y i = some (true, (planOf H st γ m).id (runOf (planOf H st γ m) m) i d) := by
    rw [hA, ← List.length_map sharesV, p1, List.length_filterMap_eq_countP, not_lt, ← rising_length,
      List.countP_le_length.ge_iff_eq, List.countP_eq_length]
    refine forall_congr' fun i => ?_
    rw [mem_rising]
    refine imp_congr_right fun hi => ?_
    simp only [ag i hi, hG]
    cases m.held i with
    | none => simp
    | some d =>
      simp only [Option.filter_some, decide_eq_true_eq, Option.mem_def, Option.some.injEq, exists_eq_left']
      split <;> rename_i u <;> simp [u, (tv i hi d).1.2.2]
  rw [_root_.Seed.Phase.spread]
  simp only [uncurry_apply_pair]
  by_cases c1 : sh.val.length < #(activeOf st m)
  · rw [if_neg fun a => cond.2 a c1, if_pos (by scalar_tac)]
    exact void_step w hk (by omega) (by rw [hl]; nofun) { r with held := alloc.vec.Vec.new _ } rfl rfl
      (List.map_eq_nil_iff.1 a11) _
  have c2 := cond.1 c1
  rw [if_pos c2, if_neg (by scalar_tac)]
  rw [hA] at c2
  have full : ∀ i ∈ rising (activeOf st m), ∃ d, m.held i = some d ∧ G i = some (V i d) ∧ (m.shares i).isSome := fun i hi => by
    obtain ⟨u, d, e, v⟩ := c2 i (mem_rising.1 hi)
    exact ⟨d, e, by rw [hG]; dsimp only; rw [e, Option.filter_some, if_pos (decide_eq_true ((ag i (mem_rising.1 hi) _).1 v))]; rfl, u⟩
  have ids : s3.val.map (fun x => (x.dealer.val, dig x.id)) = (present (rising (activeOf st m)) fun i =>
      (m.held i).map ((planOf H st γ m).id (runOf (planOf H st γ m) m) i)).map fun y => (y.1.val, y.2) := by
    refine p2.trans ?_
    rw [slice_val, show cn.val.map (fun x => (x.dealer.val, dig x.id)) = (cn.val.map heldV).map fun h => (h.1, h.2.1) by
      rw [List.map_map]; rfl, vc, present, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun i hi => ?_
    obtain ⟨d, e, g, -⟩ := full i hi
    rw [e, g]
    exact congrArg some (Prod.ext (tv i (mem_rising.1 hi) d).1.1 (tv i (mem_rising.1 hi) d).1.2.1)
  refine spec_bind (digest_spec w.S r.context s3 (by
    have := congrArg List.length ids
    have := List.length_filterMap_le (fun j => ((m.held j).map ((planOf H st γ m).id (runOf (planOf H st γ m) m) j)).map (j, ·))
      (rising (activeOf st m))
    simp only [List.length_map, present, rising_length] at *; omega) fun x hx => by
      obtain ⟨y, hy, e⟩ := List.mem_map.1 (ids ▸ List.mem_map_of_mem hx :
        (x.dealer.val, dig x.id) ∈ List.map _ _)
      have := (mem_committee' hn).1 (active_sub m (mem_rising.1 (mem_present.1 hy).1))
      rw [← (Prod.mk.inj e).1]; omega) fun a ha => ?_
  replace ha : dig a = countedOf (planOf H st γ m) m := by
    rw [ha, a3, hl, List.flatMap_map, show s3.val.flatMap (fun x => (heldV x).1 :: Log.bytesOf (heldV x).2.1) =
      (s3.val.map fun x => (x.dealer.val, dig x.id)).flatMap fun y => y.1 :: Log.bytesOf y.2 by rw [List.flatMap_map]; rfl,
      ids, List.flatMap_map, present_congr (rising_rises _) (parties_rises hn) (y := fun i =>
        (m.held i).map ((planOf H st γ m).id (runOf (planOf H st γ m) m) i)) fun j u => and_congr_left fun e => ?_]
    · rfl
    have : j ∈ activeOf st m := (w.inv.held j).1 (by cases e' : m.held j <;> simp_all)
    exact iff_of_true (mem_rising.2 this) ((Session.Proof.mem_parties hn).2 (committee_eq hn ▸ active_sub m this))
  refine spec_bind (squares_model w.ready hf sh.slice m.shares (by
    rw [slice_val, p1, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun i hi => ?_
    obtain ⟨d, -, g, u⟩ := full i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 u
    rw [g, Option.bind_some, (tv i (mem_rising.1 hi) d).1.2.2, hy]; simp [hy])) ?_
  rintro ⟨⟨values, parts⟩, _⟩ ⟨q1, q2, q3⟩
  simp only [uncurry_apply_pair] at q1 q2 q3 ⊢
  rw [hA]
  refine spec_mono (w.post hk id
    { m with values := some (_root_.Seed.Phase.valuesOf (planOf H st γ m) (activeOf st m) m.shares), last := some .spread }
    (.counted (countedOf (planOf H st γ m) m), .spread fun j => (planOf H st γ m).slice (_root_.Seed.Phase.slices (activeOf st m)
      (_root_.Seed.Phase.maskedOf (planOf H st γ m) (activeOf st m) m.shares) j), fun _ => none,
      _root_.Seed.Phase.slices (activeOf st m) (_root_.Seed.Phase.maskedOf (planOf H st γ m) (activeOf st m) m.shares))
    _ .Spread a _ parts.slice ⟨rfl, rfl⟩ rfl rfl rfl (.inr (by omega)) rfl ha (by simp [Std.Array.empty, bodyBytes, nats])
    q2 (by simp [Std.Array.empty]) q3) ?_
  rintro o ⟨e1, e2⟩
  refine ⟨?_, e2⟩
  rw [e1]
  have n1 : ∀ x : Member F (types st), x.last = some .spread → last st x = 20 := fun x h => by rw [last, h]; rfl
  rw [n0] at a8 a16 a17 a22 a23 a24 a26
  simp only [after, if_neg (show ¬ some Step.spread = some Step.reveal from nofun)]
  exact ⟨a1, rfl, ha, a4, a5, a6, a7, by rw [n1 _ rfl]; exact a8, a9, a10, a11.trans (if_neg (by simp)).symm,
    (if_neg (by simp)).symm, ha.trans (if_pos rfl).symm, q1.trans (if_pos ⟨rfl, by rw [n1 _ rfl]; omega⟩).symm, a15,
    by rw [n1 _ rfl]; exact a16, by rw [n1 _ rfl]; exact a17, a18, a19, a20, a21, by rw [n1 _ rfl]; exact a22,
    by rw [n1 _ rfl]; exact a23, by rw [n1 _ rfl]; exact a24, a25, by rw [n1 _ rfl]; exact a26⟩

end Refine.Seed.Batch.Proof
