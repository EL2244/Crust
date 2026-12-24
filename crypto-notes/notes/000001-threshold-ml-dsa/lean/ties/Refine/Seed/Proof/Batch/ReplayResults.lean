import Refine.Seed.Proof.Batch.ReplaySquares

/-! # The replay's digests of slices, and its test of results -/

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

open _root_.Seed.Phase (trueShare trueSlices trueRead recorded result slices maskedOf)

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

variable (H st γ m) in
/-- The tests of the replay on a post of slices and on a result. -/
def SpreadBad (first : Step → F → Option Log.Message) (sd : F → Option Key) (j : F) : Prop :=
  ∃ z ∈ first .spread j, z.id ≠ spreadOf H st γ m sd j
variable (H st γ m) in
noncomputable def resultOf (sd : F → Option Key) (r : F) : Option (Columns st → F) :=
  result (τ := types st) (activeOf st m) (trueSlices (planOf H st γ m) (tables H st) m sd · r)
variable (H st γ m) in
def ResultAbsent (sd : F → Option Key) (r : F) : Prop := m.seen .gather r = none ∨ resultOf H st γ m sd r = none
variable (H st γ m) in
def ResultNamed (sd : F → Option Key) (r : F) : Prop := ¬ ResultAbsent H st γ m sd r ∧ ∃ c y,
  m.seen .gather r = some (c, .gather (some (trueRead (planOf H st γ m) (tables H st) m sd, y))) ∧ y ≠ resultOf H st γ m sd r
variable (H st γ m) in
def ResultSilent (sd : F → Option Key) (r : F) : Prop := ResultAbsent H st γ m sd r ∨
  ∀ c y, m.seen .gather r ≠ some (c, .gather (some (trueRead (planOf H st γ m) (tables H st) m sd, y)))

theorem spread_id (hs : SetupOk st) (hI : Inv H st γ π c m t) (hl : m.last = some .reveal) (sd) {j : F} (hj : j.val < 256) :
    Log.idOf H.S.toCalls (recorded (planOf H st γ m) m) j.val 20 [] (slicesOf H st γ m sd j) = spreadOf H st γ m sd j := by
  have := hs.2.1
  simp only [spreadOf, spreadId, slice_eq hI hl, Sum.elim_inl, id, Log.idOf, Log.headOf, slicesOf, List.length_map,
    parties_length, List.flatMap_map, List.append_nil, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (show st.n.val < 256 by omega)]

theorem present_on {α : Type} {l : List F} (hl : Rises l) {A : Finset F} (h : ∀ j ∈ A, j ∈ l) (x : F → Option α) (g : F → α)
    (h1 : ∀ j ∈ A, x j = some (g j)) (h2 : ∀ j ∉ A, x j = none) : present l x = (rising A).map fun j => (j, g j) := by
  rw [present_congr hl (rising_rises A) (y := x) fun j a => ⟨fun ⟨_, e⟩ => ⟨mem_rising.2 (by
    by_contra k; rw [h2 j k] at e; cases e), e⟩, fun ⟨k, e⟩ => ⟨h j (mem_rising.1 k), e⟩⟩]
  exact present_total _ _ _ fun j hj => h1 j (mem_rising.1 hj)

theorem read_eq (hs : SetupOk st) (hA : Many st (activeOf st m)) (sd) : trueRead (planOf H st γ m) (tables H st) m sd =
    H.read ((rising (activeOf st m)).flatMap fun j => Log.bytesOf (spreadOf H st γ m sd j)) := by
  show H.read (List.flatMap _ (present (parties st) _)) = _
  rw [present_on (parties_rises hs.2.1) (fun j hj => List.mem_toFinset.1 (hA.1 hj)) _
    (fun j r => (planOf H st γ m).slice (trueSlices (planOf H st γ m) (tables H st) m sd j r))
    (fun j hj => by simp only [active_planOf, if_pos hj]) (fun j hj => by simp only [active_planOf, if_neg hj]), List.flatMap_map]
  rfl

variable [varve_keys.Ext]

section
variable (hH : CallsAre H) (hr : Ready H st) {fr : deal.Frame} (h : Framed H st γ m fr) (hI : Inv H st γ π c m t)
  {tw : Finset F} {x : varve_keys.blame.Record} (hR : Rec st t.first tw x) {sd : F → Option Key}
include hH hr h hI hR

omit hH in
/-- The test of reader r's result on the true slices. -/
theorem result_spec {f : varve_keys.blame.Found} {N S Ab : Finset F} (hp : Rep (activeOf st m) f N S Ab) (r : U16)
    (hj : r.val ∈ numbers (activeOf st m)) (ps : Slice (alloc.vec.Vec (alloc.vec.Vec U8)))
    (h1 : ps.val.map (·.val.map octets) = (rising (activeOf st m)).map (slicesOf H st γ m sd)) (read : Std.Array U8 48#usize)
    (h2 : dig read = trueRead (planOf H st γ m) (tables H st) m sd) (hb : f.absent.val.length < 2 ^ 20) :
    varve_keys.blame.result st fr x r ps read f ⦃ g =>
      Rep (activeOf st m) g (addIf (ResultNamed H st γ m sd (pt r)) (pt r) N) (addIf (ResultSilent H st γ m sd (pt r)) (pt r) S)
        (addIf (ResultAbsent H st γ m sd (pt r)) (pt r) Ab) ∧ g.absent.val.length ≤ f.absent.val.length + 1 ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  obtain ⟨jA, jv, j1, j2⟩ := party_of h.many a3 hj
  have big := hr.1
  have wl := (width_le' hr.2.1).1
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  have lm : fr.members.val.length = #(activeOf st m) := by rw [← numbers_length, ← hm, Rust.nats_length]
  have lp : ps.val.length = #(activeOf st m) := by simpa [rising_length] using congrArg List.length h1
  obtain ⟨Z, hZ⟩ : ∃ Z : F → Columns st → F, ∀ j, trueSlices (planOf H st γ m) (tables H st) m sd j (pt r) = some (Z j) :=
    ⟨_, fun j => if_pos (by rw [active_planOf]; exact jA)⟩
  have lZ : ∀ z : Columns st → F, (List.ofFn z).take (width st) = List.ofFn z := fun z => List.take_of_length_le (by simp)
  unfold varve_keys.blame.result
  refine spec_bind (width_spec hr.2.1) fun w hw => ?_
  refine spec_bind (Pₘ := fun o => o.1.val = fr.members.val ∧ Are o.2.val ((rising (activeOf st m)).map fun j => List.ofFn (Z j)))
    ?_ ?_
  · unfold varve_keys.blame.result_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec U16 × alloc.vec.Vec (alloc.vec.Vec U16)) => o.1.val = fr.members.val.take k ∧
      Are o.2.val (((rising (activeOf st m)).take k).map fun j => List.ofFn (Z j))) _ _ _ _ (by simp) ⟨by simp, by simp [Are]⟩ ?_ ?_
    · rintro k it it' ⟨v, u⟩ hk e ⟨b1, b2⟩
      have k1 : k.val < ps.val.length := by simpa using hk
      have k2 : k.val < (rising (activeOf st m)).length := by rw [rising_length]; omega
      dsimp only at b1 b2
      have l1 : v.val.length = k.val := by rw [b1, List.length_take]; omega
      have l2 : u.val.length = k.val := by rw [b2.len, List.length_map, List.length_take]; omega
      have e1 : ps.val[k.val].val.map octets = slicesOf H st γ m sd (rising (activeOf st m))[k.val] := by
        have := List.getElem_of_eq h1 (i := k.val) (by simpa using k1)
        rwa [List.getElem_map, List.getElem_map] at this
      have l3 : ps.val[k.val].val.length = st.n.val := by simpa [slicesOf, parties_length] using congrArg List.length e1
      have e2 : octets (ps.val[k.val].val[r.val - 1]'(by omega)) =
          sliceBytes (width st) (some (Z (rising (activeOf st m))[k.val])) := by
        have := congrArg (fun l => l[(pt r).val - 1]?) e1
        simp only [slicesOf, List.getElem?_map] at this
        rw [Params.parties_getElem? hr.2.1 ((Params.mem_parties hr.2.1).2 ⟨by omega, by omega⟩), jv,
          List.getElem?_eq_getElem (by omega)] at this
        simpa [hZ] using this
      unfold varve_keys.blame.result_loop.body
      simp only [e, wraps, bind_tc_ok, uncurry_apply_pair]
      step as ⟨p, hp'⟩
      step as ⟨i2, hi2⟩
      have i2v : i2.val = r.val - 1 := by simp [hi2]
      subst hp'
      step as ⟨q, hq⟩
      refine spec_bind (unpack_is q.slice w (by unfold packedLen; omega)) fun o ho => ?_
      have e3 : nats q.val = sliceBytes (width st) (some (Z (rising (activeOf st m))[k.val])) := by
        rw [hq]; simp only [i2v]; exact e2
      rw [slice_val, e3, hw, unpack_sliceBytes le_rfl, lZ] at ho
      obtain ⟨row, rfl, hrow⟩ := ho
      step as ⟨i3, hi3⟩
      step as ⟨v1, hv1⟩
      step as ⟨u1, hu1⟩
      refine ⟨_, rfl, by rw [hv1, b1, hi3, take_succ _ (by omega)], ?_⟩
      rw [hu1, take_succ _ k2, List.map_append]
      exact b2.concat hrow
    · rintro it it' ⟨v, u⟩ e ⟨b1, b2⟩
      unfold varve_keys.blame.result_loop.body
      simp only [e, bind_tc_ok]
      exact ret ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at b1,
        by rwa [List.take_of_length_le (by simp [rising_length]; omega)] at b2⟩
  rintro ⟨v, u⟩ ⟨b1, b2⟩
  dsimp only at b1 b2
  simp only [uncurry_apply_pair]
  step as ⟨d, hd⟩
  have pr : present (rising univ) (fun j => (if j ∈ activeOf st m then some (Z j) else none).map List.ofFn) =
      (rising (activeOf st m)).map fun j => (j, List.ofFn (Z j)) := by
    exact present_on (rising_rises _) (fun j _ => mem_rising.2 (mem_univ _)) _ _ (fun j hj => by rw [if_pos hj]; rfl)
      fun j hj => by rw [if_neg hj]; rfl
  refine spec_bind (open_result hr.2.1 h.many ⟨v, u, w⟩ (fun j => if j ∈ activeOf st m then some (Z j) else none)
    (fun j hj => by by_contra k; rw [if_neg k] at hj; cases hj) ⟨hw, ⟨?_, ?_, ?_, fun y hy => ?_⟩, ?_, ?_⟩ d ps.len hd
    (by simp [lp])) fun o ho => ?_
  · rw [b1]; exact (Is.of_numbers hm).red
  · rw [b2.len, b1, List.length_map, rising_length, lm]
  · rw [b1]; omega
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    have i := b2.at k hk
    exact ⟨by rw [alloc.vec.Vec.length, i.len, hw]; simp, i.red⟩
  · rw [pr, b1, (Is.of_numbers hm).eq, List.map_map]; exact (List.map_id _).symm
  · rw [pr, List.map_map]
    exact List.ext_getElem (by rw [rowVals, List.length_map, b2.len]; simp) fun k h1 _ => by
      have := (b2.at k (by simpa [rowVals] using h1)).eq
      simpa [rowVals] using this
  rw [result_congr (τ := types st) (Z := (trueSlices (planOf H st γ m) (tables H st) m sd · (pt r)))
    fun j hj => by rw [if_pos hj, hZ], ← resultOf] at ho
  refine spec_bind (find_spec a3 (fun s j y hy => h.many.1 (hI.first s j y hy).1) hR .Gather rfl r (by omega)) fun o1 ho1 => ?_
  have lack : ResultAbsent H st γ m sd (pt r) → varve_keys.blame.Found.lack f r ⦃ g =>
      Rep (activeOf st m) g (addIf (ResultNamed H st γ m sd (pt r)) (pt r) N) (addIf (ResultSilent H st γ m sd (pt r)) (pt r) S)
        (addIf (ResultAbsent H st γ m sd (pt r)) (pt r) Ab) ∧ g.absent.val.length ≤ f.absent.val.length + 1 ⦄ := fun a =>
    spec_mono (lack_spec hp r hj hb) fun g ⟨g1, g2⟩ => ⟨by
      rwa [addIf_neg (P := ResultNamed H st γ m sd (pt r)) fun k => k.1 a, addIf_pos (P := ResultSilent H st γ m sd (pt r)) (.inl a),
        addIf_pos a], g2.le⟩
  cases o with
  | none => exact lack (.inr (by simpa using ho.symm))
  | some vals =>
  obtain ⟨z, ez, ev⟩ := Option.map_eq_some_iff.1 ho.symm
  cases o1 with
  | none => exact lack (.inl (hI.unseen _ _ ho1))
  | some a =>
  obtain ⟨ha, y, e1, -, -, e4⟩ := ho1
  obtain ⟨-, k, es, -⟩ := hI.first .gather (pt r) y e1
  have na : ¬ ResultAbsent H st γ m sd (pt r) := by simp [ResultAbsent, es, ez]
  have by' : ∀ u ∈ y.body, u < 256 := e4 ▸ nats_lt _
  simp only [bodyOf] at es
  have en : ResultNamed H st γ m sd (pt r) ↔ (48 ≤ y.body.length ∧ digIn y.body 0 = dig read) ∧
      (unpackF (y.body.drop 48) (width st)).map (columns st) ≠ some z := by
    simp only [ResultNamed, na, not_false_eq_true, true_and, es, ez, ← h2]
    split <;> simp [*]
  have esl : ResultSilent H st γ m sd (pt r) ↔ ¬ (48 ≤ y.body.length ∧ digIn y.body 0 = dig read) := by
    simp only [ResultSilent, na, false_or, es, ← h2]
    split <;> simp [*]
  have miss : ¬ (48 ≤ y.body.length ∧ digIn y.body 0 = dig read) → varve_keys.blame.Found.miss f r ⦃ g =>
      Rep (activeOf st m) g (addIf (ResultNamed H st γ m sd (pt r)) (pt r) N) (addIf (ResultSilent H st γ m sd (pt r)) (pt r) S)
        (addIf (ResultAbsent H st γ m sd (pt r)) (pt r) Ab) ∧ g.absent.val.length ≤ f.absent.val.length + 1 ⦄ := fun a =>
    spec_mono (miss_spec hp r hj) fun g ⟨g1, g2, _⟩ => ⟨by
      rwa [addIf_neg (P := ResultNamed H st γ m sd (pt r)) fun k => a (en.1 k).1, addIf_pos (esl.2 a), addIf_neg na],
      by rw [g2]; omega⟩
  simp only [wraps, bind_tc_ok]
  have iv : Is vals.val (List.ofFn z) := ev.symm
  refine spec_bind (packed_is vals.slice iv (by simp only [List.length_ofFn, packedLen]; omega)) fun pk hpk => ?_
  step as ⟨s1, hs1⟩
  have eb : nats s1.body.val = y.body := by rw [hs1]; exact e4
  have lb : s1.body.val.length = y.body.length := by rw [← eb, Rust.nats_length]
  split
  · exact miss fun a => by scalar_tac
  rename_i c1
  have c1' : 48 ≤ y.body.length := by scalar_tac
  step as ⟨s2, hs2⟩
  refine spec_bind (Log.Proof.same_spec _ _) fun b hb' => ?_
  have eq1 : b = true ↔ digIn y.body 0 = dig read := by
    rw [hb', ← nats_injective.eq_iff, hs2, to_slice_val, ← bytesOf_dig, show digIn y.body 0 = dig read ↔ _ from ⟨congrArg Log.bytesOf, bytesOf_inj⟩,
      bytesOf_digIn by' c1', ← eb]
    simp [List.slice, hD, nats]
  split
  swap
  · exact miss fun a => ‹¬ _› (eq1.2 a.2)
  rename_i c2
  have good := And.intro c1' (eq1.1 c2)
  step as ⟨s4, hs4⟩
  refine spec_bind (Log.Proof.same_spec _ _) fun b1 hb1 => ?_
  have eq2 : b1 = true ↔ (unpackF (y.body.drop 48) (width st)).map (columns st) = some z := by
    rw [hb1, ← nats_injective.eq_iff, hs4, slice_val, show nats pk.val = _ from hpk, nats_drop, eb, hD]
    have sb : sliceBytes (width st) (some z) = packF (List.ofFn z) := by rw [sliceBytes, Option.map_some, lZ]; rfl
    constructor
    · intro e
      rw [e, ← sb, unpack_sliceBytes le_rfl, Option.map_some, columns_take z fun c hc => absurd c.isLt (by omega)]
    · intro e
      obtain ⟨l, e1, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [← sb, sliceBytes_columns le_rfl (fun u hu => by' u (List.mem_of_mem_drop hu)) e1]
  split
  · rename_i c3
    exact ret ⟨by rwa [addIf_neg fun k => (en.1 k).2 (eq2.1 c3), addIf_neg fun k => esl.1 k good, addIf_neg na], by omega⟩
  · rename_i c3
    exact spec_mono (name_spec hp r hj) fun g ⟨g1, g2⟩ => ⟨by
      rwa [addIf_pos (en.2 ⟨good, fun k => c3 (eq2.2 k)⟩), addIf_neg fun k => esl.1 k good, addIf_neg na], by rw [g2]; omega⟩

variable {sk : F → Key} (hsd : ∀ i ∈ activeOf st m, sd i = some (sk i)) {dealt : Slice varve_keys.blame.True}
  (hd : Dealings H st γ m fr sk dealt.val) (hl : m.last = some .reveal) (seeds : Slice source.Source)
  (hs1 : seeds.val.length = fr.members.val.length)
  (hs2 : ∀ k (h1 : k < seeds.val.length) (h2 : k < fr.members.val.length), sourceOf seeds.val[k] =
    (sk (pt fr.members.val[k]), fr.members.val[k].val, nameOf (planOf H st γ m) m))
  (counted : Std.Array U8 48#usize) (hc : dig counted = recorded (planOf H st γ m) m)
include hsd hd hl hs1 hs2 hc

omit hR in
/-- The slices of all members, and their digests. -/
theorem made_spec : varve_keys.blame.squares_loop0 { start := 0#usize, «end» := seeds.len } st fr counted seeds dealt
    (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) true ⦃ o => o.1 = fr ∧
      (o.2.2.2 = true ↔ ∀ j ∈ activeOf st m, Whole H st γ m sd j) ∧ (o.2.2.2 = true →
        o.2.1.val.map (·.val.map octets) = (rising (activeOf st m)).map (slicesOf H st γ m sd) ∧
        nats o.2.2.1.val = (rising (activeOf st m)).flatMap fun j => Log.bytesOf (spreadOf H st γ m sd j)) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  have big := usize_big
  have n4 := hr.2.1.1
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  have lm : fr.members.val.length = #(activeOf st m) := by rw [← numbers_length, ← hm, Rust.nats_length]
  unfold varve_keys.blame.squares_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8)) × alloc.vec.Vec U8 × Bool) =>
    o.1.val.length = k ∧ o.2.1.val.length = 48 * k ∧ (o.2.2 = true ↔ ∀ j ∈ (rising (activeOf st m)).take k, Whole H st γ m sd j) ∧
    (o.2.2 = true → o.1.val.map (·.val.map octets) = ((rising (activeOf st m)).take k).map (slicesOf H st γ m sd) ∧
      nats o.2.1.val = ((rising (activeOf st m)).take k).flatMap fun j => Log.bytesOf (spreadOf H st γ m sd j)))
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro k it it' ⟨ps, rd, w⟩ hk e ⟨b1, b2, b3, b4⟩
    have k1 : k.val < seeds.val.length := by simpa using hk
    have k2 : k.val < fr.members.val.length := by omega
    obtain ⟨k3, ek, -⟩ := members_at hm k2
    have jN : fr.members.val[k.val].val ∈ numbers (activeOf st m) := hm ▸ List.mem_map_of_mem (List.getElem_mem k2)
    obtain ⟨-, jv, j1, j2⟩ := party_of h.many a3 jN
    dsimp only at b1 b2 b3 b4
    unfold varve_keys.blame.squares_loop0.body
    simp only [e, wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨s, hs⟩
    refine spec_bind (spread_spec hH hr h hsd hd k k2 s (hs ▸ hs2 _ k1 k2)) fun v hv => ?_
    have lv : v.val.length ≤ 128 ∧ (v.val = [] ↔ ¬ Whole H st γ m sd (pt fr.members.val[k.val])) := by
      split at hv
      · have : v.val.length = st.n.val := by simpa [slicesOf, parties_length] using congrArg List.length hv
        exact ⟨by omega, iff_of_false (fun e => by simp [e] at this; omega) (not_not.2 ‹_›)⟩
      · exact ⟨by simp [hv], iff_of_true hv ‹_›⟩
    refine spec_bind (Pₘ := fun w' => w' = true ↔ w = true ∧ Whole H st γ m sd (pt fr.members.val[k.val])) (by
      split
      · rename_i c1; exact ret (by simp [c1, List.isEmpty_iff, lv.2])
      · rename_i c1; exact ret (by simp [c1])) fun w' hw => ?_
    step as ⟨j, hj⟩
    refine spec_bind (step_add 3#isize (by simp)) fun i1 h20 => ?_
    have h20' : (IScalar.hcast .U8 i1).val = 20 := by
      have : ((3#isize : Isize).val) = 3 := by simp
      rw [this] at h20; exact_mod_cast h20
    refine spec_bind (((log_claim.2.1.2.1 H.S.toCalls (CallsAre.log_is hH.1)).2 counted j _ _ v.slice (by
      simp only [Slice.length, no_bytes, slice_val, List.length_nil]; omega)).1) fun a ha => ?_
    step as ⟨rd1, hrd⟩
    step as ⟨ps1, hps⟩
    refine ⟨_, rfl, by simp [hps, b1], by simp [hrd, b2]; omega, ?_, fun c1 => ?_⟩
    · rw [take_succ _ k3, ek, hw, b3]; simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq]
    · obtain ⟨c2, c3⟩ := hw.1 c1
      rw [if_pos c3] at hv
      rw [h20', no_bytes, hc, hj, ← jv, show Log.strings v.slice = _ from hv, show nats ([] : List U8) = [] from rfl,
        spread_id hr.2.1 hI hl sd (by omega)] at ha
      rw [take_succ _ k3, ek, hps, hrd, List.map_append, List.map_append, List.flatMap_append, Rust.nats_append, (b4 c2).1, (b4 c2).2,
        List.flatMap_singleton, ← ha, bytesOf_dig, List.map_singleton, List.map_singleton, hv, to_slice_val]
      exact ⟨rfl, rfl⟩
  · rintro it it' ⟨ps, rd, w⟩ e ⟨-, -, b3, b4⟩
    unfold varve_keys.blame.squares_loop0.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [rising_length]; omega)] at b3 b4
    exact ret ⟨_, rfl, rfl, by simpa only [mem_rising] using b3, b4⟩

/-- The posts of slices against the true ones, then the results. -/
theorem squares_spec {f : varve_keys.blame.Found} (hp : Rep (activeOf st m) f ∅ ∅ ∅)
    (hb : f.absent.val.length + 2 * fr.members.val.length < 2 ^ 20) :
    varve_keys.blame.squares st fr counted x seeds dealt f ⦃ g => g.absent.val.length ≤ 2 ^ 20 ∧
      let A := activeOf st m
      if ¬ ∀ j ∈ A, Whole H st γ m sd j then Rep A g ∅ ∅ ∅
      else if A.filter (SpreadBad H st γ m t.first sd) ≠ ∅ ∨ A.filter (Absent t.first .spread) ≠ ∅ then
        Rep A g (A.filter (SpreadBad H st γ m t.first sd)) (A.filter (Absent t.first .spread)) (A.filter (Absent t.first .spread))
      else Rep A g (A.filter (ResultNamed H st γ m sd)) (A.filter (ResultSilent H st γ m sd))
        (A.filter (ResultAbsent H st γ m sd)) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  have big := usize_big
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  have lm : fr.members.val.length = #(activeOf st m) := by rw [← numbers_length, ← hm, Rust.nats_length]
  have inA : ∀ k (hk : k < fr.members.val.length), fr.members.val[k].val ∈ numbers (activeOf st m) := fun k hk =>
    hm ▸ List.mem_map_of_mem (List.getElem_mem hk)
  unfold varve_keys.blame.squares
  refine spec_bind (made_spec hH hr h hI hsd hd hl seeds hs1 hs2 counted hc) ?_
  rintro ⟨fr', ps, rd, w⟩ ⟨rfl, b1, b2⟩
  dsimp only at b1 b2
  simp only [uncurry_apply_pair]
  cases w with
  | false =>
    refine spec_bind (Pₘ := fun o => o = (fr', f, false)) ?_ ?_
    · unfold varve_keys.blame.squares_loop1
      refine index_loop _ (fun _ o => o = (f, false)) _ _ _ _ (by simp) rfl ?_ ?_
      · rintro k it it' _ - e rfl
        unfold varve_keys.blame.squares_loop1.body
        simp [e]
      · rintro it it' _ e rfl
        unfold varve_keys.blame.squares_loop1.body
        simp [e]
    rintro _ rfl
    simp only [uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact ret ⟨by omega, by rw [if_pos (by rw [← b1]; simp)]; exact hp⟩
  | true =>
  obtain ⟨c1, c2⟩ := b2 rfl
  have lr : rd.val.length = 48 * #(activeOf st m) := by
    rw [← Rust.nats_length, c2, Params.flat_len (c := 48) fun _ _ => bytesOf_length _, rising_length]
  refine spec_bind (Pₘ := fun o => o.1 = fr' ∧ o.2.2 = true ∧ Rep (activeOf st m) o.2.1
    (∅ ∪ (activeOf st m).filter (SpreadBad H st γ m t.first sd)) (∅ ∪ (activeOf st m).filter (Absent t.first .spread))
    (∅ ∪ (activeOf st m).filter (Absent t.first .spread)) ∧
    o.2.1.absent.val.length ≤ f.absent.val.length + fr'.members.val.length) ?_ ?_
  · unfold varve_keys.blame.squares_loop1
    refine found_loop _ hm _ (·.1) (·.2 = true) (SpreadBad H st γ m t.first sd) (Absent t.first .spread) (Absent t.first .spread) _ _
      (by simp [hs1]) (f, true) hp rfl ?_ ?_
    · rintro k it it' ⟨g, w⟩ N S Ab hk e rfl g1 g2
      obtain ⟨k3, ek, -⟩ := members_at hm hk
      dsimp only at g1 g2
      unfold varve_keys.blame.squares_loop1.body
      simp only [e, wraps, bind_tc_ok, uncurry_apply_pair, if_true]
      step as ⟨j, hj⟩
      step as ⟨i1, hi1⟩
      refine spec_bind (Log.Proof.digest_at_spec rd.slice i1 (by
        simp only [Slice.length, slice_val]; rw [hi1, hD]; omega)) fun a ha => ?_
      have ea : dig a = spreadOf H st γ m sd (pt j) := bytesOf_inj (by
        have := Params.chunk_drop (c := 48) (g := fun j => Log.bytesOf (spreadOf H st γ m sd j)) (fun _ _ => bytesOf_length _) [] k3
        rw [List.append_nil, ← c2, ek, ← hj] at this
        rw [bytesOf_dig, ha, nats_take, nats_drop, slice_val, hi1, hD, this, List.take_left' (bytesOf_length _)])
      refine spec_bind (compare_spec hr.2.1 (fun s j y hy => h.many.1 (hI.first s j y hy).1) hR g1 .Spread rfl j (hj ▸ inA _ hk) a
        (by omega)) fun g' ⟨u1, u2⟩ => ret ⟨_, rfl, rfl, ?_, u2⟩
      rw [ea] at u1
      rw [← hj]; exact u1
    · rintro it it' ⟨g, w⟩ e rfl g1 g2
      unfold varve_keys.blame.squares_loop1.body
      simp only [e, bind_tc_ok]
      exact ret ⟨_, rfl, rfl, rfl, g1, g2⟩
  rintro ⟨fr2, g, w⟩ ⟨rfl, rfl, g1, g2⟩
  simp only [empty_union] at g1 g2
  dsimp only at *
  simp only [uncurry_apply_pair, if_true]
  refine spec_bind (any_spec g1) fun b hb' => ?_
  simp only [if_neg (not_not.2 (b1.1 rfl))]
  split
  · exact ret ⟨by omega, by rw [if_pos (hb'.1 ‹_›)]; exact g1⟩
  rename_i c3
  have c4 := mt hb'.2 c3
  simp only [if_neg c4]
  rw [not_or, not_not, not_not] at c4
  rw [c4.1, c4.2] at g1
  unfold varve_keys.blame.squares_loop2
  refine found_loop _ hm _ id (fun _ => True) (ResultNamed H st γ m sd) (ResultSilent H st γ m sd) (ResultAbsent H st γ m sd) _ _
    (by simp [hs1]) g g1 trivial ?_ ?_
  · intro k it it' g' N S Ab hk e _ u1 u2
    unfold varve_keys.blame.squares_loop2.body
    simp only [e, wraps, bind_tc_ok, uncurry_apply_pair, id, true_and] at u1 u2 ⊢
    step as ⟨j, hj⟩
    refine spec_bind (hH.2.2.2.1 _) fun a ha => ?_
    refine spec_bind (result_spec hr h hI hR u1 j (hj ▸ inA _ hk) ps.slice c1 a (by
      rw [ha, slice_val, c2, read_eq hr.2.1 h.many]) (by omega)) fun g'' ⟨v1, v2⟩ => ret ⟨g'', rfl, hj ▸ v1, v2⟩
  · intro it it' g' e _ u1 u2
    unfold varve_keys.blame.squares_loop2.body
    simp only [e, bind_tc_ok, id, empty_union] at u1 u2 ⊢
    exact ret ⟨_, rfl, by omega, u1⟩
end

end Refine.Seed.Batch.Proof
