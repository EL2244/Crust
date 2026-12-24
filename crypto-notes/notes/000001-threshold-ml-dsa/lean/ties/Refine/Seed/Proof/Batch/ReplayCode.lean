import Refine.Seed.Proof.Batch.Found
import Refine.Seed.Proof.Batch.Two
import Refine.Seed.Proof.Batch.Result

/-! # The replay's dealings, statements, squares and results -/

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

open _root_.Seed.Phase (dealing parts sharing checked slices maskedOf extract)

variable {H : Calls} {st : setup.Setup} {γ : Ground} {m : Member F (types st)}

/-- The code's dealing x is the machine's dealing of party i from the seed s. -/
structure TrueIs (H : Calls) (st : setup.Setup) (γ : Ground) (m : Member F (types st)) (i : F) (s : Key)
    (x : varve_keys.blame.True) : Prop where
  body : octets x.dealt.body = packF (responses (activeOf st m) i
    (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) i s)).flatten
  parts : x.dealt.parts.val.map octets = (parties st).map fun j =>
    partBytes #(activeOf st m) (parts (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) i s j)
  own : sharesV x.dealt.own = sharesList st #(activeOf st m)
    (fun κ => (sharing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) i s κ i).1)
  digests : x.digests.val.map dig = (parties st).map (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) i s).1
  small : x.dealt.body.val.length ≤ 2 ^ 50 ∧ ∀ p ∈ x.dealt.parts.val, p.val.length ≤ 2 ^ 50

variable [varve_keys.Ext]

theorem with_digests_spec (hH : CallsAre H) (d : deal.Dealt) :
    varve_keys.blame.with_digests d ⦃ x => x.dealt = d ∧ x.digests.val.map dig = d.parts.val.map fun p => H.S.part (octets p) ⦄ := by
  unfold varve_keys.blame.with_digests varve_keys.blame.with_digests_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (Std.Array U8 48#usize)) => v.val.length = k ∧
    v.val.map dig = (d.parts.val.take k).map fun p => H.S.part (octets p)) (fun v => v.val.map dig =
      d.parts.val.map fun p => H.S.part (octets p)) _ _ _ (by simp) (by simp) ?_ ?_) fun v hv => ret ⟨rfl, hv⟩
  · rintro j it it' v hj e ⟨a1, a2⟩
    have hj : j.val < d.parts.val.length := by simpa using hj
    unfold varve_keys.blame.with_digests_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩
    (try dsimp only); refine spec_bind ((log_claim.2.1.2.1 H.S.toCalls (CallsAre.log_is hH.1)).1 _) ?_; rintro g hg
    have := usize_big
    step as ⟨v1, hv1⟩
    refine ⟨_, rfl, by simp [hv1, a1], ?_⟩
    rw [hv1, take_succ _ hj, List.map_append, a2, ← hp]
    simp [hg, deref_eq, octets]
  · rintro it it' v e ⟨-, a2⟩
    unfold varve_keys.blame.with_digests_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at a2⟩

section
variable (hH : CallsAre H) (hr : Ready H st) {fr : deal.Frame} (h : Framed H st γ m fr)
include hH hr h

/-- The digest of a dealing that the code forms is the machine's. -/
theorem deal_id (i : U16) (hi : i.val ∈ numbers (activeOf st m)) (s : Key) (d : deal.Dealt)
    (h1 : octets d.body = packF (responses (activeOf st m) (pt i)
      (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i) s)).flatten)
    (h2 : d.parts.val.map octets = (parties st).map fun j =>
      partBytes #(activeOf st m) (parts (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i) s j))
    (h3 : d.body.val.length ≤ 2 ^ 50) (i18 : U8) (h18 : i18.val = 18) :
    log.id_of fr.run i i18 d.body.slice d.parts.slice ⦃ z => dig z = (planOf H st γ m).id (runOf (planOf H st γ m) m) (pt i)
      (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i) s) ⦄ := by
  obtain ⟨s0, s1, hD, hs', rg, lm, r2⟩ := h.facts hr
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  obtain ⟨iA, iv, i1, i2⟩ := party_of h.many a3 hi
  have pl : d.parts.val.length = st.n.val := by simpa [parties_length] using congrArg List.length h2
  have big := hr.1
  refine spec_mono (((log_claim.2.1.2.1 H.S.toCalls (CallsAre.log_is hH.1)).2 fr.run i i18 d.body.slice d.parts.slice
    (by simp only [Slice.length, slice_val]; rw [pl]; omega)).1) fun z hz => ?_
  rw [hz, Log.idOf, Log.headOf, h.run, h18, slice_val, Log.strings, slice_val, show nats d.body.val = octets d.body from rfl, h1,
    Nat.mod_eq_of_lt (show i.val < 256 by omega), ← iv, List.length_map, pl, Nat.mod_eq_of_lt (show st.n.val < 256 by omega),
    show (fun x : alloc.vec.Vec U8 => nats x.val) = octets from rfl, h2, List.flatMap_map]
  show _ = H.S.post _ _ _
  rw [r2]
  rfl

/-- No post of the step s came from party x. -/
def Absent (first : Step → F → Option Log.Message) (s : Step) (x : F) : Prop := first s x = none

/-- A party is named at its dealing: the noted dealing has another digest than the one its seed gives. -/
def DealBad (H : Calls) (st : setup.Setup) (γ : Ground) (m : Member F (types st)) (first : Step → F → Option Log.Message)
    (sk : F → Key) (x : F) : Prop :=
  ∃ z ∈ first .deal x, z.id ≠ (planOf H st γ m).id (runOf (planOf H st γ m) m) x
    (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) x (sk x))

/-- The dealings that the seeds give, compared with those that were noted. -/
theorem dealings_spec {first : Step → F → Option Log.Message} {tw : Finset F} {x : varve_keys.blame.Record}
    {f : varve_keys.blame.Found} {N S Ab : Finset F} (hf : ∀ s j y, first s j = some y → j ∈ committee st)
    (hR : Rec st first tw x) (hp : Rep (activeOf st m) f N S Ab) (seeds : Slice source.Source) (sk : F → Key)
    (hl : seeds.val.length = fr.members.val.length)
    (hk : ∀ k (h1 : k < seeds.val.length) (h2 : k < fr.members.val.length),
      key seeds.val[k].seed.val = sk (pt fr.members.val[k]) ∧ seeds.val[k].owner = fr.members.val[k])
    (hb : f.absent.val.length + fr.members.val.length < 2 ^ 20) :
    varve_keys.blame.dealings fr x seeds f ⦃ o =>
      o.1.1.val.length = fr.members.val.length ∧ o.1.2.val.length = fr.members.val.length ∧
      (∀ k (h1 : k < o.1.1.val.length) (h2 : k < o.1.2.val.length) (h3 : k < fr.members.val.length),
        TrueIs H st γ m (pt fr.members.val[k]) (sk (pt fr.members.val[k])) o.1.1.val[k] ∧
        dig o.1.2.val[k] = (planOf H st γ m).id (runOf (planOf H st γ m) m) (pt fr.members.val[k])
          (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt fr.members.val[k])
            (sk (pt fr.members.val[k])))) ∧
      Rep (activeOf st m) o.2 (N ∪ (activeOf st m).filter (DealBad H st γ m first sk))
        (S ∪ (activeOf st m).filter (Absent first .deal))
        (Ab ∪ (activeOf st m).filter (Absent first .deal)) ∧
      o.2.absent.val.length ≤ f.absent.val.length + fr.members.val.length ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  have hm : nats fr.members.val = numbers (activeOf st m) := h.members
  have inA : ∀ j ∈ fr.members.val, j.val ∈ numbers (activeOf st m) := fun j hj => hm ▸ List.mem_map_of_mem hj
  have big := usize_big
  unfold varve_keys.blame.dealings varve_keys.blame.dealings_loop
  let P (k : ℕ) (o : varve_keys.blame.Found × alloc.vec.Vec varve_keys.blame.True × alloc.vec.Vec (Std.Array U8 48#usize)) :=
    Rep (activeOf st m) o.1 (N ∪ (pts (fr.members.val.take k)).filter (DealBad H st γ m first sk))
      (S ∪ (pts (fr.members.val.take k)).filter (Absent first .deal))
      (Ab ∪ (pts (fr.members.val.take k)).filter (Absent first .deal)) ∧
    o.1.absent.val.length ≤ f.absent.val.length + k ∧ o.2.1.val.length = k ∧ o.2.2.val.length = k ∧
    ∀ i (h1 : i < o.2.1.val.length) (h2 : i < o.2.2.val.length) (h3 : i < fr.members.val.length),
      TrueIs H st γ m (pt fr.members.val[i]) (sk (pt fr.members.val[i])) o.2.1.val[i] ∧
      dig o.2.2.val[i] = (planOf H st γ m).id (runOf (planOf H st γ m) m) (pt fr.members.val[i])
        (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt fr.members.val[i])
          (sk (pt fr.members.val[i])))
  have l : seeds.len.val = fr.members.val.length := by simp [hl]
  refine spec_bind (index_loop _ P (P fr.members.val.length) _ _ _ (by simp) ⟨by simpa [pts_nil] using hp, by simp, by simp,
    by simp, fun i h1 => absurd h1 (by simp)⟩ ?_ ?_) ?_
  · rintro k it it' ⟨g, dv, iv⟩ hkk e ⟨b1, b2, b3, b4, b5⟩
    have hk' : k.val < fr.members.val.length := by rw [← hl]; simpa using hkk
    dsimp only at b1 b2 b3 b4 b5
    unfold varve_keys.blame.dealings_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨sd, hsd⟩
    obtain ⟨k1, k2⟩ := hk k.val (by rw [hl]; exact hk') hk'
    rw [← hsd, ← hj] at k1 k2
    have jA := inA j (hj ▸ List.getElem_mem _)
    (try dsimp only); refine spec_bind (deal_model hH hr h j jA sd k2) ?_; rintro o ⟨d, rfl, d1, d2, d3, d4, d5⟩
    simp only
    step as ⟨j', hj'⟩
    obtain rfl : j = j' := by rw [hj, hj']
    (try dsimp only); refine spec_bind (step_add 1#isize (by simp)) ?_; rintro i18 h18
    have h18' : (IScalar.hcast .U8 i18).val = 18 := by
      have : ((1#isize : Isize).val) = 1 := by simp
      rw [this] at h18; exact_mod_cast h18
    simp only [lift, bind_tc_ok, deref_eq]
    (try dsimp only); refine spec_bind (deal_id hH hr h j jA _ d d1 d2 d4 _ h18') ?_; rintro z hz
    step as ⟨j'', hj''⟩
    obtain rfl : j = j'' := by rw [hj, hj'']
    (try dsimp only); refine spec_bind (compare_spec hr.2.1 hf hR b1 .Deal rfl j jA z (by omega)) ?_; rintro g' ⟨g1, g2⟩
    step as ⟨iv', hiv⟩
    (try dsimp only); refine spec_bind (with_digests_spec hH d) ?_; rintro y ⟨y1, y2⟩
    step as ⟨dv', hdv⟩
    refine ⟨_, rfl, ?_, by dsimp only; omega, by simp [hdv, b3], by simp [hiv, b4], fun i h1 h2 h3 => ?_⟩
    · rw [pts_take_succ _ hk', ← hj, filter_insert_union, filter_insert_union, filter_insert_union]
      rw [show toStep .Deal = .deal from rfl] at g1
      convert g1 using 2
      · unfold DealBad; rw [hz, k1]
      all_goals rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < k.val + 1 by simp [hdv, b3] at h1; omega) with hi | rfl
      · have e1 : dv'.val[i] = dv.val[i]'(by omega) := by simp only [hdv]; rw [List.getElem_append_left]
        have e2 : iv'.val[i] = iv.val[i]'(by omega) := by simp only [hiv]; rw [List.getElem_append_left]
        rw [e1, e2]; exact b5 i (by omega) (by omega) h3
      · have e1 : dv'.val[k.val] = y := by simp only [hdv]; rw [List.getElem_append_right (by omega)]; simp [b3]
        have e2 : iv'.val[k.val] = z := by simp only [hiv]; rw [List.getElem_append_right (by omega)]; simp [b4]
        rw [e1, e2, ← hj, ← k1]
        refine ⟨⟨by rw [y1]; exact d1, by rw [y1]; exact d2, by rw [y1]; exact d3, ?_, by rw [y1]; exact ⟨d4, d5⟩⟩, hz⟩
        rw [y2, show (fun p => H.S.part (octets p)) = H.S.part ∘ octets from rfl, ← List.map_map, d2, List.map_map]
        rfl
  · rintro it it' ⟨g, dv, iv⟩ e ⟨b1, b2, b3, b4, b5⟩
    unfold varve_keys.blame.dealings_loop.body
    simp only [e, bind_tc_ok]
    rw [l] at b1 b2 b3 b4
    exact ⟨_, rfl, b1, b2, b3, b4, b5⟩
  rintro ⟨g, dv, iv⟩ ⟨b1, b2, b3, b4, b5⟩
  rw [List.take_of_length_le le_rfl, pts_numbers hm] at b1
  exact ret ⟨b3, b4, fun k h1 h2 h3 => b5 k h1 h2 h3, b1, b2⟩

omit hH hr h in
theorem chunks_rows (L : List (List F)) (hL : ∀ r ∈ L, r.length = 36) : chunks L.flatten L.length = L := by
  apply List.ext_getElem (by simp [chunks])
  intro k h1 h2
  simp only [chunks, List.getElem_map, List.getElem_range]
  have := Params.chunk_drop (l := L) (g := id) (c := 36) (fun a ha => hL a ha) [] h2
  rw [List.flatMap_id, List.append_nil] at this
  rw [this]; simp only [id]
  exact List.take_left' (hL _ (List.getElem_mem _))

omit hH hr h in
theorem responses_rows (M : Finset F) (i : F) (d : _root_.Seed.Phase.Dealing F (types st)) :
    (responses (st := st) M i d).length = 3 * st.f.val + 1 ∧ ∀ r ∈ responses (st := st) M i d, r.length = 36 := by
  refine ⟨?_, fun r hr => ?_⟩
  · simp [responses, shownAt_length]; ring
  · simp only [responses, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨_, _, _, _, rfl⟩ := hr
    exact List.length_ofFn

/-- Member j's points of dealer i's true dealing, from its part. -/
theorem receive_true (i j : U16) (hi : i.val ∈ numbers (activeOf st m)) (hj : j.val ∈ numbers (activeOf st m)) (hne : i ≠ j)
    (si sj : Key) (x : varve_keys.blame.True) (hx : TrueIs H st γ m (pt i) si x) (dk : Slice U8)
    (hdk : nats dk.val = H.S.kemExpanded (H.S.drawWide sj j.val (nameOf (planOf H st γ m) m) 0 0)) :
    varve_keys.blame.receive fr i j dk x ⦃ r => r.map sharesV =
      ((parts (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i) si (pt j)).bind
        (checked (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i)
          (dealing (planOf H st γ m) (tables H st) (frameOf (planOf H st γ m) m) (pt i) si) (pt j) sj)).map
        (sharesList st #(activeOf st m)) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.many.sizes hr.2.1
  obtain ⟨iA, iv, i1, i2⟩ := party_of h.many a3 hi
  obtain ⟨jA, jv, j1, j2⟩ := party_of h.many a3 hj
  have big := usize_big
  set q := planOf H st γ m
  set d := dealing q (tables H st) (frameOf q m) (pt i) si with hd
  unfold varve_keys.blame.receive
  simp only [deref_eq]
  (try dsimp only); refine spec_bind (sums_model hr h x.dealt.body.slice) ?_; rintro o ho
  rw [slice_val, show nats x.dealt.body.val = octets x.dealt.body from rfl, hx.body, unpackF_packF' (responses_length ..)] at ho
  obtain ⟨sums, rfl, hs⟩ : ∃ sums, o = some sums ∧ Are sums.val (responses (activeOf st m) (pt i) d) := by
    cases o with
    | none => cases ho
    | some sums =>
      refine ⟨sums, rfl, ?_⟩
      have e := Option.some.inj ho
      simp only at e
      rw [← hd, (responses_rows (activeOf st m) (pt i) d).1.symm,
        chunks_rows _ (responses_rows (activeOf st m) (pt i) d).2] at e
      exact e
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  step as ⟨i3, hi3⟩
  have pl : x.dealt.parts.val.length = st.n.val := by simpa [parties_length] using congrArg List.length hx.parts
  step as ⟨pj, hpj⟩
  refine spec_mono (receive_model hH hr h i j hi hj d x.digests.slice sums.slice dk pj.slice sj
    (by rw [slice_val]; exact hx.digests) (by rw [slice_val]; exact hs) hdk) fun r hr' => ?_
  rw [hr', slice_val]
  have cj := castSize j
  have i3v : i3.val = j.val - 1 := by simp [hi3]
  have hp : octets pj = partBytes #(activeOf st m) (parts q (tables H st) (frameOf q m) (pt i) si (pt j)) := by
    have := congrArg (fun l => l[(pt j).val - 1]?) hx.parts
    simp only [List.getElem?_map] at this
    rw [Params.parties_getElem? hr.2.1 ((Params.mem_parties hr.2.1).2 ⟨by omega, by omega⟩), jv,
      List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [hpj]; simp only [i3v]; exact this
  have hJ : Joined H (frameOf q m).active (frameOf q m).joins := by
    obtain ⟨J, hJ, hJ', -⟩ := h.joined
    rw [Option.mem_def] at hJ
    simp only [frameOf, hJ, Option.getD_some]
    rwa [active_planOf]
  have back := (parts_back (γ := γ) (s := si) (w := if m.went then keysWidth (m.squares.getD 0) else width st) hr.2.2.2.1 hr.2.1
    (by rw [show (frameOf q m).active = activeOf st m from active_planOf ..]; exact h.many) hJ
    (show pt j ∈ (frameOf q m).active by rw [show (frameOf q m).active = activeOf st m from active_planOf ..]; exact jA)
    (fun e => hne (pt_inj (by omega) (by omega) e.symm))).2
  rw [show (frameOf q m).active = activeOf st m from active_planOf ..] at back
  have e2 : nats pj.val = partBytes #(activeOf st m) (parts q (tables H st) (frameOf q m) (pt i) si (pt j)) := hp
  have back' : partOf st #(activeOf st m) (fun κ => pt j ∈ shownAt st (activeOf st m) (pt i) κ)
      (partBytes #(activeOf st m) (parts q (tables H st) (frameOf q m) (pt i) si (pt j))) =
      parts q (tables H st) (frameOf q m) (pt i) si (pt j) := back
  rw [e2, back']
end

end Refine.Seed.Batch.Proof
