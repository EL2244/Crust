import Refine.Yedoma.Proof.Import.Strings
/-! # The owner's split -/
noncomputable section
namespace Refine.Yedoma.Import
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical ControlFlow
open Refine.SeedEngine (Matches Words64 Tape manyBelowQ manyBelowP pack digest oracle)
open Refine.Mldsa (Gives read)
open Common (Bytes q)
open Fips204 (Rq ml65 real skDecode modq)
open Refine.Mldsa (vq AllRed IsSecret)
open Refine.SeedEngine.Proof

theorem vectors_eq (G : Group) {n slots all r j} (h : HoldAll n slots all r) (hj : j < n) :
    (List.range r.length).flatMap (fun i => pack (if i = 0 then 23 else 10) (nats ((r[i]!).val[j]!).val)) = (share G all j).vectors := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h1, List.range_succ_eq_map, List.flatMap_cons, if_pos rfl, h3.2 j hj, List.flatMap_map, Share.vectors, share, List.flatMap_map]
  refine congrArg₂ (· ++ ·) (by rw [modulus, if_neg Bool.false_ne_true, Nat.add_zero]) ?_
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten ?_
  refine List.ext_getElem (by simp [h2]) fun s a b => ?_
  have hs : s < slots := by simpa using a
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.succ_eq_add_one, Nat.zero_add]
  rw [if_neg (by omega), (h4 s hs).2 j hj, getElem!_pos _ s (by omega)]
  rfl

theorem string_spec (W : Words64) (g : key.Group) (hg : GroupSound g) (hv : (Profile.of g.profile).Valid) (id : Tag)
    (r : Slice (alloc.vec.Vec (alloc.vec.Vec U32))) (j : Usize) {n slots all} (h : HoldAll n slots all r.val) (hj : j.val < n)
    (hs : slots ≤ 32) : yedoma.import.string g id r j ⦃ b =>
      bytes b.val.val = SeedEngine.ended "yedoma/string" ((Group.of g).bytes ++ le 1 j.val ++ bytes id.val ++ (share (Group.of g) all j.val).vectors) ⦄ := by
  have big := Put.usize_max W
  have sl : g.profile.slots.val ≤ 11 := hv.slots.2.2
  unfold yedoma.import.string
  step with group_bytes_spec as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step with vector_bytes_spec _ hv as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, lift]
  step with (Proof.onGroups W).2.1 g hg as ⟨v2, h2⟩
  have l2 : v2.val.length = 4584 := by rw [← bytes_length, h2, sound_len hg]
  step with extend_spec (alloc.vec.Vec.with_capacity _ i3) v2.deref (by simp [l2]; omega) as ⟨v3, h3⟩
  have l3 : v3.val.length = 4584 := by simp [h3, l2]
  step as ⟨v5, h5⟩
  have l5 : v5.val.length = 4585 := by simp [h5, l3]
  step with extend_spec v5 id.to_slice (by simp [l5]; omega) as ⟨v7, h7⟩
  have e7 : bytes v7.val = (Group.of g).bytes ++ le 1 j.val ++ bytes id.val := by
    rw [h7, h5, h3, ← h2]
    simp only [bytes_append, with_capacity_val, deref_val, to_slice_val, List.nil_append, bytes_cons, bytes_nil, byte_cast,
      show le 1 j.val = [Fin.ofNat 256 j.val] from (le_succ 0 _).trans rfl]
  have l7 : v7.val.length = 4649 := by simp [h7, l5]
  rw [← e7, ← vectors_eq _ h hj]
  have cell (k : ℕ) (hk : k < slots + 1) : j.val < (r.val[k]!).val.length ∧ ((r.val[k]!).val[j.val]!).val.length = 2816 ∧
      ∀ x ∈ ((r.val[k]!).val[j.val]!).val, x.val < 2 ^ (if k = 0 then 23 else 10) := by
    have one {short slot rows o} (H : Holds short n slot rows o) : j.val < o.length ∧ (o[j.val]!).val.length = 2816 ∧
        ∀ x ∈ (o[j.val]!).val, x.val < modulus short :=
      ⟨H.1 ▸ hj, by rw [← nats_length, H.2 _ hj, points_length], fun x hx =>
        points_lt short _ _ _ (by rw [← H.2 _ hj]; exact List.mem_map_of_mem hx)⟩
    cases k with
    | zero => obtain ⟨a, b, c⟩ := one h.2.2.1; exact ⟨a, b, fun x hx => (c x hx).trans (by decide)⟩
    | succ k => obtain ⟨a, b, c⟩ := one (h.2.2.2 k (by omega)); exact ⟨a, b, fun x hx => (c x hx).trans (by simp [modulus])⟩
  refine spec_bind (Pₘ := fun b : zeroize.Zeroizing (alloc.vec.Vec U8) => b.val.val.length ≤ 4649 + 8096 * r.val.length ∧ bytes b.val.val = bytes v7.val ++
    (List.range r.val.length).flatMap fun i => pack (if i = 0 then 23 else 10) (nats ((r.val[i]!).val[j.val]!).val)) ?_ fun b ⟨b1, b2⟩ => by
      have := h.1
      step with end_spec "yedoma/string" (by constructor <;> decide) b.val (by omega) as ⟨z, hz⟩
      rw [hz, b2]
  unfold yedoma.import.string_loop
  refine index_loop _ (fun k (b : zeroize.Zeroizing (alloc.vec.Vec U8)) => b.val.val.length ≤ 4649 + 8096 * k ∧ bytes b.val.val =
    bytes v7.val ++ (List.range k).flatMap fun i => pack (if i = 0 then 23 else 10) (nats ((r.val[i]!).val[j.val]!).val)) _ _ _ _
    (by simp) ⟨by simp [l7], by simp⟩ ?_ ?_
  · rintro k it it' b hk e ⟨b1, b2⟩
    have hk : k.val < r.val.length := by simpa using hk
    have lr := h.1
    obtain ⟨c1, c2, c3⟩ := cell k.val (by omega)
    simp only [yedoma.import.string_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨v1, g1⟩
    obtain rfl : v1 = r.val[k.val]! := by rw [g1, getElem!_pos]
    step as ⟨w, g2⟩
    obtain rfl : w = (r.val[k.val]!).val[j.val]! := g2.trans (getElem!_pos (r.val[k.val]!).val j.val c1).symm
    have fin (bits : Usize) (hb : bits.val = if k.val = 0 then 23 else 10) :
        (do let v3 ← seed_engine.wire.put_values b.val (alloc.vec.Vec.deref (r.val[k.val]!).val[j.val]!) bits
            ok (cont (it', (⟨v3⟩ : zeroize.Zeroizing (alloc.vec.Vec U8))) : ControlFlow _ (zeroize.Zeroizing (alloc.vec.Vec U8))))
          ⦃ x => ∃ s', x = cont (it', s') ∧ s'.val.val.length ≤ 4649 + 8096 * (k.val + 1) ∧ bytes s'.val.val = bytes v7.val ++
            (List.range (k.val + 1)).flatMap fun i => pack (if i = 0 then 23 else 10) (nats ((r.val[i]!).val[j.val]!).val) ⦄ := by
      have b23 : bits.val ≤ 23 := by rw [hb]; split <;> omega
      refine spec_bind (put_values_spec W _ _ bits (by omega) (by rw [deref_val, c2]; omega) (by omega) (by rw [deref_val, hb]; exact c3))
        fun v3 h3 => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · have := congrArg List.length h3
        rw [List.length_append, pack_length, bytes_length, bytes_length, nats_length, deref_val, c2] at this
        show v3.val.length ≤ _
        omega
      · show bytes v3.val = _
        rw [h3, b2, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, deref_val, hb]
    split <;> rename_i c
    · exact fin _ (by rw [c]; rfl)
    · exact fin _ (if_neg fun h => c (UScalar.eq_of_val_eq h)).symm
  · rintro it it' b e b2
    simp only [yedoma.import.string_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, b2⟩

theorem checked_profile {p holders sk G} (h : checked p holders sk = .ok G) : G.profile = p ∧ G.holders = holders ∧ G.Expands ∧
    G.rho = (skDecode ml65 sk).rho ∧ Residues q 1536 G.t := by
  unfold checked at h
  dsimp only at h
  split at h
  · rename_i c
    cases h
    exact ⟨rfl, rfl, c.2.2.1, rfl, listed_residues _⟩
  · cases h

theorem split_spec (W : Words64) (c : profile.Profile) (link : Slice U8) (terms kems) (setup : Tag) (kept : Slice U8) (fresh : Tag) (few : FewKeys kems) :
    Tells (yedoma.import.split c terms (kems, link, setup) kept fresh)
      (splitKept (.of c) terms (owned kems.val) (keyName (bytes link.val)) setup (bytes kept.val) (bytes fresh.val))
      (Matches fun a l => a.val.map (bytes ·.val.val) = l) := by
  intro out e
  have big := usize_big
  have refuse (no : ¬ ((Profile.of c).Valid ∧ (Profile.of c).Fits terms ∧ Serve terms (owned kems.val))) : out = .error .Order := by
    unfold splitKept split at e
    rw [if_neg no] at e
    by_cases v : (Profile.of c).Valid
    · rw [if_neg (not_not.2 v), if_pos fun h => no ⟨v, h⟩, ite_self] at e; exact (Option.some.inj e).symm
    · rw [if_pos v, ite_self] at e; exact (Option.some.inj e).symm
  unfold yedoma.import.split
  simp only [uncurry_apply_pair, named_eq, bind_tc_ok]
  generalize keyName _ = owner at *
  step with valid_spec as ⟨b, hb⟩
  split
  swap
  · rw [refuse fun h => ‹¬ b = true› (hb.2 h.1)]; exact (spec_ok _).2 rfl
  have hv := hb.1 ‹_›
  simp only [lists_eq W terms few, bind_tc_ok, decide_eq_true_eq]
  step with profile_fits_spec W c terms as ⟨b1, hb1⟩
  split
  swap
  · rw [refuse fun h => ‹¬ b1 = true› (hb1.2 h.2.1)]; exact (spec_ok _).2 rfl
  split
  swap
  · rw [refuse fun h => ‹¬ Serve _ _› h.2.2]; exact (spec_ok _).2 rfl
  have fit : (Profile.of c).Fits terms ∧ Serve terms (owned kems.val) := ⟨hb1.1 ‹_›, ‹_›⟩
  clear refuse
  refine whole_cut _ (by constructor <;> decide) kept _ _ _ (fun x => ?_) fun len sk x _ hu => ?_
  · rw [splitKept, if_neg x, if_pos ⟨hv, fit⟩] at e
    cases e; exact (spec_ok _).2 rfl
  rw [splitKept, if_pos x, ← hu] at e
  clear x hu
  unfold split stream short long at e
  rw [if_neg (not_not.2 hv), if_neg (not_not.2 fit), bytes_length] at e
  step with Mldsa.sk_len_spec as ⟨n, en⟩
  have en : n.val = 4032 := en
  split
  · rw [if_pos (by scalar_tac)] at e
    cases e; exact (spec_ok _).2 rfl
  have hl : sk.val.length = 4032 := by scalar_tac
  rw [if_neg (not_not.2 hl)] at e
  step with Mldsa.sk_decode_spec .MlDsa65 sk hl.ge as ⟨x, hx⟩
  refine spec_bind (checked_spec W c terms.holders x _ hx) fun r hr => ?_
  have cp := @checked_profile (.of c) terms.holders (bytes sk.val)
  generalize checked _ _ _ = D at hr e cp
  match r, D, hr with
  | .Err _, .error _, rfl =>
    cases e
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]; rfl
  | .Ok g, .ok G, ⟨hg, small⟩ =>
    obtain rfl := hg.2
    have gp : g.profile = c := Profile.of_inj (cp rfl).1
    obtain ⟨all, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨-, -, -, r1, q1, r2, q2, -⟩ := hx
    have eL : listed (modq (skDecode ml65 (bytes sk.val)).s1) ++ listed (modq (skDecode ml65 (bytes sk.val)).s2) = longOf x := by
      rw [longOf]; exact (congrArg₂ (fun a b => listed a ++ listed b) q1 q2).symm
    rw [eL, show (fun x : ℕ => (Fips204.modpm x q : ZMod 1021).val) = shortOf from rfl] at e1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, ct.open, Array.to_slice_mut, uncurry_apply_pair]
    step with (Proof.onGroups W).2.1 g hg.1 as ⟨v, ev⟩
    step with oracle_spec "yedoma/split" _ (by constructor <;> decide) as ⟨st, hst⟩
    have ej : SeedEngine.joined (Array.make 5#usize [fresh.to_slice, owner.to_slice, setup.to_slice, v.deref, sk]).to_slice =
        bytes fresh.val ++ bytes owner.val ++ bytes setup.val ++ (Group.of g).bytes ++ bytes sk.val := by simp [SeedEngine.joined, Rust.parts, ev]
    rw [ej] at hst
    generalize oracle _ _ = t at hst e1 ⊢
    step with squeeze_array st _ hst as ⟨st', y, y1, y2⟩
    generalize Array.from_slice _ y = id at y1 ⊢
    step with kid_spec W owner setup id.to_slice g hg.1 as ⟨k, hk⟩
    step with coefficients_spec x r1 r2 small as ⟨a, a', ha, ha'⟩
    have sz := hv.sizes
    have sl := hv.slots
    have n31 : c.n.val ≤ 31 := sz.2.2.2.2.2
    refine spec_bind (vectors_spec (all := all) a.deref a'.deref c n31 (sz.2.1.trans (by decide)) (sl.2.2.trans (by decide))
      (by rw [deref_val, ha]; exact long_residues x) (by rw [deref_val, ha']; exact short_residues x) y2
      (by rw [deref_val, deref_val, ha, ha']; exact e1)) fun ⟨pts, _⟩ hp => ?_
    simp only [uncurry_apply_pair]
    have hp : HoldAll c.n.val c.slots.val all pts.deref.val := by rw [deref_val]; exact hp
    let g' : key.Group := { g with kid := k }
    have s' : GroupSound g' := ⟨hg.1.parts, hg.1.key, hg.1.matrix⟩
    have eg : Group.of g' = { Group.of g with kid := kid owner setup (read t 0 64) (Group.of g) } := by
      rw [← show bytes id.val = read t 0 64 from y1, ← to_slice_val id, ← hk]; rfl
    have key : yedoma.import.split_loop ⟨0#usize, c.n⟩ g.profile g.holders k g.pk g.tr g.a g.t id pts (alloc.vec.Vec.with_capacity _ c.n) ⦃ o =>
        o.val.map (bytes ·.val.val) = (List.range c.n.val).map fun j =>
          SeedEngine.ended "yedoma/string" ((Group.of g').bytes ++ le 1 j ++ read t 0 64 ++ (share (Group.of g') all j).vectors) ⦄ := by
      unfold yedoma.import.split_loop
      refine index_loop _ (fun m (o : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) => o.val.map (bytes ·.val.val) =
        (List.range m).map fun j => SeedEngine.ended "yedoma/string"
          ((Group.of g').bytes ++ le 1 j ++ read t 0 64 ++ (share (Group.of g') all j).vectors)) _ _ _ _
        (by simp) rfl ?_ ?_
      · rintro j it it' o hj en ho
        simp only [yedoma.import.split_loop.body, en, bind_tc_ok, uncurry_apply_pair]
        refine spec_bind (string_spec W g' s' (gp ▸ hv) id _ j hp hj (sl.2.2.trans (by decide))) fun z hz => ?_
        have lo : o.val.length = j.val := by simpa using congrArg List.length ho
        step as ⟨o', ho'⟩
        refine ⟨_, rfl, ?_⟩
        rw [ho', List.map_append, ho, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hz, y1]
      · rintro it it' o en ho
        simp only [yedoma.import.split_loop.body, en, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, ho⟩
    refine spec_bind key fun o ho => spec_bind (wipes32 _) fun _ _ => spec_bind (wipes32 _) fun _ _ =>
      spec_bind (wipes _ (wipes _ wipes32) _) fun _ _ => (spec_ok _).2 ?_
    rw [eg] at ho
    exact ho

end Refine.Yedoma.Import
