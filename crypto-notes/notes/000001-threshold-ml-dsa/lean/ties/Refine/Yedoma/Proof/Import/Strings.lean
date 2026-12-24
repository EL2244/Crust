import Refine.Yedoma.Proof.Import.Checked
/-! # Coefficients, the name of the key, strings, and what a holder takes -/
noncomputable section
namespace Refine.Yedoma.Import
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical ControlFlow
open Refine.SeedEngine (Matches Words64 Tape manyBelowQ manyBelowP pack digest oracle)
open Refine.Mldsa (Gives read)
open Common (Bytes q)
open Fips204 (Rq ml65 real skDecode modq)
open Refine.Mldsa (vq AllRed IsSecret)
open Refine.SeedEngine.Proof

/-- The coefficients of the key modulo q and modulo p. -/
def longOf (x : mldsa.encode.SecretParts) : List ℕ := listed (vq x.s1.val 5) ++ listed (vq x.s2.val 6)
def shortOf (a : ℕ) : ℕ := (Fips204.modpm a q : ZMod 1021).val

theorem short_eq {a : ℕ} (_ : a < q) (s : (Fips204.modpm a q).natAbs ≤ 4) : (a + 4) % q < 1021 ∧ ((a + 4) % q + 1021 - 4) % 1021 = shortOf a := by
  have := ZMod.val_intCast (n := 1021) (Fips204.modpm a q)
  unfold shortOf
  simp only [Fips204.modpm, Common.modpm, q] at *
  split_ifs at * <;> omega
theorem cell {N : Usize} (v : Array Mldsa.Poly N) (n : ℕ) (h : AllRed v.val n) (s : Fips204.norm (Fips204.centre (vq v.val n)) ≤ 4) {i : ℕ}
    (hi : i < 256 * n) : let a := ((v.val[i / 256]!).val[i % 256]!).val
    (listed (vq v.val n))[i]! = a ∧ a < q ∧ (Fips204.modpm a q).natAbs ≤ 4 := by
  have l := h.2 (i / 256) (by omega) (i % 256) (Nat.mod_lt _ (by decide))
  have e : ((vq v.val n)[i / 256]'(by omega))[i % 256]'(Nat.mod_lt _ (by decide)) = (((v.val[i / 256]!).val[i % 256]!).val : ZMod q) := by
    rw [Mldsa.vq_getElem, Mldsa.rq, Vector.getElem_ofFn]
  have b := (Fips204.norm_le _ _).1 s ⟨i / 256, by omega⟩ ⟨i % 256, Nat.mod_lt _ (by decide)⟩
  simp only [Fips204.centre, Fin.getElem_fin, Vector.getElem_map, e, ZMod.val_natCast, Nat.mod_eq_of_lt l] at b
  exact ⟨by rw [listed_get _ hi, e, ZMod.val_natCast, Nat.mod_eq_of_lt l], l, b⟩
theorem long_residues (x) : Residues q 2816 (longOf x) := by
  have a := listed_residues (vq x.s1.val 5)
  have b := listed_residues (vq x.s2.val 6)
  exact ⟨by rw [longOf, List.length_append, a.1, b.1], fun y hy => (List.mem_append.1 hy).elim (a.2 y) (b.2 y)⟩
theorem short_residues (x) : Residues 1021 2816 ((longOf x).map shortOf) :=
  ⟨by rw [List.length_map, (long_residues x).1], fun y hy => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; exact ZMod.val_lt _⟩

theorem push_pair (v w : alloc.vec.Vec U32) (i : Usize) (a : U32) (L : List ℕ) (hi : i.val < L.length) (hL : L.length = 2816)
    (hv : nats v.val = L.take i.val) (hw : nats w.val = (L.take i.val).map shortOf) (ha : L[i.val]! = a.val) (h : a.val < q)
    (s : (Fips204.modpm a.val q).natAbs ≤ 4) {β} (k : alloc.vec.Vec U32 → alloc.vec.Vec U32 → Result β) (post : β → Prop)
    (hk : ∀ v' w', nats v'.val = L.take (i.val + 1) → nats w'.val = (L.take (i.val + 1)).map shortOf → k v' w' ⦃ post ⦄) :
    (do let v1 ← alloc.vec.Vec.push v a
        let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v1 i
        let i5 ← mldsa.ring.add i4 4#u32
        let i6 ← seed_engine.fp.sub i5 4#u32
        let w1 ← alloc.vec.Vec.push w i6
        k v1 w1) ⦃ post ⦄ := by
  have big := usize_big
  have lv : v.val.length = i.val := by rw [← nats_length, hv, List.length_take]; omega
  have lw : w.val.length = i.val := by rw [← nats_length, hw, List.length_map, List.length_take]; omega
  have e : L.take (i.val + 1) = L.take i.val ++ [a.val] := by rw [List.take_succ_eq_append_getElem hi, ← ha, getElem!_pos L _ hi]
  step as ⟨v1, e1⟩
  step as ⟨b, eb⟩
  obtain rfl : b = a := by rw [eb]; simp [e1, lv]
  refine spec_bind (Mldsa.add_spec b 4#u32 h (by decide)) fun c ⟨c1, c2⟩ => ?_
  have ec : c.val = (b.val + 4) % q := by
    have : (c.val : ZMod q) = ((b.val + 4 : ℕ) : ZMod q) := by push_cast; exact c2
    rw [← Nat.mod_eq_of_lt c1]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  obtain ⟨s1, s2⟩ := short_eq h s
  refine spec_bind (fp_sub_spec c 4#u32 (by omega) (by decide)) fun d ed => ?_
  step as ⟨w1, e2⟩
  refine hk _ _ (by rw [e1, nats_append, hv, e]; rfl) ?_
  rw [e2, nats_append, hw, e, List.map_append, List.map_singleton, ← s2, ← ec]
  exact congrArg (_ ++ [·]) ed

theorem coefficients_spec (x : mldsa.encode.SecretParts) (r1 : AllRed x.s1.val 5) (r2 : AllRed x.s2.val 6) (s : Small x) :
    yedoma.import.coefficients x ⦃ a b => nats a.val = longOf x ∧ nats b.val = (longOf x).map shortOf ⦄ := by
  have hL := (long_residues x).1
  have l1 := (listed_residues (vq x.s1.val 5)).1
  unfold yedoma.import.coefficients yedoma.import.coefficients_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U32 × alloc.vec.Vec U32) => nats y.1.val = (longOf x).take k ∧
    nats y.2.val = ((longOf x).take k).map shortOf) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨v, w⟩ hi e ⟨h1, h2⟩
    rw [key_val] at hi
    simp only [yedoma.import.coefficients_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · have c : i.val < 1280 := by scalar_tac
      obtain ⟨c1, c2, c3⟩ := cell x.s1 5 r1 s.1 c
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with Mldsa.read_spec as ⟨a, ea⟩
      step with Mldsa.read_spec as ⟨y, ey⟩
      rw [← e1, ← e2, ← ea, ← ey] at c1 c2 c3
      exact push_pair v w i y _ (by omega) hL h1 h2 (by rw [longOf, List.getElem!_append_left _ _ _ (by omega), c1]) c2 c3 _ _
        fun v' w' a b => (spec_ok _).2 ⟨_, rfl, a, b⟩
    · have c : 1280 ≤ i.val := by scalar_tac
      obtain ⟨c1, c2, c3⟩ := cell x.s2 6 r2 s.2 (i := i.val - 1280) (by omega)
      step as ⟨i1, e1⟩
      step as ⟨i1', e1', _⟩
      step as ⟨i2, e2⟩
      step with Mldsa.read_spec as ⟨a, ea⟩
      step with Mldsa.read_spec as ⟨y, ey⟩
      rw [show (i.val - 1280) / 256 = i1'.val by omega, show (i.val - 1280) % 256 = i2.val by omega, ← ea, ← ey] at c1 c2 c3
      exact push_pair v w i y _ (by omega) hL h1 h2 (by rw [longOf, List.getElem!_append_right _ _ _ (by omega), l1, c1]) c2 c3 _ _
        fun v' w' a b => (spec_ok _).2 ⟨_, rfl, a, b⟩
  · rintro it it' ⟨v, w⟩ e ⟨h1, h2⟩
    simp only [yedoma.import.coefficients_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [key_val, List.take_of_length_le hL.le] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

theorem bytes_len {G : Group} (h1 : G.rho.length = 32) (h2 : G.t.length = 1536) : G.bytes.length = 4584 := by
  simp [Group.bytes, Profile.bytes, pack, h1, h2]
theorem sound_len {g} (h : GroupSound g) : (Group.of g).bytes.length = 4584 := bytes_len h.parts.1 h.parts.2.1.1

theorem kid_spec (W : Words64) (owner setup : Tag) (id : Slice U8) (g : key.Group) (h : GroupSound g) :
    yedoma.import.kid owner setup id g ⦃ r => r = kid owner setup (bytes id.val) (Group.of g) ⦄ := by
  unfold yedoma.import.kid
  step with (Proof.onGroups W).2.1 g h as ⟨b, hb⟩
  have lb : b.val.length = 4584 := by rw [← bytes_length, hb, sound_len h]
  step as ⟨s, back, hs, ls, hback⟩
  step as ⟨s1, ls1, hs1⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide)) fun r e => ?_
  rw [← tag_bytes r, e, kid]
  have z : bytes (back s1).val = ({ Group.of g with kid := tagOf [] } : Group).bytes := by
    have c : (back s1).val = b.val.take 72 ++ List.replicate 64 0#u8 ++ b.val.drop 136 := by
      have l64 : s.length = 64 := ls
      rw [hback, hs1, l64]
      have e : (b.setSlice! 72 (List.replicate 64 0#u8)).val = b.val.setSlice! 72 (List.replicate 64 0#u8) := by
        simp only [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val, Slice.from_val]
      rw [e]
      simp only [List.setSlice!, List.length_replicate, lb]
      rw [List.take_of_length_le (l := List.replicate 64 0#u8) (by simp)]
      rfl
    have l1 : ((Group.of g).profile.bytes ++ bytes (Group.of g).holders.val).length = 72 := by simp [Profile.bytes]
    have l2 : ((Group.of g).profile.bytes ++ bytes (Group.of g).holders.val ++ bytes (Group.of g).kid.val).length = 136 := by
      simp [Profile.bytes]
    rw [c, bytes_append, bytes_append, bytes_take, bytes_drop, hb, Group.bytes, Group.bytes, tag_nil,
      List.append_assoc _ (Group.of g).rho, List.drop_left' l2, List.append_assoc _ (bytes (Group.of g).kid.val), List.take_left' l1,
      List.append_assoc _ (Group.of g).rho]
    rfl
  simp [SeedEngine.joined, Rust.parts, z]

theorem vec_eq (v : alloc.vec.Vec U8) (s : Slice U8) : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 v s =
    ok (decide (v.val = s.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful _ fun x y => by simp]
  · rename_i hl
    rw [decide_eq_false fun e => hl (by rw [e])]

theorem listed_spec (l : Slice Tag) (x : Tag) : yedoma.import.listed l x ⦃ b => (b = true ↔ x ∈ l.val) ⦄ := by
  unfold yedoma.import.listed yedoma.import.listed_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ x ∈ l.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' b hi e hb
    have hi : i.val < l.val.length := by simpa using hi
    simp only [yedoma.import.listed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    simp only [array_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, ← hb, ← ha, Bool.or_eq_true, decide_eq_true_eq, eq_comm (a := a)]
  · rintro it it' b e hb
    simp only [yedoma.import.listed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hb⟩

theorem take_spec (W : Words64) (c : profile.Profile) (link : Slice U8) (stored : Slice Tag) (ks : seed_engine.keys.Keys) (dealer kems)
    (pk b : Slice U8) (fit : SeedEngine.Either ks ∨ ks.tag.digest.val ≠ []) (few : FewKeys kems) :
    yedoma.import.take c (link, stored) (ks, dealer, kems) pk b ⦃ r =>
      Matches IsShare r (take (.of c) (keyName (bytes link.val)) stored.val ks (keyBytes dealer) (owned kems.val) (bytes pk.val) (bytes b.val)) ⦄ := by
  have big := usize_big
  obtain ⟨n, en, hn⟩ := spec_imp_exists group_bytes_spec
  unfold yedoma.import.take take
  simp only [uncurry_apply_pair, named_eq, bind_tc_ok]
  generalize keyName _ = owner
  refine whole_cut _ (by constructor <;> decide) b _ _ _ (fun c => by rw [if_neg c]; exact (spec_ok _).2 rfl) fun len u c hlen hu => ?_
  rw [if_pos c, ← hu]
  clear hu c b
  rename' u => b
  unfold taken
  simp only [en, bind_tc_ok, uncurry_apply_pair, ct.open_slice, bytes_length]
  step as ⟨i2, e2⟩
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  have hl : 4649 ≤ b.val.length := by scalar_tac
  rw [if_neg (by omega)]
  step as ⟨i4, e4⟩
  step as ⟨s0, _, _⟩
  step as ⟨s, hs, ls⟩
  have eb : bytes s.val = (bytes b.val).take 4584 := by rw [hs, hn, ← bytes_take]; simp [List.slice]
  refine spec_bind ((Proof.onGroups W).2.2.1 s) fun r hr => ?_
  rw [eb] at hr
  generalize Group.decode _ = D at hr ⊢
  match r, D, hr with
  | .Err e, .error _, rfl =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]; rfl
  | .Ok g, .ok G, ⟨hg, f⟩ =>
    obtain rfl := hg.2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, array_eq, array_ne, vec_eq, lift]
    step as ⟨i7, e7⟩
    step as ⟨i9, e9⟩
    step as ⟨id, hid, lid⟩
    have hid : bytes id.val = ((bytes b.val).drop 4585).take 64 := by
      rw [hid, show i7.val = 4585 by omega, show i9.val = 4649 by omega, List.slice, bytes_take, bytes_drop]
    step with profile_eq_spec as ⟨p, hp⟩
    step with profile_fits_spec W as ⟨w, hw⟩
    step as ⟨y, hy⟩
    have hy : (UScalar.cast .Usize y).val = ((bytes b.val)[4584]!).val := by
      rw [getElem!_pos _ _ (by simp; omega), hy]; simp [hn, bytes]
    simp only [recorded_eq W ks dealer few, array_eq, profile_sealed, sealed_eq, family_eq, family_empty, bind_tc_ok]
    step with kid_spec W owner ks.name id g hg.1 as ⟨k, hk⟩
    rw [hid] at hk
    generalize Recorded ks _ _ = R
    have iff : (((¬ ((p && decide (g.holders = ks.terms.holders)) && decide (g.pk.val = pk.val))) ||
        (¬ ((((w && (UScalar.cast .Usize y = ks.me)) && decide R) && decide (ks.tag.digest.val = [])) &&
          decide (decide (Profile.of c).Sealed = ks.«seal».isSome)))) ||
        decide (g.kid ≠ k)) = true ↔
        ¬ ((Group.of g).profile = .of c ∧ (Group.of g).holders = ks.terms.holders ∧ (Group.of g).pk = bytes pk.val ∧
          (Profile.of c).Fits ks.terms ∧ ((bytes b.val)[4584]!).val = ks.me.val ∧ R ∧
          (Profile.of c).Kind ks ∧ ks.tag.digest.val = [] ∧
          (Group.of g).kid = kid owner ks.name (((bytes b.val).drop 4585).take 64) (Group.of g)) := by
      rw [← hk, ← hy, ← hg.1.key.1, bytes_inj, ← UScalar.eq_equiv, ← hw, ← kind_iff]
      have : (Group.of g).profile = .of c ↔ p = true := hp.symm
      rw [this]
      simp only [Group.of]
      generalize UScalar.cast .Usize y = z
      clear * -
      cases p <;> cases w <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] <;> tauto
    rw [show ∀ (G : Group) (f : Group → Except seed_engine.Abort Share), Except.ok G >>= f = f G from fun _ _ => rfl]
    split
    · rw [if_neg (iff.1 ‹_›)]; exact (spec_ok _).2 rfl
    have pass := not_not.1 (mt iff.2 ‹_›)
    replace fit := fit.resolve_right (not_not.2 pass.2.2.2.2.2.2.2.1)
    rw [if_pos pass]
    clear pass iff
    step with listed_spec as ⟨u, hu⟩
    split
    · rw [if_pos (show (Group.of g).kid ∈ _ from hu.1 ‹_›)]; exact (spec_ok _).2 rfl
    rw [if_neg (show ¬ (Group.of g).kid ∈ _ from fun h => ‹¬ u = true› (hu.2 h))]
    step as ⟨i14, e14⟩
    step as ⟨v, hv, lv⟩
    rw [← bytes_drop, ← show i14.val = 4649 by omega, ← hv]
    refine spec_bind (of_vectors_spec W g _ hg f ks.me v) fun r hr => ?_
    generalize Share.ofVectors _ _ _ = D at hr ⊢
    match r, D, hr with
    | .Err e, .error _, rfl =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]; rfl
    | .Ok x, .ok _, ⟨sound, rfl, fx⟩ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Array.to_slice_mut, lift, uncurry_apply_pair]
      step with SeedEngine.Proof.Sealed.delta_spec W fit.fit.by fit.marks.1 as ⟨z, hz⟩
      step as ⟨a, ha⟩
      step with full_index a as ⟨s1, hs1⟩
      step with bind_spec W ⟨sound, rfl, fx⟩ (.Dealt owner) s1 as ⟨y, hy⟩
      rw [hs1, ha, hz] at hy
      exact hy

end Refine.Yedoma.Import
