import Refine.Serac.Proof.Profile.Facts
import Refine.NunatakCores.Proof.Cores
/-! # The calls on profiles -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open Refine.NunatakCores (block chain lines Serves deg Wide Cores wideChain)
open Refine.NunatakCores.Proof (mem_listed listed_length)
open Refine.SeedEngine.Batch (listed)
variable {p : Profile} {S : ℕ}
open Refine.SeedEngine.Batch.Proof (members_spec)
open Refine.NunatakCores.Proof (members_or members_one members_zero members_eq_empty members_diff listed_diff to_u8)

theorem kindEq_eq (a b : Kind) : profile.Kind.Insts.CoreCmpPartialEqKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [profile.Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, profile.Kind.read_discriminant]
@[step] theorem kindEq_spec (a b : Kind) : profile.Kind.Insts.CoreCmpPartialEqKind.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  simp [kindEq_eq]
theorem profileEq_eq (a b : Profile) : profile.Profile.Insts.CoreCmpPartialEqProfile.eq a b = ok (decide (a = b)) := by
  cases a; cases b
  simp only [profile.Profile.Insts.CoreCmpPartialEqProfile.eq, kindEq_eq, NunatakCores.Proof.profileEq_eq, bind_tc_ok, decide_eq_true_eq,
    Profile.mk.injEq]
  split_ifs <;> simp [*]
@[step] theorem profileEq_spec (a b : Profile) : profile.Profile.Insts.CoreCmpPartialEqProfile.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  simp [profileEq_eq]
@[step] theorem profileClone_spec (a : Profile) : profile.Profile.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  simp [profile.Profile.Insts.CoreCloneClone.clone]

theorem cores_eq (n f s a b c d : Usize) : nunatak_cores.profile.Profile.cores n f s (Array.make 4#usize [a, b, c, d]) =
    ok ⟨.Coarse, n, f, s, 0#usize, a, b, c, Array.repeat 4#usize 0#usize, d, 0#usize, false⟩ := by
  obtain ⟨⟨_, _, _, _, x, _, _, _, m, _, y, _⟩, e, rfl, rfl, rfl, rfl, h, hx, hm, hy, ⟨⟩⟩ :=
    spec_imp_exists (NunatakCores.Proof.makesCores_holds n f s (Array.make 4#usize [a, b, c, d]))
  obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa [Array.make] using h
  obtain rfl : x = 0#usize := UScalar.eq_of_val_eq hx
  obtain rfl : y = 0#usize := UScalar.eq_of_val_eq hy
  obtain rfl : m = Array.repeat 4#usize 0#usize := Aeneas.Std.Array.ext _ _ 
    (List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) (hm.trans (by simp [Array.repeat, List.replicate])))
  exact e
/-- What row must give: a row with these numbers, or none if there is no such row. -/
def Finds (t n g s : Usize) : Option Profile → Prop
  | some p => Row p ∧ T p = t.val ∧ N p = n.val ∧ f p = g.val ∧ p.cores.stages = s ∧ p.sealed = false
  | none => table t.val n.val g.val = none ∨ ¬ (1 ≤ s.val ∧ s.val ≤ 3)
theorem row_finds (t n g s : Usize) : Profile.row t n g s ⦃ Finds t n g s ⦄ := by
  unfold Profile.row
  split <;> (try split) <;> (try split)
  all_goals first
    | (rw [spec_ok]; left; unfold table; split <;> simp_all)
    | skip
  all_goals
    simp only [core.ops.range.RangeInclusive.new, bind_tc_ok, contains_usize]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    simp [Array.make] at ha hb hc hd he
    subst ha hb hc hd he
    split
    · rename_i hs
      replace hs : 1 ≤ s.val ∧ s.val ≤ 3 := by simpa using hs
      step as ⟨m, hm⟩
      rw [cores_eq, bind_tc_ok]
      step as ⟨i, hi⟩
      split
      · first
        | (exfalso; scalar_tac)
        | exact spec_ok _ |>.2 ⟨⟨by simp [T, N, f, slots, kept, table, hm], hs, by simp [T, f], by simp [nats, Array.repeat, List.replicate], rfl⟩,
            by simp [T, *], by simp [N, *], by simp [f, *], rfl, rfl⟩
      · first
        | (exfalso; scalar_tac)
        | exact spec_ok _ |>.2 ⟨⟨by simp [T, N, f, slots, kept, table, hm], hs, by simp [T, f], by simp [nats, Array.repeat, List.replicate], rfl⟩,
            by simp [T, *], by simp [N, *], by simp [f, *], rfl, rfl⟩
    · rename_i hs
      exact spec_ok _ |>.2 (.inr (by simpa using hs))
@[step] theorem row_spec (_ : Words64) (t n g s : Usize) :
    Profile.row t n g s ⦃ r => ∀ p, r = some p ↔ Row p ∧ p.t = t ∧ p.cores.n = n ∧ p.cores.f = g ∧ p.cores.stages = s ∧ p.sealed = false ⦄ := by
  refine spec_mono (row_finds t n g s) fun r hr p => ?_
  cases r with
  | none =>
    refine ⟨nofun, ?_⟩
    rintro ⟨h, rfl, rfl, rfl, rfl, -⟩
    rcases hr with e | e
    · have := h.row
      simp [e] at this
    · exact absurd h.stages e
  | some x =>
    obtain ⟨h, a, b, c, d, e⟩ := hr
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl⟩
      exact ⟨h, UScalar.eq_of_val_eq a, UScalar.eq_of_val_eq b, UScalar.eq_of_val_eq c, d, e⟩
    · rintro ⟨h', rfl, rfl, rfl, rfl, e'⟩
      rw [row_ext h h' a b c (congrArg (·.val) d) (e.trans e'.symm)]
theorem validPlain_spec (W : Words64) (p : Profile) (s : p.sealed = false) : Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ := by
  rw [Profile.valid, if_neg (by simp [s])]
  refine spec_bind (row_spec W ..) fun o ho => ?_
  refine spec_mono (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ profileEq_eq ..) fun b hb => ?_
  simp [hb, ho, s]
@[step] theorem valid_spec (W : Words64) (p : Profile) : Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ := by
  by_cases s : p.sealed
  · rw [Profile.valid, if_pos s, ← row_form p false]
    exact validPlain_spec W _ rfl
  · exact validPlain_spec W p (by simpa using s)
theorem encodePlain_spec (h : Row p) (s : p.sealed = false) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := by
  have := h.fields
  rw [Profile.encode, if_neg (by simp [s])]
  simp only [lift, bind_tc_ok, spec_ok]
  rw [profileBytes, T, N, f, stages, ← to_u8 p.t (by omega), ← to_u8 p.cores.n (by omega), ← to_u8 p.cores.f (by omega), ← to_u8 p.cores.stages (by omega),
    s, show le 1 (1 + if false = true then 128 else 0) = le 1 profile.VERSION.val by simp [profile.VERSION]]
  simp only [le_one]
  simp
@[step] theorem encodeRow_spec (h : Row p) : Profile.encode p ⦃ r => bytes r.val = profileBytes p ⦄ := by
  by_cases s : p.sealed
  swap
  · exact encodePlain_spec h (by simpa using s)
  rw [Profile.encode, if_pos s]
  refine spec_bind (encodePlain_spec ((row_form p false).2 h) rfl) fun a ha => ?_
  have la : a.val.length = 5 := a.property
  step as ⟨a0, b0⟩
  step as ⟨a1, b1⟩
  step as ⟨a2, b2⟩
  step as ⟨a3, b3⟩
  step as ⟨a4, b4⟩
  have e : a.val = [a0, a1, a2, a3, a4] := by
    rw [b0, b1, b2, b3, b4]
    exact List.ext_getElem la fun i h _ => by rw [la] at h; interval_cases i <;> rfl
  have one : ∀ x, le 1 x = [Fin.ofNat 256 x] := fun x => by simp [le]
  simp only [e, profileBytes, one, bytes, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true] at ha
  obtain ⟨c0, c1, c2, c3, c4⟩ := ha
  obtain rfl : a4 = 1#u8 := UScalar.eq_of_val_eq (congrArg Fin.val c4)
  simp only [lift, bind_tc_ok, spec_ok, profileBytes, one, s, T, N, f, stages] at c0 c1 c2 c3 ⊢
  rw [← c0, ← c1, ← c2, ← c3]
  simp [bytes, Array.make, sealed.FLAG]
  rfl
theorem form_eq (o : Option Profile) (b : U8) : ∃ c : U8, c.val = b.val % 128 ∧
    sealed.form o b = ok (o.map fun p => { p with sealed := decide (128 ≤ b.val) }, c) := by
  have e : ∀ v : BitVec 8, (v &&& ~~~128#8).toNat = v.toNat % 128 ∧ ((v &&& 128#8) ≠ 0#8 ↔ 128 ≤ v.toNat) := by decide +kernel
  refine ⟨b &&& ~~~128#u8, (e b.bv).1, ?_⟩
  have : (b &&& 128#u8 != 0#u8) = decide (128 ≤ b.val) := by
    exact Bool.eq_iff_iff.2 (bne_iff_ne.trans (((not_congr (UScalar.eq_equiv_bv_eq _ _)).trans (e b.bv).2).trans decide_eq_true_iff.symm))
  cases o <;> simp [sealed.form, sealed.FLAG, lift, this]
@[step] theorem fits_spec (p : Profile) (t : seed_engine.keys.Terms) : Profile.fits p t ⦃ r => (r = true ↔ Serves t p.cores) ⦄ :=
  NunatakCores.Proof.sized_spec _ _
@[step] theorem dealing_spec (_ : Words64) (h : Row p) : Profile.dealing p ⦃ r => r.val = dealing p ⦄ := by
  have := h.fields; have := summands_pos h
  unfold Profile.dealing dealing dealers
  refine spec_bind (NunatakCores.Proof.chain_spec' h.cores) fun c hc => ?_
  have l := hc.lines_length
  have d := hc.1
  step as ⟨k, hk⟩
  step as ⟨i, hi⟩
  have ei : i.val = if lines p.cores = 1 then 1 else 0 := by
    rw [hi, ← l]
    split
    · rw [decide_eq_true (by scalar_tac)]; simp
    · rw [decide_eq_false (by scalar_tac)]; simp
  have : i.val ≤ 1 := by rw [ei]; split <;> omega
  step as ⟨j, hj⟩
  refine spec_bind (Pₘ := fun m : Usize => m.val = max j.val k.val) ?_ fun m hm => ?_
  · simp only [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body, liftFun2, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok]
    split <;> simp only [spec_ok] <;> scalar_tac
  have : k.val ≤ m.val := by omega
  step as ⟨r, hr⟩
  rw [← ei, N, T]
  omega
theorem helpers_eq (h : Row p) : (listed (everyone p)).filter (!S.testBit ·) = helpers p S := by
  have := h.sizes
  have : listed (everyone p) = List.range (N p) := by
    rw [listed, everyone, show 32 = N p + (32 - N p) by omega, List.range_add, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2]
    · simp
    · simp [Nat.testBit_two_pow_sub_one]
    · simp [Nat.testBit_two_pow_sub_one]
  rw [this, helpers]
theorem within_iff (h : Row p) (S : U32) : members S.val ⊆ members (everyone p) ↔ S.val < 2 ^ N p := by
  have := h.sizes
  refine ⟨fun s => Nat.lt_pow_two_of_testBit _ fun j hj => Bool.eq_false_iff.2 fun b => ?_, fun s j hj => ?_⟩
  · have : j < 32 := by
      by_contra c
      rw [Nat.testBit_lt_two_pow (S.hBounds.trans_le (Nat.pow_le_pow_right (by norm_num) (by simpa using c)))] at b
      cases b
    have := (mem_members.1 (s (mem_members.2 ⟨this, b⟩))).2
    simp [everyone, Nat.testBit_two_pow_sub_one] at this
    omega
  · have := members_subset s hj
    exact mem_members.2 ⟨(mem_members.1 hj).1, by simpa [everyone, Nat.testBit_two_pow_sub_one] using this⟩
@[step] theorem roles_spec (_ : Words64) (S P : U32) (τ : Usize) (h : Row p) : Profile.roles p S P τ ⦃ r => match r with
    | some x => Chosen p S.val ∧ P.val = everyone p ∧ τ.val < T p ∧ x.signers = S ∧ x.preparers = P ∧ nats x.order.val = order p S.val τ.val
    | none => ¬ (Chosen p S.val ∧ P.val = everyone p ∧ τ.val < T p) ⦄ := by
  have := h.fields
  have := @usize_big
  unfold Profile.roles
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have e1 : i1.val = (members S.val).card := by rw [h1, ← hi]; simp
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (members S.val).card = T p ∧ P.val = everyone p) ?_ fun b hb => ?_
  · split
    · step as ⟨i2, h2⟩
      have e2 : i2.val = 2 ^ N p := by
        rw [h2, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
        rw [show U32.size = 2 ^ 32 by simp [U32.size, U32.numBits]]
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have := Nat.one_le_two_pow (n := N p)
      step as ⟨i3, h3⟩
      have : (members S.val).card = T p := by rw [← e1]; scalar_tac
      simp only [decide_eq_true_eq, this, true_and, everyone, ← e2, ← h3]
      exact UScalar.eq_equiv _ _
    · have : ¬ (members S.val).card = T p := by rw [← e1]; scalar_tac
      simp [this]
  split
  · obtain ⟨b1, b2⟩ := hb.1 ‹_›
    simp only [lift, bind_tc_ok]
    have e : (S &&& ~~~P).val = 0 ↔ S.val < 2 ^ N p := by
      rw [NunatakCores.Proof.members_eq_empty, members_diff, Finset.sdiff_eq_empty_iff_subset, b2, within_iff h]
    split
    · have : ¬ (S &&& ~~~P).val = 0 := by scalar_tac
      exact spec_ok _ |>.2 fun a => this (e.2 a.1.2)
    have b3 := e.1 (by simpa using ‹¬ (S &&& ~~~P != 0#u32) = true›)
    split
    · exact spec_ok _ |>.2 fun a => absurd a.2.2 (by scalar_tac)
    have b4 : τ.val < p.t.val := by scalar_tac
    step as ⟨o, ho⟩
    step as ⟨v, hv⟩
    have lo : o.val.length ≤ 32 := by rw [← nats_length, ho, listed_length]; exact Naming.members_le _
    have lv : v.val.length = p.t.val := by rw [← nats_length, hv, listed_length, b1]
    step as ⟨s, hs, ls⟩
    refine spec_bind (extend_spec' _ (fun _ => rfl) o _ (by simp [hs]; omega)) fun r hr => ?_
    step as ⟨s', hs', ls'⟩
    refine spec_bind (extend_spec' _ (fun _ => rfl) r _ (by simp [hr, hs, hs']; omega)) fun r' hr' => ?_
    refine spec_ok _ |>.2 ⟨⟨b1, b3⟩, b2, b4, rfl, rfl, ?_⟩
    rw [order, ← helpers_eq h, ← b2, ← listed_diff, ← ho, ← hv, List.rotate_eq_drop_append_take (by simp; omega)]
    simp [hr', hr, hs, hs', nats]
  · exact spec_ok _ |>.2 fun a => ‹¬ _› (hb.2 ⟨a.1.1, a.2.1⟩)
theorem openers_spec (W : Words64) (all : Slice Usize) (b t : Usize) (ha : nats all.val = listed S) (ht : (listed S).length = t.val) (h0 : 0 < t.val)
    (hb : b.val < t.val) : profile.openers all b t ⦃ r => r.val = openers S t.val b.val ⦄ := by
  have M := Copy.usize_max W
  have l32 : t.val ≤ 32 := by rw [← ht, listed_length]; exact Naming.members_le _
  have la : all.val.length = t.val := by rw [← nats_length, ha, ht]
  unfold profile.openers profile.openers_loop
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  refine spec_mono (index_loop _ (fun k (o : U32) => members o.val = (Finset.range k).image fun i => (listed S)[(b.val + i) % t.val]!)
    (fun o : U32 => members o.val = members (openers S t.val b.val)) _ _ _ (by simp) (by simp [members_zero]) ?_ ?_) fun o ho =>
    members_inj o.hBounds ?_ ho
  · intro k it it' o hk e ho
    simp only [profile.openers_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have lt : y.val < t.val := hy ▸ Nat.mod_lt _ h0
    step as ⟨j, hj⟩
    have ej : j.val = (listed S)[y.val]! := by rw [← ha, hj, getElem!_pos (nats all.val) _ (by simpa using la ▸ lt)]; simp [nats]
    have : j.val < 32 := ej ▸ (mem_members.1 (listed_get (lt.trans_eq ht.symm))).1
    step as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [show o' = o ||| z by scalar_tac, members_or, ho, members_one hz this, Finset.range_add_one, Finset.image_insert, ← hx, ← hy, ← ej,
      Finset.union_comm, Finset.insert_eq]
  · intro it it' o e ho
    simp only [profile.openers_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [ho, members_openers ht h0, hn, hi]⟩
  · refine Nat.lt_pow_two_of_testBit _ fun j hj => Bool.eq_false_iff.2 fun c => ?_
    obtain ⟨i, -, e⟩ := (testBit_openers ..).1 c
    have := (mem_members.1 (listed_get (S := S) ((Nat.mod_lt (b.val + i) h0).trans_eq ht.symm))).1
    omega
@[step] theorem parts_spec (W : Words64) (S : U32) (h : Row p) (hS : Chosen p S.val) :
    Profile.parts p S ⦃ r => r.val.map part = blocks p S.val ⦄ := by
  have M := Copy.usize_max W
  have := h.fields; have := h.cores.block_eq
  unfold Profile.parts blocks
  refine spec_bind (NunatakCores.Proof.block_spec' h.cores) fun n hn => ?_
  step as ⟨all, ha⟩
  rw [kindEq_eq, bind_tc_ok]
  split
  · rw [if_pos (by simpa using ‹decide _ = true›)]
    simp [lift, alloc.slice.Slice.into_vec, part, hn]
  rw [if_neg (by simpa using ‹¬ decide _ = true›), ← hn]
  unfold Profile.parts_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec (Usize × Usize × U32)) => o.val.map part = (List.range k).map fun b =>
    (b * n.val / T p, (b + 1) * n.val / T p - b * n.val / T p, openers S.val (T p) b)) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro k it it' o hk e ho
    simp only [Profile.parts_loop.body, e, bind_tc_ok]
    have b1 : k.val * n.val ≤ 17 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    have b2 : (k.val + 1) * n.val ≤ 17 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    have b3 : k.val * n.val / p.t.val ≤ (k.val + 1) * n.val / p.t.val := Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have lo : o.val.length = k.val := by simpa using congrArg List.length ho
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    rw [hi] at h1; rw [h3, h2] at h4; rw [h5] at h6
    step as ⟨i7, h7⟩
    refine spec_bind (openers_spec W _ k p.t (by simpa using ha) hS.length (by omega) hk) fun x hx => ?_
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', List.map_append, ho, List.range_succ, List.map_append]
    simp [part, h1, h7, h4, h6, hx]
  · intro it it' o e ho
    simp only [Profile.parts_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, ho⟩

end Refine.Serac.Proof
