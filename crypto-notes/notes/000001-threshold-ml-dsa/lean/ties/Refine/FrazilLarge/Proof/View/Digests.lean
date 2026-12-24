import Refine.FrazilLarge.Proof.View.Base
/-! # Names, digests and covers -/
noncomputable section
namespace Refine.FrazilLarge.View
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group)
open large_engine.base (Ring)
open large_engine.points (Terms)
open Common (Bytes Vec)
open Refine.Frazil (Ident nameBytes under Chosen IsPick challengeBytes)
open Refine.Frazil.Proof.View (low_byte two_bytes four_bytes)

@[step] theorem name_eq_spec (a b : view.Name) :
    view.Name.Insts.CoreCmpPartialEqName.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold view.Name.Insts.CoreCmpPartialEqName.eq
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  rw [array_eq, bind_tc_ok]
  by_cases h : a1 = b1 <;> simp [h]
theorem ident_inj {a b : view.Name} (h : ident a = ident b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [ident, Prod.mk.injEq, bytes_inj] at h
  have e : a1 = b1 := by apply Aeneas.Std.Array.ext; exact h.1
  rw [e, UScalar.eq_of_val_eq h.2]
@[step] theorem name_bytes_spec (x : view.Name) (n : Usize) (hn : n.val ≤ 64) :
    view.Name.bytes x n ⦃ r => bytes r.val = nameBytes n.val (ident x) ∧ r.val.length = n.val + 2 ⦄ := by
  have := usize_big
  unfold view.Name.bytes
  step as ⟨s, hs, ls⟩
  have ls : s.val.length = n.val := by simpa using ls
  step as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (extend_spec _ _ (by simp [ho]; omega)) fun r hr => ?_
  refine ⟨?_, by simp [hr, ho, ls]⟩
  rw [hr, ho, bytes_append, to_slice_val, two_bytes, hs, nameBytes, ident]
  simp [List.slice, bytes_take]
@[step] theorem body_bytes_spec (p : Profile) (W : Words64) (hp : Seated p) : view.body_bytes p ⦃ r => r.val = bodyBytes p ⦄ := by
  have := seated_sizes hp
  have := usize_big
  have := bundles_le p
  unfold view.body_bytes
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have c : (UScalar.cast_fromBool .Usize p.chain).val = p.chain.toNat := by cases p.chain <;> simp
  have c' : p.chain.toNat ≤ 1 := Bool.toNat_le _
  step as ⟨j, hj⟩
  have : i.val * j.val ≤ 3200 * 2 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨k, hk⟩
  refine spec_bind (bundles_spec W hp) fun n hn => ?_
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  rw [hr, hm, hl, hn, hk, hj, hi, c, bodyBytes, termsBytes]
@[step] theorem given_spec (p : Profile) (hp : Seated p) (j : Usize) : view.given p j ⦃ r => nats r.val = givenTo p j.val ⦄ := by
  have := seated_sizes hp
  have := usize_big
  unfold view.given
  step as ⟨n, hn⟩
  unfold view.given_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec Usize) => nats o.val = (List.range i).filter (· ≠ j.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro i it it' o hi e h
    have l : o.val.length ≤ i.val := by
      have := List.length_filter_le (· ≠ j.val) (List.range i.val)
      rwa [← h, nats_length, List.length_range] at this
    simp only [view.given_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.range_succ, List.filter_append, ← h]
    split <;> rename_i c
    · have c : i.val ≠ j.val := by scalar_tac
      step as ⟨o', ho'⟩
      exact ⟨_, rfl, by simp [ho', c, nats]⟩
    · have c : i.val = j.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
  · rintro it it' o e h
    simp only [view.given_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, hn, givenTo]⟩
@[step] theorem attempt_spec (x : view.Name) (w : Slice U8) :
    view.attempt x w ⦃ r => bytes r.val = attemptDigest (ident x) (bytes w.val) ⦄ := by
  unfold view.attempt
  refine spec_bind (name_bytes_spec x 64#usize (by simp)) fun v ⟨hv, _⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, attemptDigest]
  simp [joined, Rust.parts, hv]
theorem list_loop_spec (l : Slice (Digest × view.Name)) (all : alloc.vec.Vec U8) (W : Words64)
    (hl : l.val.length < 2 ^ 32) (ha : all.val.length < 2 ^ 32) : view.list_loop ⟨0#usize, l.len⟩ l all ⦃ r => bytes r.val =
      bytes all.val ++ (l.val.map fun x => (bytes x.1.val, ident x.2)).flatMap fun x => x.1 ++ nameBytes 64 x.2 ⦄ := by
  have := most W
  unfold view.list_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec U8) => o.val.length = all.val.length + 130 * i ∧ bytes o.val = bytes all.val ++
    ((l.val.map fun x => (bytes x.1.val, ident x.2)).take i).flatMap fun x => x.1 ++ nameBytes 64 x.2)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [view.list_loop.body, e, bind_tc_ok]
    step as ⟨a, n, hx⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 ho1 => ?_
    step as ⟨a', n', hy⟩
    obtain ⟨-, rfl⟩ : a' = a ∧ n' = n := by simpa [← hx] using hy
    refine spec_bind (name_bytes_spec n' 64#usize (by simp)) fun v ⟨h3, h4⟩ => ?_
    have h4 : v.val.length = 66 := h4
    refine spec_bind (extend_spec _ _ (by simp [ho1]; omega)) fun o2 ho2 => (spec_ok _).2 ⟨_, rfl, by simp [ho2, ho1]; omega, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ← List.append_assoc, ← h2]
    simp [← hx, ho2, ho1, h3]
  · rintro it it' o e ⟨-, h2⟩
    simp only [view.list_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp)]⟩
@[step] theorem list_spec (g : Group) (S : Slice U8) (μ : Digest) (coin : view.Name) (l : Slice (Digest × view.Name)) (W : Words64)
    (hl : l.val.length < 2 ^ 32) : view.list g S μ coin l ⦃ r =>
    bytes r.val = listDigest g (bytes S.val) (bytes μ.val) (ident coin) (l.val.map fun x => (bytes x.1.val, ident x.2)) ⦄ := by
  have := most W
  unfold view.list
  refine spec_bind (name_bytes_spec coin 64#usize (by simp)) fun o ⟨h1, h2⟩ => ?_
  simp only [lift, bind_tc_ok]
  have h2 : o.val.length = 66 := h2
  step as ⟨o2, h3⟩
  refine spec_bind (list_loop_spec l o2 W hl (by simp [h3, h2])) fun o3 h4 => ?_
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  have e : [byte (UScalar.cast .U8 l.len)] = le 1 l.val.length := by simpa using low_byte l.len
  have e2 : bytes o2.val = nameBytes 64 (ident coin) ++ le 1 l.val.length := by rw [h3, bytes_append, h1, ← e]; rfl
  rw [e2] at h4
  rw [hr, listDigest, List.length_map, List.append_assoc _ (nameBytes _ _), List.append_assoc _ (nameBytes _ _ ++ _), ← h4]
  simp [joined, Rust.parts]
/-- What number reads of a pick. -/
def pickBytes (r : view.Picked) : Bytes := bytes r.pick.ctilde.val ++ le 4 r.pick.offset.val
theorem number_any (d : Digest) (κ : Slice U8) (l : Slice view.Picked) (W : Words64) (hl : l.val.length < 2 ^ 32) :
    view.number d κ l ⦃ r => bytes r.val = numberDigest (bytes d.val) (bytes κ.val) (l.val.flatMap pickBytes) ⦄ := by
  have := most W
  unfold view.number
  step as ⟨n, _⟩
  have h : view.number_loop ⟨0#usize, l.len⟩ l (alloc.vec.Vec.with_capacity U8 n) ⦃ r => bytes r.val = l.val.flatMap pickBytes ⦄ := by
    unfold view.number_loop
    refine index_loop _ (fun i (o : alloc.vec.Vec U8) => o.val.length = 52 * i ∧ bytes o.val = (l.val.take i).flatMap pickBytes)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' o hi e ⟨h1, h2⟩
      have hi : i.val < l.val.length := by simpa using hi
      simp only [view.number_loop.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      simp only [lift, bind_tc_ok]
      refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 ho1 => ?_
      step as ⟨b, hb⟩
      refine spec_bind (extend_spec _ _ (by simp [ho1]; omega)) fun o2 ho2 => (spec_ok _).2 ⟨_, rfl, by simp [ho2, ho1]; omega, ?_⟩
      rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, ← h2, ho2, ho1, bytes_append, bytes_append, to_slice_val, to_slice_val,
        four_bytes, ha, hb]
      simp [pickBytes]
    · rintro it it' o e ⟨-, h2⟩
      simp only [view.number_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h2, List.take_of_length_le (by simp)]⟩
  refine spec_bind h fun o ho => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, numberDigest, ← ho]
  simp [joined, Rust.parts]
theorem picks_bytes {l : List view.Picked} {x : List Chosen} (h : List.Forall₂ IsChosen l x) :
    l.flatMap pickBytes = x.flatMap (challengeBytes ·.pick) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.flatMap_cons, List.flatMap_cons, ih, pickBytes, challengeBytes, h.2.1.1, h.2.1.2.2.1]
@[step] theorem number_spec (d : Digest) (κ : Slice U8) (l : Slice view.Picked) (x : List Chosen) (hx : List.Forall₂ IsChosen l.val x)
    (W : Words64) (hl : l.val.length < 2 ^ 32) :
    view.number d κ l ⦃ r => bytes r.val = numberDigest (bytes d.val) (bytes κ.val) (x.flatMap (challengeBytes ·.pick)) ⦄ :=
  picks_bytes hx ▸ number_any d κ l W hl
@[step] theorem release_spec (d : Digest) (i : Usize) (a : Slice U8) :
    view.release d i a ⦃ r => bytes r.val = releaseDigest (bytes d.val) i.val (bytes a.val) ⦄ := by
  simp only [view.release, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, releaseDigest, ← low_byte]
  simp [joined, Rust.parts]
@[step] theorem chain_spec (d : Digest) (j : Usize) (a : Slice U8) :
    view.chain d j a ⦃ r => bytes r.val = chainStart (bytes d.val) j.val (bytes a.val) ⦄ := by
  simp only [view.chain, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, chainStart, ← low_byte]
  simp [joined, Rust.parts]
@[step] theorem next_spec (ch : Digest) (a : Slice U8) : view.next ch a ⦃ r => bytes r.val = chainNext (bytes ch.val) (bytes a.val) ⦄ := by
  simp only [view.next, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, chainNext]
  simp [joined, Rust.parts]
@[step] theorem add_spec (b pad : Slice U8) (h : b.val.length ≤ pad.val.length) :
    view.add b pad ⦃ r => bytes r.val = xorBytes (bytes b.val) (bytes pad.val) ∧ r.val.length = b.val.length ⦄ := by
  unfold view.add view.add_loop
  refine index_loop _ (fun i (o : Slice U8) => o.val.length = b.val.length ∧ ∀ k < b.val.length,
    (o.val[k]!).val = if k < i then (b.val[k]!).val ^^^ (pad.val[k]!).val else (b.val[k]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    simp only [view.add_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', h1], fun k hk => ?_⟩
    by_cases c : k = i.val
    · have := h2 k hk
      rw [if_neg (by omega)] at this
      subst c
      rw [if_pos (by omega), ← this, ho', getElem!_pos o.val _ (by omega), getElem!_pos pad.val _ (by omega), ← hx, ← hy]
      simp [h1, hi, hz]
    · rw [if_congr (show k < i.val + 1 ↔ k < i.val by omega) rfl rfl, ← h2 k hk, ho']
      simp [List.getElem?_set_ne (Ne.symm c)]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [view.add_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [xorBytes, h1, h]) fun k a c => ?_, h1⟩
    have hk : k < b.val.length := by simpa [h1] using a
    have := h2 k hk
    rw [if_pos (by simpa using hk), getElem!_pos o.val _ (by omega), getElem!_pos b.val _ hk, getElem!_pos pad.val _ (by omega)] at this
    refine Fin.ext ?_
    simp only [xorBytes, bytes, List.getElem_map, List.getElem_zipWith, byte_val, Fin.val_ofNat, ← this]
    exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
theorem cover_spec (s : String) (parts : Slice (Slice U8)) (b : Slice U8) (h : Label s) :
    view.cover (toStr s) parts b ⦃ r => bytes r.val = under (oracle s (joined parts)) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  unfold view.cover
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 b.len rfl as ⟨v, _, lv⟩
  have lv : v.val.length = b.val.length := by simpa using lv
  have lv' : v.slice.val.length = b.val.length := lv
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (oracle_spec s parts h) fun st hs => ?_
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok,
    alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (Refine.Mldsa.squeeze_spec st _ hs) ?_
  rintro ⟨u, y⟩ ⟨h1, h2, -⟩
  simp only [uncurry_apply_pair]
  refine spec_mono (add_spec b _ (by simp at h1 ⊢; omega)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, under, bytes_length, ← lv']
  simpa using congrArg (xorBytes (bytes b.val)) h2
@[step] theorem wrap_spec (d : Digest) (j : Usize) (a b : Slice U8) :
    view.wrap d j a b ⦃ r => bytes r.val = wrapped (bytes d.val) j.val (bytes a.val) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  simp only [view.wrap, lift, bind_tc_ok]
  refine spec_mono (cover_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, wrapped, ← low_byte]
  simp [joined, Rust.parts]
@[step] theorem lock_spec (d : Digest) (i j : Usize) (a b : Slice U8) :
    view.lock d i j a b ⦃ r => bytes r.val = locked (bytes d.val) i.val j.val (bytes a.val) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  simp only [view.lock, lift, bind_tc_ok]
  refine spec_mono (cover_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, locked, ← low_byte, ← low_byte]
  simp [joined, Rust.parts]
@[step] theorem hide_spec (d : Digest) (i j : Usize) (ch : Digest) (b : Slice U8) :
    view.hide d i j ch b ⦃ r => bytes r.val = hidden (bytes d.val) i.val j.val (bytes ch.val) (bytes b.val) ∧ r.val.length = b.val.length ⦄ := by
  simp only [view.hide, lift, bind_tc_ok]
  refine spec_mono (cover_spec _ _ _ (by constructor <;> decide +kernel)) fun r hr => ⟨?_, hr.2⟩
  rw [hr.1, hidden, ← low_byte, ← low_byte]
  simp [joined, Rust.parts]

end Refine.FrazilLarge.View
