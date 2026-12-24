import Refine.NunatakCores.Proof.Import.Tests
import Refine.NunatakCores.Proof.Keys.Record
import Refine.NunatakCores.Proof.Keys.Sealed
/-! # The name of an imported key, the owner's tests, and a holder's string -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys
open Taken

variable (W : Words64)
include W
@[step] theorem kid_spec (owner setup : Array U8 64#usize) (id : Slice U8) (g : Group) (h : FitGroup g) :
    nunatak_cores.import.kid owner setup id g ⦃ r => bytes r.val = importKid (bytes owner.val) (bytes setup.val) (bytes id.val) g ⦄ := by
  unfold nunatak_cores.import.kid
  step with group_encode_spec W g h as ⟨b, hb⟩
  have lb : b.val.length = 4580 := by rw [← bytes_length, hb, groupBytes_length h]
  step as ⟨s, back, hs, ls, hback⟩
  step as ⟨s1, ls1, hs1⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide)) fun r e => e.trans (congrArg _ ?_)
  have z : bytes (back s1).val = groupZero g := by
    obtain ⟨e1, e2, -, e4, e5⟩ := five (hb.symm.trans (cut5 b.val)) (by simp [profileBytes_length, lb]) (by simp [List.slice, lb])
      (by simp [List.slice, lb]) (by simp [rho_length h, List.slice, lb])
    have c : (back s1).val = b.val.take 4 ++ b.val.slice 4 68 ++ List.replicate 64 0#u8 ++ b.val.slice 132 164 ++ b.val.drop 164 := by
      have l64 : s.length = 64 := ls
      rw [hback, hs1, l64]
      have e : (b.setSlice! 68 (List.replicate 64 0#u8)).val = b.val.setSlice! 68 (List.replicate 64 0#u8) := by
        simp only [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val, Slice.from_val]
      rw [e]
      simp only [List.setSlice!, List.slice, List.length_replicate, lb]
      rw [← List.take_add, List.append_assoc _ _ (b.val.drop 164), show b.val.drop 164 = (b.val.drop 132).drop (164 - 132) by simp,
        List.take_append_drop, List.take_of_length_le (l := List.replicate 64 0#u8) (by simp)]
      rfl
    rw [c, groupZero, groupWith, e1, e2, e4, e5]
    simp only [bytes_append]
    rfl
  simp [joined, Rust.parts, z]
omit W in
theorem group_of_spec (p : Profile) (holders : Array U8 64#usize) (x : mldsa.encode.SecretParts) (sk : Bytes) (h : Row p)
    (hl : sk.length = 4032) (hx : IsSecret x (skDecode ml65 sk)) : nunatak_cores.import.group_of p holders x ⦃ r => match r with
    | .Ok g => Importable sk ∧ GroupOf sk p holders g ∧ bytes g.kid.val = List.replicate 64 0
    | .Err e => e = .Malformed ∧ ¬ Importable sk ⦄ := by
  obtain ⟨er, -, et, r1, e1, r2, e2, r0, e0⟩ := hx
  have r1 : AllRed x.s1.val 5 := r1
  have r2 : AllRed x.s2.val 6 := r2
  have r0 : AllRed x.t0.val 6 := r0
  have e1 : vq x.s1.val 5 = keyS1 sk := e1
  have e2 : vq x.s2.val 6 = keyS2 sk := e2
  have e0 : vq x.t0.val 6 = modq (skDecode ml65 sk).t0 := e0
  unfold nunatak_cores.import.group_of
  simp only [lift, bind_tc_ok, ct.open, Array.to_slice_mut, uncurry_apply_pair]
  step with Mldsa.vector_norm_spec x.s1.to_slice 5#usize (by rw [to_slice_val]; exact r1) as ⟨n1, h1⟩
  step with Mldsa.vector_norm_spec x.s2.to_slice 6#usize (by rw [to_slice_val]; exact r2) as ⟨n2, h2⟩
  have h1 : n1.val = Fips204.norm (Fips204.centre (vq x.s1.val 5)) := by rw [h1, to_slice_val]; rfl
  have h2 : n2.val = Fips204.norm (Fips204.centre (vq x.s2.val 6)) := by rw [h2, to_slice_val]; rfl
  have b1 := h1 ▸ norm_small _ _ r1
  have b2 := h2 ▸ norm_small _ _ r2
  step with Mldsa.larger_spec n1 n2 b1 b2 as ⟨n, hn⟩
  step as ⟨top, htop⟩
  have ht : top.val = if 4 < n.val then 1 else 0 := by
    rw [htop]; exact Scalar.top_of_sub (k := 31) rfl (by simp) (by omega)
  rw [e1] at h1
  rw [e2] at h2
  split
  · refine (spec_ok _).2 ⟨rfl, fun c => ?_⟩
    have := c.2.1
    have := c.2.2.1
    exact bne_iff_ne.1 ‹(top != 0#u32) = true› (UScalar.eq_of_val_eq (by rw [ht, if_neg (by omega)]; rfl))
  have small : n.val ≤ 4 := by
    by_contra c
    exact ‹¬ (top != 0#u32) = true› (bne_iff_ne.2 fun e => by rw [e, if_pos (by omega)] at ht; cases ht)
  step with Mldsa.expand_a_exact as ⟨m, hm, _⟩
  step with Mldsa.times_spec m _ x.s1.to_slice (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice hm
    (by rw [to_slice_val]; exact r1) (by rw [to_slice_val, Array.repeat_val, List.length_replicate]; exact le_rfl) as ⟨u, u1, u2, u3⟩
  have lu : u.val.length = 6 := by simpa using u3.1
  have fu := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) u lu
  step with loop_spec x.s2 x.t0 _ r2 r0 (by rw [fu]; exact u1) as ⟨t, d, t1, t2, t3⟩
  have eT : vq t.val 6 = keyT sk := by
    rw [to_slice_val] at u2
    rw [t2, fu, e2, keyT, ← er, ← e1]
    exact congrArg (fun y : Vector Rq 6 => Fips204.add y (keyS2 sk)) u2
  rw [eT, e0] at t3
  step with group_new_spec p holders _ x.rho t h t1 as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    refine ⟨trivial, fun c => ?_⟩
    have := c.2.2.2.1
    rw [← er, ho] at this
    cases this
  | some g =>
    obtain ⟨f, g1, g2, g3, g4, g5⟩ := ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, array_ne]
    have gt : tOf g = keyT sk := by rw [tOf, g5, eT]
    have tr : g.tr = x.tr ↔ (skDecode ml65 sk).tr = real.h (publicKey (skDecode ml65 sk).rho (keyT sk)) 64 := by
      rw [← et, ← er, ← g4, ← gt, ← f.pk.2, ← f.tr, bytes_inj]
      exact ⟨fun e => by rw [e], fun e => (Aeneas.Std.Array.ext _ _ e).symm⟩
    split
    · exact (spec_ok _).2 ⟨rfl, fun c => t3.1 ‹_› c.2.2.2.2.1⟩
    have t0 : modq (skDecode ml65 sk).t0 = modq ((keyT sk).map (·.map fun x => (power2Round x).2)) := by
      by_contra c; exact ‹¬ d = true› (t3.2 c)
    split
    · exact (spec_ok _).2 ⟨rfl, fun c => of_decide_eq_true ‹decide (g.tr ≠ x.tr) = true› (tr.2 c.2.2.2.2.2)⟩
    have same : g.tr = x.tr := by
      by_contra c; exact ‹¬ decide (g.tr ≠ x.tr) = true› (decide_eq_true c)
    refine (spec_ok _).2 ⟨⟨hl, by omega, by omega, ?_, t0, tr.1 same⟩, ⟨f, g1, g2, g4.trans er, gt⟩, by rw [g3]; rfl⟩
    rw [← er, ← g4, f.matrix.1]; rfl
omit W in
theorem listed_spec (x l) : nunatak_cores.import.listed l x ⦃ r => (r = true ↔ x ∈ l.val) ⦄ := by
  unfold nunatak_cores.import.listed nunatak_cores.import.listed_loop
  refine index_loop _ (fun i (r : Bool) => (r = true ↔ x ∈ l.val.take i)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [nunatak_cores.import.listed_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [array_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton, ← h, ← ha]
    rw [Bool.or_eq_true, decide_eq_true_eq]
    exact or_congr Iff.rfl eq_comm
  · intro it it' r e h
    simp only [nunatak_cores.import.listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
omit W in
/-- The key in its stored form. -/
theorem secret_key_spec (kept : Slice U8) : nunatak_cores.import.secret_key kept ⦃ r => match r with
    | .Ok sk => Untorn "nunatak-cores/owner-key" (bytes kept.val) ∧ bytes sk.val = bodyOf (bytes kept.val) ∧ sk.val.length = 4032
    | .Err e => e = .Malformed ∧ ¬ KeptKey (bytes kept.val) ⦄ := by
  have skl : (Refine.Mldsa.par .MlDsa65).skLen = 4032 := by decide
  unfold nunatak_cores.import.secret_key
  step with whole_spec "nunatak-cores/owner-key" (by constructor <;> decide) kept as ⟨o, ho⟩
  rcases o with _ | len
  · exact (spec_ok _).2 ⟨rfl, fun c => ho ⟨_, c.1⟩⟩
  obtain ⟨hlen, e⟩ := ho
  have eb : bodyOf (bytes kept.val) = (bytes kept.val).take len.val := by rw [bodyOf, bytes_length, show kept.val.length - 64 = len.val by omega]
  step with Refine.Mldsa.sk_len_spec .MlDsa65 as ⟨l, hl⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun c => ?_⟩
    have := c.2.1
    rw [eb, List.length_take, bytes_length] at this
    exact bne_iff_ne.1 ‹_› (UScalar.eq_of_val_eq (by omega))
  have : len = l := by by_contra c; exact ‹¬ (len != l) = true› (bne_iff_ne.2 c)
  subst this
  step as ⟨s, hs, ls⟩
  exact ⟨by rw [Untorn, eb]; exact e, by rw [eb, hs, ← bytes_take]; simp [List.slice], by rw [hs]; simp only [List.slice, List.drop_zero, List.length_take]; omega⟩
set_option maxHeartbeats 400000 in
omit W in
theorem takesString_holds : TakesString := by
  intro W p owner held k o hs' pk dealt fresh fk few
  dsimp only
  have big := umax W
  unfold nunatak_cores.import.take
  simp only [uncurry_apply_pair]
  refine whole_cut _ (by constructor <;> decide) dealt _ _ _ (fun c => (spec_ok _).2 (by rw [if_pos (show ¬ Untorn _ _ from c)])) fun len u c hlen hu => ?_
  simp only [if_neg (not_not.2 (show Untorn _ _ from c)), show bodyOf (bytes dealt.val) = bytes u.val from hu.symm]
  clear hu c dealt
  rename' u => dealt
  generalize ej : k.me = j
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  split
  · have c : ¬ 4645 ≤ (bytes dealt.val).length := by rw [bytes_length]; scalar_tac
    refine (spec_ok _).2 ⟨?_, fun ⟨sh, h, _⟩ => c h.2.2.2.1⟩
    rw [if_neg (by rintro (h | ⟨_, h, _⟩); exacts [c h.1, c h.1]), if_neg fun ⟨_, h, _⟩ => c h.2.2.2.1, if_neg fun ⟨_, h⟩ => c h.2.2.2.1]
  have hl : 4645 ≤ dealt.val.length := by scalar_tac
  have hl' : 4645 ≤ (bytes dealt.val).length := by rwa [bytes_length]
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨s0, _, _⟩
  simp only [ct.open_slice, bind_tc_ok]
  step as ⟨i5, e5⟩
  step as ⟨s, hs, ls⟩
  have hs : s.val = dealt.val.take 4580 := by rw [hs, e5]; simp [List.slice]
  have eb : bytes s.val = (bytes dealt.val).take 4580 := by rw [hs, bytes_take]
  step with group_decode_spec W s as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    obtain ⟨h1, h2⟩ := hr
    refine ⟨?_, fun ⟨sh, h, _⟩ => h2 ⟨_, h.1.group, hs ▸ (brought h).1⟩⟩
    have no (g : key.Group) : ¬ Heads (bytes dealt.val) g :=
      fun c => h2 ⟨g, c.2.1, c.2.2.trans eb.symm⟩
    rw [h1, hs, Secret.names_take]
    by_cases nr : NamesRow (bytes dealt.val)
    · rw [if_neg fun c => c.2 nr, if_neg (by rintro (c | ⟨g, c, -⟩); exacts [c.2 nr, no g c]),
        if_neg fun ⟨sh, h, _⟩ => h2 ⟨_, h.1.group, hs ▸ (brought h).1⟩, if_neg fun ⟨sh, h⟩ => h2 ⟨_, h.1.group, hs ▸ (brought h).1⟩]
    · rw [if_pos ⟨by simp; omega, nr⟩, if_pos (.inl ⟨hl', nr⟩)]
  | Ok g =>
    obtain ⟨f, eg⟩ := hr
    have one {sh} (h : Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh) : sh.group = g :=
      group_inj W h.1.group f (by rw [(brought h).1, eg, hs])
    have same' {g'} (c : Heads (bytes dealt.val) g') : g' = g :=
      group_inj W c.2.1 f (c.2.2.trans (eg.trans eb).symm)
    have refuse {E} (c : ¬ NamesCaller p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) g) :
        Abort.Order = (if 4645 ≤ (bytes dealt.val).length ∧ ¬ NamesRow (bytes dealt.val) ∨ ∃ g,
          Heads (bytes dealt.val) g ∧
          ¬ NamesCaller p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) g then .Order else E) ∧
        ¬ ∃ sh, Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh ∧ sh.group.kid ∉ held.val ∧ Suits sh k ∧
          k.tag.digest.val = [] ∧ OnRecord k o hs' :=
      ⟨(if_pos (.inr ⟨g, ⟨hl', f, eg.trans eb⟩, c⟩)).symm, fun ⟨sh, h, _⟩ => c (one h ▸ h.2.2.1)⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, profileEq_eq, array_eq, array_ne, vec_eq, lift]
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨id, hid, lid⟩
    have hid : bytes id.val = ((bytes dealt.val).drop 4581).take 64 := by
      rw [hid, show i7.val = 4581 by omega, show i9.val = 4645 by omega, name_eq]
    apply WP.spec_bind (Pₘ := fun b : Bool => (b = true ↔ g.profile = p ∧ g.pk.val = pk.val))
    · split_ifs <;> simp_all
    intro same hsame
    split
    swap
    · exact (spec_ok _).2 (refuse fun c => ‹¬ same = true› (hsame.2 ⟨c.1, bytes_injective c.2.1⟩))
    obtain ⟨c1, c3⟩ := hsame.1 ‹_›
    step as ⟨i10, e10⟩
    step as ⟨y, hy⟩
    have hy : (UScalar.cast .Usize y).val = ((bytes dealt.val)[4580]!).val := by
      rw [at_eq _ hl, getElem!_pos _ _ (by omega), hy]; simp [e10]
    split
    · exact (spec_ok _).2 (refuse fun c => bne_iff_ne.1 ‹(_ != j) = true› (UScalar.eq_of_val_eq (hy.trans c.2.2.1)))
    have c4 : ((bytes dealt.val)[4580]!).val = j.val := by
      by_contra c; exact ‹¬ (_ != j) = true› (bne_iff_ne.2 fun e => c (by rw [← hy, e]))
    step with kid_spec W owner k.«name» id g f as ⟨kd, hk⟩
    rw [hid] at hk
    split
    · exact (spec_ok _).2 (refuse fun c => of_decide_eq_true ‹decide (g.kid ≠ kd) = true› (Aeneas.Std.Array.ext _ _ (bytes_injective (c.2.2.2.trans hk.symm))))
    have c5 : g.kid = kd := by
      by_contra c; exact ‹¬ decide (g.kid ≠ kd) = true› (decide_eq_true c)
    have names : NamesCaller p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) g := ⟨c1, by rw [c3], c4, by rw [c5, hk]⟩
    have past : ¬ (4645 ≤ (bytes dealt.val).length ∧ ¬ NamesRow (bytes dealt.val) ∨ ∃ g,
        Heads (bytes dealt.val) g ∧ ¬ NamesCaller p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) g) := by
      rintro (⟨-, c⟩ | ⟨g', c', c⟩)
      · exact c ((Secret.names_take _).1 (by rw [← hs, ← eg]; exact Secret.names_group f))
      · exact c (same' c' ▸ names)
    step as ⟨i13, e13⟩
    step as ⟨i14, e14⟩
    step as ⟨v, hv, lv⟩
    have j8 : j.val < 256 := c4 ▸ ((bytes dealt.val)[4580]!).isLt
    step with own_key_spec fresh g.kid j v j8 as ⟨own, hown⟩
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    step as ⟨i15, e15⟩
    step as ⟨i16, e16⟩
    step as ⟨v', hv', lv'⟩
    have hv : v.val = dealt.val.drop 4645 := by rw [hv, show i14.val = 4645 by omega]
    have hv' : v'.val = dealt.val.drop 4645 := by rw [hv', show i16.val = 4645 by omega]
    refine spec_bind (of_vectors_spec W g j own v' f) fun r hr => ?_
    cases r with
    | Ok sh =>
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hr
      have br : Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh := by
        refine ⟨s1, by rw [s3], s2 ▸ names, hl', ?_⟩
        have c := congrArg bytes (pieces dealt.val hl)
        simp only [bytes_append, bytes_cons, bytes_nil, ← le_one] at c
        rw [dealtString, s2, eg, s3, s6, hs, hv', ← c4, at_eq _ hl, ← name_eq]
        exact c
      simp only [bind_tc_ok]
      have order (c : ¬ ((Suits sh k ∧ k.tag.digest.val = []) ∧ OnRecord k o hs')) : Abort.Order =
          (if ∃ sh, Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh ∧ Suits sh k ∧
            k.tag.digest.val = [] ∧ OnRecord k o hs' then Abort.Used
          else if ∃ sh, Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh then Abort.Order else .Malformed) ∧
          ¬ ∃ sh, Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh ∧ sh.group.kid ∉ held.val ∧ Suits sh k ∧
            k.tag.digest.val = [] ∧ OnRecord k o hs' := by
        have no : ¬ ∃ sh, Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh ∧ Suits sh k ∧
            k.tag.digest.val = [] ∧ OnRecord k o hs' := fun ⟨x, h, y, w, z⟩ => c ⟨⟨⟨s2 ▸ one h ▸ y.1, s2 ▸ one h ▸ y.2.1, ej.trans s3.symm,
          s2 ▸ one h ▸ y.2.2.2⟩, w⟩, z⟩
        exact ⟨by rw [if_neg no, if_pos ⟨_, br⟩], fun ⟨x, h, _, y⟩ => no ⟨x, h, y⟩⟩
      refine spec_bind (matches_spec sh k) fun m hm => ?_
      split
      swap
      · rw [spec_ok]; (try rw [if_neg past]); exact order fun c => ‹¬ m = true› (hm.2 c.1)
      obtain ⟨su, plain⟩ := hm.1 ‹_›
      replace fk := fk.resolve_right (not_not.2 plain)
      simp only [recorded_eq W k o few, bind_tc_ok]
      by_cases eo : OnRecord k o hs'
      swap
      · rw [if_neg (by simp [eo]), spec_ok]; (try rw [if_neg past]); exact order fun c => eo c.2
      rw [if_pos (decide_eq_true eo)]
      refine spec_bind (listed_spec sh.group.kid held) fun used hu => ?_
      split
      · have u := hu.1 ‹_›
        exact (spec_ok _).2 ⟨by (try rw [if_neg past]); rw [if_pos ⟨sh, br, su, plain, eo⟩], fun ⟨x, h, c, _⟩ => c (one h ▸ s2 ▸ u)⟩
      have new : g.kid ∉ held.val := s2 ▸ mt hu.2 ‹_›
      split
      · rename_i on
        refine spec_bind (derive_own_spec W sh s1 k) fun ⟨r, sh'⟩ hd => ?_
        obtain ⟨t, et⟩ := Option.isSome_iff_exists.1 (su.2.2.2.symm.trans (by rw [s2, c1, on]))
        simp only [sealedOwn, et, Option.map_some, uncurry'_pair] at hd
        obtain ⟨rfl, e', ho⟩ := hd
        generalize sh'.own = w at e' ho
        subst e'
        simp only [uncurry_apply_pair, bind_tc_ok]
        refine spec_bind (Sealed.delta_spec W fk.fit.by fk.marks.1) fun z hz => ?_
        simp only [full_slice, bind_tc_ok]
        refine spec_bind (bind_spec W _ (fit_own s1 w) (.Dealt owner) _) fun x ⟨ex, bx⟩ => (spec_ok _).2 ?_
        generalize x.setup = y at ex
        subst ex
        rw [to_slice_val, hz] at bx
        exact ⟨⟨fit_with (fit_own s1 w) _ y, br.2⟩, s2 ▸ new, plain, eo, rfl, ⟨su, bx⟩, by simp only [sealedOwn, et, Option.map_some, ho]; rfl⟩
      refine spec_bind (Sealed.delta_spec W fk.fit.by fk.marks.1) fun z hz => ?_
      simp only [full_slice, bind_tc_ok]
      refine spec_bind (bind_spec W sh s1 (.Dealt owner) _) fun x ⟨ex, bx⟩ => (spec_ok _).2 ?_
      generalize x.setup = y at ex
      subst ex
      rw [to_slice_val, hz] at bx
      exact ⟨⟨fit_with s1 _ y, br.2⟩, s2 ▸ new, plain, eo, rfl, ⟨su, bx⟩,
        by show bytes sh.own.val = ownKey _ (bytes sh.group.kid.val) _ (vectors sh); rw [s4, hown, s2, s6, hv, hv']⟩
    | Err e =>
      simp only [bind_tc_ok, Take.passed_on, spec_ok]
      have none : ¬ ∃ sh, Brings p (bytes owner.val) (bytes k.«name».val) j.val (bytes pk.val) (bytes dealt.val) sh := fun ⟨sh, h⟩ =>
        hr.2 ⟨sh, h.1, one h, UScalar.eq_of_val_eq h.2.1, by rw [(brought h).2, hv']⟩
      exact ⟨by rw [hr.1]; (try rw [if_neg past]); rw [if_neg fun ⟨sh, h, _⟩ => none ⟨sh, h⟩, if_neg none], fun ⟨sh, h, _⟩ => none ⟨sh, h⟩⟩

end Refine.NunatakCores.Proof
