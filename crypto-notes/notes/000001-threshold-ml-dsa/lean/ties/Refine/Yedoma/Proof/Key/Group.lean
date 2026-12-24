import Refine.Yedoma.Proof.Key.Pure
import Refine.Mldsa.Proof.Parts
import Fips204.Proof.RoundTrips
/-! # Groups -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open _root_.seed_engine (keys.Keys Abort)
open Refine.SeedEngine (Matches Words64 orOrder orElse pack split unpack unpackQ digest Either originBytes)
open Refine.SeedEngine.Seal (delta)
open Refine.SeedEngine.Proof
open Common (Bytes q)
open Fips204 (ml65 real)

theorem matches_cases {α β : Type} {rel : α → β → Prop} {r} {x : Except Abort β} (h : Matches rel r x) :
    (∃ e, r = .Err e ∧ x = .error e) ∨ ∃ a b, r = .Ok a ∧ x = .ok b ∧ rel a b := by
  cases r <;> cases x
  · exact h.elim
  · exact .inr ⟨_, _, rfl, rfl, h⟩
  · exact .inl ⟨_, rfl, congrArg _ (Eq.symm h)⟩
  · exact h.elim
theorem from_slice_val {α : Type} {N : Usize} (a : Array α N) (s : Slice α) (h : s.val.length = N.val) : (a.from_slice s).val = s.val := by
  simp only [Array.from_slice]
  rw [dif_pos h]
  simp
theorem list_slice {α : Type} (a b : ℕ) (l : List α) : List.slice a b l = (l.drop a).take (b - a) := rfl
theorem Group.pk_take {G : Group} (h : G.rho.length = 32) : G.pk.take 32 = G.rho := by
  rw [Group.pk, Fips204.pkEncode_form]; exact List.take_left' h

theorem group_new_spec (c : profile.Profile) (holders kid : Tag) (rho : Array U8 32#usize) (t : Array Mldsa.Poly 6#usize)
    (ht : Residues q 1536 (flat t.val)) :
    key.Group.new c holders kid rho t ⦃ r => Option.Rel IsGroup r
      (if Group.Expands ⟨.of c, holders, kid, bytes rho.val, flat t.val⟩ then some ⟨.of c, holders, kid, bytes rho.val, flat t.val⟩ else none) ⦄ := by
  have lt : t.val.length = 6 := by simp
  have red : Mldsa.AllRed t.to_slice.val 6 := by have := allRed_iff.2 ht.2; rwa [lt, ← to_slice_val] at this
  unfold key.Group.new
  refine spec_bind (Mldsa.try_expand_a_exact _ rho) ?_
  rintro ⟨a, whole⟩ ⟨ha, hz, hw⟩
  step as ⟨n, hn⟩
  have hn : n.val = 1952 := hn
  step as ⟨pk, hpk⟩
  simp only [Array.to_slice_mut, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have lp : pk.val.length = 1952 := by rw [hpk, List.length_replicate, hn]
  refine spec_bind (Mldsa.split_public_spec .MlDsa65 rho t.to_slice _ red (show 1952 ≤ pk.val.length by omega)) ?_
  rintro ⟨t0, s2⟩ ⟨-, -, -, hw2⟩
  step as ⟨tr, htr⟩
  have within : Fips204.Within (-1) 1023 ((polys 6 (flat t.val)).map (·.map fun x => (Fips204.power2Round x).1)) := by
    intro i j
    simp only [Vector.getElem_map, Fin.getElem_fin, Fips204.power2Round]
    have := ZMod.val_lt (polys 6 (flat t.val))[i.val][j.val]
    generalize ZMod.val (polys 6 (flat t.val))[i.val][j.val] = x at this
    have hq : x < 8380417 := this
    simp only [Common.modpm, show (2 : ℤ) ^ Fips204.d = 8192 from rfl]
    split <;> omega
  let G : Group := ⟨.of c, holders, kid, bytes rho.val, flat t.val⟩
  have lk : G.pk.length = 1952 := ((Fips204.roundTrips_hold ml65 (Mldsa.par_stock .MlDsa65)).1 _ _ (show (bytes rho.val).length = 32 by simp) within).1
  have epk : bytes s2.val = G.pk := by
    have e : Mldsa.vq t.to_slice.val 6 = polys 6 (flat t.val) := by rw [to_slice_val]; exact vq_flat _ _ lt.ge
    have w : bytes s2.val = (bytes pk.val).take 0 ++ Fips204.pkEncode ml65 (bytes rho.val)
        ((Mldsa.vq t.to_slice.val 6).map (·.map fun x => (Fips204.power2Round x).1)) ++ (bytes pk.val).drop (0 + (Fips204.pkEncode ml65
          (bytes rho.val) ((Mldsa.vq t.to_slice.val 6).map (·.map fun x => (Fips204.power2Round x).1))).length) := hw2.1
    rw [e] at w
    rw [w, List.take_zero, List.nil_append, List.drop_of_length_le (by rw [bytes_length, lp, zero_add]; exact lk.ge), List.append_nil]; rfl
  have eg : Group.of ⟨c, holders, kid, ⟨s2⟩, tr, a, t⟩ = G := by
    show (⟨_, _, _, (bytes s2.val).take 32, _⟩ : Group) = _
    rw [epk, Group.pk_take (by simp [G])]
  have ew : whole = true ↔ G.Expands := by rw [hw]; rfl
  split
  · rename_i x
    refine (spec_ok _).2 ?_
    rw [if_pos (ew.1 x)]
    refine .some ⟨⟨?_, ?_, ?_⟩, eg⟩ <;> rw [eg]
    · exact ⟨by simp [G], ht, ew.1 x⟩
    · exact ⟨epk, by rw [htr, deref_val, vec_mk_val, epk]; rfl⟩
    · exact ⟨ha, hz⟩
  · rename_i x
    refine (spec_ok _).2 ?_
    rw [if_neg (mt ew.2 x)]
    exact .none

theorem group_encode_spec (W : Words64) (g : key.Group) (h : GroupSound g) : key.Group.encode g ⦃ r => bytes r.val = (Group.of g).bytes ⦄ := by
  have lr : ((bytes g.pk.val).take 32).length = 32 := h.parts.1
  have lp : 32 ≤ g.pk.val.length := by rw [List.length_take, bytes_length] at lr; omega
  have lt : g.t.val.length = 6 := by simp
  have ht : ∀ x ∈ flat g.t.val, x < q := h.parts.2.1.2
  have um := Take.usize_max W
  unfold key.Group.encode
  step with group_bytes_spec as ⟨n, hn⟩
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with extend_spec (alloc.vec.Vec.with_capacity U8 n) a.to_slice (by simp; omega) as ⟨o1, h1⟩
  step with extend_spec o1 g.holders.to_slice (by simp [h1]; omega) as ⟨o2, h2⟩
  step with extend_spec o2 g.kid.to_slice (by simp [h2, h1]; omega) as ⟨o3, h3⟩
  step as ⟨s3, hs3, l3⟩
  have l3 : s3.val.length = 32 := l3
  step with extend_spec o3 s3 (by simp [h3, h2, h1, l3]; omega) as ⟨o4, h4⟩
  have e4 : bytes o4.val = (Profile.of g.profile).bytes ++ bytes g.holders.val ++ bytes g.kid.val ++ (bytes g.pk.val).take 32 := by
    rw [h4, h3, h2, h1, hs3, ← ha, ← bytes_take]
    simp [list_slice]
  have l4 : o4.val.length = 168 := by
    have := congrArg List.length e4
    simpa [Profile.bytes_length, lr] using this
  unfold key.Group.encode_loop
  refine index_loop _ (fun i (o : alloc.vec.Vec U8) => bytes o.val = bytes o4.val ++ pack 23 (flat (g.t.val.take i))) _ _ _ _ (by simp)
    (by simp [pack, le]) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < 6 := hi
    simp only [key.Group.encode_loop.body, e, bind_tc_ok]
    have lo : o.val.length = 168 + 736 * i.val := by
      have := congrArg List.length ho
      simp only [bytes_length, List.length_append, l4, pack_length, group_flat_length, List.length_take, Array.length_eq] at this
      simp at this; omega
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have mem : x ∈ g.t.val := by rw [hx]; exact List.getElem_mem _
    have red : ∀ z ∈ x.val, z.val < 2 ^ 23 := fun z hz =>
      (ht _ (List.mem_flatMap.2 ⟨x, mem, List.mem_map_of_mem hz⟩)).trans q_lt
    step with put_values_spec W o y 23#usize (by omega) (by simp [hy]) (by simp) (by simpa [hy] using red) as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    have et : g.t.val.take (i.val + 1) = g.t.val.take i.val ++ [x] := by rw [hx]; exact (List.take_append_getElem _).symm
    rw [ho', ho, et, flat_append, pack_append (m := 736 * i.val) _ (by simp; omega) fun z hz =>
      (ht z (by obtain ⟨u, hu, hz⟩ := List.mem_flatMap.1 hz; exact List.mem_flatMap.2 ⟨u, List.mem_of_mem_take hu, hz⟩)).trans q_lt]
    simp [hy]
  · intro it it' o e ho
    simp only [key.Group.encode_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho, e4, List.take_of_length_le (l := g.t.val) (by simp)]; rfl

theorem group_rows (v : alloc.vec.Vec U32) (hv : v.val.length = 1536) (t : Array Mldsa.Poly 6#usize) :
    key.Group.decode_loop ⟨0#usize, 6#usize⟩ v t ⦃ r => flat r.val = nats v.val ⦄ := by
  unfold key.Group.decode_loop
  refine index_loop _ (fun i (r : Array Mldsa.Poly 6#usize) => flat (r.val.take i) = nats (v.val.take (256 * i))) _ _ _ _ (by simp)
    (by simp [nats]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 6 := hi
    simp only [key.Group.decode_loop.body, e, bind_tc_ok]
    step as ⟨a, back, ha, hback⟩
    simp only [Array.to_slice_mut, lift, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s1, hs1, ls1⟩
    have l1 : s1.val.length = 256 := by have : s1.val.length = i3.val - i1.val := ls1; omega
    step with core.slice.Slice.copy_from_slice.step_spec _ _ _ (show a.to_slice.length = s1.length by simp [l1]) as ⟨s2, hs2⟩
    refine ⟨_, rfl, ?_⟩
    subst hback hs2
    have lr : r.val.length = 6 := by simp
    rw [Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega), flat_append, hr,
      show 256 * (i.val + 1) = 256 * i.val + 256 by omega, List.take_add, nats_append]
    simp only [Option.toList_some, flat_cons, flat_nil, List.append_nil, from_slice_val a s2 l1, hs1, list_slice, e1,
      show i3.val - 256 * i.val = 256 by omega]
  · intro it it' r e hr
    simp only [key.Group.decode_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp), List.take_of_length_le (by simp [hv])] at hr

theorem group_decode_spec (W : Words64) (b : Slice U8) :
    key.Group.decode b ⦃ r => Matches (fun g G => IsGroup g G ∧ G.Formed) r (Group.decode (bytes b.val)) ⦄ := by
  unfold key.Group.decode
  step as ⟨n, hn⟩
  split
  · refine (spec_ok _).2 ?_
    rw [Group.decode, if_pos (by rw [bytes_length]; scalar_tac)]; rfl
  rename_i c
  have c : b.val.length = 4584 := by scalar_tac
  rw [Group.decode, if_neg (by rw [bytes_length]; omega)]
  step as ⟨s, hs⟩
  step as ⟨r, hr⟩
  have e8 : bytes s.val = (bytes b.val).take 8 := by rw [hs, list_slice, bytes_take]; rfl
  rw [e8] at hr
  rcases matches_cases hr with ⟨e, rfl, he⟩ | ⟨c1, p, rfl, he, rfl⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, he]
    exact (spec_ok _).2 rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, he]
  step as ⟨s1, hs1⟩
  step with take_residues_spec W s1 1536#usize (by simp) as ⟨r1, hr1⟩
  have e168 : bytes s1.val = (bytes b.val).drop 168 := by rw [hs1, bytes_drop]
  have hr1 : Matches SeedEngine.Hold r1 (orElse .Malformed (unpackQ 1536 ((bytes b.val).drop 168))) := e168 ▸ hr1
  rcases Take.cases hr1 with ⟨rfl, e⟩ | ⟨v, l, rfl, e, hv⟩
  · simp only [bind_tc_ok, Take.passed_on, e]
    exact (spec_ok _).2 rfl
  have hv : nats v.val = l := hv
  have res := unpackQ_residues e
  simp only [bind_tc_ok, e, Array.to_slice_mut, lift]
  step as ⟨s3, hs3, l3⟩
  step as ⟨s4, hs4⟩
  step as ⟨s6, hs6, l6⟩
  step as ⟨s7, hs7⟩
  step as ⟨s9, hs9, l9⟩
  step as ⟨s10, hs10⟩
  subst hs4 hs7 hs10
  step with group_rows v (by rw [← nats_length, hv, res.1]) as ⟨t1, ht1⟩
  rw [hv] at ht1
  refine spec_bind (group_new_spec c1 _ _ _ t1 (ht1 ▸ res)) fun o ho => ?_
  have a1 : (Array.repeat 64#usize 0#u8).from_slice s4 = tagOf ((bytes b.val).drop 8) :=
    (tagOf_eq (by rw [from_slice_val _ _ l3, hs3, list_slice, bytes_take, bytes_drop])).symm
  have a2 : (Array.repeat 64#usize 0#u8).from_slice s7 = tagOf ((bytes b.val).drop 72) :=
    (tagOf_eq (by rw [from_slice_val _ _ l6, hs6, list_slice, bytes_take, bytes_drop])).symm
  have a3 : bytes ((Array.repeat 32#usize 0#u8).from_slice s10).val = ((bytes b.val).drop 136).take 32 := by
    rw [from_slice_val _ _ l9, hs9, list_slice, bytes_take, bytes_drop]
  rw [a1, a2, a3, ht1] at ho
  simp only [orElse, Bind.bind, Except.bind, core.option.Option.ok_or]
  split at ho
  · rename_i x
    cases ho with | some ho =>
    rw [if_pos x]
    exact (spec_ok _).2 ⟨ho, (Profile.decode_ok he).1, ho.2 ▸ ho.1.parts.1, res, x⟩
  · rename_i x
    cases ho
    rw [if_neg x]
    exact (spec_ok _).2 rfl

theorem array_clone' {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = .ok x) (a : Array T N) :
    core.array.CloneArray.clone inst a = .ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem group_clone (g : key.Group) : key.Group.Insts.CoreCloneClone.clone g = ok g := by
  have h1 := array_clone' (N := 256#usize) core.clone.CloneU32 fun _ => rfl
  have h2 (N : Usize) := array_clone' (N := N) (core.clone.CloneArray 256#usize core.clone.CloneU32) h1
  have h3 := array_clone' (N := 8#usize) (core.clone.CloneArray 7#usize (core.clone.CloneArray 256#usize core.clone.CloneU32)) (h2 _)
  simp [key.Group.Insts.CoreCloneClone.clone, profile.Profile.Insts.CoreCloneClone.clone, mldsa.ring.Matrix.Insts.CoreCloneClone.clone,
    array_clone, vec_clone, h2, h3, lift]

end Refine.Yedoma
