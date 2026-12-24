import Refine.Gyre.Proof.UseKey
import Refine.Gyre.Proof.Transport
/-! # Shares for newcomers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre _root_.Gyre.Engine _root_.Gyre.Circuit
variable [X : gyre.Ext] {O : Party.Oracles} {x : member.Member} {y : Party.Member} {r : Party.Run} {req : Party.Request}

theorem put_at {v : field.Shares} {n : ℕ} {f g : ℕ → Fq} {c : Usize} {z : U32} {β : Type} {k : (U32 → alloc.vec.Vec U32) → Result β}
    {Q : β → Prop} (h : Has v.val n fun i => if i < c.val then g i else f i) (hc : c.val < n) (hz : Is z (g c.val))
    (hk : ∀ back : U32 → alloc.vec.Vec U32, Has (back z).val n (fun i => if i < c.val + 1 then g i else f i) → k back ⦃ Q ⦄) :
    (do let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) v c
        k back) ⦃ Q ⦄ := by
  have := h.1
  step as ⟨w, back, _, eb⟩
  refine hk back ?_
  rw [eb, alloc.vec.Vec.set_val_eq]
  refine (h.set (i := c.val) hz).congr fun i _ => ?_
  by_cases e : i = c.val
  · subst e; rw [Function.update_self, if_pos (by omega)]
  · rw [Function.update_of_ne e]; exact if_congr (by omega) rfl rfl
theorem padded_spec {party : U32} {share : field.Shares} {s p τ : ℕ → Fq} {f n : ℕ} (hs : Reads x.key.val 1280 s) (hp : Has share.val 1280 p)
    (hτ : Reads x.fresh.val n τ) (hn : 1280 * f ≤ n) (hf : f ≤ 64) (hj : party.val ≤ 128)
    (hw : task.Task.work_values x.task ⦃ m => m.val = f * 1280 ⦄) : online.Member.padded x party share ⦃ z => Has z.val 1280 fun i =>
      p i + (s i + ∑ k ∈ Finset.range f, (party.val : Fq) ^ (k + 1) * τ (1280 * k + i)) ⦄ := by
  have := N1_val
  have hq : Is party party.val := ⟨by unfold q; omega, rfl⟩
  unfold online.Member.padded online.Member.padded_loop0 online.Member.padded_loop1
  refine spec_bind (index_loop _ (fun c (z : field.Shares) => Has z.val 1280 fun i => if i < c then p i + s i else p i)
    (fun z : member.Member × field.Shares => z.1 = x ∧ Has z.2.val 1280 fun i => p i + s i) _ _ _ (by simp) (by simpa using hp) ?_ ?_) ?_
  · intro c it it' z hc e h
    simp only [online.Member.padded_loop0.body, e, bind_tc_ok]
    exact spec_bind (read_vec h.reads rfl (by omega)) fun _ a1 => spec_bind (read_vec hs rfl (by omega)) fun _ a2 =>
      spec_bind (add_is a1 a2) fun _ a3 => put_at h (by omega) (a3.of_eq (by simp)) fun back hb => (spec_ok _).2 ⟨_, rfl, hb⟩
  · intro it it' z e h
    simp only [online.Member.padded_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h.congr fun i hi => if_pos (by omega)⟩
  rintro ⟨x', sh⟩ ⟨h0, h1⟩
  obtain rfl : x = x' := h0.symm
  refine spec_bind hw fun m hm => ?_
  step as ⟨f', hf'⟩
  have ef : f'.val = f := by rw [hf', hm, N1_val]; omega
  let G (j i : ℕ) : Fq := p i + (s i + ∑ k ∈ Finset.range j, (party.val : Fq) ^ (k + 1) * τ (1280 * k + i))
  refine index_loop _ (fun j (z : field.Shares × field.Shares × U32) => z.1 = x.fresh ∧ Has z.2.1.val 1280 (G j) ∧
    Is z.2.2 ((party.val : Fq) ^ j)) _ _ _ _ (by simp) ⟨rfl, h1.congr fun i _ => by simp [G], by simpa using is_one⟩ ?_ ?_
  · rintro j it it' ⟨_, z, pw⟩ hj' e ⟨rfl, h2, h3⟩
    simp only [online.Member.padded_loop1.body, e, bind_tc_ok, online.Member.padded_loop1_loop0]
    refine spec_bind (mul_is h3 hq) fun pw' h4 => spec_bind (index_loop _
      (fun c (z : field.Shares × field.Shares) => z.1 = x.fresh ∧ Has z.2.val 1280 fun i => if i < c then G (j.val + 1) i else G j.val i)
      (fun z => z.1 = x.fresh ∧ Has z.2.val 1280 (G (j.val + 1))) _ _ _ (by simp) ⟨rfl, by simpa using h2⟩ ?_ ?_) ?_
    · rintro c it it' ⟨_, z⟩ hc e ⟨rfl, h⟩
      simp only [online.Member.padded_loop1_loop0.body, e, bind_tc_ok]
      refine spec_bind (read_vec h.reads rfl (by omega)) fun _ a1 => ?_
      step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
      rw [N1_val] at e1
      refine spec_bind (read_vec hτ (k := 1280 * j.val + c.val) (by omega) (by omega)) fun _ a2 => spec_bind (mul_is h4 a2) fun _ a3 =>
        spec_bind (add_is a1 a3) fun _ a4 => ?_
      rw [← alloc.vec.Vec.index_mut_slice_index]
      refine put_at (v := z) h (by omega) (a4.of_eq ?_) fun back hb => (spec_ok _).2 ⟨_, rfl, rfl, hb⟩
      simp only [G, lt_irrefl, if_false, Finset.sum_range_succ, pow_succ]; ring
    · rintro it it' ⟨_, z⟩ e ⟨rfl, h⟩
      simp only [online.Member.padded_loop1_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h.congr fun i hi => if_pos (by omega)⟩
    rintro ⟨_, z'⟩ ⟨rfl, h5⟩
    exact (spec_ok _).2 ⟨_, rfl, rfl, h5, h4.of_eq (pow_succ _ _).symm⟩
  · rintro it it' ⟨_, z, pw⟩ e ⟨-, h2, -⟩
    simp only [online.Member.padded_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ef ▸ h2⟩
theorem wipe_bytes {N : Usize} (a : Array U8 N) : Array.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ :=
  spec_bind (each_ends _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial
/-- The parcel of newcomer `j`, for its share `g`. -/
def parcelOf (O : Party.Oracles) (y : Party.Member) (view ek : Bytes) (j : ℕ) (g : ℕ → Fq) : Bytes :=
  (Party.linkTo O y.link ek).elim [] fun (ct, secret) =>
    ct ++ Party.pack ((List.range 1280).map fun i => O.givePad secret y.batch.sid y.me j view ct i + g i)
theorem parcel_spec (hA : Answers O) (h : Live O true x y r) (hc : ¬ Cleared x) {party : U32} {key : Slice U8} {s τ : ℕ → Fq} {f n : ℕ}
    (hs : Reads x.key.val 1280 s) (hτ : Reads x.fresh.val n τ) (hn : 1280 * f ≤ n) (hf : f ≤ 64) (hj : party.val ≤ 128)
    (hw : task.Task.work_values x.task ⦃ m => m.val = f * 1280 ⦄) : online.Member.parcel x party key ⦃ z => z.val.length ≤ 5248 ∧
      bytes z.val = parcelOf O y r.view (bytes key.val) party.val fun i =>
        s i + ∑ k ∈ Finset.range f, (party.val : Fq) ^ (k + 1) * τ (1280 * k + i) ⦄ := by
  have := N1_val; have big := @usize_big
  unfold online.Member.parcel parcelOf
  refine spec_bind (link_to_spec _ key hA) ?_
  rw [← h.base.link hc]
  rintro (_ | ⟨out, secret⟩) ⟨h1, h2⟩ <;> rw [← h1]
  · exact (spec_ok _).2 ⟨by simp, rfl⟩
  have lo := h2 _ rfl
  step as ⟨a, ea⟩
  refine spec_bind (hA.givePad _ _ _ _ _ _) fun pad hp => spec_bind (padded_spec hs (holds_range.1 hp) hτ hn hf hj hw) fun z hz => ?_
  have lz := hz.1
  refine spec_mono (pack_spec _ _ _ _ _ (by simp) (by rw [deref_val]; omega) (by
    rw [deref_val, N1_val]; simpa [List.take_of_length_le lz.le] using holds_range.2 hz) (by
    simp only [List.length_map, List.length_range]; exact le_trans (by rw [lo]; decide) big)) fun w hw => ⟨?_, ?_⟩
  · rw [← bytes_length, hw, List.length_append, bytes_length, lo, Party.pack_length]; simp; decide
  · rw [hw, ea, h.joined.shape.sid, h.view, h.base.me.1]; rfl
theorem gift_value (f : ℕ) (s1 : Vec 5 Fq) (τ : ℕ → Fq) {n j i : ℕ} (hj : j < n) (hi : i < 1280) :
    ((Party.upTo n).flatMap (Party.gift f s1 τ)).getD (1280 * j + i) 0 =
      nth s1 i + ∑ k ∈ Finset.range f, ((j + 1 : ℕ) : Fq) ^ (k + 1) * τ (1280 * k + i) := by
  have l (a) : (Party.gift f s1 τ a).length = 1280 := List.length_ofFn
  have e : Party.upTo n = List.range' 1 j ++ (j + 1) :: List.range' (j + 2) (n - j - 1) := by
    rw [Party.upTo, show n = j + ((n - j - 1) + 1) by omega, ← List.range'_append_1, List.range'_succ]
    congr 2 <;> [omega; congr 1] <;> omega
  have lj : ((List.range' 1 j).flatMap (Party.gift f s1 τ)).length = 1280 * j := by simp [List.length_flatMap, l, mul_comm]
  rw [e, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), lj,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [l]; exact hi), Party.gift, List.getElem?_ofFn, dif_pos hi,
    nth_lt s1 (show i < 5 * 256 from hi)]
  rfl
attribute [local irreducible] List.range Party.pack in
theorem says_give (hA : Answers O) (h : Live O true x y r) (hk : x.task.kind = .Reshare) (id : task.Identity) {c} (hc : c ∈ y.task.target)
    {τ n} (hn : 1280 * c.f ≤ n) (harm : Armed x) (hτ : Streams x.fresh n τ) :
    online.Member.give x id ⦃ v x' => Says O true x (y.enter O E Ends (some (caller x id)) req r
      (.tell (c.all.flatMap (Party.gift c.f y.s1 τ)) .stop)) v x' ⦄ := by
  have big := @usize_big
  have kind : y.task.kind = .reshare := by rw [h.base.task.kind, hk]; rfl
  obtain ⟨next, hx, rfl⟩ := Option.map_eq_some_iff.1 (h.base.task.target.symm.trans hc)
  have vc := (h.base.valid.2.2.1 _ hc).1
  have kc : Keyed next := .of_valid vc
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (h.base.valid.2.2.2.1.2 (by rw [kind]; nofun))
  obtain ⟨s', hs', -⟩ := h.base.sharing hs
  have armed := harm (h.base.key rfl).1
  have hkey := (holds_ofFn.1 ((h.base.key rfl).2 armed s' hs').1).reads
  have few := kc.few
  have ln : (committee next).keys.length = next.keys.val.length := by simp [committee, strings]
  have hf : (committee next).f ≤ 64 := by have := vc.2.1; have := vc.2.2.1; omega
  have hw : task.Task.work_values x.task ⦃ m => m.val = (committee next).f * 1280 ⦄ :=
    spec_mono (task_work_values_spec _ _ h.base.task h.base.valid) fun m hm => by
      simpa [hk, Party.Task.values, kind, show y.task.target = _ from hc] using hm
  let P (j : ℕ) := parcelOf O y r.view ((committee next).linkKey j) j fun i =>
    nth y.s1 i + ∑ k ∈ Finset.range (committee next).f, (j : Fq) ^ (k + 1) * τ (1280 * k + i)
  unfold online.Member.give
  rw [hx]
  unfold online.Member.give_loop
  refine spec_bind (index_loop _ (fun k (z : alloc.vec.Vec U8 × alloc.vec.Vec U8) => z.1.val.length ≤ 64 * k ∧ z.2.val.length ≤ 5248 * k ∧
      bytes z.1.val = ((Party.upTo k).map P).flatMap (O.digest 23) ∧ bytes z.2.val = ((Party.upTo k).map P).flatten)
    (fun z => z.1.val.length ≤ 64 * 128 ∧ z.2.val.length ≤ 5248 * 128 ∧ bytes z.1.val = ((committee next).all.map P).flatMap (O.digest 23) ∧
      bytes z.2.val = ((committee next).all.map P).flatten) _ _ _ (by simp) ⟨by simp, by simp, rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨ds, ps⟩ hk' e ⟨l1, l2, h1, h2⟩
    have hk' : k.val < next.keys.val.length := hk'
    simp only [online.Member.give_loop.body, e, bind_tc_ok, ← hx]
    dsimp only at l1 l2 h1 h2
    step as ⟨i8, e8⟩; step as ⟨i9, e9⟩; step as ⟨i10, e10⟩; step as ⟨i11, e11⟩
    have v9 : i9.val = k.val + 1 := by scalar_tac
    have v11 : i11.val = k.val + 1 := by scalar_tac
    refine spec_bind (committee_link_key_spec next i11 ⟨by omega, by omega⟩ kc hA) fun ek ⟨hek, _⟩ =>
      spec_bind (parcel_spec hA h armed hkey (holds_range.1 hτ).reads hn hf (by omega) hw) fun p ⟨lp, hp⟩ =>
      spec_bind (digest_spec hA _ _) fun d hd => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun ds' e1 =>
      spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val]; omega)) fun ps' e2 => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩
    · rw [e1]; simp; omega
    · rw [e2, deref_val]; simp; omega
    · rw [e1, bytes_append, h1, to_slice_val, hd, deref_val, hp, hek, v9, v11, Party.upTo, Party.upTo, List.range'_concat]
      simp [P, add_comm]
    · rw [e2, bytes_append, h2, deref_val, hp, hek, v9, v11, Party.upTo, Party.upTo, List.range'_concat]
      simp [P, add_comm]
  · rintro it it' ⟨ds, ps⟩ e ⟨l1, l2, h1, h2⟩
    simp only [online.Member.give_loop.body, e, bind_tc_ok]
    have : (alloc.vec.Vec.len next.keys).val = next.keys.val.length := rfl
    exact (spec_ok _).2 ⟨_, rfl, by dsimp only at l1 ⊢; omega, by dsimp only at l2 ⊢; omega, by rw [Party.Committee.all, ln]; exact h1,
      by rw [Party.Committee.all, ln]; exact h2⟩
  rintro ⟨ds, ps⟩ ⟨l1, l2, h1, h2⟩
  dsimp only at l1 l2 h1 h2
  have what : online.give_statement x.task_name x.shape.session x.view ds.deref ⦃ d =>
      bytes d.val = O.digest 22 (y.task.name O ++ y.batch.sid ++ r.view ++ bytes ds.val) ⦄ := by
    unfold online.give_statement
    step as ⟨a, ea⟩; step as ⟨b0, e0⟩; step as ⟨a1, ea1⟩; step as ⟨b1, e1⟩; step as ⟨a2, ea2⟩; step as ⟨b2, e2⟩
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val]; simp [*]; omega)) fun b3 e3 =>
      spec_mono (digest_spec hA _ _) fun d hd => ?_
    rw [hd, deref_val, e3, deref_val, e2, e1, e0, ea, ea1, ea2]
    simp only [bytes_append, to_slice_val, h.base.called, h.joined.shape.sid, h.view, of_given_val]
  refine spec_bind what fun d hd => ?_
  simp only [lift, bind_tc_ok]
  have l0 : (alloc.slice.Slice.into_vec (Array.make 1#usize [message.GIVE] (by simp)).to_slice).val.length = 1 := by
    rw [← bytes_length, one_byte]; rfl
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val, l0]; omega)) fun o1 e1 =>
    spec_bind (identity_sign_spec id _ d _ hA) fun sg hsg => ?_
  rw [given_bytes, identity_sign_eq] at hsg
  have ls : sg.val.length = 4627 := by rw [← bytes_length, hsg, identity_sign_length hA]
  have l1' : o1.val.length ≤ 1 + 64 * 128 := by rw [e1, List.length_append, l0, deref_val]; omega
  refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val]; omega)) fun o2 e2 =>
    spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by rw [deref_val, e2, List.length_append, deref_val]; omega)) fun o3 e3 => ?_
  step as ⟨z, _⟩; step as ⟨z1, ez⟩; step as ⟨z2, _⟩
  refine spec_bind (wipe_bytes _) fun a _ => (spec_ok _).2 ?_
  have gone : z1.val = [] := by simpa using ez
  simp only [Party.Member.enter, if_pos kind, ← hx]
  refine ⟨rfl, rfl, ?_, ended_inv (r := { r with plan := .stop })
    { h.base with link := fun c => absurd ⟨hk, gone⟩ c, key := fun e => ⟨(h.base.key e).1, fun c => absurd ⟨hk, gone⟩ c⟩ } { h.joined with } h.many h.vote h.locked
    { h.links with } rfl rfl rfl⟩
  have eP : (committee next).all.map P = y.task.target.elim [] fun c => c.all.map fun j => (Party.linkTo O y.link (c.linkKey j)).elim []
      fun (ct, secret) => ct ++ Party.pack ((List.range 1280).map fun i => O.givePad secret y.batch.sid y.me j r.view ct i +
        ((committee next).all.flatMap (Party.gift (committee next).f y.s1 τ)).getD (1280 * (j - 1) + i) 0) := by
    rw [show y.task.target = _ from hc]
    refine List.map_congr_left fun j hj => ?_
    simp only [P, parcelOf]
    refine congrArg (Option.elim _ []) (funext fun a => ?_)
    refine congrArg (fun l => a.1 ++ Party.pack l) (List.map_congr_left fun i hi => ?_)
    simp only [Party.Committee.all, Party.upTo, List.mem_range'_1] at hj
    rw [Party.Committee.all, gift_value _ _ _ (by omega) (List.mem_range.1 hi), show j - 1 + 1 = j by omega]
  show bytes o3.val = y.give O (caller x id) r _
  rw [Party.Member.give, ← eP, ← h1, ← h2, e3, e2, e1, bytes_append, bytes_append, bytes_append, one_byte, deref_val, deref_val,
    deref_val, hsg, hd]
  unfold message.GIVE; rfl
end Refine.Gyre
