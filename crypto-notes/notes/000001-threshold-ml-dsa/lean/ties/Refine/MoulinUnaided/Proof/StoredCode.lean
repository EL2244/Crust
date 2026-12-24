import Refine.MoulinUnaided.Proof.StoredTask
import Refine.MoulinUnaided.Proof.OpenV
/-! # src/share.rs, with the channel of a task and the names -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical
open Ring (Patch blocks sliced_at)
theorem holding_of {ty m n} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) : Holding l (List.ofFn x) := by
  unfold Holding; rw [h, List.map_ofFn]; rfl
theorem stored_below_of {ty m n} [NeZero m] {l : List (UScalar ty)} {v : List (ZMod m)} (h : Holding l v) (hn : v.length = n) :
    Below m l (fun i : Fin n => v[i.val]'(hn ▸ i.2)) ∧ List.ofFn (fun i : Fin n => v[i.val]'(hn ▸ i.2)) = v := by
  subst hn
  exact ⟨h.trans (by rw [← List.ofFn_getElem_eq_map]), List.ofFn_getElem ..⟩
theorem lens : moulin_core.fips.LEN_K = ok 1536#usize ∧ moulin_core.fips.LEN_L = ok 1280#usize := by
  have a : moulin_core.fips.LEN_K ⦃ r => r = 1536#usize ⦄ := by unfold moulin_core.fips.LEN_K moulin_core.fips.K moulin_core.fips.N; step*
  have b : moulin_core.fips.LEN_L ⦃ r => r = 1280#usize ⦄ := by unfold moulin_core.fips.LEN_L moulin_core.fips.L moulin_core.fips.N; step*
  obtain ⟨_, e, rfl⟩ := spec_imp_exists a; obtain ⟨_, e', rfl⟩ := spec_imp_exists b; exact ⟨e, e'⟩
theorem vec_clone {α : Type} (i : core.clone.Clone α) (v : alloc.vec.Vec α) (h : ∀ x, i.clone x = ok x) :
    alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice) (clone := i.clone) fun x _ => h x)
  subst h; simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok]
theorem pack_length {m n} (x : Fin n → ZMod m) : (packMod (List.ofFn x)).length = (n * bitsOf m + 7) / 8 := by simp [packMod]
variable [X : Ext] (w : Wide) {t : task.Task} (ht : t.signers.val.length < 256) (dm : t.design = labels.NAME)
include w
section
include ht dm
theorem channel_party (few : t.signers.val.length ≤ 128) {m j : Usize} (hm : m.val ≤ 128 ∧ (t.kind ≠ .Reshare → m.val = 0))
    (hj : j.val < t.signers.val.length + m.val) {k : alloc.vec.Vec U8} {key : ℕ → Bytes}
    (hk : k.val.length = 32 * (t.signers.val.length + m.val) ∧ ∀ i < t.signers.val.length + m.val,
      key i = ((bytes k.val).drop (32 * i)).take 32) (seed) (seeded : seed = none → t.kind ≠ .Batch) :
    channel.Channel.party t m j k seed ⦃ n =>
      ChannelIs n ((jobOf t).channel m.val j.val key true (seed.map (bytes ·.val))) ⦄ := by
  unfold channel.Channel.party parties.Parties.of
  simp only [vec_clone core.clone.CloneU8 _ fun _ => rfl, bind_tc_ok]
  have kd : (t.kind = .Reshare) = ((jobOf t).kind = 3) := by unfold jobOf; cases t.kind <;> simp
  refine (spec_ok _).2 ⟨by simp only [partiesOf, Job.channel, kd]; rfl, ⟨by simpa [Job.channel, jobOf, nats] using few, hm.1, fun c => hm.2 ?_⟩,
    rfl, by simp [Job.channel, bytes]; rfl, by simp [Job.channel, bytes]; rfl, rfl, rfl, congrArg some (partsOf_eq t dm),
    fun _ e => Option.some.inj e ▸ rfl, rfl, fun e => seeded (Option.map_eq_none_iff.1 e), fun _ => ?_⟩
  · rw [ne_eq, kd]; simpa [Job.channel] using c
  · simp only [Job.channel, Parties.places, Parties.others, jobOf, nats, List.length_map, List.mem_range, List.length_range]
    exact ⟨hj, hk.1, fun i hi => hk.2 i (List.mem_range.1 (List.mem_of_mem_erase hi))⟩
theorem channel_coordinator (few : t.signers.val.length ≤ 128) {m : Usize} (hm : m.val ≤ 128 ∧ (t.kind ≠ .Reshare → m.val = 0)) (key seed)
    (seeded : seed = none → t.kind ≠ .Batch) :
    channel.Channel.coordinator t m seed ⦃ n => ChannelIs n ((jobOf t).channel m.val 0 key false (seed.map (bytes ·.val))) ⦄ := by
  unfold channel.Channel.coordinator channel.Channel.party parties.Parties.of
  simp only [vec_clone core.clone.CloneU8 _ fun _ => rfl, bind_tc_ok, secret_new]
  have kd : (t.kind = .Reshare) = ((jobOf t).kind = 3) := by unfold jobOf; cases t.kind <;> simp
  refine (spec_ok _).2 ⟨by simp only [partiesOf, Job.channel, kd]; rfl, ⟨by simpa [Job.channel, jobOf, nats] using few, hm.1, fun c => hm.2 ?_⟩,
    rfl, by simp [Job.channel, bytes]; rfl, by simp [Job.channel, bytes]; rfl, rfl, rfl, congrArg some (partsOf_eq t dm),
    fun _ e => Option.some.inj e ▸ rfl, rfl, fun e => seeded (Option.map_eq_none_iff.1 e), fun c => by cases c⟩
  rw [ne_eq, kd]; simpa [Job.channel] using c
end
omit w in
theorem find_lt (r : crs.Crs) (seed) (n : U16) : crs.Crs.find r seed n ⦃ i =>
    i.val < r.keys.val.length ↔ ∃ k ∈ r.keys.val, k.seed = seed ∧ k.number = n ⦄ := by
  unfold crs.Crs.find crs.Crs.find_loop
  refine index_loop _ (fun j (i : Usize) => i.val < r.keys.val.length ↔ ∃ k ∈ r.keys.val.take j, k.seed = seed ∧ k.number = n) _ _ _ _
    (by simp) (by simp) (fun j it it' i hj e h => ?_) fun it it' i e h => ?_
  · unfold crs.Crs.find_loop.body
    simp only [e, bind_tc_ok]
    have lt : j.val < r.keys.val.length := by scalar_tac
    step as ⟨k, hk⟩
    have keep (c : ¬ (k.seed = seed ∧ k.number = n)) : i.val < r.keys.val.length ↔
        ∃ k ∈ r.keys.val.take (j.val + 1), k.seed = seed ∧ k.number = n := by
      rw [h, List.take_succ_eq_append_getElem lt, ← hk]; simp [or_and_right, exists_or, c]
    split
    · step as ⟨k', hk'⟩
      obtain rfl : k' = k := hk'.trans hk.symm
      refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ (fun a b => array_eq a b) _ _) fun b hb => ?_
      split
      · refine (spec_ok _).2 ⟨j, rfl, iff_of_true lt ⟨k', ?_, by simp_all, ‹_›⟩⟩
        rw [List.take_succ_eq_append_getElem lt, ← hk]; simp
      · exact (spec_ok _).2 ⟨i, rfl, keep fun c => by simp_all⟩
    · exact (spec_ok _).2 ⟨i, rfl, keep fun c => absurd c.2 ‹_›⟩
  · unfold crs.Crs.find_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem holds_spec' (r : crs.Crs) (seed) (S : Slice U8) (L) (j : Job) (hS : nats S.val = j.signers) :
    crs.Crs.holds r seed S L ⦃ b => b = true ↔ Serves r L (seed.map (bytes ·.val)) j ⦄ := by
  unfold crs.Crs.holds layout.Layout.impl.ciphertexts
  simp only [bind_tc_ok]
  unfold crs.Crs.holds_loop
  refine spec_mono (every_loop _ (fun i => ∃ k ∈ r.keys.val, k.seed.map (bytes ·.val) = seed.map (bytes ·.val) ∧
    k.number.val = (S.val[i]!).val) _ _ (fun i it it' b hi e => ?_) fun it it' b e => ?_) fun b hb => hb.trans ?_
  · unfold crs.Crs.holds_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have ey : y.val = x.val := by scalar_tac
    refine spec_bind (find_lt _ seed y) fun f hf => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [decide_eq_true_eq, Ring.get_of hx, ← ey]
    refine Iff.trans (by scalar_tac) (hf.trans (exists_congr fun k => and_congr_right fun _ => and_congr ?_ (UScalar.eq_equiv _ _)))
    exact ⟨fun e => by rw [e], fun e => Option.map_injective (fun a b c => Aeneas.Std.Array.ext _ _ (bytes_injective c)) e⟩
  · unfold crs.Crs.holds_loop.body
    simp only [e, bind_tc_ok]; rfl
  · rw [Serves, Stocks, ← hS]
    refine and_congr (by simp) ⟨fun a i hi => ?_, fun a i hi => a _ ?_⟩
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
      have hn' : n < S.val.length := by simpa [nats] using hn
      simpa [nats, hn'] using a n (by simpa using hn')
    · rw [getElem!_pos _ _ (by simpa using hi)]; exact List.mem_map_of_mem (List.getElem_mem _)
theorem keys_for_spec {s S} (hs : ShareIs s S) {v : Slice U8} (hv : S.com.Quorum (nats v.val)) {m : Usize}
    (hm : v.val.length ≤ m.val ∧ m.val ≤ 256) : share.Share.keys_for s v m ⦃ k => k.val.length = 32 * m.val ∧
      ∀ i < m.val, S.keyFor (nats v.val) i = ((bytes k.val).drop (32 * i)).take 32 ⦄ := by
  have big := usize_big
  have kl : s.keys.val.length = 32 * S.com.N := by rw [← bytes_length, hs.2.2.2.2.2.1]; exact hs.2.2.2.2.2.2.2.2.2.2.2
  have few := hs.2.1.few
  unfold share.Share.keys_for channel.PAIR_KEY
  step as ⟨n, hn⟩
  step as ⟨z, hz, hz'⟩
  simp only [secret_new, bind_tc_ok]
  let Q (j : ℕ) (x : U8) := x = s.keys.val[32 * ((v.val[j / 32]!).val - 1) + j % 32]!
  have zl : z.val.length = 32 * m.val := by scalar_tac
  unfold share.Share.keys_for_loop
  refine blocks (fun o : alloc.vec.Vec U8 => o.val) (fun _ => True) Q 0 32 _ _ _ z trivial (fun p it it' o hp hn _ hl _ => ?_)
    fun it it' o hn _ h => ?_
  · unfold share.Share.keys_for_loop.body channel.PAIR_KEY
    simp only [hn, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, secret_deref]
    step as ⟨a, ha⟩
    have rng := hv.2.2 a.val (ha ▸ List.mem_map_of_mem (List.getElem_mem _))
    step as ⟨b, hb⟩
    have : b.val = a.val := by scalar_tac
    step as ⟨c, hc⟩
    step as ⟨f, hf⟩
    step as ⟨i3, a3⟩
    step as ⟨i4, a4⟩
    step as ⟨i5, a5⟩
    step as ⟨d, back, t1, t2, t3⟩
    step as ⟨i6, a6⟩
    step as ⟨u, u1, u2⟩
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by rw [t2, u2]; scalar_tac)) fun y hy => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [t3, Nat.zero_add, show i3.val = 32 * p.val by scalar_tac]
    refine Patch.vec (by scalar_tac) (by scalar_tac) fun j hj => ?_
    have := Ring.at_row (n := 32) (c := p.val) hj
    simp only [Q, this.1, this.2, Ring.get_of ha]
    rw [hy, u1, sliced_at (by scalar_tac)]; congr 1; scalar_tac
  · unfold share.Share.keys_for_loop.body
    simp only [hn, bind_tc_ok]
    have ol := h.1.trans zl
    refine (spec_ok _).2 ⟨_, rfl, ol, fun i hi => ?_⟩
    have at' {l : List U8} {a j : ℕ} (h1 : j < (((bytes l).drop a).take 32).length) : (((bytes l).drop a).take 32)[j] = byte l[a + j]! := by
      simp only [List.length_take, List.length_drop, bytes_length] at h1
      rw [getElem!_pos _ _ (by omega)]; simp [bytes]
    simp only [Share.keyFor, nats, List.length_map, ← hs.2.2.2.2.2.1]
    split
    · rename_i c
      have rng := hv.2.2 _ (List.mem_map_of_mem (List.getElem_mem c))
      have e : (List.map (·.val) v.val).getD i 0 = (v.val[i]).val := by simp [c]
      refine List.ext_getElem (by simp only [List.length_take, List.length_drop, bytes_length, e]; omega) fun j h1 h2 => ?_
      have j32 : j < 32 := by simp only [List.length_take] at h1; omega
      have := Ring.at_row (n := 32) (c := i) j32
      rw [at', at', h.2.1 (32 * i + j) (by omega) (by scalar_tac), this.1, this.2, e, getElem!_pos v.val]
    · refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      have j32 : j < 32 := by simpa using h1
      rw [at', h.2.2 _ (.inr (by scalar_tac)), hz, getElem!_pos _ _ (by simp; scalar_tac), List.getElem_replicate, List.getElem_replicate]; rfl
omit w
theorem key_parts {k G} (hk : KeyIs k (Group.pk G)) (ht : Below q k.t.val G.t) : bytes k.matrix.rho.val = List.ofFn G.rho ∧
    moulin_core.pack.write_values moulin_core.field.Fq.Insts.Moulin_coreFieldScalar k.t.deref ⦃ y => bytes y.val = G.tBytes ⦄ :=
  ⟨by rw [← ofFn_fixed 32 _ (by simp), hk.1.1]; rfl,
    write_values_q (deref_val k.t ▸ holding_of ht) (by have := usize_big; simp only [List.length_ofFn]; omega)⟩
theorem image_spec {k G} (hk : KeyIs k (Group.pk G)) (ht : Below q k.t.val G.t) : share.image k ⦃ d => bytes d.val = G.image calls ⦄ := by
  have lab : bytes labels.IMAGE.val = purpose "image" := by unfold labels.IMAGE; rw [toStr_bytes _ (by decide)]; decide
  unfold share.image moulin_core.fips.PublicKey.impl.matrix moulin_core.fips.PublicKey.impl.t
  simp only [lens, bind_tc_ok]
  have tl : k.t.deref.val.length = 1536 := by rw [deref_val]; exact ht.upto.1
  step as ⟨s, s1, s2⟩
  have hs : Upto Word 1280 s.val fun i : Fin 1280 => G.t (i.castLE (by norm_num)) :=
    ⟨s2, fun i _ => by rw [s1, sliced_at (by simp), deref_val]; simpa using ht.upto.2 (i.castLE (by norm_num)) (i.castLE _).2⟩
  refine spec_bind (times_spec hk.1 hs.below) fun u hu => ?_
  simp only [secret_deref, bind_tc_ok, Std.lift]
  refine spec_bind (write_values_q (deref_val u ▸ holding_of hu) (by have := usize_big; simp only [List.length_ofFn]; omega)) fun v hv => ?_
  change _ = packMod (List.ofFn (G.A.app _)) at hv
  exact spec_mono (answers.hash _ _) fun d hd => by rw [hd, lab, Group.image, Calls.digest, ← hv]; simp [parts]
theorem group_write {g G} (hg : GroupIs g G) : share.GroupKey.write g ⦃ y => bytes y.val = G.write calls ⦄ := by
  have kp := key_parts hg.2.2.2.1 hg.2.2.2.2
  have nm : bytes labels.NAME.val = ascii "moulin-u" := by unfold labels.NAME; decide
  unfold share.GroupKey.write moulin_core.fips.PublicKey.impl.matrix moulin_core.fips.PublicKey.impl.t moulin_core.fips.Matrix.impl.rho
  simp only [bind_tc_ok, Std.lift]
  refine spec_bind kp.2 fun t ht => spec_bind (image_spec hg.2.2.2.1 hg.2.2.2.2) fun d hd => ?_
  have tl : t.val.length = 4416 := by rw [← bytes_length, ht, Group.tBytes, pack_length, bitsOf_q]
  refine spec_bind (encode_spec _ (by simp [parts, tl]) (by have := usize_big; simp [parts, tl]; omega)) fun u hu => ?_
  simp only [secret_deref, bind_tc_ok]
  refine spec_mono (to_vec_spec _) fun r hr => ?_
  rw [hr, deref_val, hu, Group.write, ← nm, ← hg.1, ← hg.2.1, ← kp.1, ← ht, ← hd, ← hg.2.2.1]; simp [parts]
omit X in
theorem file_length (O : Calls) (G : Group) (o) : (G.keyFile O o).length = 65 := by simp [Group.keyFile, digest_length]
theorem key_file_spec {g G} (hg : GroupIs g G) (o : U64) :
    share.GroupKey.key_file g o ⦃ y => bytes y.val = G.keyFile calls (le 8 o.val) ⦄ := by
  have kp := key_parts hg.2.2.2.1 hg.2.2.2.2
  have lab : bytes labels.HOLDS.val = purpose "holds" := by unfold labels.HOLDS; rw [toStr_bytes _ (by decide)]; decide
  unfold share.GroupKey.key_file moulin_core.fips.PublicKey.impl.matrix moulin_core.fips.PublicKey.impl.t moulin_core.fips.Matrix.impl.rho
  simp only [bind_tc_ok, Std.lift]
  refine spec_bind kp.2 fun t ht => spec_bind (answers.hash _ _) fun d hd => ?_
  refine spec_mono (extend_spec _ _ (by have := usize_big; simp [alloc.slice.Slice.into_vec]; omega)) fun r hr => ?_
  rw [hr, bytes_append, to_slice_val, hd, lab, Group.keyFile, Calls.digest, ← hg.1, ← hg.2.1, ← kp.1, ← ht, le_eq, ← u64_to_le]
  simp [parts, alloc.slice.Slice.into_vec]; rfl
theorem write_length {G : Group} (h : G.Formed) : (G.write calls).length = 4732 := by
  have l (x : ℕ) : (leftEncode x).length = 1 + max 1 (Nat.clog 256 (x + 1)) := by simp [leftEncode, Nat.add_comm]
  simp only [Group.write, encode_cons, List.length_append, l, h.1, h.2.1, h.2.2, Group.tBytes, pack_length, bitsOf_q, Group.image,
    digest_length, List.length_ofFn, show (ascii "moulin-u").length = 8 from rfl]
  norm_num [encode]
theorem GroupIs.formed {g G} (h : GroupIs g G) : G.Formed := ⟨by simp [← h.1], by simp [← h.2.1], by simp [← h.2.2.1]⟩
theorem key_keeps {m v k} (h : moulin_core.fips.PublicKey.new m v = ok k) : k.t = v := by
  unfold moulin_core.fips.PublicKey.new at h
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, Std.uncurry_apply_pair] at h
  obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h
  obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h; obtain ⟨_, h⟩ := Second.bind_some h
  rw [← Result.ok_injective h]
theorem fine_mod : (Form.mod q 1536).Fine ∧ (Form.mod q 1280).Fine ∧ (Form.mod P 5895).Fine := by
  have := usize_big
  simp only [Form.Fine, Form.mod, bitsOf_P, bitsOf_q]
  refine ⟨⟨by omega, by omega, fun _ => by norm_num [q]⟩, ⟨by omega, by omega, fun _ => by norm_num [q]⟩, by omega, by omega, fun _ => by norm_num⟩
/-- One vector of values: the check of its form. -/
theorem fits_mod {l : Slice moulin_core.pack.Vector} {f} (hl : formsOf l.val = [f]) (hf : f.Fine) (y : Slice U8) :
    moulin_core.pack.fits l y ⦃ r => r = true ↔ Fits [f] (bytes y.val) ⦄ :=
  hl ▸ fits_spec (hl ▸ fun _ h => List.mem_singleton.1 h ▸ hf) (by have := hf.1; simp [hl, len, Form.len]; omega) y
theorem fits_length {m n y} (h : Fits [.mod m n] y) : y.length = (n * bitsOf m + 7) / 8 := by simpa [len, Form.len, Form.mod] using h.1
theorem fifth (a b c d e f g : Bytes) : [a, b, c, d, e, f, g].getD 4 [] = e := rfl
theorem group_read (expand : Rho → Mat) (he : ∀ rho, Expands rho (expand rho)) (y : Slice U8) : share.GroupKey.read y ⦃ o => match o with
    | some g => ∃ G, GroupIs g G ∧ G.A = expand G.rho ∧ G.write calls = bytes y.val
    | none => ∀ G : Group, G.Formed → G.A = expand G.rho → G.write calls ≠ bytes y.val ⦄ := by
  have big := usize_big
  let pts (G : Group) := [ascii "moulin-u", G.committee, G.title, List.ofFn G.rho, G.tBytes, G.image calls, G.seed]
  have short (G : Group) (f : G.Formed) : ∀ p ∈ pts G, p.length < 2 ^ 61 := by
    simp only [pts, List.forall_mem_cons, f.1, f.2.1, f.2.2, Group.tBytes, pack_length, bitsOf_q, Group.image, digest_length,
      List.length_ofFn, show (ascii "moulin-u").length = 8 from rfl]
    norm_num
  unfold share.GroupKey.read
  refine spec_bind (spans_spec y _) fun o ho => ?_
  generalize hd : decode _ _ = d at ho
  cases ho <;> simp only [options, bind_tc_ok]
  swap; · exact (spec_ok _).2 fun G f _ e => by rw [← e] at hd; cases (decode_encode (short G f)).symm.trans hd
  rename_i l ps sp
  obtain ⟨len, enc, sh⟩ := decode_some hd
  generalize hp : (fun o : Option share.GroupKey => match o with
    | some g => ∃ G, GroupIs g G ∧ G.A = expand G.rho ∧ G.write calls = bytes y.val
    | none => ∀ G : Group, G.Formed → G.A = expand G.rho → G.write calls ≠ bytes y.val) = post
  have no (h : ∀ G : Group, G.Formed → G.A = expand G.rho → pts G = ps → False) : post none :=
    hp ▸ fun G f a e => h G f a (encode_same (short G f) sh (e.trans enc.symm))
  have yes (g G) (f : GroupIs g G) (a : G.A = expand G.rho) (e : pts G = ps) : post (some g) := hp ▸ ⟨G, f, a, enc ▸ congrArg encode e⟩
  have in7 : ∀ i : Usize, i.val < 7 → i.val < ps.length := fun i h => len ▸ h
  clear hp hd enc sh short
  have nm : bytes labels.NAME.val = ascii "moulin-u" := by unfold labels.NAME; decide
  refine part_then sp _ (in7 _ (by decide)) fun rho h3 => part_then sp _ (in7 _ (by decide)) fun t h4 => ?_
  refine part_then sp _ (in7 _ (by decide)) fun p0 h0 => ?_
  simp only [Std.lift, bind_tc_ok, lens]
  refine spec_bind (same_spec _ _) fun b hb => ?_
  rw [to_slice_val, ← bytes_inj, h0, nm] at hb
  refine either (fun c0 => ?_) fun c => (spec_ok _).2 (no fun G _ _ e => c (hb.2 (by rw [← e]; rfl)))
  refine either (fun c => (spec_ok _).2 (no fun G _ _ e => ?_)) fun c => ?_
  · have := congrArg List.length h3; rw [← e] at this; simp [pts] at this; clear * - c this; scalar_tac
  have rl : rho.val.length = 32 := by clear * - c; scalar_tac
  refine spec_bind (vector_values_q _) fun v hv => spec_bind (fits_mod (f := .mod q 1536) (by simp [formsOf, hv]) fine_mod.1 t) fun b hb' => ?_
  refine either (fun c => ?_) fun c => (spec_ok _).2 (no fun G _ _ e => c (hb'.2 (by
    have := fits_pack (List.ofFn G.t)
    rw [List.length_ofFn] at this
    rw [h4, ← e]; exact this)))
  have ft := hb'.1 c
  have tl := fits_length ft
  rw [bitsOf_q, bytes_length] at tl
  simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simpa using rl.symm)) fun s hs => ?_
  refine spec_bind (read_into_q t (v := []) rfl (by omega) (by simp)) fun vs hvs => ?_
  obtain ⟨n1, n2⟩ := pack_read count_q ft
  obtain ⟨b1, b2⟩ := stored_below_of (n := 1536) hvs n1
  rw [show Array.from_slice _ s = arr 32#usize (fixed 32 rho.val) from Aeneas.Std.Array.ext _ _ (bytes_injective (by
    rw [hs]
    exact Eq.trans (by simp [Array.from_slice, rl]) ((Rust.bytes_arr 32#usize _).trans (ofFn_fixed 32 _ rl)).symm))]
  refine spec_bind (expand_spec (he _)) fun m hm => ?_
  generalize ht : (fun i : Fin 1536 => _) = tt at b1 b2
  let K (a b c : Bytes) : Group := ⟨a, b, fixed 32 rho.val, expand (fixed 32 rho.val), tt, c⟩
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (key_new (pk := (K [] [] []).pk) hm b1 rfl)
  have kt : Below q k.t.val tt := key_keeps ek ▸ b1
  have tb : packMod (List.ofFn tt) = ps.getD 4 [] := by rw [b2, List.nil_append, n2]; exact h4
  simp only [ek, bind_tc_ok]
  refine spec_bind (image_spec (G := K [] [] []) hk kt) fun d hd => part_then sp _ (in7 _ (by decide)) fun p5 h5 => ?_
  refine spec_bind (same_spec _ _) fun b hb5 => ?_
  rw [to_slice_val, ← bytes_inj, hd, h5] at hb5
  refine either (fun c5 => ?_) fun c => (spec_ok _).2 (no fun G _ a e => c (hb5.2 ?_))
  swap
  · have r : G.rho = fixed 32 rho.val := List.ofFn_injective (by rw [ofFn_fixed _ _ rl, h3, ← e]; rfl)
    have t' : G.t = tt := List.ofFn_injective (by rw [← read_pack count_q (List.ofFn tt), tb, ← e, fifth, Group.tBytes, read_pack count_q])
    rw [← e]; simp only [Group.image, K, ← r, ← a, ← t']; rfl
  refine part_then sp _ (in7 _ (by decide)) fun p1 h1 => digest_then p1 (fun c => no fun G f _ e => c ?_) fun d1 e1 => ?_
  · rw [← bytes_length, h1, ← e]; exact f.1
  refine part_then sp _ (in7 _ (by decide)) fun p2 h2 => digest_then p2 (fun c => no fun G f _ e => c ?_) fun d2 e2 => ?_
  · rw [← bytes_length, h2, ← e]; exact f.2.1
  refine part_then sp _ (in7 _ (by decide)) fun p6 h6 => digest_then p6 (fun c => no fun G f _ e => c ?_) fun d6 e6 => ?_
  · rw [← bytes_length, h6, ← e]; exact f.2.2
  refine (spec_ok _).2 (yes _ (K (bytes d1.val) (bytes d2.val) (bytes d6.val)) ⟨rfl, rfl, rfl, hk, kt⟩ rfl ?_)
  have im : (K (bytes d1.val) (bytes d2.val) (bytes d6.val)).image calls = ps.getD 5 [] := hb5.1 c5
  show [_, bytes d1.val, bytes d2.val, List.ofFn (fixed 32 rho.val), packMod (List.ofFn tt), _, bytes d6.val] = ps
  rw [im, tb, ofFn_fixed _ _ rl, e1, e2, e6, h1, h2, h3, h6, ← hb.1 c0]
  match ps, len with
  | [_, _, _, _, _, _, _], _ => rfl
include w
theorem group_facts {g G} (hg : GroupIs g G) : share.GroupKey.Insts.CoreCloneClone.clone g = ok g ∧
    share.key_hash g.key ⦃ d => bytes d.val = G.keyHash calls ⦄ ∧
    ∀ o : U64, share.GroupKey.key_file g o ⦃ y => bytes y.val = G.keyFile calls (le 8 o.val) ⦄ := by
  refine ⟨?_, ?_, key_file_spec hg⟩
  · simp only [share.GroupKey.Insts.CoreCloneClone.clone, moulin_core.fips.PublicKey.Insts.CoreCloneClone.clone,
      moulin_core.fips.Matrix.Insts.CoreCloneClone.clone, array_clone, bind_tc_ok,
      vec_clone moulin_core.field.Fq.Insts.CoreCloneClone _ fun _ => rfl]
  have kp := key_parts hg.2.2.2.1 hg.2.2.2.2
  have lab : bytes labels.KEY.val = purpose "key" := by unfold labels.KEY; rw [toStr_bytes _ (by decide)]; decide
  unfold share.key_hash moulin_core.fips.PublicKey.impl.matrix moulin_core.fips.PublicKey.impl.t moulin_core.fips.Matrix.impl.rho
  simp only [bind_tc_ok, Std.lift]
  refine spec_bind kp.2 fun t ht => spec_bind (image_spec hg.2.2.2.1 hg.2.2.2.2) fun d hd => spec_mono (answers.hash _ _) fun r hr => ?_
  rw [hr, lab, Group.keyHash, Calls.digest, ← kp.1, ← ht, ← hd]; simp [parts]
theorem share_write {s S} (hs : ShareIs s S) : share.Share.write s ⦃ y => bytes y.val = S.write calls ⦄ := by
  unfold Wide at w
  have lab : bytes labels.STORED.val = purpose "stored" := by unfold labels.STORED; rw [toStr_bytes _ (by decide)]; decide
  obtain ⟨hg, hc, hi, hp, hq, hk, f⟩ := hs
  have few := hc.few; have cl := hc.shaped.length
  have kl : s.keys.val.length = 32 * S.com.N := by rw [← bytes_length, hk]; exact f.2.2.2.2.2
  unfold share.Share.write committee.Committee.bytes
  simp only [secret_deref, secret_new, bind_tc_ok, Std.lift]
  refine spec_bind (write_values_p (deref_val s.mod_p ▸ holding_of hp) (by simp only [List.length_ofFn]; omega)) fun a ha => ?_
  refine spec_bind (write_values_q (deref_val s.mod_q ▸ holding_of hq) (by simp only [List.length_ofFn]; omega)) fun b hb => ?_
  refine spec_bind (group_write hg) fun g hg' => ?_
  have l1 : a.val.length = 32423 := by rw [← bytes_length, ha, pack_length, bitsOf_P]
  have l2 : b.val.length = 3680 := by rw [← bytes_length, hb, pack_length, bitsOf_q]
  have l3 : g.val.length = 4732 := by rw [← bytes_length, hg', write_length f.1]
  refine spec_bind (encode_spec _ (by simp [parts, l1, l2, l3, cl, kl]; omega) (by simp [parts, l1, l2, l3, cl, kl]; omega)) fun u hu => ?_
  have e : bytes u.val = encode [S.group.write calls, S.com.bytes, le 1 S.index, packMod (List.ofFn (authValues S.sh)),
      packMod (List.ofFn S.sq), S.keys] := by
    rw [hu, ← hg', ← hc.1, ← hi, ← ha, ← hb, ← hk, le_one, byte_ofNat]; simp [parts]
  have ul : u.val.length ≤ 2 ^ 30 := by
    have l (x : ℕ) (h : x < 2 ^ 24) : (leftEncode x).length ≤ 4 := by
      have := Nat.clog_le_of_le_pow (b := 256) (x := x + 1) (y := 3) (by omega); simp [leftEncode]; omega
    rw [← bytes_length, hu, encode]
    refine (length_flatMap_le (c := 2 ^ 21 + 4) fun p hp => ?_).trans (by simp [parts])
    have : p.length < 2 ^ 21 := by revert p; simp [parts, l1, l2, l3, cl, kl]; omega
    have := l (8 * p.length) (by omega); rw [List.length_append]; omega
  step as ⟨n, _⟩
  refine spec_bind (secret_extend _ (fun _ => rfl) _ _ (by simp <;> omega)) fun v hv => spec_bind (answers.hash _ _) fun d hd => ?_
  refine spec_mono (secret_extend _ (fun _ => rfl) _ _ (by simp [hv] <;> omega)) fun r hr => ?_
  rw [hr, hv, Share.write, ← e, Calls.digest, ← lab, bytes_append, to_slice_val, hd]; simp [parts]
omit w in
theorem auth_onto (v : Fin (2946 + 3 + 2946) → Fp) : ∃ M : Auth, authValues M = v := by
  have back (x : Fin 2946 → Fp) : ungroup (fun r : Fin 982 => group x r) = x := funext fun i => by
    have e : i = ⟨3 * (i.val / 3) + (⟨i.val % 3, by omega⟩ : Fin 3).val, by dsimp only; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [e, ungroup_at _ (by omega), coords_group]
  refine ⟨(fun r => group (fun i => v ((i.castAdd 3).castAdd 2946)) r, coords.symm fun i => v ((i.natAdd 2946).castAdd 2946),
    fun r => group (fun i => v (i.natAdd (2946 + 3))) r), ?_⟩
  rw [authValues, back, back, LinearEquiv.apply_symm_apply]
  exact (congrArg (Fin.append · _) (Fin.append_castAdd_natAdd (f := fun i => v (i.castAdd 2946)))).trans Fin.append_castAdd_natAdd
theorem share_read (expand : Rho → Mat) (he : ∀ rho, Expands rho (expand rho)) {c C} (hc : ComIs c C) (y : Slice U8) :
    share.Share.read c y ⦃ o => match o with
    | some s => ∃ S, ShareIs s S ∧ S.com = C ∧ S.group.A = expand S.group.rho ∧ S.write calls = bytes y.val
    | none => ∀ S : Share, S.Formed calls → S.com = C → S.group.A = expand S.group.rho → S.write calls ≠ bytes y.val ⦄ := by
  have big := usize_big
  have lab : bytes labels.STORED.val = purpose "stored" := by unfold labels.STORED; rw [toStr_bytes _ (by decide)]; decide
  have few := hc.few; have cl := hc.shaped.length; have cs := hc.shaped.size
  let pts (S : Share) := [S.group.write calls, S.com.bytes, le 1 S.index, packMod (List.ofFn (authValues S.sh)), packMod (List.ofFn S.sq), S.keys]
  let ns := [4732, 3 + 1568 * C.N + 40, 1, 32423, 3680, 32 * C.N]
  have wr (S : Share) : S.write calls = encode (pts S) ++ calls.digest "stored" [encode (pts S)] := rfl
  have lengths (S : Share) (f : S.Formed calls) (e : S.com = C) : (pts S).map List.length = ns := by
    simp only [pts, ns, List.map_cons, List.map_nil, write_length f.1, e, cs, length_le, pack_length, bitsOf_P, bitsOf_q, f.2.2.2.2.2]
  have short {ps : List Bytes} (h : ps.map List.length = ns) : ∀ p ∈ ps, p.length < 2 ^ 61 := fun p hp => by
    have := List.mem_map_of_mem (f := List.length) hp
    simp only [h, ns, List.mem_cons, List.not_mem_nil, or_false] at this; omega
  generalize hp : (fun o : Option share.Share => match o with
    | some s => ∃ S, ShareIs s S ∧ S.com = C ∧ S.group.A = expand S.group.rho ∧ S.write calls = bytes y.val
    | none => ∀ S : Share, S.Formed calls → S.com = C → S.group.A = expand S.group.rho → S.write calls ≠ bytes y.val) = post
  have no₀ (h : ∀ S : Share, S.Formed calls → S.com = C → S.group.A = expand S.group.rho → S.write calls ≠ bytes y.val) : post none := hp ▸ h
  have yes₀ (s S) (f : ShareIs s S) (e : S.com = C) (a : S.group.A = expand S.group.rho) (x : S.write calls = bytes y.val) :
      post (some s) := hp ▸ ⟨S, f, e, a, x⟩
  clear hp
  unfold share.Share.read share.SHARE_Q share.PUBLIC_BYTES committee.Committee.bytes channel.PAIR_KEY share.SHARE_P
  refine either (fun c => (spec_ok _).2 (no₀ fun S _ _ _ e => ?_)) fun c => ?_
  · have := congrArg List.length e
    rw [wr, List.length_append, digest_length, bytes_length] at this; clear * - c this; scalar_tac
  have y64 : 64 ≤ y.val.length := by clear * - c; scalar_tac
  refine spec_bind (Usize.sub_spec (by simpa using y64)) fun i2 a2 => ?_
  have a2 : i2.val = y.val.length - 64 := by simpa using a2.1
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _ (by simp only [a2]; simp)) fun body ⟨b1, b2⟩ => ?_
  have bl : body.val.length = y.val.length - 64 := b2.trans a2
  simp only [Std.lift, bind_tc_ok, lens]
  refine spec_bind (answers.hash _ _) fun d hd => ?_
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by simp [bl])) fun tl ⟨t1, _⟩ => ?_
  refine spec_bind (same_spec _ _) fun b hb => ?_
  have split : bytes y.val = bytes body.val ++ bytes tl.val := by
    rw [← bytes_append, b1, t1]; simp [List.slice, bl, a2]
  have dg : bytes d.val = calls.digest "stored" [bytes body.val] := by rw [hd, lab, Calls.digest]; simp [parts]
  rw [to_slice_val, ← bytes_inj, dg] at hb
  have cutup (S : Share) (e : S.write calls = bytes y.val) : encode (pts S) = bytes body.val ∧
      calls.digest "stored" [encode (pts S)] = bytes tl.val :=
    List.append_inj' ((wr S).symm.trans (e.trans split)) (by
      have := congrArg List.length split
      rw [digest_length]; simp only [List.length_append, bytes_length] at this ⊢; omega)
  refine either (fun c0 => ?_) fun c => (spec_ok _).2 (no₀ fun S _ _ _ e => c (hb.2 ((cutup S e).1 ▸ (cutup S e).2)))
  refine spec_bind (vector_values _) fun v hv => spec_bind (vector_values_q _) fun v1 hv1 => spec_bind (com_size hc.shaped) fun n hn => ?_
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun ks hks => ?_
  have size {u : moulin_core.pack.Vector} {m k} (h : formOf u = .mod m k) (f : (Form.mod m k).Fine) :
      moulin_core.pack.Vector.len u ⦃ r => r.val = (k * bitsOf m + 7) / 8 ⦄ :=
    spec_mono (vector_len (by have := f.1; rw [← h] at this; simp only [formOf] at this; omega)) fun r hr => by rw [hr, h]; rfl
  simp only [LawfulMonad.bind_assoc]
  refine spec_bind (vector_values_q _) fun u hu => spec_bind (size hu fine_mod.1) fun u1 hu1 => ?_
  rw [bitsOf_q] at hu1
  refine spec_bind (Usize.add_spec (by simp at hu1 ⊢; omega)) fun pb hpb => ?_
  refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun x0 e0 => ?_
  obtain rfl : x0 = v := e0
  refine spec_bind (size hv fine_mod.2.2) fun i7 a7 => spec_bind (Array.index_usize_spec _ _ (by simp)) fun x1 e1 => ?_
  obtain rfl : x1 = v1 := e1
  refine spec_bind (size hv1 fine_mod.2.1) fun i8 a8 => ?_
  rw [bitsOf_P] at a7; rw [bitsOf_q] at a8
  generalize hl : Array.to_slice _ = L
  have eL : nats L.val = ns := by
    rw [← hl]; simp only [ns, nats]; simp at hu1 a7 a8 hks hpb; simp [hpb, hu1, a7, a8, hks, hn, cl]
  refine spec_bind (spans_as_spec body L (by simp only [eL, ns, List.forall_mem_cons]; simp; omega) (by simp [← hl]) w) fun o ho => ?_
  rw [eL] at ho
  cases o <;> simp only [options, bind_tc_ok]
  · exact (spec_ok _).2 (no₀ fun S f e _ x => ho _ (lengths S f e) (cutup S x).1)
  rename_i l
  obtain ⟨ps, pl, enc, sp⟩ := ho
  have no (h : ∀ S : Share, S.Formed calls → S.com = C → S.group.A = expand S.group.rho → pts S = ps → False) : post none :=
    no₀ fun S f e a x => h S f e a (encode_same (short (lengths S f e)) (short pl) ((cutup S x).1.trans enc.symm))
  have yes (s S) (f : ShareIs s S) (e : S.com = C) (a : S.group.A = expand S.group.rho) (x : pts S = ps) : post (some s) :=
    yes₀ s S f e a (by rw [wr, x, enc, split, hb.1 c0])
  obtain ⟨z0, z1, z2, z3, z4, z5, rfl⟩ : ∃ a b c d e f, ps = [a, b, c, d, e, f] := by
    have six : ps.length = 6 := by simpa [ns] using congrArg List.length pl
    clear * - six
    match ps, six with
    | [_, _, _, _, _, _], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  simp only [ns, List.map_cons, List.map_nil, List.cons.injEq, and_true] at pl
  have pe (S : Share) (e : pts S = [z0, z1, z2, z3, z4, z5]) := by simpa only [pts, List.cons.injEq, and_true] using e
  clear no₀ yes₀ cutup eL hl enc split dg hb hd short lengths wr
  refine part_then sp _ (by simp) fun p0 h0 => spec_bind (group_read expand he p0) fun o ho => ?_
  change _ = z0 at h0
  cases o <;> simp only [options, bind_tc_ok]
  · exact (spec_ok _).2 (no fun S f _ a e => ho _ f.1 a ((pe S e).1.trans h0.symm))
  rename_i g
  obtain ⟨G, hG, hA, hw⟩ := ho
  refine part_then sp _ (by simp) fun p2 h2 => ?_
  change _ = z2 at h2
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.1 (show p2.val.length = 1 by rw [← bytes_length, h2, pl.2.2.1])
  refine spec_bind (Slice.index_usize_spec _ _ (by simp [hi])) fun i' hi' => ?_
  obtain rfl : i' = i := by simp [hi', hi]
  have e2 : z2 = le 1 i'.val := by rw [← h2, hi, le_one, byte_ofNat]; rfl
  refine part_then sp _ (by simp) fun p1 h1 => spec_bind (same_spec _ _) fun b1 hb1 => ?_
  change _ = z1 at h1
  rw [deref_val, ← bytes_inj, h1, hc.1] at hb1
  refine spec_bind (Pₘ := fun r => r.1 = g ∧ (r.2 = true ↔ z1 = C.bytes ∧ G.committee = C.hash calls)) ?_ ?_
  · refine either (fun c => spec_bind (com_numbers w hc).2.2.2.2.1 fun a ha => ?_) fun c =>
      (spec_ok _).2 ⟨rfl, iff_of_false (by simp) fun a => c (hb1.2 a.1)⟩
    simp only [array_eq, bind_tc_ok]
    refine (spec_ok _).2 ⟨rfl, ?_⟩
    rw [decide_eq_true_eq, ← hG.1, ← ha, bytes_inj]
    exact ⟨fun e => ⟨hb1.1 c, by rw [e]⟩, fun e => Aeneas.Std.Array.ext _ _ e.2⟩
  rintro ⟨g', placed⟩ ⟨e, hpl⟩
  obtain rfl : g = g' := e.symm
  dsimp only at hpl
  simp only [Std.uncurry_apply_pair]
  step as ⟨s12, a12⟩
  refine part_then sp _ (by simp) fun p3 h3 => spec_bind (fits_mod (f := .mod P 5895) (by simp [formsOf, a12, List.slice, hv]) fine_mod.2.2 p3) fun b2 hb2 => ?_
  change _ = z3 at h3
  rw [h3] at hb2
  refine spec_bind (Pₘ := fun r => r = true ↔ Fits [.mod P 5895] z3 ∧ Fits [.mod q 1280] z4) ?_ fun formed hf => ?_
  · refine either (fun c => ?_) fun c => (spec_ok _).2 (iff_of_false (by simp) fun a => c (hb2.2 a.1))
    step as ⟨s15, a15⟩
    refine part_then sp _ (by simp) fun p4 h4 => spec_mono (fits_mod (f := .mod q 1280) (by simp [formsOf, a15, hv1]) fine_mod.2.1 p4) fun b hb => ?_
    change _ = z4 at h4
    rw [hb, h4]; exact ⟨fun a => ⟨hb2.1 c, a⟩, fun a => a.2⟩
  refine either (fun c1 => ?_) fun c => (spec_ok _).2 (no fun S f e _ x => c (hpl.2 ⟨(pe S x).2.1.symm.trans (by rw [e]), ?_⟩))
  swap
  · have sh (G : Group) (f : G.Formed) : ∀ p ∈ [ascii "moulin-u", G.committee, G.title, List.ofFn G.rho, G.tBytes, G.image calls, G.seed],
        p.length < 2 ^ 61 := by
      simp only [List.forall_mem_cons, f.1, f.2.1, f.2.2, Group.tBytes, pack_length, bitsOf_q, Group.image, digest_length,
        List.length_ofFn, show (ascii "moulin-u").length = 8 from rfl]
      norm_num
    have := encode_same (sh G hG.formed) (sh S.group f.1) (hw.trans (h0.trans (pe S x).1.symm))
    rw [← e, ← f.2.2.1]; exact (List.cons.inj (List.cons.inj this).2).1
  refine either (fun c2 => ?_) fun c => (spec_ok _).2 (no fun S _ _ _ x => c (hf.2 ?_))
  swap
  · have a := fits_pack (List.ofFn (authValues S.sh)); have b := fits_pack (List.ofFn S.sq)
    rw [List.length_ofFn] at a b
    rw [← (pe S x).2.2.2.1, ← (pe S x).2.2.2.2.1]; exact ⟨a, b⟩
  have idx (S : Share) (f : S.Formed calls) (e : S.com = C) (x : pts S = [z0, z1, z2, z3, z4, z5]) : 1 ≤ i'.val ∧ i'.val ≤ C.N := by
    have a := f.2.2.2.1; have b := f.2.2.2.2.1
    rw [e] at b
    have z : S.index = i'.val := le_inj (w := 1) (by omega) i'.bv.isLt ((pe S x).2.2.1.trans e2)
    exact z ▸ ⟨a, b⟩
  refine either (fun c => (spec_ok _).2 (no fun S f e _ x => by have := (idx S f e x).1; rw [c] at this; cases this)) fun c3 => ?_
  refine spec_bind (com_size hc.shaped) fun n' hn' => either (fun c => (spec_ok _).2 (no fun S f e _ x => ?_)) fun c4 => ?_
  · have := (idx S f e x).2; clear * - this c hn'; scalar_tac
  simp only [secret_new, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, Std.uncurry_apply_pair]
  refine part_then sp _ (by simp) fun q3 r3 => ?_
  change _ = z3 at r3
  have l3 : q3.val.length = 32423 := by rw [← bytes_length, r3, pl.2.2.2.1]
  refine spec_bind (read_into_p q3 (v := []) rfl (by omega) (by simp [l3]; omega)) fun a ha => part_then sp _ (by simp) fun q4 r4 => ?_
  change _ = z4 at r4
  have l4 : q4.val.length = 3680 := by rw [← bytes_length, r4, pl.2.2.2.2.1]
  refine spec_bind (read_into_q q4 (v := []) rfl (by omega) (by simp [l4]; omega)) fun b hb => part_then sp _ (by simp) fun q5 r5 => ?_
  change _ = z5 at r5
  refine spec_bind (to_vec_spec _) fun k hk => ?_
  simp only [(com_numbers w hc).2.2.2.2.2.2, bind_tc_ok]
  rw [r3, List.nil_append] at ha; rw [r4, List.nil_append] at hb
  obtain ⟨n1, n2⟩ := pack_read count_P (hf.1 c2).1
  obtain ⟨m1, m2⟩ := pack_read count_q (hf.1 c2).2
  obtain ⟨x1, x2⟩ := stored_below_of (n := 2946 + 3 + 2946) ha n1
  obtain ⟨y1, y2⟩ := stored_below_of (n := 1280) hb m1
  generalize (fun i : Fin (2946 + 3 + 2946) => _) = xs at x1 x2
  generalize (fun i : Fin 1280 => _) = ys at y1 y2
  obtain ⟨M, rfl⟩ := auth_onto xs
  refine (spec_ok _).2 (yes _ ⟨G, C, i'.val, M, ys, z5⟩ ⟨hG, hc, rfl, x1, y1, by rw [hk, r5], hG.formed, hc.2, (hpl.1 c1).2, ?_, ?_,
    pl.2.2.2.2.2⟩ rfl hA ?_)
  · clear * - c3; scalar_tac
  · clear * - c4 hn'; scalar_tac
  · show [G.write calls, C.bytes, le 1 i'.val, packMod (List.ofFn (authValues M)), packMod (List.ofFn ys), z5] = _
    rw [hw, h0, ← (hpl.1 c1).1, ← e2, x2, y2, n2, m2]
theorem names : Names := by
  refine ⟨fun K seed hK => ?_, com_read, fun t s keys label order h => com_new t s keys label order w h, task_read⟩
  have lab : bytes labels.IDENTITY.val = purpose "identity" := by unfold labels.IDENTITY; rw [toStr_bytes _ (by decide)]; decide
  unfold committee.Identity.new committee.Identity.of binding.identity_keys
  simp only [secret.erase, core.hint.black_box, secret_new, secret_deref, bind_tc_ok, LawfulMonad.bind_assoc, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair,
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
  step as ⟨a, _, ha⟩
  step as ⟨b, _, hb⟩
  refine spec_bind (answers.g _ _) fun s hs => spec_bind (stream_fill hs _) fun ⟨s1, x⟩ ⟨h1, h2⟩ => ?_
  simp only [Std.uncurry_apply_pair, LawfulMonad.bind_assoc]
  refine spec_bind (stream_fill h1 _) fun ⟨s2, y⟩ ⟨_, h4⟩ => ?_
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  have la : a.slice.val.length = 64 := ha
  have lb : b.slice.val.length = 64 := hb
  rw [la, lab] at h2 h4; rw [lb] at h4
  have e : parts (Array.make 1#usize [seed.to_slice]).to_slice.val = [bytes seed.val] := by simp [parts]
  rw [e] at h2 h4
  generalize hf : calls.g (purpose "identity") [bytes seed.val] = f at h2 h4
  have t1 : (Stream.first f 128).take 64 = Stream.first f 64 := List.ext_getElem (by
      simp only [Stream.first, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
    simp only [Stream.first, List.getElem_take, List.getElem_ofFn]
  have t2 : (Stream.first f 128).drop 64 = Stream.first (fun i => f (64 + i)) 64 := List.ext_getElem (by
      simp only [Stream.first, List.length_drop, List.length_ofFn]) fun i _ _ => by
    simp only [Stream.first, List.getElem_drop, List.getElem_ofFn]
  have xl : (Stream.first f 64).length = 64 := by simp only [Stream.first, List.length_ofFn]
  simp only [LawfulMonad.bind_assoc, bind_tc_ok]
  refine spec_bind (hK.pub _ (by rw [deref_val, ← bytes_length, ← xl, ← h2]; rfl)) fun p hp => (spec_ok _).2 ?_
  simp only [IdentityIs, Identity.new, hf, t1, t2]
  exact ⟨⟨h2, xl⟩, h4, hp.trans (congrArg _ (by rw [deref_val]; exact h2))⟩
theorem stores' : Stores' := fun expand he =>
  ⟨fun _ _ hg => ⟨group_write hg, (spec_ok _).2 hg.2.2.2.1.2.1, key_file_spec hg⟩, group_read expand he, fun _ _ hs => share_write w hs,
    fun _ _ y hc => share_read w expand he hc y⟩
end Refine.MoulinUnaided.Wire
