import Refine.MoulinHelped.Proof.Channel.Keys
import Refine.MoulinHelped.Proof.Task.Greet
open Common Refine.Moulin MoulinHelped
/-! # The start of key generation and resharing, and the pair keys -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup} (X : Tables)
open Result Refine.Helped.Code
attribute [-simp] List.ofFn_succ
open Moulin.Engine (nth)
variable {t : MoulinHelped.Task G}

theorem branch_ok {T : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T Abort) = ok (.Continue v) := rfl
theorem branch_err {T : Type} (a : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err a : core.result.Result T Abort) = ok (.Break (.Err a)) := rfl
theorem residual_err (T : Type) (a : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame Abort) (.Err a) = ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem kem_key_spec (hK : Sized X.K) (kem : Array U8 64#usize) :
    ext.kem_key (X := X.ext) kem ⦃ r => bytes r.val = (X.K.gen (Rust.fixed 64 kem.val)).1 ⦄ :=
  vec_spec _ (by have := usize_big; rw [hK.key]; omega)
variable (hG : Laid G) (hK : Sized X.K)
include hG hK
/-- The start where no party of the named side has this key. -/
theorem greeting_refuses {c : committee.Task} {parts : List Bytes} (hc : TaskIs c t parts)
    {old new : committee.Committee} {hostKey : Party G → Bytes} (hr : Registered old new t hostKey) (joins : Bool) (kem : Array U8 64#usize)
    (keys : alloc.vec.Vec U8) (seeds : Array (Array U8 64#usize) 2#usize)
    (hk : ∀ j ∈ (if joins then t.receivers else t.parties), hostKey j ≠ (X.K.gen (Rust.fixed 64 kem.val)).1) :
    pairs.Greeting.start (X := X.ext) c old new joins kem keys seeds ⦃ r => r = .Err .Task ⦄ := by
  unfold pairs.Greeting.start
  refine spec_bind (kem_key_spec X hK kem) fun v hv => spec_bind (place_with_spec hG hc.group hr joins _) fun me ⟨_, hme⟩ => ?_
  refine spec_bind hc.group.size_spec fun n hn => ?_
  have := hme (by simpa [hv] using hk)
  simp only [require_eq, bind_tc_ok, decide_eq_true_eq, if_neg (show ¬ me < n by scalar_tac), branch_err, residual_err, spec_ok]
/-- The start at party j, whose key comes from kem. keys is empty, or holds the pair keys of the duty d. -/
theorem greeting_start {c : committee.Task} {parts : List Bytes} (hc : TaskIs c t parts) (ht : t.attempts = 0)
    {old new : committee.Committee} {d : Duty G} (hr : Registered old new t d.hostKey) (joins : Bool) (kem : Array U8 64#usize)
    (keys : alloc.vec.Vec U8) (seeds : Array (Array U8 64#usize) 2#usize) {j : Party G} (hj : j ∈ if joins then t.receivers else t.parties)
    (hk : d.hostKey j = (X.K.gen (Rust.fixed 64 kem.val)).1)
    (hkeys : keys.val = [] ∧ (∀ i, d.keys i = []) ∨ KeysIn keys.val t j d.keys ∧ d.keys j ≠ []) {l : Line}
    (hl : Given (some (Rust.fixed 64 kem.val)) 0 seeds.val l) :
    pairs.Greeting.start (X := X.ext) c old new joins kem keys seeds ⦃ r =>
      let H := begun X d l.host j t parts
      if ∀ i ∈ greeted t j, X.K.key (d.hostKey i) then ∃ ch g m, r = .Ok (ch, g, m) ∧ ChannelIs .live false 0 ch H ∧
        GreetingIs g (Rust.fixed 64 kem.val) H ∧ MessageIs X .live H {} m
      else r = .Err .Task ⦄ := by
  have := usize_big
  have hg := hc.group; have hs := hg.sound; have h256 := hs.size_le
  have hm : j ∈ partyList t := mem_partiesOf.2 (by cases joins; exacts [.inl hj, .inr hj])
  have lt := placeOf_lt hm
  have src (n : ℕ) (hn : n < seeds.val.length) : List.ofFn (l.host.tape n) = bytes seeds.val[n].val := by
    rw [hl.2.2.2.2 n hn, ofFn_fixed _ _ (by simp)]
  unfold pairs.Greeting.start committee.KEY
  refine spec_bind (kem_key_spec X hK kem) fun v hv => spec_bind (place_with_spec hG hg hr joins _) fun me ⟨hme, _⟩ => ?_
  have hme := hme j hj (by simpa [hv] using hk)
  refine spec_bind hg.size_spec fun n hn => ?_
  simp only [require_eq, bind_tc_ok, decide_eq_true_eq, if_pos (show me < n by scalar_tac), branch_ok]
  refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun a ha => ?_
  refine spec_bind (greet_all_spec X hG hK hg ht hr hm hme a) fun ⟨gr, valid⟩ ⟨h1, h2⟩ => ?_
  have u0 : X.gOf "source" [bytes a.val, [], le 8 0] = l.host.source X := by
    rw [Host.source, src 0 (by simp), hl.2.2.2.1, ha]; rfl
  simp only [u0] at h2
  simp only [uncurry_apply_pair]
  cases valid
  · simp only [Bool.false_eq_true, if_false, branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [if_neg fun u => by simpa using h1.2 u]; trivial
  obtain ⟨s1, s2⟩ := h2 rfl
  have hval := h1.1 rfl
  simp only [if_true, branch_ok, bind_tc_ok, secret_new, if_pos hval, Std.lift, to_vec_eq, group_clone]
  refine spec_bind (Array.index_usize_spec _ _ (by simp)) fun a1 ha1 => spec_bind (source_spec X a1 _) fun s hs' => ?_
  have u1 : X.gOf "source" [bytes a1.val, [], le 8 suite.FOR_NONCE.val] = l.host.later.source X := by
    rw [Host.source, show l.host.later.tape 0 = l.host.tape 1 from rfl, src 1 (by simp), show l.host.later.calls = l.host.calls + 1 from rfl,
      hl.2.2.2.1, ha1]
    unfold suite.FOR_NONCE; rfl
  rw [u1] at hs'
  refine spec_bind (hs'.at.bytes 64#usize (by simp)) fun ⟨a2, _⟩ ⟨ha2, _⟩ => ?_
  have sent (i) (hi : i ∈ greeted t j) : (begun X d l.host j t parts).sent i = madeFor X d.hostKey (l.host.source X) (greeted t j) i := if_pos hi
  have e1 : bytes gr.sent.val = (greeted t j).flatMap fun i => ((begun X d l.host j t parts).sent i).1 :=
    s1.trans (List.flatMap_congr fun i hi => by rw [sent i hi])
  simp only [uncurry_apply_pair]
  refine spec_bind (fields_spec X .live (H := begun X d l.host j t parts) hg ht rfl rfl _ _ {} fun _ => ⟨?_, by rw [deref_val]; exact e1⟩) fun m hm' => ?_
  · rw [vec_mk_val, to_slice_val]
    show bytes a2.val = (if t.attempts = 0 then l.host.later.source X else l.host.source X).read 0 64
    rw [if_pos ht]; exact ha2
  refine spec_bind hg.size_spec fun n1 hn1 => spec_bind (Usize.mul_spec (by scalar_tac)) fun i2 hi2 => ?_
  refine spec_bind (Pₘ := fun k : alloc.vec.Vec U8 => KeysIn k.val t j d.keys ∧ (d.keys j = [] → blockAt 64 (placeOf t j) (bytes k.val) = List.replicate 64 0))
    ?_ fun k ⟨k1, k2⟩ => ?_
  · unfold pairs.or_zeros
    simp only [secret_deref, bind_tc_ok, secret_new, alloc.vec.Vec.is_empty]
    rcases hkeys with ⟨e, z⟩ | ⟨e, z⟩
    · rw [if_pos (by simp [e])]
      step as ⟨w, hw⟩
      exact ⟨⟨by scalar_tac, fun i _ _ u => absurd (z i) u⟩, fun _ => by rw [hw]; exact blockAt_zero (by have e : i2.val = 64 * n1.val := hi2; rw [e]; exact Nat.mul_le_mul_left _ (by omega))⟩
    · rw [if_neg (by have := e.1; simp only [List.isEmpty_iff]; intro u; rw [u, List.length_nil] at this; clear hi2; omega)]
      exact (spec_ok _).2 ⟨e, fun u => absurd u z⟩
  refine spec_bind (new_live (H := begun X d l.host j t parts) hg hm hme ⟨rfl, rfl⟩ k1.1 k1.2 k2) fun ch ⟨hch, _⟩ => (spec_ok _).2 ?_
  exact ⟨_, _, _, rfl, hch, ⟨rfl, e1, s2.trans (List.flatMap_congr fun i hi => by rw [sent i hi]),
    fun i hi => by rw [sent i hi]; exact hK.made _ _ (hval i hi)⟩, hm'⟩

omit hG hK
theorem xor_bytes (out a b : Slice U8) (h1 : out.val.length ≤ a.val.length) (h2 : out.val.length ≤ b.val.length) :
    pairs.xor out a b ⦃ r => bytes r.val = (List.range out.val.length).map fun n => (bytes a.val).getD n 0 ^^^ (bytes b.val).getD n 0 ⦄ := by
  unfold pairs.xor pairs.xor_loop
  refine index_loop _ (fun k (o : Slice U8) => o.val.length = out.val.length ∧ ∀ n < k, (bytes o.val).getD n 0 = (bytes a.val).getD n 0 ^^^ (bytes b.val).getD n 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨e1, e2⟩
    have hi : i.val < out.val.length := by simpa using hi
    simp only [pairs.xor_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', e1], fun n hn => ?_⟩
    have g (l : List U8) (n : ℕ) (h : n < l.length) : (bytes l).getD n 0 = byte l[n] := by simp [bytes, List.getD_eq_getElem?_getD, h]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with u | rfl
    · rw [← e2 n u, g _ _ (by simp [ho']; omega), g _ _ (by omega)]; simp [ho', List.getElem_set_ne (Nat.ne_of_gt u)]
    · rw [g _ _ (by simp [ho']; omega), g _ _ (by omega), g _ _ (by omega), ← hx, ← hy]
      simp only [ho', Slice.set_val_eq, List.getElem_set_self]
      refine Fin.ext ?_
      show (x ^^^ y).val = (x.val ^^^ y.val) % 256
      rw [Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (by scalar_tac) (by scalar_tac))]; simp
  · rintro it it' o e ⟨e1, e2⟩
    simp only [pairs.xor_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [e1]) fun n a1 a2 => ?_⟩
    rw [List.getElem_map, List.getElem_range, ← e2 n (by simpa using a2), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a1]; rfl
theorem half_spec (s i j c lo hi : Slice U8) : pairs.half (X := X.ext) s i j c lo hi ⦃ r => bytes (show Array U8 64#usize from r).val =
    (X.prfOf (bytes s.val) "pair" [bytes i.val, bytes j.val, bytes c.val, bytes lo.val, bytes hi.val]).read 0 64 ⦄ := by
  unfold pairs.half
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (X.prf_spec _ label_pair _) fun u hu => spec_bind (hu.at.bytes 64#usize (by simp)) fun ⟨a, _⟩ ⟨ha, _⟩ => ?_
  simp only [uncurry_apply_pair, secret_new, spec_ok]
  simpa [parts] using ha
theorem decapsulate_spec (seed : Array U8 64#usize) (ct : Slice U8) (h : ct.val.length = 1568) : pairs.decapsulate (X := X.ext) seed ct ⦃ r =>
    bytes (show Array U8 32#usize from r).val = List.ofFn (X.K.dec (X.K.gen (Rust.fixed 64 seed.val)).2 (bytes ct.val)) ⦄ := by
  unfold pairs.decapsulate
  step as ⟨s, back, hs, hback⟩
  have : s.length = ct.length := by
    show s.val.length = ct.val.length
    rw [hs, h]; exact (Array.repeat 1568#usize 0#u8).property
  step as ⟨s1, h1⟩
  show ((ok (arr 32#usize _) : Result _) >>= _) ⦃ _ ⦄
  simp only [bind_tc_ok, secret_new, spec_ok]
  refine (bytes_arr 32#usize _).trans ?_
  rw [hback, h1]; simp [Array.from_slice, h]; rfl
theorem xor64_eq (a b : MoulinHelped.Stream) : xor64 a b = (List.range 64).map fun n => (a.read 0 64).getD n 0 ^^^ (b.read 0 64).getD n 0 :=
  List.map_congr_left fun n hn => by simp [Stream.read, List.getD_eq_getElem?_getD, List.mem_range.1 hn]
theorem greet_pair {H H' : Here G} {g : pairs.Greeting} {kem : Dig} (hg : GreetingIs g kem H) (e : H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.sent = H.sent)
    {ch : channel.Channel} (hgr : GroupIs ch.group H.l.task) (hj : H.l.party ∈ partyList H.l.task) (hme : ch.me.val = placeOf H.l.task H.l.party)
    (hl : ch.pair_keys.val.length = 64 * (partyList H.l.task).length) (context : Slice U8)
    (hc : bytes context.val = if H'.l.task.receivers = ∅ then H'.l.parts.getD 3 [] else hashed X "task" H'.l.parts) (k p : Usize)
    (hk : k.val < (greeted H.l.task H.l.party).length) (hto : p.val = placeOf H.l.task (greeted H.l.task H.l.party)[k.val]) (got : Slice U8) (hgot : got.val.length = 1568) :
    pairs.Greeting.pair (X := X.ext) g ch context k p got ⦃ r => ∃ (keys : alloc.vec.Vec U8) (s : List U8), r = { ch with pair_keys := keys } ∧
      keys.val = ch.pair_keys.val.setSlice! (64 * p.val) s ∧ bytes s = H'.pairKeyAt X kem (greeted H.l.task H.l.party)[k.val] (bytes got.val) ⦄ := by
  have := usize_big
  have hs := hgr.sound; have h256 := hs.size_le
  generalize hx : greeted H.l.task H.l.party = xs at *
  have hi : xs[k.val] ∈ partyList H.l.task := greeted_sub (j := H.l.party) (by rw [hx]; exact List.getElem_mem hk)
  have hlt := placeOf_lt hi
  have h2 : xs.length ≤ 256 := hx ▸ ((greeted_nodup hs).1.subperm greeted_sub).length_le.trans h256
  have s1 := hg.sent; have s2 := hg.secrets; have s3 := hg.sized
  rw [hx] at s1 s2 s3
  have l1 : g.sent.val.length = 1568 * xs.length := by
    rw [← bytes_length, s1, List.length_flatMap, List.map_congr_left s3]; simp; omega
  have l2 : (show alloc.vec.Vec U8 from g.secrets).val.length = 32 * xs.length := by rw [← bytes_length, s2]; simp [List.length_flatMap]; omega
  unfold pairs.Greeting.pair committee.KEM_KEY committee.KEY
  step as ⟨i0, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨sent, hsent, _⟩
  have hsent : bytes sent.val = (H.sent xs[k.val]).1 := by
    rw [hsent, List.slice, bytes_take, bytes_drop, s1, show i2.val - i0.val = 1568 by omega, e0, ← blockAt_eq, blockAt_flat s3 _ hk]
  refine spec_bind (hgr.part_spec hj hme) fun own hown => spec_bind (hgr.part_spec hi hto) fun other hother => ?_
  refine spec_bind (Pₘ := fun p : Slice U8 × Slice U8 => [bytes p.1.val, bytes p.2.val] =
    if H.l.task.number H.l.party < H.l.task.number xs[k.val] then [(H.sent xs[k.val]).1, bytes got.val] else [bytes got.val, (H.sent xs[k.val]).1]) ?_
    fun ⟨lo, hi'⟩ hp => ?_
  · have := hs.place_lt hj hi
    split
    · rw [spec_ok, if_pos (this.1 (by scalar_tac)), hsent]
    · rw [spec_ok, if_neg fun u => by have := this.2 u; scalar_tac, hsent]
  simp only [uncurry_apply_pair, secret_deref, secret_deref_mut, bind_tc_ok, full_index]
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨sec, hsec, _⟩
  have hsec : bytes sec.val = List.ofFn (H.sent xs[k.val]).2 := by
    rw [hsec, List.slice, bytes_take, bytes_drop, s2, show i5.val - i3.val = 32 by omega, e3, ← blockAt_eq, blockAt_flat (by simp) _ hk]
  refine spec_bind (half_spec X ..) fun a ha => spec_bind (decapsulate_spec X _ _ hgot) fun dd hd => spec_bind (half_spec X ..) fun b hb => ?_
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨sl, back, _, hlen, hback⟩
  have hlen : sl.val.length = 64 := by scalar_tac
  refine spec_bind (xor_bytes _ _ _ (by simp [hlen]) (by simp [hlen])) fun z hz => (spec_ok _).2 ⟨_, z.val, rfl, ?_, ?_⟩
  · rw [hback, e6]; exact alloc.vec.Vec.from_val ..
  · simp only [deref_val, to_slice_val] at ha hb hz
    rw [hz, hlen, ha, hb, hd, hsec, hown, hother, hc, hg.seed, Here.pairKeyAt, xor64_eq, e.1, e.2.1, e.2.2, ← hp]; rfl
/-- The pair keys and session keys from the first reply. H is the state before the reply. -/
theorem greeting_finish {role : Role} (hrole : role ≠ .replay) {c : committee.Task} {H : Here G} (hc : TaskIs c H.l.task H.l.parts)
    (ht : H.l.task.attempts = 0) (hn : H.l.n = 0) (h0 : H.l.attempts = 0) {g : pairs.Greeting} {h : Host} (hg : role = .live → GreetingIs g h.seed H)
    (hk : role = .live → ∀ i ∈ partyList H.l.task, i ≠ H.l.party → i ∉ greeted H.l.task H.l.party → H.keys i ≠ [])
    {ch : channel.Channel} {x : Cut G} {common : Bytes} (hch : ChannelIs role false 0 ch { H with l := H.linkAt X x common })
    {d : wire.Landed} (hd : LandedIs role H.l d x common) :
    pairs.Greeting.finish (X := X.ext) g ch c d ⦃ r => r.1 = .Ok () ∧ ChannelIs role true 0 r.2 (H.afterAt X h x common) ∧
      r.2.fields = ch.fields ∧ r.2.listed = ch.listed ∧ (role = .live → (H.afterAt X h x common).Keyed) ⦄ := by
  have := usize_big
  have hgr : GroupIs ch.group H.l.task := hch.group
  have hs := hgr.sound; have hj : H.l.party ∈ partyList H.l.task := hch.member
  have hf := round_one hn h0
  obtain ⟨priv, hx, -⟩ := hd.cut
  have two : 2 ≤ H.l.fields.length ∧ (ch.group.new > 0#usize → H.l.fields.length = 3) := by
    rcases keying_cases ht hs with ⟨ρ, e⟩ | ⟨S, key, ρ, e⟩
    · exact ⟨by rw [hf, e]; exact le_rfl, fun u => absurd u (new_zero hgr e)⟩
    · exact ⟨by rw [hf, e]; exact Nat.le_succ _, fun _ => by rw [hf, e]; rfl⟩
  have move {role early c} (hc : ChannelIs role early 0 c (Here.keyedAt X { H with l := H.linkAt X x common } h.seed x)) :
      ChannelIs role early 0 c (H.afterAt X h x common) := by
    refine hc.congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun _ => ?_ <;> simp only [Here.afterAt, Here.tailAt, Here.landingAt, hn, if_true]
  have ek : (H.afterAt X h x common).keys = (Here.keyedAt X { H with l := H.linkAt X x common } h.seed x).keys := keys_afterAt X hn h x common
  unfold pairs.Greeting.finish pairs.Greeting.finish_loop
  by_cases hr : role = .follower
  · subst hr
    refine spec_bind (hd.private_follower rfl (by simp; omega)) fun s e => ?_
    simp only [to_vec_eq, bind_tc_ok]
    refine spec_bind (context_spec X hc) fun ctx _ => spec_bind (Pₘ := fun _ => True) ?_ fun got _ => spec_bind hch.is_party fun b hb => ?_
    · split
      · exact spec_bind (hd.private_follower rfl (by rw [two.2 ‹_›]; simp)) fun s1 e1 => spec_mono (extend_spec _ _ (by simp [e, e1])) fun _ _ => trivial
      · exact (spec_ok _).2 trivial
    subst hb
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_bind (Pₘ := fun c => c = ch) (index_loop _ (fun _ c => c = ch) _ _ _ _ (by simp) rfl (fun i _ _ _ hi => absurd hi (by simp)) ?_) ?_
    · rintro it it' _ e rfl
      simp only [pairs.Greeting.finish_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl⟩
    rintro _ rfl
    rw [hch.derive_other (by simp), bind_tc_ok, spec_ok]
    exact ⟨rfl, move ⟨hch.group, hch.member, hch.me, hch.session, hch.view, hch.round, hch.small, hch.keys, nofun, fun u => absurd rfl u,
      fun _ => hch.erased (.inl rfl), hch.tail⟩, rfl, rfl, nofun⟩
  obtain rfl : role = .live := by cases role <;> simp_all
  have hg := hg rfl; have hk := hk rfl
  have hps := first_ps hs hj hn h0 hx
  have hct := first_sized (roundOk_session hs h0 (.inr (by omega))) { X.K with ct := fun y => y.length = 1568 } (fun _ => Iff.rfl) hn h0 x hx
  have hnd := greeted_nodup (j := H.l.party) hs
  have hafter := keys_first X hs hj hn h0 hx h
  have h2 : (greeted H.l.task H.l.party).length ≤ 256 := (hnd.1.subperm greeted_sub).length_le.trans hs.size_le
  have hlen : x.ps.length = (greeted H.l.task H.l.party).length := by simpa using congrArg List.length hps
  have flat : (x.ps.flatMap (·.2)).length = 1568 * x.ps.length := by rw [List.length_flatMap, List.map_congr_left hct]; simp; omega
  have whole : x.ps.flatMap (·.2) = H.l.fields.flatMap fun f => (f.sources H.l.task H.l.party).flatMap (x.pieceOf f) := by
    conv_lhs => rw [cut_ps hd.ok hx]
    simp [List.flatMap_assoc, List.flatMap_map]
  have none0 : (Field.nonces : MoulinHelped.Field G).sources H.l.task H.l.party = [] := by simp [Field.sources, Field.targets]
  obtain ⟨f1, hf1⟩ : ∃ f, H.l.fields[1]? = some f := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine spec_bind (hd.private_at (by simp) (n := 1#usize) hf1) fun s e => ?_
  simp only [to_vec_eq, bind_tc_ok]
  refine spec_bind (context_spec X hc) fun ctx hctx => spec_bind (Pₘ := fun v : alloc.vec.Vec U8 => bytes v.val = x.ps.flatMap (·.2)) ?_
    fun got hgot => spec_bind hch.is_party fun b hb => ?_
  · rcases keying_cases ht hs with ⟨ρ, e'⟩ | ⟨S, key, ρ, e'⟩
    · have hf' : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.partyList] := by rw [hf, e']; rfl
      rw [hf'] at hf1 whole
      obtain rfl := Option.some.inj hf1
      rw [if_neg (new_zero hgr e'), spec_ok, whole]; simpa [none0] using e
    · have hf' : H.l.fields = [.nonces, .ciphertexts H.l.task.partyList H.l.task.receiverList, .ciphertexts H.l.task.receiverList (partyList H.l.task)] := by rw [hf, e']; rfl
      rw [if_pos (reshare_new hgr e')]
      refine spec_bind (hd.private_at (by simp) (n := 2#usize) (by rw [hf']; rfl)) fun s1 e1 => ?_
      rw [hf'] at hf1 whole
      obtain rfl := Option.some.inj hf1
      have w : x.ps.flatMap (·.2) = bytes s.val ++ bytes s1.val := by rw [whole, e, e1]; simp [none0]
      have wl := congrArg List.length w
      simp only [flat, List.length_append, bytes_length] at wl
      exact spec_mono (extend_spec _ _ (by simp; omega)) fun r hr => by rw [hr, w]; simp
  have lgot : got.val.length = 1568 * x.ps.length := by rw [← bytes_length, hgot, flat]
  subst hb
  have hme : ch.me.val = placeOf H.l.task H.l.party := hch.me_eq (by simp)
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true]
  refine spec_bind (targets_spec hgr ht hj hme) fun tos hto => ?_
  have ltos : tos.val.length = x.ps.length := by simpa [placesOf, hlen] using congrArg List.length hto
  obtain ⟨kl, kb⟩ : ch.pair_keys.val.length = 64 * (partyList H.l.task).length ∧ ∀ j ∈ partyList H.l.task, j ≠ H.l.party → H.keys j ≠ [] →
    blockAt 64 (placeOf H.l.task j) (bytes ch.pair_keys.val) = H.keys j := (if_pos rfl).mp hch.keys
  have seat (m : ℕ) (hm : m < x.ps.length) : (greeted H.l.task H.l.party)[m] = x.ps[m].1.2 := by simp only [← hps, List.getElem_map]
  let I (k : ℕ) (c : channel.Channel) : Prop := ∃ keys : alloc.vec.Vec U8, c = { ch with pair_keys := keys } ∧ keys.val.length = ch.pair_keys.val.length ∧
    (∀ m (hm : m < x.ps.length), m < k → blockAt 64 (placeOf H.l.task x.ps[m].1.2) (bytes keys.val) =
      Here.pairKeyAt X { H with l := H.linkAt X x common } h.seed x.ps[m].1.2 x.ps[m].2) ∧
    ∀ i ∈ partyList H.l.task, i ∉ greeted H.l.task H.l.party → blockAt 64 (placeOf H.l.task i) (bytes keys.val) = blockAt 64 (placeOf H.l.task i) (bytes ch.pair_keys.val)
  refine spec_bind (Pₘ := I x.ps.length) (index_loop _ I _ _ _ _ (by simp) ⟨ch.pair_keys, rfl, rfl, by simp, fun _ _ _ => rfl⟩ ?_ ?_) ?_
  · rintro k it it' _ hk' e' ⟨keys, rfl, a1, a2, a3⟩
    have hk' : k.val < x.ps.length := by simpa [ltos] using hk'
    simp only [pairs.Greeting.finish_loop.body, e', bind_tc_ok, uncurry_apply_pair, committee.KEM_KEY]
    step as ⟨p, hp⟩
    have hp : p.val = placeOf H.l.task (greeted H.l.task H.l.party)[k.val] := by
      rw [hp]; simpa [nats, placesOf, ← hlen, ltos, hk'] using congrArg (·[k.val]?) hto
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨ct, hct', lct⟩
    have ect : bytes ct.val = x.ps[k.val].2 := by
      rw [hct', List.slice, bytes_take, bytes_drop, hgot, show i3.val - i1.val = 1568 by omega, e1, ← blockAt_eq, blockAt_flat hct _ hk']
    refine spec_bind (greet_pair X (H' := { H with l := H.linkAt X x common }) (ch := { ch with pair_keys := keys }) hg ⟨rfl, rfl, rfl⟩ hgr hj hme
      (a1.trans kl) _ (by rw [deref_val]; exact hctx) k p (by omega) hp ct (by scalar_tac)) fun r ⟨keys', z, b1, b2, b3⟩ => (spec_ok _).2 ⟨_, rfl, keys', b1, ?_, ?_, ?_⟩
    all_goals have lz : z.length = 64 := by rw [← bytes_length, b3, pairKey_length]
    all_goals have hmem : (greeted H.l.task H.l.party)[k.val] ∈ partyList H.l.task := greeted_sub (List.getElem_mem _)
    all_goals have := placeOf_lt hmem
    · rw [b2]; simpa using a1
    · intro m hm lt
      rw [b2, block_written lz (by dsimp only; omega), hp, ← seat m hm]
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with u | rfl
      · rw [if_neg fun v => by have := (List.Nodup.getElem_inj_iff hnd.1).1 (placeOf_inj (greeted_sub (List.getElem_mem _)) v); omega, seat m hm]
        exact a2 m hm u
      · rw [if_pos rfl, b3, ect]
    · intro i hi hn'
      rw [b2, block_written lz (by dsimp only; omega), hp, if_neg fun v => hn' (by rw [placeOf_inj hi v]; exact List.getElem_mem _)]
      exact a3 i hi hn'
  · rintro it it' c e' hc'
    simp only [pairs.Greeting.finish_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ltos] using hc'⟩
  rintro _ ⟨keys, rfl, a1, a2, a3⟩
  have keyed : ∀ i ∈ partyList H.l.task, i ≠ H.l.party → (H.afterAt X h x common).keys i ≠ [] := fun i hi hne => by
    have := hafter i
    split at this
    · intro u; rw [u] at this; simp at this
    · rw [this]; exact hk i hi hne ‹_›
  have mid : ChannelIs .live false 0 { ch with pair_keys := keys } (Here.keyedAt X { H with l := H.linkAt X x common } h.seed x) := by
    refine ⟨hch.group, hch.member, hch.me, hch.session, hch.view, hch.round, hch.small, ?_, fun _ u => ?_, nofun, hch.erased, hch.tail⟩
    · refine (if_pos rfl).mpr ⟨a1.trans kl, fun i hi hne hz => ?_⟩
      rw [← ek] at hz ⊢
      by_cases hin : i ∈ greeted H.l.task H.l.party
      · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hin
        have := lookup_get (·.1.2) (fun p => Here.pairKeyAt X { H with l := H.linkAt X x common } h.seed p.1.2 p.2) x.ps (hps ▸ hnd.1) m (by omega)
        rw [keys_afterAt X hn, seat m (by omega)]
        simp only [this, Option.getD_some]
        exact a2 m (by omega) (by omega)
      · have e := hafter i
        rw [if_neg hin] at e
        rw [e] at hz ⊢
        exact (a3 i hi hin).trans (kb i hi hne hz)
    · have e := hafter H.l.party
      rw [if_neg hnd.2, ek] at e
      exact (a3 _ hj hnd.2).trans (hch.own rfl (e.symm.trans u))
  refine spec_bind (mid.derive_live (X := X) (Nat.succ_ne_zero _) fun i hi => ⟨ek ▸ keyed i (partners_sub hi) fun u => hs.partners_nodup.2 (u ▸ hi),
    if_pos hi⟩) fun r ⟨c1, k, c2⟩ => (spec_ok _).2 ⟨rfl, move c1, by rw [c2], by rw [c2], fun _ => ?_⟩
  have e1 : (H.afterAt X h x common).l.task = H.l.task := by simp only [Here.afterAt, Here.tailAt, Here.landingAt, hn, if_true]; rfl
  have e2 : (H.afterAt X h x common).l.party = H.l.party := by simp only [Here.afterAt, Here.tailAt, Here.landingAt, hn, if_true]; rfl
  rw [Here.Keyed, e1, e2]; exact keyed
end Refine.Helped
