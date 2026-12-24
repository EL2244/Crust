import Sylvanite.Proof.Impl.ReduceForgerBase
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Impl.ReduceOmuStep
/-! forger.rs: the steps of a hash call, and those that read the forgery. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Hashes
open Final Cost Scheme Trie Table Hash

theorem umax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem usize_lt (n : Usize) : n.val < 2 ^ 128 :=
  n.hBounds.trans_le (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *])

theorem join_spec (a b : Slice U8) (h : (bs a).length + (bs b).length ≤ Usize.max) :
    books.join a b ⦃ r => bv r = bs a ++ bs b ⦄ := by
  unfold books.join
  simp only [length_bytesV] at h
  step with to_vec8 as ⟨k, hk⟩
  step with extend_u8 _ _ (by rwa [hk]) as ⟨r, hr⟩
  simp [bv, bs, hr, hk, bytesV]

theorem pair_spec (i t : Slice U8) (h : (bs i).length + 16 + (bs t).length ≤ Usize.max) :
    books.pair i t ⦃ r => bv r = bs i ++ num (bs t).length ++ bs t ⦄ := by
  unfold books.pair
  step as ⟨n, hn⟩
  have hn : n.val = (bs t).length := by
    have := usize_lt t.len
    rw [hn, length_bytesV]; simpa [UScalar.cast_val_eq] using this
  step as ⟨v, hv⟩
  have hv : bs v.deref = num (bs t).length := by rw [← hn, ← hv, bs, dval]; rfl
  step with join_spec i v.deref (by rw [hv, length_num]; omega) as ⟨k, hk⟩
  have : k.val.length = (bs i).length + 16 := by
    have := congrArg List.length hk; simpa [hv] using this
  step with extend_u8 _ _ (by rw [this]; simpa using h) as ⟨r, hr⟩
  rw [← hv, ← hk]; simp [bv, bs, hr, bytesV]

theorem count_spec (t) (k : Slice U8) :
    books.count t k ⦃ n => n.val = ((lookB t (bs k)).map (·.val)).getD 0 ⦄ := by
  unfold books.count
  step with getB as ⟨o, ho⟩
  rw [← ho]; cases o <;> simp

theorem one_spec (x) : forger.one x ⦃ m => ofMsg m = [bv x] ⦄ := by
  unfold forger.one
  step as ⟨m, hm⟩
  simp [ofMsg, hm]

theorem two_spec (x y) : forger.two x y ⦃ m => ofMsg m = [bv x, bv y] ⦄ := by
  unfold forger.two forger.one
  step as ⟨m, hm⟩
  step as ⟨r, hr⟩
  simp [ofMsg, hm, hr]

theorem at_spec (m : RMsg) (i : Usize) {l : List Bytes} (h : ofMsg m = l) (hi : i.val < l.length) :
    m.index_usize i ⦃ v => bv v = l[i.val] ⦄ :=
  WP.spec_mono (msg_at m i h hi) fun v e => by rwa [dval] at e

theorem push_spec (m : RMsg) (x) {l : List Bytes} (h : ofMsg m = l) (hl : l.length < 2 ^ 31) :
    m.push x ⦃ r => ofMsg r = l ++ [bv x] ⦄ := by
  have : m.val.length = l.length := by simp [← h, ofMsg]
  step as ⟨r, hr⟩
  simp [← h, ofMsg, hr]

theorem has_ok (m : RMsg) (h : ReplyOk (ofMsg m)) : layer.has m 3#usize ⦃ b => b = (Reply.dec (ofMsg m)).ok ⦄ := by
  obtain ⟨-, h1, h2, -⟩ := h
  unfold layer.has
  simp only [alloc.vec.Vec.index_slice_index]
  step with at_spec m 1#usize rfl (by simp; omega) as ⟨v, hv⟩
  have e : (ofMsg m).getD 1 [] = bv v := by rw [hv, List.getD_eq_getElem]
  have l : v.val.length = 4 := by rw [e] at h2; simpa using h2
  step as ⟨x, hx⟩
  simp only [Reply.dec, e, hx]
  rw [List.getD_eq_getElem _ _ (by simp [l])]
  simp [bytesV, U8.eq_equiv_bv_eq]

/-- The 136 bytes of a hash value. -/
abbrev blk136 (v : Block) : Bytes := bytes (List.ofFn v)
theorem length_blk (v) : (blk136 v).length = 136 := by simp [-List.ofFn_succ]
theorem block_blk (v) : block [blk136 v] = v :=
  funext fun i => (wordAt_bytes _ i).trans (by simp [-List.ofFn_succ])

section
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]
theorem hash_gen (b : Slice U8) : forger.hash b ⦃ v => bv v = blk136 (𝒪 (bs b)) ⦄ := by
  unfold forger.hash
  step with Hashing.new_spec as ⟨h0, e0⟩
  step with Hashing.absorb_spec _ _ b e0 as ⟨h1, e1⟩
  step with Hashing.block_spec _ _ e1 as ⟨x, e2⟩
  replace e2 : blockV x = 𝒪 (bs b) := e2
  step as ⟨s, hs'⟩
  step with words_to_bytes_spec' s (alloc.vec.Vec.new U8) (by simp [hs']; scalar_tac) as ⟨o, ho⟩
  rw [bv, ho, hs', ← e2]
  exact congrArg bytes (Array.val_to_slice x ▸ wordsV_block x)
end

theorem hash_spec (O) (b : Slice U8) : @forger.hash (Hasher.oracle O) b ⦃ v => bv v = blk136 (O (bs b)) ⦄ :=
  @hash_gen O (Hashing.oracle O) b

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} (K : ClientCode cx S L X E ε) (O : Bytes → Block) (u : U128)
  {s : forger.St} {c : ℕ}

/-- The step returns the strings `l` and is ready in the state `s`. -/
def Replies (s : forger.St) (l : List Bytes) (o : forger.ForgerPhase × act.Act) : Prop :=
  ∃ r, o = (.Ready s, .Return r) ∧ ofMsg r = l

theorem done_one (x) : (forger.one x >>= forger.done s) ⦃ o => Replies s [bv x] o ⦄ := by
  step with one_spec as ⟨r, hr⟩
  exact (WP.spec_ok _).2 ⟨r, rfl, hr⟩

include K in
theorem step_hash (hf : s.forgery = none) (hn : ∀ b i, lookB s.keys.names b = some i → i.length = 16)
    (m : RMsg) (w) {b} (hm : ofMsg m = [b]) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) 1#u8 m w ⦃ o =>
      (Replies s [blk136 (O b)] o ∧ ∀ p ∈ L.parse b, lookB s.keys.names p.1 = none) ∨
      ∃ nm t x i m' q, L.parse b = some (nm, t, x) ∧ lookB s.keys.names nm = some i ∧
        t.length + x.length ≤ b.length ∧ o = (.Checked s m', .Ask q) ∧
        ofMsg m' = [bv i, t, x, (blk136 (O b)).take num(digestBytes), blk136 (O b)] ∧
        ofMsg q = [[7], bv i, t, x, (blk136 (O b)).take num(digestBytes)] ⦄ := by
  unfold forger.step forger.ready
  simp only [hf]
  unfold forger.call forger.on_hash params.HW params.DIGEST_BYTES
  simp only [if_true, alloc.vec.Vec.index_slice_index]
  step with at_spec m 0#usize hm (by simp) as ⟨a, ha⟩
  replace ha : bs a.deref = b := by rw [bs, dval]; exact ha
  step with hash_spec O as ⟨v, hv⟩
  have kp := K.parse a.deref
  step with kp as ⟨o, ho, hl⟩
  rw [ha] at hv ho
  rcases o with _ | ⟨r, t, x⟩
  · exact WP.spec_mono (done_one v) fun o h => .inl ⟨hv ▸ h, by simp [← ho]⟩
  step with getB as ⟨o, hk⟩
  rw [dval] at hk
  cases o with
  | none => exact WP.spec_mono (done_one v) fun o h => .inl ⟨hv ▸ h, by simpa [← ho] using hk.symm⟩
  | some i =>
    have lv : v.val.length = 136 := by simpa [length_blk] using congrArg List.length hv
    simp only [clone8, bind_tc_ok]
    step with two_spec as ⟨m0, h0⟩
    step with push_spec _ _ h0 (by simp) as ⟨m1, h1⟩
    step as ⟨p, hp, _⟩
    step with to_vec8 as ⟨y, hy⟩
    have ey : bv y = (blk136 (O b)).take num(digestBytes) := by rw [← hv, bv, hy, hp]; simp [bytesV, List.slice, List.map_take]
    step with push_spec _ _ h1 (by simp) as ⟨m2, h2⟩
    have : m2.val.length = 4 := by simpa [ofMsg] using congrArg List.length h2
    step as ⟨q, hq⟩
    step with push_spec _ _ h2 (by simp) as ⟨m3, h3⟩
    refine .inr ⟨_, _, _, i, m3, q, ho.symm, hk.symm, ?_, rfl, rfl, by rw [h3, ey, hv]; rfl, by rw [hq, h2, ey]; rfl⟩
    have := hl _ rfl
    rw [← ha]; simpa using this

theorem forge_spec (m : RMsg) {i t x y v} (hm : ofMsg m = [i, t, x, y, v]) :
    forger.forge s m ⦃ o => Replies { s with forgery := some m } [v] o ⦄ := by
  unfold forger.forge
  simp only [alloc.vec.Vec.index_slice_index]
  step with at_spec m 4#usize hm (by simp) as ⟨a, ha⟩
  simp only [clone8, bind_tc_ok]
  exact WP.spec_mono (done_one a) fun o h => by rwa [ha] at h

/-- `f'` is `f` after point `k` of the pair `p` is paid for, as number `n`. -/
structure Paid (f f' : forger.Fun) (p k x y : Bytes) (n : ℕ) : Prop where
  table : f'.table = f.table
  ok : Ok f'.used ∧ Ok f'.paid ∧ Ok f'.found
  used : ∀ b, lookB f'.used b = if b = k then some true else lookB f.used b
  paid : ∃ n' : U128, n'.val = n + 1 ∧ ∀ b, lookB f'.paid b = if b = p then some n' else lookB f.paid b
  found : ∃ r, ofMsg r = [x, y] ∧ ∀ b, lookB f'.found b = if b = p ++ num n then some r else lookB f.found b

theorem pay_spec (f : forger.Fun) (p : alloc.vec.Vec U8) (k : Slice U8) (n : U128) (m : RMsg) {i t x y v}
    (hm : ofMsg m = [i, t, x, y, v]) (h1 : Ok f.used) (h2 : Ok f.paid) (h3 : Ok f.found)
    (hp : (bv p).length < 2 ^ 31) (hn : n.val < 2 ^ 127) :
    forger.pay f p k n m ⦃ f' => Paid f f' (bv p) (bs k) x y n.val ⦄ := by
  unfold forger.pay
  simp only [alloc.vec.Vec.index_slice_index]
  have := umax
  step as ⟨a, ha⟩
  replace ha : bs a.deref = num n.val := by rw [bs, dval]; exact ha
  step with join_spec p.deref a.deref (by rw [ha, length_num, bs, dval]; show (bv p).length + 16 ≤ _; omega) as ⟨j, hj⟩
  step with at_spec m 2#usize hm (by simp) as ⟨a2, h4⟩
  simp only [clone8, bind_tc_ok]
  step with at_spec m 3#usize hm (by simp) as ⟨a3, h5⟩
  step with two_spec as ⟨r, hr⟩
  step with setB _ _ _ h3 as ⟨t3, g1, g2⟩
  step with to_vec8 as ⟨k', hk⟩
  step with setB _ _ _ h1 as ⟨t1, g3, g4⟩
  step as ⟨n', hn'⟩
  step with setB _ _ _ h2 as ⟨t2, g5, g6⟩
  refine ⟨rfl, ⟨g3, g5, g1⟩, by rw [bs, ← hk]; exact g4, ⟨n', hn', g6⟩, r, by rw [hr, h4, h5]; rfl, ?_⟩
  rw [← ha, show bv p = bs p.deref by rw [bs, dval], ← hj]; exact g2

/-- What the tables hold for a key and a tag. -/
abbrev at0 (t : trie.Trie U128) (p : Bytes) : ℕ := ((lookB t p).map (·.val)).getD 0

theorem at0_le {t : trie.Trie U128} {c p} (h : ∀ b n, lookB t b = some n → n.val ≤ c) : at0 t p ≤ c := by
  unfold at0; cases e : lookB t p with
  | none => simp
  | some n => exact h _ _ e

/-- The four ways to go on after the test of an output; `p` is the key of the pair. -/
inductive AfterTest (s : forger.St) (m : RMsg) (ok : Bool) (n : ℕ) (i t p x y v : Bytes) :
    forger.ForgerPhase × act.Act → Prop
  | no {o} : ok = false ∨ 65535 ≤ t.length ∨ 65535 ≤ x.length → Replies s [v] o → AfterTest s m ok n i t p x y v o
  | forge {o} : ok = true → t.length < 65535 → x.length < 65535 →
      (lookB s.keys.live i).isSome = false ∨ ((lookB s.book.corrupt i).isSome = false ∧
        (lookB s.fun.used (p ++ x)).isSome = false ∧ ¬ at0 s.fun.paid p < at0 s.book.cnt p * n) →
      Replies { s with forgery := some m } [v] o → AfterTest s m ok n i t p x y v o
  | free {k v'} : ok = true → (lookB s.keys.live i).isSome →
      (lookB s.book.corrupt i).isSome ∨ (lookB s.fun.used (p ++ x)).isSome → bv k = p ++ x → bv v' = v →
      AfterTest s m ok n i t p x y v (.Patch s k v', .Draw num(digestWords)#usize false)
  | pay {f k v'} : ok = true → x.length < 65535 → (lookB s.keys.live i).isSome →
      (lookB s.book.corrupt i).isSome = false → (lookB s.fun.used (p ++ x)).isSome = false →
      at0 s.fun.paid p < at0 s.book.cnt p * n → bv k = p ++ x → bv v' = v →
      Paid s.fun f p (p ++ x) x y (at0 s.fun.paid p) →
      AfterTest s m ok n i t p x y v (.Patch { s with «fun» := f } k v', .Draw num(digestWords)#usize false)

theorem step_checked (hs : StWf K c s) (hc : c < 2 ^ 111) (m ans : RMsg) (op w) {i t x y v}
    (hm : ofMsg m = [i, t, x, y, v]) (li : i.length = 16) (ha : ReplyOk (ofMsg ans)) :
    @forger.step (Hasher.oracle O) cx u (.Checked s m) op ans w ⦃ o =>
      AfterTest s m (Reply.dec (ofMsg ans)).ok S.nOut i t (i ++ num t.length ++ t) x y v o ⦄ := by
  unfold forger.step forger.checked params.HW
  simp only [alloc.vec.Vec.index_slice_index]
  have := umax
  step with has_ok ans ha as ⟨b, hb⟩
  rw [← hb]
  have out : (do
      let v ← m.index_usize 4#usize
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
      let v2 ← forger.one v1
      forger.done s v2) ⦃ o => Replies s [v] o ⦄ := by
    step with at_spec m 4#usize hm (by simp) as ⟨a, h4⟩
    simp only [clone8, bind_tc_ok]
    exact WP.spec_mono (done_one a) fun o h => by rwa [h4] at h
  cases b
  · exact WP.spec_mono out fun _ => .no (.inl rfl)
  simp only [if_true, params.MAX_INPUT_LEN, bind_tc_ok]
  step with at_spec m 1#usize hm (by simp) as ⟨a1, h1⟩
  have l1 : a1.val.length = t.length := by simpa using congrArg List.length h1
  replace h1 : bs a1.deref = t := by rw [bs, dval]; exact h1
  split
  · exact WP.spec_mono out fun _ => .no (.inr (.inl (by scalar_tac)))
  have lt : t.length < 65535 := by scalar_tac
  step with at_spec m 2#usize hm (by simp) as ⟨a2, h2⟩
  have l2 : a2.val.length = x.length := by simpa using congrArg List.length h2
  replace h2 : bs a2.deref = x := by rw [bs, dval]; exact h2
  split
  · exact WP.spec_mono out fun _ => .no (.inr (.inr (by scalar_tac)))
  have lx : x.length < 65535 := by scalar_tac
  step with at_spec m 0#usize hm (by simp) as ⟨a0, h0⟩
  replace h0 : bs a0.deref = i := by rw [bs, dval]; exact h0
  unfold forger.is_live
  simp only [bind_assoc]
  step with getB as ⟨o, ho⟩
  replace ho : o = lookB s.keys.live i := h0 ▸ ho
  cases o
  · simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    exact WP.spec_mono (forge_spec m hm) fun _ => .forge rfl lt lx (.inl (by rw [← ho]; rfl))
  have live : (lookB s.keys.live i).isSome := by rw [← ho]; rfl
  simp only [bind_tc_ok, if_true]
  step with pair_spec a0.deref a1.deref (by rw [h0, h1]; omega) as ⟨p, hp⟩
  rw [h0, h1] at hp
  have hp' : bs p.deref = i ++ num t.length ++ t := by rw [bs, dval]; exact hp
  have lp : (i ++ num t.length ++ t).length = 32 + t.length := by simp [li]; omega
  step with join_spec p.deref a2.deref (by rw [hp', h2, lp]; omega) as ⟨k, hk⟩
  rw [hp', h2] at hk
  have hk' : bs k.deref = i ++ num t.length ++ t ++ x := by rw [bs, dval]; exact hk
  step with member_spec as ⟨b2, e2⟩
  rw [h0] at e2
  have fin : ∀ (s' : forger.St) (Q : forger.ForgerPhase × act.Act → Prop), (∀ v', bv v' = v → Q (.Patch s' k v', .Draw num(digestWords)#usize false)) → (do
      let v3 ← m.index_usize 4#usize
      let v4 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v3
      Result.ok (forger.ForgerPhase.Patch s' k v4, act.Act.Draw num(digestWords)#usize false)) ⦃ o => Q o ⦄ := fun s' Q hQ => by
    step with at_spec m 4#usize hm (by simp) as ⟨a, h4⟩
    simp only [clone8, bind_tc_ok, WP.spec_ok]
    exact hQ a h4
  cases b2
  swap
  · exact fin s _ fun _ => .free rfl live (.inl e2.symm) hk
  rw [if_neg (by simp)]
  step with member_spec as ⟨b3, e3⟩
  rw [hk'] at e3
  cases b3
  swap
  · exact fin s _ fun _ => .free rfl live (.inr e3.symm) hk
  rw [if_neg (by simp)]
  step with count_spec as ⟨n, hn⟩
  step with count_spec as ⟨q, hq⟩
  rw [hp'] at hn hq
  have b1 : n.val ≤ 1024 * c := hn ▸ at0_le hs.paid
  have b2 : q.val ≤ c := hq ▸ at0_le hs.cnt
  step as ⟨z, hz⟩
  have hz : z.val = S.nOut := by
    have := usize_lt cx.s.n_main
    rw [hz, K.nOut.1]; simpa [UScalar.cast_val_eq] using this
  have b3 : q.val * z.val ≤ c * 1024 := Nat.mul_le_mul b2 (hz ▸ K.nOut.2)
  step as ⟨g, hg⟩
  rw [hq, hz] at hg
  split
  · step with pay_spec s.fun p k.deref n m hm hs.ok.2.2.2.2.2.2.1 hs.ok.2.2.2.2.2.2.2.1 hs.ok.2.2.2.2.2.2.2.2
      (by rw [hp, lp]; omega) (by omega) as ⟨f, hf⟩
    rw [hp, hk', hn] at hf
    exact fin _ _ fun _ e => .pay rfl lx live e2.symm e3.symm (by unfold at0; rw [← hn, ← hg]; scalar_tac) hk e hf
  · exact WP.spec_mono (forge_spec m hm) fun _ =>
      .forge rfl lt lx (.inr ⟨e2.symm, e3.symm, by unfold at0; rw [← hn, ← hg]; scalar_tac⟩)

theorem step_patch (hs : StWf K c s) (k v : alloc.vec.Vec U8) (lv : v.length = 136) (op m)
    (w : alloc.vec.Vec U64) (hw : w.length = num(digestWords)) :
    @forger.step (Hasher.oracle O) cx u (.Patch s k v) op m w ⦃ o => ∃ t y, y.val.length = num(digestBytes) ∧
      StWf K c { s with «fun» := { s.fun with table := t } } ∧
      (lookB s.fun.table (bv k) = some y ∧ t = s.fun.table ∨ lookB s.fun.table (bv k) = none ∧
        bv y = bytes (wordsV w.val) ∧ ∀ b, lookB t b = if b = bv k then some y else lookB s.fun.table b) ∧
      Replies { s with «fun» := { s.fun with table := t } } [bv y ++ (bv v).drop num(digestBytes)] o ⦄ := by
  unfold forger.step forger.patch params.DIGEST_BYTES
  have := umax
  step with value_spec hs k w.deref (by simpa using hw) as ⟨s', y, h1, ly, t, e, h3⟩
  subst e
  rw [dval] at h3
  have lv' : v.deref.val.length = 136 := by simpa using lv
  step as ⟨d, hd, ld⟩
  step with join_spec y.deref d (by simp only [length_bytesV, dval]; scalar_tac) as ⟨j, hj⟩
  refine WP.spec_mono (done_one j) fun o h => ⟨t, y, ly, h1, h3, ?_⟩
  rw [hj, bs, bs, hd, dval] at h
  simpa [bytesV, List.slice, List.map_drop, List.take_of_length_le] using h

theorem step_forged {f} (hf : s.forgery = some f) (op) (m : RMsg) (w) (h : op ≠ 255#u8)
    (hm : op = 1#u8 → ∃ b, ofMsg m = [b]) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) op m w ⦃ o =>
      Replies s (if op = 1#u8 then [blk136 (O ((ofMsg m).headD []))] else Reply.enc {}) o ⦄ := by
  unfold forger.step forger.ready
  simp only [hf, if_neg h, alloc.vec.Vec.index_slice_index]
  split
  · obtain ⟨b, hb⟩ := hm ‹_›
    step with at_spec m 0#usize hb (by simp) as ⟨a, ha⟩
    step with hash_spec O as ⟨v, hv⟩
    replace hv : bv v = blk136 (O b) := by rw [hv, bs, dval]; exact congrArg (blk136 <| O ·) ha
    exact WP.spec_mono (done_one v) fun o h => by rwa [hv, ← show (ofMsg m).headD [] = b by rw [hb]; rfl] at h
  · unfold forger.idle
    step as ⟨r, hr⟩
    exact (WP.spec_ok _).2 ⟨r, rfl, hr⟩

theorem step_none (hf : s.forgery = none) (m w) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) 255#u8 m w = .ok (.Ready s, .Return (alloc.vec.Vec.new _)) := by
  unfold forger.step forger.ready
  simp only [hf]
  unfold forger.call params.HW
  simp [forger.done]

theorem step_first {f} (hf : s.forgery = some f) {i t x y v} (hm : ofMsg f = [i, t, x, y, v]) (m w) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) 255#u8 m w ⦃ o =>
      ∃ r, o = (.Last s f, .Return r) ∧ ofMsg r = [i, t] ⦄ := by
  unfold forger.step forger.ready
  simp only [hf, copy_eq, bind_tc_ok, if_true, alloc.vec.Vec.index_slice_index, clone8]
  rw [if_neg (by decide)]
  step with at_spec f 0#usize hm (by simp) as ⟨a, ha⟩
  step with at_spec f 1#usize hm (by simp) as ⟨b, hb⟩
  step with two_spec as ⟨r, hr⟩
  exact ⟨r, rfl, by rw [hr, ha, hb]; rfl⟩

theorem step_last (f : RMsg) {i t x y v} (hm : ofMsg f = [i, t, x, y, v]) (li : i.length = 16)
    (lt : t.length < 2 ^ 30) (op m w) :
    @forger.step (Hasher.oracle O) cx u (.Last s f) op m w ⦃ o => ∃ p n r, o = (.Rest s p n, .Return r) ∧
      bv p = i ++ num t.length ++ t ∧ n.val = at0 s.fun.paid (bv p) ∧ ofMsg r = [x, y] ⦄ := by
  unfold forger.step forger.last
  simp only [alloc.vec.Vec.index_slice_index, clone8, bind_tc_ok]
  have := umax
  step with at_spec f 0#usize hm (by simp) as ⟨a0, h0⟩
  step with at_spec f 1#usize hm (by simp) as ⟨a1, h1⟩
  replace h0 : bs a0.deref = i := by rw [bs, dval]; exact h0
  replace h1 : bs a1.deref = t := by rw [bs, dval]; exact h1
  step with pair_spec a0.deref a1.deref (by rw [h0, h1]; omega) as ⟨p, hp⟩
  step with count_spec as ⟨n, hn⟩
  step with at_spec f 2#usize hm (by simp) as ⟨a2, h2⟩
  step with at_spec f 3#usize hm (by simp) as ⟨a3, h3⟩
  step with two_spec as ⟨r, hr⟩
  exact ⟨p, n, r, rfl, rfl, by rw [hp, h0, h1], by rw [hn, bs, dval], by rw [hr, h2, h3]; rfl⟩

theorem step_rest (p : alloc.vec.Vec U8) (n : U128) (lp : p.length < 2 ^ 30 + 32) (op m w) :
    @forger.step (Hasher.oracle O) cx u (.Rest s p n) op m w ⦃ o => ∃ n' r, o = (.Rest s p n', .Return r) ∧
      (n.val = 0 → ofMsg r = []) ∧
      (∀ g, 0 < n.val → lookB s.fun.found (bv p ++ num (n.val - 1)) = some g → r = g ∧ n'.val = n.val - 1) ∧
      (ofMsg r = [] ∨ n'.val < n.val ∧ ∃ b, lookB s.fun.found b = some r) ⦄ := by
  unfold forger.step forger.rest
  have := umax
  dsimp only
  split
  · rename_i e
    exact (WP.spec_ok _).2 ⟨_, _, rfl, fun _ => rfl, fun _ h => by simp [e] at h, .inl rfl⟩
  have : n.val ≠ 0 := by scalar_tac
  step as ⟨j, hj, _⟩
  step as ⟨a, ha⟩
  replace ha : bs a.deref = num (n.val - 1) := by rw [bs, dval, ← show j.val = n.val - 1 from hj]; exact ha
  step with join_spec p.deref a.deref (by rw [ha, length_num, length_bytesV, dval]; scalar_tac) as ⟨k, hk⟩
  step with getB as ⟨o, ho⟩
  rw [dval] at ho
  replace ho : o = lookB s.fun.found (bv p ++ num (n.val - 1)) := by
    rw [ho, ← ha, bv, ← dval p]; exact congrArg _ hk
  cases o with
  | none => exact (WP.spec_ok _).2 ⟨_, _, rfl, fun _ => rfl, fun _ _ e => (by cases ho.trans e), .inl rfl⟩
  | some g =>
    simp only [copy_eq, bind_tc_ok, WP.spec_ok]
    exact ⟨_, _, rfl, fun h => absurd h this, fun _ _ e => ⟨Option.some.inj (ho.trans e), hj⟩,
      .inr ⟨by scalar_tac, _, ho.symm⟩⟩

end Sylvanite.Impl.Forger.Hashes
