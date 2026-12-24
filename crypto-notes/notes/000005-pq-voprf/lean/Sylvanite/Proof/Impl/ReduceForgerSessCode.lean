import Sylvanite.Proof.Impl.ReduceForgerDefs
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Impl.WireBytes
/-! The functions of forger.rs that serve sessions. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Sess
open Final Cost Scheme Trie Table

theorem idx (m : RMsg) (i : Usize) {b : Bytes} (h : (ofMsg m)[i.val]? = some b) :
    alloc.vec.Vec.index_usize m i ⦃ v => bv v = b ⦄ := by
  simp only [ofMsg, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨v, h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  step as ⟨x, hx⟩
  rw [hx]

theorem len_bv (v : alloc.vec.Vec U8) : (bv v).length = v.length := by simp [bytesV]
theorem bs_deref (v : alloc.vec.Vec U8) : bs v.deref = bv v := by simp [bs, bv, dval]
theorem len_ofMsg (m : RMsg) : (ofMsg m).length = m.length := by simp [ofMsg]

def leaks (n a : ℕ) : List ℕ := (List.replicate n 0).set 1 a

theorem answer_spec {β} (n : Usize) (a : U32) (ha : a.val < 256) (x y : Option (alloc.vec.Vec U8)) (ok : Bool)
    (k : RMsg → Result β) (Q : β → Prop)
    (hk : ∀ m, ofMsg m = Reply.enc ⟨leaks n.val a.val, x.map bv, y.map bv, none, ok⟩ → k m ⦃ r => Q r ⦄) :
    (do let l ← forger.leak n a; let m ← layer.reply l x y ok; k m) ⦃ r => Q r ⦄ := by
  have : forger.leak n a ⦃ l => bv l = (leaks n.val a.val).map (BitVec.ofNat 8) ⦄ := by
    unfold forger.leak
    step as ⟨l, hl⟩
    split
    · step as ⟨x, f, hx, hf⟩
      step as ⟨i, hi⟩
      have : i.bv = BitVec.ofNat 8 a.val := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        change i.val = _
        rw [hi]; simp
      simp [hf, bv, bytesV, hl, leaks, List.map_set, this]
    · have : n.val = 0 ∨ n.val = 1 := by scalar_tac
      rcases this with h | h <;> simp [bv, bytesV, hl, leaks, h]
  step with this as ⟨l, hl⟩
  step as ⟨m, hm⟩
  apply hk
  rw [hm, Layer.reply_enc, ← hl]
  cases x <;> cases y <;> rfl

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {c : ℕ} {s : forger.St}

theorem idle_spec : forger.idle ⦃ m => ofMsg m = Reply.enc {} ⦄ := by
  unfold forger.idle
  step as ⟨m, hm⟩
  rw [hm]; rfl

/-- The state with one more number taken, if the call is `start`. -/
def Skipped (whole : Bool) (s s' : forger.St) : Prop :=
  ∃ i : U128, i.val = s.cl.started.val + (if whole then 0 else 1) ∧ s' = { s with cl := { s.cl with started := i } }

theorem unstarted_spec (h : StWf K c s) (hc : c < 2 ^ 111) (whole m) :
    forger.unstarted s whole m ⦃ r => ∃ s', r = (.Ready s', .Return m) ∧ Skipped whole s s' ⦄ := by
  unfold forger.unstarted forger.done
  have := h.started
  split
  · exact (WP.spec_ok _).2 ⟨s, rfl, s.cl.started, by simp [*], rfl⟩
  · step as ⟨i, hi⟩
    exact ⟨_, rfl, i, by simp [*], rfl⟩

/-- The state after a simulated request with identifier `k` and response `resp`. -/
def Noted (s s' : forger.St) (k resp : Bytes) : Prop :=
  ∃ t t' v, bv v = resp ∧ v.length < 2 ^ 20 ∧ Ok t ∧ Ok t' ∧
    (∀ y, lookB t y = if y = k then some true else lookB s.book.seen y) ∧
    (∀ y, lookB t' y = if y = k then some v else lookB s.cl.replies y) ∧
    s' = { s with book := { s.book with seen := t }, cl := { s.cl with replies := t' } }

/-- The state after session `j` is set to `d`. -/
def Stored (s s' : forger.St) (j : Bytes) (d : Option dummy.Dummy) (more : ℕ) : Prop :=
  ∃ (n : U128) (t : _), n.val = s.cl.started.val + more ∧ Ok t ∧
    (∀ y, lookB t y = if y = j then some d else lookB s.cl.sessions y) ∧
    s' = { s with cl := { s.cl with started := n, sessions := t } }

theorem session_spec (h : StWf K c s) (hc : c < 2 ^ 112) (j d) (more : U128) (hm : more.val ≤ 1) :
    forger.session s j d more ⦃ s' => Stored s s' (bv j) d more.val ⦄ := by
  unfold forger.session
  have := h.started
  step as ⟨i, hi⟩
  step with setB _ _ _ h.ok.2.2.2.1 as ⟨t, h1, h2⟩
  exact ⟨i, t, hi, h1, h2, rfl⟩

theorem requested_spec (h : StWf K c s) (k) (resp : Slice U8) (hr : resp.length < 2 ^ 20) :
    forger.requested s k resp ⦃ s' => Noted s s' (bv k) (bs resp) ⦄ := by
  unfold forger.requested
  rw [clone_vec_eq _ (fun _ => rfl), bind_tc_ok]
  step with setB _ _ _ h.ok.2.1 as ⟨t, h1, h2⟩
  step as ⟨v, hv⟩
  step with setB _ _ _ h.ok.2.2.2.2.1 as ⟨t', h3, h4⟩
  exact ⟨t, t', v, by rw [hv]; rfl, by rw [hv] at hr; exact hr, h1, h3, h2, h4, rfl⟩

/-- The strings of a call of `session` or `start`. -/
def sessMsg (whole : Bool) (i : ℕ) (t : Bytes) (shown : Bool) (xs : List Bytes) : List Bytes :=
  num i :: t :: (if whole then [[flag shown]] else []) ++ xs

structure IsSess (whole : Bool) (m : RMsg) (i : ℕ) (t : Bytes) (shown : Bool) (xs : List Bytes) : Prop where
  msg : ofMsg m = sessMsg whole i t shown xs
  num : i < 2 ^ 128
  tag : t.length < 2 ^ 30
  inputs : ∀ x ∈ xs, x.length < 2 ^ 30

theorem isSess_of {whole m} (h : IsCall (sessionOp whole) m) : ∃ i t shown xs, IsSess whole m i t shown xs := by
  obtain ⟨q, hq, e⟩ := h
  rcases q with b | q
  · cases whole <;> exact absurd (congrArg (·.1.val) e) (by simp [srvCodec, sessionOp])
  cases whole <;> rcases q with (_ | _) | _ | _ | _ | _ | _ | ⟨i, t, xs, sh⟩ | ⟨i, t, xs⟩ | _ <;>
    first
    | exact ⟨i, t, false, xs, (congrArg Prod.snd e).symm, hq.2.2, hq.2.1 t (by simp [srvMsg]),
        fun x hx => hq.2.1 x (by simp [srvMsg, hx])⟩
    | exact ⟨i, t, sh, xs, (congrArg Prod.snd e).symm, hq.2.2, hq.2.1 t (by simp [srvMsg]),
        fun x hx => hq.2.1 x (by simp [srvMsg, hx])⟩
    | exact absurd (congrArg (·.1.val) e) (by simp [srvCodec, srvMsg, sessionOp])

theorem isFin_of {m} (h : IsCall 10#u8 m) : ∃ j r, ofMsg m = [num j, r] := by
  obtain ⟨q, hq, e⟩ := h
  rcases q with b | q
  · exact absurd (congrArg (·.1.val) e) (by simp [srvCodec])
  rcases q with (_ | _) | _ | _ | _ | _ | _ | _ | _ | ⟨j, r⟩ <;>
    first
    | exact ⟨j, r, (congrArg Prod.snd e).symm⟩
    | exact absurd (congrArg (·.1.val) e) (by simp [srvCodec, srvMsg])

/-- The call ends without a request. -/
def Ends (whole : Bool) (s : forger.St) (l : List ℕ) (r : forger.ForgerPhase × act.Act) : Prop :=
  ∃ s' m, r = (.Ready s', .Return m) ∧ Skipped whole s s' ∧ ofMsg m = Reply.enc { leak := l }

variable {whole : Bool} {m : RMsg} {i : ℕ} {t : Bytes} {shown : Bool} {xs : List Bytes}

theorem ends_spec (h : StWf K c s) (hc : c < 2 ^ 111) (n : Usize) (a : U32) (ha : a.val < 256) :
    (do let l ← forger.leak n a; let v ← layer.reply l none none false; forger.unstarted s whole v)
      ⦃ r => Ends whole s (leaks n.val a.val) r ⦄ :=
  answer_spec n a ha none none false _ _ fun v hv =>
    WP.spec_mono (unstarted_spec h hc whole v) fun _ ⟨s', e, x⟩ => ⟨s', v, e, x, hv⟩

theorem on_request_spec (O) (h : StWf K c s) (hc : c < 2 ^ 111) (hm : IsSess whole m i t shown xs) :
    @forger.on_request (Hasher.oracle O) cx s m whole ⦃ r =>
      match lookB s.keys.live (num i) with
      | none => Ends whole s [] r
      | some k => ∃ o, (S.validate (bv k.1) (some (bv k.2))).eval O = PMF.pure (0, o) ∧
        match o with
        | none => Ends whole s [0] r
        | some ck => ((X.start ck t (xs.map List.length)).eval O = PMF.pure (0, none) ∧ Ends whole s [0, 0] r) ∨
          ∃ key tw g, r = (.Trying s m whole key tw 0#u32, .Draw 0#usize true) ∧ K.Key key ck ∧ K.Tw tw t g ∧
            m.length ≤ 1027 ∧ (X.start ck t (xs.map List.length)).eval O = triesLaw (K.att O ck t g) 32 ⦄ := by
  unfold forger.on_request
  simp only [alloc.vec.Vec.index_slice_index]
  step with idx m 0#usize (b := num i) (by rw [hm.msg]; rfl) as ⟨v, hv⟩
  step with getB as ⟨o, ho⟩
  rw [dval, show bytesV v.val = num i from hv] at ho
  rw [← ho]
  rcases o with _ | ⟨k1, k2⟩
  · step with idle_spec as ⟨w, hw⟩
    exact WP.spec_mono (unstarted_spec h hc whole w) fun _ ⟨s', e, x⟩ => ⟨s', w, e, x, hw⟩
  dsimp only
  step with K.vet O as ⟨o, o', h1, h2⟩
  rw [bs_deref, bs_deref] at h1
  cases h2 with
  | none => exact WP.spec_mono (ends_spec h hc 1#usize 0#u32 (by simp)) fun _ x => ⟨_, h1, x⟩
  | @some key ck hk =>
    dsimp only
    unfold forger.vetted
    simp only [alloc.vec.Vec.index_slice_index]
    step with idx m 1#usize (b := t) (by rw [hm.msg]; rfl) as ⟨v1, hv1⟩
    have hl := (len_ofMsg m).symm.trans (congrArg List.length hm.msg)
    obtain ⟨j, ej, hj, hd⟩ : ∃ j : Usize, (if whole then Result.ok 3#usize else Result.ok 2#usize) = Result.ok j ∧
        j.val ≤ 3 ∧ j.val ≤ m.length ∧ (ofMsg m).drop j.val = xs := by
      rw [hm.msg]
      cases whole
      · exact ⟨_, rfl, by simp, by simp [hl, sessMsg], rfl⟩
      · exact ⟨_, rfl, by simp, by simp [hl, sessMsg], rfl⟩
    rw [ej, bind_tc_ok]
    step with K.prepare O key ck v1.deref m.deref j hk (by simpa using hd.1) as ⟨r, hr⟩
    have e : (m.deref.val.drop j.val).map (fun x => x.val.length) = xs.map List.length := by
      rw [← hd.2, dval, ofMsg, ← List.map_drop, List.map_map]
      exact List.map_congr_left fun x _ => by simp [bytesV]
    rw [e, bs_deref, hv1] at hr
    rcases r with _ | tw
    · exact WP.spec_mono (ends_spec h hc 2#usize 0#u32 (by simp)) fun _ x => ⟨_, h1, .inl ⟨hr, x⟩⟩
    · obtain ⟨g, g1, g2, g3⟩ := hr
      have := K.nOut.2
      exact (WP.spec_ok _).2 ⟨_, h1, .inr ⟨key, tw, g, rfl, hk, g1, by
        simp only [Slice.length, dval] at g2; simp only [alloc.vec.Vec.length]; omega, g3⟩⟩

theorem trying_spec (O) (h : StWf K c s) (hc : c < 2 ^ 111) {v} (hv : m.val[1]? = some v) (key tw) (a : U32)
    (ha : a.val < 32) {Q : Option (alloc.vec.Vec U8 × dummy.Dummy) → Prop}
    (hb : @dummy.blind (Hasher.oracle O) cx key v.deref tw ⦃ r => Q r ⦄) :
    @forger.trying (Hasher.oracle O) cx s m whole key tw a ⦃ o => ∃ r, Q r ∧
      match r with
      | none => if a.val + 1 < 32 then ∃ n : U32, n.val = a.val + 1 ∧
          o = (.Trying s m whole key tw n, .Draw 0#usize true) else Ends whole s [0, 32] o
      | some x => ∃ n : U32, n.val = a.val + 1 ∧
          o = (.Made s m whole key n x.1 x.2, .Echo (alloc.vec.Vec.new _)) ⦄ := by
  unfold forger.trying
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hv
  step as ⟨x, hx⟩
  subst hx
  step with hb as ⟨r, hr⟩
  rcases r with _ | ⟨req, d⟩
  · step as ⟨n, hn⟩
    have e32 : params.MAX_BLIND_ATTEMPTS.val = 32 := by unfold params.MAX_BLIND_ATTEMPTS; rfl
    split
    · exact (WP.spec_ok _).2 ⟨_, hr, by rw [if_pos (by scalar_tac)]; exact ⟨n, hn, rfl⟩⟩
    · refine WP.spec_mono (ends_spec h hc 2#usize n (by scalar_tac)) fun _ x => ⟨_, hr, ?_⟩
      rw [if_neg (by scalar_tac)]
      rwa [show n.val = 32 by scalar_tac] at x
  · step as ⟨n, hn⟩
    exact ⟨_, hr, n, hn, rfl⟩

theorem join_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    books.join a b ⦃ k => bv k = bs a ++ bs b ⦄ := by
  unfold books.join
  step as ⟨k, hk⟩
  have hk : k.val = a.val := by rw [hk]; rfl
  apply WP.spec_mono (extend_gen core.clone.CloneU8 (fun _ => rfl) k b (by rwa [hk]))
  intro r hr; simp [hr, hk, bytesV]

theorem pair_spec (a b : Slice U8) (ha : bs a = num i) (hb : bs b = t) (ht : t.length < 2 ^ 30) :
    books.pair a b ⦃ k => bv k = pairKey i t ⦄ := by
  have : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have la : a.val.length = 16 := by simpa [bytesV] using congrArg List.length ha
  have lb : b.val.length = t.length := by simpa [bytesV] using congrArg List.length hb
  unfold books.pair
  step as ⟨n, hn⟩
  have hn : n.val = t.length := by rw [hn]; simp; omega
  step as ⟨v, hv⟩
  have lv : v.val.length = 16 := by simpa [Layer.str, bytesV] using congrArg List.length hv
  step with join_spec a v.deref (by rw [dval]; omega) as ⟨k, hk⟩
  have lk : k.val.length = 32 := by simpa [bytesV, la, lv] using congrArg List.length hk
  apply WP.spec_mono (extend_gen core.clone.CloneU8 (fun _ => rfl) k b (by omega))
  intro r hr
  rw [bv, hr, pairKey, ← hn, ← ha, ← hb, ← hv]
  simp only [bv, bs, dval, bytesV, Layer.str, List.map_append] at hk ⊢
  rw [hk]

theorem length_pairKey : (pairKey i t).length = 32 + t.length := by simp [pairKey]; omega

theorem Noted.wf {s' k r} (h : StWf K c s) (x : Noted s s' k r) : StWf K c s' := by
  obtain ⟨t, t', v, -, hv, h1, h2, -, h4, rfl⟩ := x
  obtain ⟨a, -, b, d, -, e⟩ := h.ok
  refine { h with ok := ⟨a, h1, b, d, h2, e⟩, replies := fun y r hy => ?_ }
  rw [h4] at hy
  split at hy
  · cases hy; exact hv
  · exact h.replies y r hy

theorem Stored.wf {s' j d more} (h : StWf K c s) (x : Stored s s' j d more) (hd : ∀ y ∈ d, ∃ st, K.Dm y st) :
    StWf K (c + more) s' := by
  obtain ⟨n, t, hn, h1, h2, rfl⟩ := x
  obtain ⟨a, b, d', -, e⟩ := h.ok
  have := h.started
  refine { h with
    keys := { h.keys with given := h.keys.given.trans (by omega) }, ok := ⟨a, b, d', h1, e⟩
    cnt := fun b n x => (h.cnt b n x).trans (by omega)
    paid := fun b n x => (h.paid b n x).trans (by omega)
    started := by dsimp only; omega, sessions := fun y r hy => ?_ }
  rw [h2] at hy
  split at hy
  · cases hy; exact hd _ rfl
  · exact h.sessions y r hy

theorem wf_mono {c'} (h : StWf K c s) (e : c ≤ c') : StWf K c' s :=
  { h with
    keys := { h.keys with given := h.keys.given.trans e }
    cnt := fun b n x => (h.cnt b n x).trans e
    paid := fun b n x => (h.paid b n x).trans (by omega)
    started := h.started.trans e }

theorem Skipped.wf {s'} (h : StWf K c s) (x : Skipped whole s s') : StWf K (c + 1) s' := by
  obtain ⟨n, hn, rfl⟩ := x
  have := h.started
  exact { wf_mono h (Nat.le_succ c) with started := by dsimp only; split at hn <;> omega }

theorem blinded_spec (O) (h : StWf K c s) (hc : c < 2 ^ 111) (hm : IsSess whole m i t shown xs) {key ck}
    (hk : K.Key key ck) (a : U32) (ha : a.val ≤ 32) (req : alloc.vec.Vec U8) (hr : req.length < 2 ^ 24) {d st}
    (hd : K.Dm d st) :
    @forger.blinded (Hasher.oracle O) cx s m whole key a req d ⦃ o => ∃ resp s₁,
      (E.reply st).eval O = PMF.pure resp ∧ resp.length < 2 ^ 20 ∧
      Noted s s₁ (tripleKey (i, t, S.reqId (bv req))) resp ∧
      if whole then ∃ b : Bool, (∀ pk r y, (S.validate pk (some r)).eval O = PMF.pure (0, some ck) →
          (E.again pk t (bv req) y).eval O = PMF.pure (0, if b then some y else none)) ∧ ∃ ans,
        if b then o = (.Picking s₁ m ans d, .Draw 0#usize true) ∧
          ofMsg ans = Reply.enc { leak := [0, a.val, 0, 0], a := some (bv req), b := some resp }
        else o = (.Ready s₁, .Return ans) ∧ ofMsg ans = Reply.enc { leak := [0, a.val, 0], a := some (bv req) }
      else ∃ s₂ ans, o = (.Ready s₂, .Return ans) ∧ Stored s₁ s₂ (num s.cl.started.val) (some d) 1 ∧
        ofMsg ans = Reply.enc { leak := [0, a.val], a := some (bv req) } ⦄ := by
  unfold forger.blinded
  step with K.answer O d st hd as ⟨resp, h1, h2⟩
  step with idx m 0#usize (b := num i) (by rw [hm.msg]; rfl) as ⟨v, hv⟩
  step with idx m 1#usize (b := t) (by rw [hm.msg]; rfl) as ⟨v1, hv1⟩
  step with pair_spec _ _ ((bs_deref v).trans hv) ((bs_deref v1).trans hv1) hm.tag as ⟨p, hp⟩
  have lp : p.val.length = 32 + t.length := by rw [← length_pairKey (i := i), ← hp]; simp [bytesV]
  have := hm.tag
  step with K.req_id p.deref req.deref (by simp only [Slice.length, dval, lp]; scalar_tac) as ⟨k, k1, k2⟩
  rw [bs_deref, bs_deref, hp] at k1
  step with requested_spec h k resp.deref (by simpa [Slice.length] using h2) as ⟨s₁, hn⟩
  rw [bs_deref, k1] at hn
  have l2 : (bv resp).length < 2 ^ 20 := (len_bv _).trans_lt h2
  cases whole
  · simp only [Bool.false_eq_true, if_false]
    step as ⟨j, hj⟩
    step with session_spec (hn.wf h) (by omega) j (some d) 1#u128 (by simp) as ⟨s₂, g⟩
    refine answer_spec 2#usize a (by omega) (some req) none false _ _ fun ans e => ?_
    have e0 : s₁.cl.started = s.cl.started := by obtain ⟨_, _, _, -, -, -, -, -, -, rfl⟩ := hn; rfl
    exact (WP.spec_ok _).2 ⟨_, s₁, h1, l2, hn, s₂, ans, rfl, e0 ▸ hj ▸ g, e⟩
  · simp only [if_true]
    have hvf := K.verified O key ck v1.deref req.deref hk
    rw [bs_deref, bs_deref, hv1] at hvf
    rw [← bind_assoc]
    refine WP.spec_bind hvf fun b hb => ?_
    cases b
    · refine answer_spec 3#usize a (by omega) (some req) none false _ _ fun ans e => ?_
      exact (WP.spec_ok _).2 ⟨_, s₁, h1, l2, hn, false, hb, ans, rfl, e⟩
    · refine answer_spec 4#usize a (by omega) (some req) (some resp) false _ _ fun ans e => ?_
      exact (WP.spec_ok _).2 ⟨_, s₁, h1, l2, hn, true, hb, ans, rfl, e⟩

/-- The table after the value `y` at `k` was read, or set from the words `w`. -/
def Valued (s s' : forger.St) (k : Bytes) (w : List Word) (y : alloc.vec.Vec U8) : Prop :=
  ∃ tb, Ok tb ∧ y.length = num(digestBytes) ∧ s' = { s with «fun» := { s.fun with table := tb } } ∧
    ((lookB s.fun.table k = some y ∧ tb = s.fun.table) ∨ (lookB s.fun.table k = none ∧ bv y = Hash.bytes w ∧
      ∀ z, lookB tb z = if z = k then some y else lookB s.fun.table z))

theorem Valued.wf {s' k w y} (h : StWf K c s) (x : Valued s s' k w y) : StWf K c s' := by
  obtain ⟨tb, h1, h2, rfl, h3⟩ := x
  obtain ⟨a, b, d, e, f, -, g⟩ := h.ok
  refine { h with ok := ⟨a, b, d, e, f, h1, g⟩, table := fun z v hz => ?_ }
  rcases h3 with ⟨-, rfl⟩ | ⟨-, -, h3⟩
  · exact h.table z v hz
  · rw [h3] at hz
    split at hz
    · cases hz; exact h2
    · exact h.table z v hz

theorem value_spec (h : StWf K c s) (k) (w : Slice U64) (hw : w.length = num(digestWords)) :
    forger.value s k w ⦃ r => Valued s r.1 (bv k) (wordsV w.val) r.2 ⦄ := by
  have : books.rand s.fun.table k w ⦃ r => Valued s { s with «fun» := { s.fun with table := r.1 } } (bv k)
      (wordsV w.val) r.2 ⦄ := by
    unfold books.rand
    step with getB as ⟨o, ho⟩
    rw [dval] at ho
    have ok := h.ok.2.2.2.2.2.1
    rcases o with _ | y
    · step with words_to_bytes_spec' as ⟨y, hy⟩
      rw [clone_vec_eq _ (fun _ => rfl), bind_tc_ok]
      step with setB _ _ _ ok as ⟨tb, h1, h2⟩
      have e : bv y = Hash.bytes (wordsV w.val) := by simpa [bytesV] using hy
      exact ⟨tb, h1, by rw [← len_bv, e, Hash.length_bytes]; simp [wordsV, hw], rfl, .inr ⟨ho.symm, e, h2⟩⟩
    · dsimp only
      rw [clone_vec_eq _ (fun _ => rfl), bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, ok, h.table _ _ ho.symm, rfl, .inl ⟨ho.symm, rfl⟩⟩
  unfold forger.value
  refine WP.spec_bind this fun r hr => (WP.spec_ok _).2 hr

theorem outs_spec {ans ys : RMsg} {r : Reply} (ha : ofMsg ans = r.enc) (hr : r.outs = none) (j : Usize)
    (hy : ys.length ≤ 1027) :
    forger.outs s m ans ys j ⦃ o => if j.val < m.length then o = (.Outs s m ans ys j, .Draw num(digestWords)#usize false)
      else ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc { r with outs := some (ofMsg ys) } ⦄ := by
  unfold forger.outs forger.done params.HW
  dsimp only
  split
  · rw [bind_tc_ok]; exact (WP.spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  · obtain ⟨l, a, b, o, k⟩ := r
    obtain rfl : o = none := hr
    have hl : ans.val.length = 4 := (len_ofMsg ans).symm.trans (congrArg List.length ha)
    step with Layer.with_outs_spec ans ys.deref ha (by rw [dval]; scalar_tac) as ⟨v, hv⟩
    rw [if_neg (by scalar_tac)]
    exact ⟨v, rfl, by rw [hv, dval]; rfl⟩

theorem closing_spec (O) (hm : IsSess true m i t shown xs) {ans : RMsg} {r : Reply} (ha : ofMsg ans = r.enc)
    (hr : r.outs = none) {d st src x} (hd : K.Dm d st) (hs : K.Src src x) :
    @forger.closing (Hasher.oracle O) cx s m ans d src ⦃ o =>
      if K.ver O st x (r.b.getD []) && shown then
        if xs ≠ [] then o = (.Outs s m ans (alloc.vec.Vec.new _) 3#usize, .Draw num(digestWords)#usize false)
        else ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc { r with outs := some [] }
      else o = (.Ready s, .Return ans) ⦄ := by
  unfold forger.closing forger.done
  simp only [alloc.vec.Vec.index_slice_index]
  step with idx ans 3#usize (b := r.b.getD []) (by rw [ha]; rfl) as ⟨v, hv⟩
  step with K.accepts O d st src x v.deref hd hs as ⟨b, hb⟩
  rw [bs_deref, hv] at hb
  rw [← hb]
  cases b
  · simp
  simp only [if_true, Bool.true_and]
  step with idx m 2#usize (b := [flag shown]) (by rw [hm.msg]; rfl) as ⟨w, hw⟩
  have lw : w.val.length = 1 := (len_bv w).symm.trans (congrArg List.length hw)
  step as ⟨z, hz⟩
  have e : z.bv = flag shown := by
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 lw
    simp only [bv, bytesV, hy, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw
    simp [hz, hy, hw]
  have hl : m.val.length = 3 + xs.length := by
    refine (len_ofMsg m).symm.trans ?_; rw [hm.msg]; simp [sessMsg]; omega
  cases shown
  · rw [if_neg (by rintro rfl; cases e)]; simp
  · rw [if_pos (by apply U8.bv_eq_imp_eq; exact e)]
    refine WP.spec_mono (outs_spec ha hr 3#usize (by simp)) fun o ho => ?_
    simp only [if_true]
    cases xs
    · rw [if_neg (by simp [hl])] at ho; exact ho
    · rw [if_pos (by simp [hl])] at ho; simpa using ho

theorem out_spec (h : StWf K c s) (hm : IsSess true m i t shown xs) (hl : m.length ≤ 1027) {ans ys : RMsg}
    {r : Reply} (ha : ofMsg ans = r.enc) (hr : r.outs = none) (j : Usize) {x} (hx : (ofMsg m)[j.val]? = some x)
    (lx : x.length < 2 ^ 30) (hy : ys.length ≤ j.val) (w : Slice U64) (hw : w.length = num(digestWords)) :
    forger.out s m ans ys j w ⦃ o => ∃ s' y ys', ∃ j' : Usize, Valued s s' (tripleKey (i, t, x)) (wordsV w.val) y ∧
      ys'.val = ys.val ++ [y] ∧ j'.val = j.val + 1 ∧
      if j'.val < m.length then o = (.Outs s' m ans ys' j', .Draw num(digestWords)#usize false)
      else ∃ a, o = (.Ready s', .Return a) ∧ ofMsg a = Reply.enc { r with outs := some (ofMsg ys') } ⦄ := by
  have hj : j.val < m.length := len_ofMsg m ▸ (List.getElem?_eq_some_iff.1 hx).1
  have := hm.tag
  have pt : forger.point m j ⦃ k => bv k = tripleKey (i, t, x) ⦄ := by
    unfold forger.point
    simp only [alloc.vec.Vec.index_slice_index]
    step with idx m 0#usize (b := num i) (by rw [hm.msg]; rfl) as ⟨v, hv⟩
    step with idx m 1#usize (b := t) (by rw [hm.msg]; rfl) as ⟨v1, hv1⟩
    step with pair_spec _ _ ((bs_deref v).trans hv) ((bs_deref v1).trans hv1) hm.tag as ⟨p, hp⟩
    have lp : p.val.length = 32 + t.length := by rw [← length_pairKey (i := i), ← hp]; simp [bytesV]
    step with idx m j hx as ⟨y, hy⟩
    have ly : y.val.length = x.length := by rw [← hy]; simp [bytesV]
    refine WP.spec_mono (join_spec p.deref y.deref (by simp only [dval]; scalar_tac)) fun k hk => ?_
    rw [hk, bs_deref, bs_deref, hp, hy]; rfl
  unfold forger.out
  step with pt as ⟨k, hk⟩
  refine WP.spec_bind (value_spec h k w hw) ?_
  rintro ⟨s', y⟩ hv
  rw [hk] at hv
  step as ⟨ys', hys⟩
  step as ⟨j', hj'⟩
  exact WP.spec_mono (outs_spec ha hr j' (by simp [hys]; scalar_tac)) fun o ho => ⟨s', y, ys', j', hv, hys, hj', ho⟩

theorem on_finish_spec {j r} (hm : ofMsg m = [j, r]) : forger.on_finish s m ⦃ o =>
    match lookB s.cl.sessions j with
    | none => ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc {}
    | some none => ∃ a, o = (.Ready s, .Return a) ∧ ofMsg a = Reply.enc { leak := [0] }
    | some (some _) => o = (.Opening s m, .Draw 0#usize true) ⦄ := by
  unfold forger.on_finish forger.done
  simp only [alloc.vec.Vec.index_slice_index]
  step with idx m 0#usize (b := j) (by rw [hm]; rfl) as ⟨v, hv⟩
  step with getB as ⟨o, ho⟩
  rw [dval, show bytesV v.val = j from hv] at ho
  rw [← ho]
  rcases o with _ | _ | d
  · step with idle_spec as ⟨a, ha⟩
    exact ⟨a, rfl, ha⟩
  · exact answer_spec 1#usize 0#u32 (by simp) none none false _ _ fun a ha => (WP.spec_ok _).2 ⟨a, rfl, ha⟩
  · exact (WP.spec_ok _).2 rfl

theorem finishing_spec (O) (h : StWf K c s) (hc : c < 2 ^ 111) {j r} (hm : ofMsg m = [j, r]) {src x st}
    (hs : K.Src src x) (hd : ∀ d, lookB s.cl.sessions j = some (some d) → K.Dm d st) :
    @forger.finishing (Hasher.oracle O) cx s m src ⦃ o => ∃ s' a b, o = (.Ready s', .Return a) ∧
      Stored s s' j none 0 ∧ ofMsg a = Reply.enc { leak := [0], ok := b } ∧
      ∀ d, lookB s.cl.sessions j = some (some d) → b = K.ver O st x r ⦄ := by
  have vd : @forger.verdict (Hasher.oracle O) cx s m src ⦃ b =>
      ∀ d, lookB s.cl.sessions j = some (some d) → b = K.ver O st x r ⦄ := by
    unfold forger.verdict
    simp only [alloc.vec.Vec.index_slice_index]
    step with idx m 0#usize (b := j) (by rw [hm]; rfl) as ⟨v, hv⟩
    step with getB as ⟨o, ho⟩
    rw [dval, show bytesV v.val = j from hv] at ho
    rw [← ho] at hd ⊢
    rcases o with _ | _ | d
    · simp
    · simp
    · step with idx m 1#usize (b := r) (by rw [hm]; rfl) as ⟨w, hw⟩
      refine WP.spec_mono (K.accepts O d st src x w.deref (hd d rfl) hs) fun b hb _ _ => ?_
      rw [hb, bs_deref, hw]
  unfold forger.finishing forger.done
  simp only [alloc.vec.Vec.index_slice_index]
  step with vd as ⟨b, hb⟩
  step with idx m 0#usize (b := j) (by rw [hm]; rfl) as ⟨v, hv⟩
  rw [clone_vec_eq _ (fun _ => rfl), bind_tc_ok]
  step with session_spec h (by omega) v none 0#u128 (by simp) as ⟨s', g⟩
  exact answer_spec 1#usize 0#u32 (by simp) none none b _ _ fun a ha =>
    (WP.spec_ok _).2 ⟨s', a, b, rfl, hv ▸ g, ha, hb⟩

end Sylvanite.Impl.Forger.Sess
