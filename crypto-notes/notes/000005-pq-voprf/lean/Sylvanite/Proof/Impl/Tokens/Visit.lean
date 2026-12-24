import Sylvanite.Proof.Impl.Tokens.VisitSteps
/-! Honest visits fail only if the OPRF does or two nonces are equal. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Visit
open Final hiding Bytes
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Visit Sylvanite.Tok.Client Cl Engine Sylvanite.Comp

variable {T K St Sk' E' T' K' St' Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk' E'}
  {J : sylvanite_core.scheme.Scheme T' K' St' Sk E} {z : Scene} {sk : Sk} {ek : E} {pk : Cl.V}
  {nx : Option Cl.V → Bool → (U8 → Cl.V) → PMF Bool}
  {𝒪 : Bytes → Block} [Hashing 𝒪] (hc : ConfigOk (cfgV z.cfg))

/-- The plan before the list is read. -/
abbrev blank (p : Plan) : Plan := { p with key := none, url := [] }

abbrev Nx := Next L Bytes Bytes Bytes

theorem Here.to {a} {c : engine.Client K St} {x y e} (h : Here z a c x e) (q : x = y) : Here z a c y e := q ▸ h

theorem wallet_nil : decWallet [] = some ⟨0, []⟩ := by
  rw [decWallet, (Rec.readWallet_iff _ (0, [])).2 (.inl ⟨rfl, rfl⟩)]; rfl

include hc in
/-- From the outputs to the end of the refill. -/
theorem tail {a} {c : engine.Client K St} {m p l e} (h : Here z a c (m, .addRead p l, .readW) e)
    (n recs) (w : vV (recs 2#u8) = []) (t : vV (recs 3#u8) = Rec.encTimes [p.now]) (tn : p.now < 2 ^ 64) :
    ∃ recs', vV (recs' 2#u8) = Wallet.bytes ⟨1, add [] l⟩ ∧ vV (recs' 3#u8) = Rec.encTimes [] ∧
      run I J z sk pk nx false (n + 5) (.ok (a, c)) recs = nx none false recs' := by
  obtain ⟨a, c, e1, h⟩ := h.read (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) hc (n + 4) recs 2#u8 rfl
  replace h := h.to (y := (m, .addSwap p l, .swapW (vV (recs 2#u8)) ⟨1, add [] l⟩)) (by
    simp only [After, BEvent.typed, BEvent.wallet, w, wallet_nil, step, Event.toWallet, top]
    simp [orRefund, others])
  obtain ⟨a, c, v, hv, e2, h⟩ := h.swap (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) hc (n + 3) recs 2#u8 rfl
  replace h := h.to (y := (m, .refundRead p.now (.count l.length) 0, .read 3)) rfl
  obtain ⟨a, c, e3, h⟩ := h.read (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) hc (n + 2) (Function.update recs 2#u8 v) 3#u8 rfl
  have u : Function.update recs 2#u8 v 3#u8 = recs 3#u8 := Function.update_of_ne (by decide) ..
  have r : Rec.readTimes (Rec.encTimes [p.now]) = some [p.now] := Rec.readTimes_enc ⟨by simp, by simpa using tn⟩
  have ln : (Rec.encTimes [p.now]).length ≤ maxRecord := by simp [Rec.encTimes, encList, maxRecord]
  replace h := h.to (y := (m, .refundSwap p.now (.count l.length) 0,
      .swap 3 (vV (Function.update recs 2#u8 v 3#u8)) (L.writeTimes ([p.now].erase p.now)))) (by
    simp only [After, BEvent.typed, BEvent.plain, step, u, t, Event.toTimes, Event.toBytes, if_pos ln, r]; rfl)
  obtain ⟨a, c, v', hv', e4, h⟩ := h.swap (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) hc (n + 1) _ 3#u8 rfl
  have e5 := h.count (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) n (Function.update (Function.update recs 2#u8 v) 3#u8 v') (y := l.length) rfl
  exact ⟨Function.update (Function.update recs 2#u8 v) 3#u8 v',
    by rw [Function.update_of_ne (by decide), Function.update_self, hv],
    by rw [Function.update_self, hv', List.erase_cons_head], by rw [e1, e2, e3, e4, e5]⟩

variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} {code : U8} (ρ : Runs I code S H)
  (σ : Runs J code S H)

omit [Hashing 𝒪] in
theorem mem_mapM {f : Bytes → Comp Q R (Leak × Option Bytes)} : ∀ {xs : List Bytes} {vs},
    vs ∈ ((xs.mapM fun x => Prod.snd <$> f x).eval H).support →
      List.Forall₂ (fun x v => ∃ o ∈ ((f x).eval H).support, o.2 = v) xs vs
  | [], vs, h => by
    obtain rfl : vs = [] := by simpa using h
    exact .nil
  | x :: xs, vs, h => by
    simp only [List.mapM_cons, eval_bind, eval_map, pure_def, eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨_, ⟨o, ho, rfl⟩, r, hr, rfl⟩ := h
    exact .cons ⟨o, ho, rfl⟩ (mem_mapM hr)

/-- What remains of `checked` after Finalize. -/
noncomputable def last (S : Scheme Q R Leak) (b : S.SK) (tag : Bytes) (xs : List Bytes) (ys : Option (List Bytes)) : Comp Q R Bool :=
  match ys with
  | some ys => (xs.mapM fun x => Prod.snd <$> S.evaluate b tag x) >>= fun vs => Pure.pure (decide (vs = ys.map some))
  | none => Pure.pure false

omit [Hashing 𝒪] in
theorem checked_eq (b pk tag xs) : (S.checked b pk tag xs).eval H =
    ((S.validate pk (some (S.ref b))).eval H).bind fun o => o.2.elim (PMF.pure false) fun ck =>
    ((S.blind ck tag xs).eval H).bind fun o => o.2.elim (PMF.pure false) fun y =>
    ((S.blindEval b tag y.1).eval H).bind fun o => o.2.elim (PMF.pure false) fun resp =>
    ((S.finalize y.2 resp).eval H).bind fun o => (last S b tag xs o.1.2).eval H := by
  simp only [Scheme.checked, Scheme.session, Scheme.request, eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ⟨_, o⟩ => ?_)
  rcases o with _ | ck
  · simp
  simp only [eval_map, PMF.bind_map, Option.elim, Function.comp_def]
  refine congrArg _ (funext fun ⟨_, o⟩ => ?_)
  rcases o with _ | ⟨req, st⟩
  · simp
  simp only [eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ⟨_, o⟩ => ?_)
  rcases o with _ | resp
  · simp
  simp only [eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun ⟨⟨_, o⟩, _⟩ => ?_)
  rcases o with _ | ys <;> simp [last]

/-- `Scheme.Verifies` for one key. -/
def Tests (S : Scheme Q R Leak) (H : ∀ q, R q) (b : S.SK) : Prop := ∀ t x y,
  ((S.verify b t x y).eval H).map Prod.snd = ((S.evaluate b t x).eval H).map fun o => decide (o.2 = some y)

/-- What the settings give on the model. -/
structure Setup (z : Scene) (k : Kind) (p : Plan) (e : directory.Entry) : Prop where
  kind : (cfgV z.cfg).kind = k ∧ k ∈ kinds ∧ (originV z.site).kind = k
  now : p.now = z.now.val
  one : (cfgV z.cfg).count = 1
  site : (originV z.site).WF ∧ z.site.keys.val = [e] ∧ (entryV e).kind = k.value ∧ (entryV e).ValidAt z.now.val
  digest : p.digest = sha256 ((originV z.site).challengeAt z.now.val 0).enc
  ext : Tok.Allowed k (originV z.site).exts p.ext ∧ Tok.Allowed k (listV z.allowed.val) p.ext

/-- An open store that holds only nonces of `seen`. -/
def Open (now : U64) (seen : List Bytes) (st : Store) : Prop :=
  ∃ m, st.mem = some m ∧ MemOk m st.disk ∧ m.logs.val.length ≤ seen.length ∧ m.dropped.val ≤ now.val ∧
    (∀ l ∈ m.logs.val, l.nonces.items.val.length ≤ seen.length) ∧ ∀ x, Held m.logs.val x → bytesV x.val ∈ seen

omit [Hashing 𝒪] in
theorem open_empty (now) {how : Restart} (hl : how.last = []) : ∃ st, Store.empty.restart how = some st ∧ Open now [] st :=
  ⟨⟨some ⟨how.key, 0#u64, .new _⟩, Disk.crash {} how.junk⟩,
    by simp [Store.restart, Store.empty, hl, spent.new, val_ok, Disk.loadAll, Disk.crash],
    _, rfl, ⟨by simp, by simp, .inl rfl⟩, by simp, by simp, by simp, by simp [Held]⟩

omit [Hashing 𝒪] in
theorem Open.insert {now seen st} (o : Open now seen st) (l : seen.length ≤ 100) {n : Nonce} {e : U64}
    (hn : bytesV n.val ∉ seen) (he : now.val < e.val) :
    ∃ st', st.insert n e now [] = some (.Ok (), st') ∧ Open now (bytesV n.val :: seen) st' := by
  obtain ⟨_, d⟩ := st
  obtain ⟨m, rfl, a1, a2, a3, a4, a5⟩ := o
  obtain ⟨⟨r, m', d'⟩, a, b1, -, -, b2, -, f⟩ := val_of_spec (insert_spec m (d, []) n e now a1)
  obtain rfl : r = .Ok () := f rfl ⟨by omega, fun x hx => by have := a4 x hx; omega⟩
    (fun x hx q => absurd (a5 n ⟨x, hx, q⟩) hn) (by omega) he
  obtain ⟨-, -, -, g, -⟩ := b2 rfl
  refine ⟨⟨some m', d'.1⟩, by simp [Store.insert, a], m', rfl, b1, g.len.trans (by simpa using a2), ?_,
    g.size _ a4, fun x ⟨y, hy, q⟩ => ?_⟩
  · rcases g.dropped with q | q
    · exact q ▸ a3
    · have : m'.dropped.val ≤ U64.max := by scalar_tac
      omega
  · rcases g.items y hy x q with u | ⟨rfl, -⟩
    · exact List.mem_cons_of_mem _ (a5 x u)
    · exact List.mem_cons_self

theorem Setup.accepts {k p e} (s : Setup z k p e) {b} (hb : σ.ev ek b) (vf : Tests S H b) {nonce y} (hn : nonce.length = 32)
    (hy : y.length = num(digestBytes)) {v} (hv : vV v = Cred.header ⟨inp (cfgV z.cfg) p (entryV e) nonce, y, p.ext, p.till⟩)
    (ok : ∃ o ∈ ((S.evaluate b p.ext (inp (cfgV z.cfg) p (entryV e) nonce).bytes).eval H).support, o.2 = some y)
    {seen st} (op : Open z.now seen st) (l : seen.length ≤ 100) (fr : nonce ∉ seen) :
    ∃ st', Visit.accepts J z ek st v = some st' ∧ Open z.now (nonce :: seen) st' := by
  obtain ⟨k1, k2, k3⟩ := s.kind
  obtain ⟨w, ks, ek', va⟩ := s.site
  have kv : (originV z.site).keys = [entryV e] := by simp [originV, entriesV, ks]
  have wf : Token.WF ⟨k.value, nonce, p.digest, sha256 (entryV e).key, y⟩ :=
    ⟨(kinds_bounds k k2).1, hn, by rw [s.digest]; exact length_sha256 _, length_sha256 _, hy⟩
  have hf : bytesV v.deref.val = headerOf ⟨k.value, nonce, p.digest, sha256 (entryV e).key, y⟩ p.ext := by
    rw [← bv, bv_deref, ← vV_eq, hv]; simp only [Cred.header, Cred.pair, Inp.token, inp, k1, L_sha]
  have ad : (originV z.site).Admits ⟨k.value, nonce, p.digest, sha256 (entryV e).key, y⟩ p.ext z.now.val 0
      (min ((originV z.site).endAt z.now.val 0) (entryV e).na) := by
    refine ⟨by rw [k3], by rw [k3]; exact s.ext.1, entryV e, by simp [kv], ⟨by rw [k3, ek'], va, rfl⟩, 0, by simp, ?_, rfl⟩
    exact s.digest.symm
  have ein : Token.input ⟨k.value, nonce, p.digest, sha256 (entryV e).key, y⟩ = (inp (cfgV z.cfg) p (entryV e) nonce).bytes := by
    simp only [Token.input, Inp.bytes, Inp.token, inp, k1, L_sha]
  obtain ⟨c, c1, c2, c3, c4, c5, c6, -⟩ := redeem_correct z.site v.deref z.now w
    (by rw [show kindV z.site.kind = k from k3]; exact k2) wf hf ad
  have i0 : c.key.val = 0 := by
    obtain ⟨-, -, x, hx, -⟩ := c2
    rw [kv] at hx
    by_contra q; simp [List.getElem?_eq_none (l := [entryV e]) (i := c.key.val) (by simp; omega)] at hx
  obtain ⟨r, r1, r2⟩ := σ.verify _ _ c.input.deref c.info.deref c.auth.to_slice hb
  obtain ⟨o, o1, o2⟩ := ok
  have : true ∈ (((S.verify b p.ext (inp (cfgV z.cfg) p (entryV e) nonce).bytes y).eval H).map Prod.snd).support := by
    rw [vf]; exact (PMF.mem_support_map_iff ..).2 ⟨o, o1, by simp [o2]⟩
  obtain ⟨u, u1, u2⟩ := (PMF.mem_support_map_iff ..).1 this
  obtain rfl : r = true := by
    rw [← r2 u (by rw [bv_deref, bv_deref, c3, c4, show bv c.auth.to_slice = y from by simpa [bv] using c5, ein]; exact u1), u2]
  obtain rfl : bytesV c.nonce.val = nonce := c6
  obtain ⟨st', t1, t2⟩ := op.insert l fr (lt_expires c2 w.keys)
  have ad : val (serve.admit J z.site (Visit.one ek) v.deref z.now) = some (.Ok c) := by
    rw [Served.admit_eq, c1]; simp [i0, Visit.one, r1, val_ok]
  exact ⟨st', by simp only [Visit.accepts, ad, t1], t2⟩

/-- A token of the session whose authenticator is the value of the OPRF. -/
def Good (z : Scene) (p : Plan) (e : directory.Entry) (S : Scheme Q R Leak) (H : ∀ q, R q) (b : S.SK)
    (x : Cred Bytes Bytes) : Prop :=
  ∃ n y, x = ⟨inp (cfgV z.cfg) p (entryV e) n, y, p.ext, p.till⟩ ∧ n.length = 32 ∧ y.length = num(digestBytes) ∧
    ∃ o ∈ ((S.evaluate b p.ext (inp (cfgV z.cfg) p (entryV e) n).bytes).eval H).support, o.2 = some y

/-- `f` succeeds on a wallet of `n` good tokens whose nonces are distinct and not in `seen`, if no failure is on record
and the version is at most `100 - n`. -/
def Spends (z : Scene) (p : Plan) (e : directory.Entry) (S : Scheme Q R Leak) (H : ∀ q, R q) (b : S.SK) (n : ℕ)
    (seen : List Bytes) (f : (U8 → Cl.V) → PMF Bool) : Prop :=
  ∀ recs v l, vV (recs 2#u8) = Wallet.bytes ⟨v, l⟩ → vV (recs 3#u8) = Rec.encTimes [] → v + n ≤ 100 → l.length = n →
    (∀ u ∈ l, Good z p e S H b u) → (l.map (·.inp.nonce) ++ seen).Nodup → f recs = PMF.pure true

omit [Hashing 𝒪] in
theorem good_signed {p e b} : ∀ {ns ys : List Bytes}, (∀ x ∈ ns, x.length = 32) → (∀ y ∈ ys, y.length = num(digestBytes)) →
    List.Forall₂ (fun x v => ∃ o ∈ ((S.evaluate b p.ext x).eval H).support, o.2 = v)
      (ns.map fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes) (ys.map some) →
    ∀ x ∈ signed (cfgV z.cfg) p (entryV e) ns ys, Good z p e S H b x
  | [], _, _, _, _ => by simp [signed]
  | _ :: _, [], _, _, _ => by simp [signed]
  | n :: ns, y :: ys, h1, h2, h3 => by
    have h3 := List.forall₂_cons.1 h3
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨n, y, rfl, h1 _ (by simp), h2 _ (by simp), h3.1⟩
    · exact good_signed (fun _ m => h1 _ (by simp [m])) (fun _ m => h2 _ (by simp [m])) h3.2 x hx

include hc in
/-- From the response on. -/
theorem from_finalize {k p e} (s : Setup z k p e) {b} (sp : Spends z p e S H b k.outputs [] (nx none false)) {a} {c : engine.Client K St}
    {m ns resp en key st t} (h : Here z a c (m, .finalize p (entryV e) ns [] [resp] 0, .finalize resp) en)
    (e1 : en.key = some key) (e2 : en.states.val = [st]) (e3 : en.next = 0#usize) (r : ρ.st key st t)
    (l : ns.length = k.outputs) (l32 : ∀ x ∈ ns, x.length = 32) (nd : ns.Nodup) (n recs)
    (w : vV (recs 2#u8) = []) (tm : vV (recs 3#u8) = Rec.encTimes [p.now]) :
    run I J z sk pk nx false (n + 6) (.ok (a, c)) recs false ≤ ((S.finalize t resp).eval H).bind
      (fun o => (last S b p.ext (ns.map fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes) o.1.2).eval H) false := by
  have sa := h.sim.2.2.1
  obtain ⟨v, rfl, hv⟩ : ∃ v, a = .Finalize v ∧ vV v = resp := by
    cases a <;> simp [actionV, Client.Action.bytes] at sa ⊢; exact sa
  obtain ⟨x, s', ex, hx⟩ := ρ.finalize key st t v.deref r
  rw [bv_deref, ← vV_eq, hv] at hx
  refine le_bind fun o ho => ?_
  by_cases good : true ∈ ((last S b p.ext (ns.map fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes) o.1.2).eval H).support
  swap; · exact le_false good
  have hx := hx o ho
  rcases q : o.1.2 with _ | ys <;> rw [q] at good hx
  · simp [last] at good
  simp only [last, eval_bind, pure_def, eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at good
  obtain ⟨vs, g1, g2⟩ := good
  obtain rfl : vs = ys.map some := by simpa using g2
  have g := mem_mapM g1
  rcases x with out | _
  swap; · simp [okOf] at hx
  obtain rfl : asV out.val = ys := Option.some.inj hx
  have pos := (kinds_bounds k s.kind.2.1).2.1
  have lo : (asV out.val).length = k.outputs := by simpa [l] using g.length_eq.symm
  obtain ⟨e', pf⟩ : ∃ e', ∀ y, engine.perform I en (.Finalize v) y = .ok (.Outputs out, e') := by
    have i1 : (0#usize + 1#usize : Result Usize) = .ok 1#usize := by
      obtain ⟨i, ei, hi⟩ := WP.spec_imp_exists (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
      rw [ei]; congr 1; scalar_tac
    obtain ⟨⟨u, back⟩, eu, hu, -⟩ := WP.spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec en.states 0#usize (by simp [e2]))
    obtain rfl : u = st := by simpa [e2] using hu
    refine ⟨{ en with key := some key, states := back s', next := 1#usize }, fun y => ?_⟩
    simp only [engine.perform, engine.finalize, e1, e3]
    rw [if_neg (by simp [e2])]
    simp only [i1, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index, eu, uncurry, ex]
  obtain ⟨a, c, r1, h⟩ := h.fixed (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) hc (n + 5) recs rfl rfl rfl pf
  replace h := h.to (y := (m, .addRead p (signed (cfgV z.cfg) p (entryV e) ns (asV out.val)), .readW)) (by
    simp only [After, BEvent.typed, BEvent.plain, eventV, step, lo, s.kind.1]
    simp)
  obtain ⟨recs', hw, ht, r2⟩ := tail (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) hc h n recs w tm (by rw [s.now]; scalar_tac)
  have y48 : ∀ y ∈ asV out.val, y.length = num(digestBytes) := fun y hy => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hy
    simp [bytesV]
  have up := (kinds_bounds k s.kind.2.1).2.2.1
  have ls : (signed (cfgV z.cfg) p (entryV e) ns (asV out.val)).length = k.outputs := by
    rw [signed, List.length_zipWith, l, lo, min_self]
  rw [add, List.nil_append, show _ - maxHeld = 0 by rw [ls, maxHeld]; omega, List.drop_zero] at hw
  have sn : ∀ {ns ys : List Bytes}, ns.length = ys.length →
      (signed (cfgV z.cfg) p (entryV e) ns ys).map (·.inp.nonce) = ns := by
    intro ns ys q
    induction ns generalizing ys with
    | nil => simp [signed]
    | cons a ns ih =>
      obtain _ | ⟨y, ys⟩ := ys
      · simp at q
      · exact congrArg (a :: ·) (ih (by simpa using q))
  rw [r1, r2, sp _ _ _ hw ht (by omega) ls (good_signed l32 y48 g)
    (by rw [List.append_nil]; exact (sn (l.trans lo.symm)).symm ▸ nd)]
  simp

include hc in
/-- From the request on. -/
theorem from_post {k p e} (s : Setup z k p e) {b} (hs : σ.sk sk b) (sp : Spends z p e S H b k.outputs [] (nx none false))
    (sz : Sized I J sk pk code k) {a} {c : engine.Client K St} {m ns req en key st t}
    (h : Here z a c (blinded (cfgV z.cfg) m p (entryV e) ns [request (cfgV z.cfg) p (entryV e) req]) en)
    (e1 : en.key = some key) (e2 : en.states.val = [st]) (e3 : en.next = 0#usize) (r : ρ.st key st t)
    (l : ns.length = k.outputs) (l32 : ∀ x ∈ ns, x.length = 32) (nd : ns.Nodup) (lr : k.minRequest ≤ req.length ∧ req.length ≤ k.maxRequest)
    (n recs) (w : vV (recs 2#u8) = []) (tm : vV (recs 3#u8) = Rec.encTimes [p.now]) :
    run I J z sk pk nx true (n + 7) (.ok (a, c)) recs false ≤ ((S.blindEval b p.ext req).eval H).bind
      (fun o => o.2.elim (PMF.pure false) fun resp => ((S.finalize t resp).eval H).bind
      (fun o => (last S b p.ext (ns.map fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes) o.1.2).eval H)) false := by
  obtain ⟨k1, k2, k3⟩ := s.kind
  obtain ⟨wf, ks, ek', va⟩ := s.site
  simp only [blinded, s.one, List.length_singleton, lt_irrefl, if_false, List.headD_cons] at h
  obtain ⟨form, body, lim, hf, hbd, hl, g, r1, h⟩ := h.post (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) hc (n + 6) recs rfl
  have ff : form.val = formOf k := by rw [hf, Config.form, s.one, k1]; rfl
  have f2 : form.val ≠ 2 := by rw [ff, formOf]; split <;> simp
  have kd : z.site.keys.deref.val = [e] := by simpa [alloc.vec.Vec.deref] using ks
  have sh : Short z.site.keys.deref.val := kd ▸ ks ▸ short_of_ok wf.keys
  let rq : Request := ⟨k, (sha256 (entryV e).key).getD 31 0, req, p.ext⟩
  have rw' : rq.WF := ⟨k2, lr.1, lr.2, by
    have := s.ext.1
    unfold Tok.Allowed at this; unfold Kind.Fits; rw [show rq.kind = k from rfl]
    split_ifs at this ⊢
    exacts [wf.exts _ this, this]⟩
  have eb : bytesV body.deref.val = rq.enc := by rw [← bv, bv_deref, ← vV_eq, hbd, request, k1]
  obtain ⟨pl, p1, p2⟩ := (plan_iff z.site.keys.deref z.allowed form body.deref z.now sh f2 0).2
    ⟨rq, rw', eb, ff.symm, s.ext.2, ⟨entryV e, by simp [kd, entriesV], ek', va, by
      simp only [rq, List.getD, List.getElem?_eq_getElem (l := sha256 (entryV e).key) (i := 31) (by rw [length_sha256]; omega),
        Option.getD_some]⟩, by simp⟩
  obtain ⟨pl', p3, hp⟩ := val_of_spec (plan_spec z.site.keys.deref z.allowed form body.deref z.now sh)
  obtain rfl : pl' = .Ok pl := by rw [p1] at p3; exact (Option.some.inj p3).symm
  have c := hp.parsed
  rw [if_neg f2] at c
  obtain ⟨x, i, c1, c2, c3, c4, -⟩ := c
  have ex : requestV x = rq := request_inj c3 rw' (c4.symm.trans eb)
  have i0 : i.val = 0 := by simpa [c2, keysV] using p2
  obtain ⟨md, m1, m2⟩ := val_of_spec (c_media form)
  obtain ⟨u, u1, -, a2⟩ := σ.answer sk b x.blinded.deref x.extensions.deref hs
  rw [bv_deref, bv_deref, show bytesV x.blinded.val = req from congrArg Request.blinded ex,
    show bytesV x.extensions.val = p.ext from congrArg Request.ext ex] at a2
  obtain ⟨rm, n1, n2⟩ := val_of_spec (request_media_val form)
  obtain ⟨lt, n3, n4⟩ := val_of_spec (limit_spec rm.deref)
  rw [← bv, bv_deref, n2] at n4
  have lw : ∀ f ≤ 2, ∀ f' ≤ 2, (lower (requestMedia f) = requestMedia f' ↔ f = f') := by decide +kernel
  have f1 : form.val ≤ 2 := by rw [ff, formOf]; split <;> simp
  rcases lt with ⟨f', most⟩ | _
  swap; · exact absurd ((lw _ f1 _ f1).2 rfl) (n4.2 _)
  obtain rfl : form = f' := UScalar.eq_of_val_eq ((lw _ f1 _ n4.1).1 n4.2.1)
  have lb : body.length ≤ most.val := by
    have a : ∀ k ∈ kinds, 7 + k.maxRequest + (if k.tagged then 256 else 0) ≤ longest ∧ k.maxRequest < 2 ^ 30 := by decide +kernel
    have b := a k k2
    have c : (varint req.length).length ≤ 4 := by unfold varint; split_ifs <;> simp; omega
    have d : p.ext.length ≤ if k.tagged then 256 else 0 := by
      have := rw'.2.2.2; unfold Kind.Fits at this; simp only [rq] at this
      split_ifs at this ⊢
      exacts [this.length.2, by simp [this]]
    have e := congrArg List.length eb
    simp [rq, Request.enc, vecVar, alloc.vec.Vec.deref] at e
    rw [n4.2.2, if_neg f2]; simp only [alloc.vec.Vec.length]; omega
  rw [r1, issue, n1, Option.bind_some, n3]
  simp only [p1, m1]
  simp only [PMF.pure_map, PMF.pure_bind]
  refine le_bind fun ⟨_, o⟩ ho => ?_
  have u2 := a2 _ ho
  rcases o with _ | resp
  · exact le_false (by simp)
  rcases u with v | _
  swap; · simp [okOf] at u2
  obtain rfl : vV v = resp := by simpa [okOf] using u2
  have lv := (sz.request _ _ _ u1).2.2
  have ts : ∀ {α} (q : α), toSlice [q] = some (Visit.one q) := fun q => dif_pos (by scalar_tac)
  have an := answer_eq (I := J) (Visit.one sk) pl [.Done v] (by simp [c1, c2])
    (by simp [c1, c2, Visit.one, item, i0, serve.evaluate, u1])
  obtain ⟨⟨st', bd⟩, q1, q2⟩ := val_of_spec (reply_spec pl (Visit.one (.Done v)) hp (by simp [c1, Visit.one]))
  rw [show (Visit.one (issuer.Answer.Done v)).val = [.Done v] from by simp [Visit.one], reply_done hp f2 v (by
    simp only [c1, List.mem_singleton, forall_eq]
    exact lv.trans (congrArg (·.kind.response) ex).symm)] at q2
  obtain ⟨q2, q3⟩ := Prod.mk.inj q2
  rw [ts, Option.bind_some] at an
  simp only [ts, Option.bind_some, Visit.one] at an q1 ⊢
  have lr' : bd.length ≤ lim.val := by
    have := congrArg List.length q3
    simp [s.one, k1] at this hl lv ⊢; omega
  rw [an, q1, Option.elim, if_pos ⟨lb, lr'⟩]
  refine from_finalize hc ρ s sp (m := m) (a := (g (.Reply st' md bd)).1) (c := (g (.Reply st' md bd)).2)
    ((h _).to ?_) e1 e2 e3 r l l32 nd n recs w tm
  simp only [Option.elim, After, BEvent.typed, BEvent.plain, eventV, step, responses, q2, m2, hf, s.one]
  simp [orRefund, q3]

/-- `checked` after ValidateKey. -/
noncomputable def rest (S : Scheme Q R Leak) (H : ∀ q, R q) (b : S.SK) (ck : S.CK) (tag : Bytes) (xs : List Bytes) : PMF Bool :=
  ((S.blind ck tag xs).eval H).bind fun o => o.2.elim (PMF.pure false) fun y =>
    ((S.blindEval b tag y.1).eval H).bind fun o => o.2.elim (PMF.pure false) fun resp =>
    ((S.finalize y.2 resp).eval H).bind fun o => (last S b tag xs o.1.2).eval H

noncomputable def nonces (k : Kind) : PMF Bytes := (PMF.uniformOfFintype (Fin (32 * k.outputs) → Byte)).map List.ofFn

/-- A bound on the probability that two nonces of a request are equal. -/
noncomputable def clash (k : Kind) : ℝ≥0∞ := (k.outputs * k.outputs : ℕ) / 2 ^ 256

include hc in
/-- From the nonces on. -/
theorem from_random {k p e} (s : Setup z k p e) {b} (hs : σ.sk sk b) (sp : Spends z p e S H b k.outputs [] (nx none false))
    (sz : Sized I J sk pk code k) {a} {c : engine.Client K St} {m en key ck}
    (h : Here z a c (m, .nonces p (entryV e), .random ((cfgV z.cfg).kind.outputs * (cfgV z.cfg).count)) en)
    (e1 : en.key = some key) (e2 : en.states.val = []) (e3 : en.next = 0#usize) (r : ρ.ck key ck)
    (n recs) (w : vV (recs 2#u8) = []) (tm : vV (recs 3#u8) = Rec.encTimes [p.now]) :
    run I J z sk pk nx true (n + 9) (.ok (a, c)) recs false ≤ (nonces k).bind
      (fun x => rest S H b ck p.ext ((chunks x).map fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes)) false + clash k := by
  have k1 := s.kind.1
  have sa := h.sim.2.2.1
  obtain ⟨j, rfl, hj⟩ : ∃ j, a = .Random j ∧ j.val = 32 * k.outputs := by
    cases a <;> simp [actionV, Client.Action.bytes, s.one, k1] at sa ⊢; exact sa
  obtain ⟨g, r1, h⟩ := h.inner (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc (n + 8) recs rfl (m := j) rfl
  have nj : nonces k = (draw j).map vV := by
    rw [draw_map, nonces]
    exact congrArg (fun n => (PMF.uniformOfFintype (Fin n → Byte)).map List.ofFn) hj.symm
  have cl : Pr (draw j) (fun x => ¬ (chunks (vV x)).Nodup) ≤ clash k := by
    have := Vault.chunks_clash k.outputs
    rwa [show Vault.bytesLaw (32 * k.outputs) = (draw j).map vV from nj, Pr, PMF.toOuterMeasure_map_apply] at this
  rw [r1, nj, PMF.bind_map]
  refine (bind_le_bad _ fun x hx nd => ?_).trans (add_le_add le_rfl cl)
  replace nd := not_not.1 nd
  have lx := (draw_len hx).trans hj
  obtain ⟨a, c, e4, h⟩ := h x (.Bytes x) _ rfl
  have lc : (chunks (vV x)).length = k.outputs := by simp only [chunks, List.length_map, List.length_range, lx]; omega
  have l32 : ∀ y ∈ chunks (vV x), y.length = 32 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    rw [List.mem_range, lx] at hi
    simp only [List.length_take, List.length_drop, lx]; omega
  replace h := h.to (y := (m, .blind p (entryV e) (chunks (vV x)) [],
      .blind ((chunks (vV x)).map (inp (cfgV z.cfg) p (entryV e))) p.ext)) (by
    simp only [After, BEvent.typed, BEvent.nonces, eventV, lx, Nat.mul_mod_right, if_true, step, lc, k1, s.one, mul_one,
      inputs, zero_mul, List.drop_zero, List.take_of_length_le lc.le])
  have sa := h.sim.2.2.1
  obtain ⟨xs, tg, rfl, h1, h2⟩ : ∃ xs tg, a = .Blind xs tg ∧ vsV xs.val = (chunks (vV x)).map
      (fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes) ∧ vV tg = p.ext := by
    cases a <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, BAction.blind.injEq] at sa
    exact ⟨_, _, rfl, sa.1.trans (List.map_map ..), sa.2⟩
  obtain ⟨nc, b1, b2⟩ := ρ.blind key ck xs tg.deref r
  rw [bv_deref, ← vV_eq, h2, show xs.val.map (bytesV ·.val) = _ from h1] at b2
  obtain ⟨g, r2, h⟩ := h.inner (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc (n + 7) recs rfl (m := nc) (by
    simp only [engine.coins, h.eng rfl, asks, if_true, e1, b1, bind_tc_ok])
  simp only [Function.comp_apply, e4, r2, rest]
  refine coupled_le b2 ?_
  rintro y ⟨_, o⟩ ⟨u, u1, u2⟩
  rcases o with _ | ⟨req, t⟩
  · exact le_false (by simp)
  rcases u with ⟨v, st⟩ | _
  swap; · cases u2
  obtain ⟨rfl, u3⟩ : bytesV v.val = req ∧ ρ.st key st t := by cases u2; assumption
  by_cases lr : k.minRequest ≤ (vV v).length ∧ (vV v).length ≤ k.maxRequest
  swap
  · refine le_bind fun o ho => ?_
    obtain ⟨u, u1, -, a2⟩ := σ.answer sk b v.deref tg.deref hs
    rw [bv_deref, bv_deref, show bytesV tg.val = p.ext from h2] at a2
    have u2 := a2 o ho
    rcases u with u | _
    · have := sz.request _ _ _ u1
      exact absurd ⟨by simpa [alloc.vec.Vec.deref] using this.1, by simpa [alloc.vec.Vec.deref] using this.2.1⟩ lr
    · rw [← u2]; exact le_false (by simp [okOf])
  obtain ⟨sts, p1, p2⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec en.states st (by simp [e2]; scalar_tac))
  obtain ⟨_, er, -⟩ := WP.spec_imp_exists (Api.erase_bytes_spec (alloc.vec.Vec.deref_mut y).1)
  obtain ⟨a, c, e5, h⟩ := h y (.Bytes v) { en with drawn := true, states := sts } (by
    simp [engine.perform, engine.blind, asks, e1, u1, p1, uncurry, lift, er])
  rw [e5]
  refine from_post hc ρ σ s hs sp sz (m := m) (h.to ?_) e1 (by simp [p2, e2]) e3 u3 lc l32 nd lr n recs w tm
  simp only [After, BEvent.typed, BEvent.plain, eventV, step, Event.toBytes, k1, if_pos lr.2]
  rfl

include hc in
/-- From the stored key to the nonces. -/
theorem from_key {p : Plan} {e} {a} {c : engine.Client K St} {m en new} (recs) (f : 0 < (cfgV z.cfg).failures)
    (h : Here z a c (m, .keySwap p e, .swap 1 (vV (recs 1#u8)) new) en) (n) (t : vV (recs 3#u8) = []) :
    ∃ a' c' recs', run I J z sk pk nx true (n + 3) (.ok (a, c)) recs = run I J z sk pk nx true n (.ok (a', c')) recs' ∧
      recs' 2#u8 = recs 2#u8 ∧ vV (recs' 3#u8) = Rec.encTimes [p.now] ∧
      Here z a' c' (m, .nonces p e, .random ((cfgV z.cfg).kind.outputs * (cfgV z.cfg).count)) en := by
  obtain ⟨a, c, v, -, e1, h⟩ := h.swap (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc (n + 2) recs 1#u8 rfl
  replace h := h.to (y := (m, .beginRead p e 0, .read 3)) (by
    simp [After, BEvent.typed, BEvent.plain, step, Event.toFlag, orStop, haveKey])
  obtain ⟨a, c, e2, h⟩ := h.read (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc (n + 1) (Function.update recs 1#u8 v) 3#u8 rfl
  have u : Function.update recs 1#u8 v 3#u8 = recs 3#u8 := Function.update_of_ne (by decide) ..
  have r : Rec.readTimes [] = some [] := (Rec.readTimes_iff ..).2 (.inl ⟨rfl, rfl⟩)
  replace h := h.to (y := (m, .beginSwap p e 0, .swap 3 (vV (Function.update recs 1#u8 v 3#u8)) (Rec.encTimes [p.now]))) (by
    simp only [After, BEvent.typed, BEvent.plain, step, u, t, Event.toTimes, Event.toBytes, r]
    simp [orStop, recent, f.ne', r])
  obtain ⟨a, c, v', hv, e3, h⟩ := h.swap (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc n _ 3#u8 rfl
  refine ⟨a, c, _, by rw [e1, e2, e3], ?_, by rw [Function.update_self, hv], h⟩
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]

include hc ρ in
/-- From the start of the refill on. -/
theorem from_start {k p e} (s : Setup z k p e) {b} (hs : σ.sk sk b) (sp : Spends z p e S H b k.outputs [] (nx none false))
    (sz : Sized I J sk pk code k) (ref : (entryV e).key = S.ref b) (pe : p.key = some (entryV e))
    (ll : (vV z.list).length ≤ maxList) (co : ∀ old new, (listed (cfgV z.cfg) {} (blank p) old new (vV z.list) : Nx) =
      ({}, .dueSwap p, .swap 0 old new))
    (f : 0 < (cfgV z.cfg).failures) {a} {c : engine.Client K St} {en}
    (h : Here z a c ({}, .dueRead (blank p), .read 0) en) (e0 : en.code = code) (e2 : en.states.val = []) (e3 : en.next = 0#usize) :
    run I J z sk pk nx true 20 (.ok (a, c)) (fun _ => .new _) false ≤ (nonces k).bind (fun x =>
      (S.checked b (vV pk) p.ext ((chunks x).map fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes)).eval H) false + clash k := by
  have k1 := s.kind.1
  have nil : vV (.new _) = [] := rfl
  have wf : (entryV e).WF := s.site.1.keys _ (by simp [originV, entriesV, s.site.2.1])
  obtain ⟨a, c, r0, h⟩ := h.read (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc 19 (fun _ => .new _) 0#u8 rfl
  have r : Rec.readTimes [] = some [] := (Rec.readTimes_iff ..).2 (.inl ⟨rfl, rfl⟩)
  obtain ⟨new, h⟩ : ∃ new, Here z a c ({}, .list (blank p) [] new, .list) en := ⟨_, h.to (by
    simp only [After, BEvent.typed, BEvent.plain, step, nil, Event.toTimes, Event.toBytes, r]
    simp [orStop, r]; rfl)⟩
  obtain ⟨a, c, r1, h⟩ := h.list (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc 18 (fun _ => .new _) rfl
  replace h := h.to (y := ({}, .dueSwap p, .swap 0 [] new)) (by
    simp only [After, BEvent.typed, BEvent.plain, step, Event.toBytes, if_pos ll, orStop, co])
  obtain ⟨a, c, v, -, r2, h⟩ := h.swap (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc 17 (fun _ => .new _) 0#u8 rfl
  replace h := h.to (y := ({}, .keyRead p (entryV e), .read 1)) (by
    have ok : Dir.entryOk (entryV e) = true := (Dir.entryOk_iff wf.2.2.2).2 wf
    simp only [After, BEvent.typed, BEvent.plain, step, Event.toFlag, orStop, if_true, needKey, pe, ok, k1, s.site.2.2.1]
    simp [ok])
  generalize hr : Function.update (fun _ : U8 => alloc.vec.Vec.new U8) 0#u8 v = recs at r2
  have q1 : vV (recs 1#u8) = [] := by rw [← hr, Function.update_of_ne (by decide)]; rfl
  have q2 : vV (recs 2#u8) = [] := by rw [← hr, Function.update_of_ne (by decide)]; rfl
  have q3 : vV (recs 3#u8) = [] := by rw [← hr, Function.update_of_ne (by decide)]; rfl
  obtain ⟨a, c, r3, h⟩ := h.read (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc 16 recs 1#u8 rfl
  replace h := h.to (y := keyGet (cfgV z.cfg) {} p (entryV e) (vV (recs 1#u8))) (by
    simp only [After, BEvent.typed, BEvent.plain, step, q1]; rfl)
  rw [r0, r1, r2, r3]
  simp only [checked_eq]
  rw [PMF.bind_comm]
  refine le_bind_add fun o ho => ?_
  obtain ⟨x, x1, x2⟩ := ρ.validate pk.deref e.key.deref
  have x2 := x2 o (by rw [bv_deref, bv_deref, show bytesV e.key.val = _ from ref]; exact ho)
  rcases q : o.2 with _ | ck
  · exact le_add_right (le_false (by simp))
  rw [q] at x2
  rcases x with key | _
  swap; · cases x2
  have rk : ρ.ck key ck := by cases x2; assumption
  obtain ⟨l1, sh, s1, l2⟩ := sz.key _ _ x1
  obtain ⟨a, c, r4, h⟩ := h.get (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc 15 recs rfl
    ⟨⟨e, by simp [s.site.2.1], by
      by_cases q : z.cfg.key_base.val = [] <;> simp [keyUrl, cfgV, Dir.keyPath, q, entryV, bytesV]⟩, k1 ▸ l1⟩
  rw [r4]
  replace h := h.to (y := ({}, .keyNew p (entryV e) (vV (recs 1#u8)) (vV pk), .validate (entryV e).key (vV pk))) (by
    simp only [After, keyGet, BEvent.typed, BEvent.plain, step, Event.toBytes, k1]
    rw [if_pos (by simpa using l1)]; rfl)
  have sa := h.sim.2.2.1
  obtain rfl : a = .Validate e.key pk := by
    cases a <;> simp only [actionV, Client.Action.bytes, reduceCtorEq, BAction.validate.injEq] at sa
    rw [vV_inj' (b := e.key) sa.1, vV_inj' sa.2]
  obtain ⟨a, c, r5, h⟩ := h.fixed (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc 14 recs rfl rfl rfl
    (ev := .Bytes sh) (e' := { en with key := some key }) fun _ => by
      simp [engine.perform, engine.validate, e0, x1, s1]
  have fin {a c new n} (h : Here z a c ({ loaded := (entryV e).key }, .keySwap p (entryV e), .swap 1 (vV (recs 1#u8)) new)
      { en with key := some key }) : run I J z sk pk nx true (n + 9 + 3) (.ok (a, c)) recs false ≤ (nonces k).bind
      (fun x => rest S H b ck p.ext ((chunks x).map fun x => (inp (cfgV z.cfg) p (entryV e) x).bytes)) false + clash k := by
    obtain ⟨a, c, recs', r, t1, t2, h⟩ := from_key (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) hc recs f h (n + 9) q3
    rw [r]
    exact from_random hc ρ σ s hs sp sz h rfl e2 e3 rk n recs' (t1 ▸ q2) t2
  rw [r5]
  have ls : (vV sh).length ≤ k.maxPublicKey := by simpa using l2
  cases sl : (cfgV z.cfg).sealed
  · exact fin (n := 2) (h.to (by
      simp only [After, BEvent.typed, BEvent.plain, eventV, step, Event.toBytes, k1, if_pos ls, sl]; rfl))
  replace h := h.to (y := ({ loaded := (entryV e).key }, .keySeal p (entryV e) (vV (recs 1#u8)) (vV sh),
      .seal (keyText L (entryV e)))) (by
    simp only [After, BEvent.typed, BEvent.plain, eventV, step, Event.toBytes, k1, if_pos ls, sl]; rfl)
  have sa := h.sim.2.2.1
  obtain ⟨t, rfl⟩ : ∃ t, a = .Seal t := by cases a <;> simp [actionV, Client.Action.bytes] at sa ⊢
  obtain ⟨tag, t1, -⟩ := WP.spec_imp_exists (mac_spec en.secret t.deref)
  obtain ⟨tv, t2, t3⟩ := WP.spec_imp_exists (to_vec_spec tag.to_slice)
  obtain ⟨a, c, r6, h⟩ := h.fixed (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := true) hc 13 recs rfl rfl rfl
    (ev := .Bytes tv) (e' := { en with key := some key }) fun _ => by simp [engine.perform, t1, lift, t2]
  rw [r6]
  refine fin (n := 1) (new := vV sh ++ vV tv) (h.to ?_)
  simp only [After, BEvent.typed, BEvent.plain, eventV, step, Event.toBytes]
  rw [if_pos (by simp [t3])]; rfl

omit hc in
theorem text_le (o : Tok.Offer) (h : o.WF) (c : o.challenge.context = []) (k : ∀ x ∈ o.tokenKey, x.length ≤ 128)
    (a : o.maxAge = none) : o.text.length ≤ 2 ^ 20 := by
  obtain ⟨⟨-, -, h1, -, -, h2⟩, -, h3⟩ := h
  have x : o.ext.length ≤ 256 := h3.elim (fun e => by simp [e]) fun e => e.1.length.2
  have a1 : ∀ s v, (paramText s v).length = (ascii s).length + v.length + 5 := fun s v => by
    simp only [paramText, List.length_append]; change 2 + _ + 2 + _ + 1 = _; omega
  have e1 : (extText o.ext).length ≤ 400 := by
    unfold extText; split
    · simp
    · rw [a1, length_b64]; change 10 + _ + 5 ≤ _; omega
  have e2 : (o.tokenKey.elim [] fun k => paramText "token-key" (b64 k)).length ≤ 400 := by
    rcases q : o.tokenKey with _ | y
    · simp
    · have := k y q; rw [Option.elim, a1, length_b64]; change 9 + _ + 5 ≤ _; omega
  simp only [Offer.text, a, Option.elim, List.length_append, length_b64, Challenge.enc, c, length_be, length_vec16,
    List.length_nil] at e2 ⊢
  change 24 + _ + 1 + _ + _ + _ ≤ _
  omega

omit [Hashing 𝒪] hc in
theorem periods (c : Config L) (h : 0 < c.period) {b t u e} (t0 : b = t - t % c.period) (t1 : b + c.period ≤ u)
    (t2 : u < b + 2 * c.period) (t3 : b + 2 * c.period ≤ e) (t4 : b + 3 * c.period < 2 ^ 64) :
    b ≤ t ∧ t < e ∧ b ≤ u ∧ u < e ∧ b + 2 * c.period < 2 ^ 64 ∧ till c t = b + 2 * c.period ∧ b + 2 * c.period < till c u := by
  have := Nat.mod_lt t h
  have := Nat.mod_le t c.period
  have := Nat.mod_lt u h
  have := Nat.mod_le u c.period
  simp only [till, begun, top]; omega

omit hc in
/-- The start of the refill and of a visit. -/
theorem begins {k ref} (ag : Agree z k ref) (cd : UScalar.cast .U8 z.cfg.kind.value = code) :
    ConfigOk (cfgV z.cfg) ∧ ∃ p e, Setup z k p e ∧ (entryV e).key = ref ∧ p.key = some (entryV e) ∧
      (vV z.list).length ≤ maxList ∧ (∀ old new, (listed (cfgV z.cfg) {} (blank p) old new (vV z.list) : Nx) =
        ({}, .dueSwap p, .swap 0 old new)) ∧
      p.ext = z.ext ∧ p.digest = sha256 (Challenge.enc ⟨k.value, bytesV z.site.issuer.val, [], bytesV z.site.origin_info.val⟩) ∧
      (∃ a c en, Here z a c ({}, .dueRead (blank p), .read 0) en ∧ en.code = code ∧ en.states.val = [] ∧ en.next = 0#usize ∧
        ∀ n st lv recs, visits I J z sk ek pk n st lv recs = run I J z sk pk (fun h first recs =>
          h.elim (shows I J z.after sk ek pk n st first recs) fun _ => PMF.pure false) lv 20 (.ok (a, c)) recs) ∧
      Setup z.after k { p with now := z.later.val } e ∧
      ∃ a c en m q, Here z.after a c (m, .takeRead q, .readW) en ∧
        ((q.now < p.till ∧ p.till < q.till ∧ p.till < 2 ^ 64) ∧ q.digest = p.digest ∧ q.ext = p.ext) ∧
        ∀ nx lv recs, visit I J z.after sk pk nx lv recs = run I J z.after sk pk nx lv 20 (.ok (a, c)) recs := by
  obtain ⟨⟨c1, c2⟩, ⟨o1, o2, o3⟩, ⟨d, e, url, b0, t0, t1, t2, t3, t4, d0, d1, d2, d3, d4, d5⟩, ⟨n1, n2, ⟨hn, n3, n5⟩, n4⟩, ⟨y, y1, y2, y3⟩, ex, fl, one⟩ := ag
  have hc : ConfigOk (cfgV z.cfg) := by
    obtain ⟨_, a, g⟩ := WP.spec_imp_exists (config_ok_spec z.cfg)
    exact g (Result.ok_injective (a.symm.trans c1))
  have wf : (originV z.site).WF := by
    obtain ⟨_, a, g⟩ := WP.spec_imp_exists (origin_ok_spec z.site)
    exact g.1 (Result.ok_injective (a.symm.trans o1))
  have k1 : (cfgV z.cfg).kind = k := c2
  have k3 : (originV z.site).kind = k := o2
  have kv : z.cfg.kind.value.val = k.value := congrArg Kind.value c2
  have cu : Dir.current (consV d) k.value b0.val = some (entryV e) := by
    obtain ⟨_, a, g⟩ := WP.spec_imp_exists (c_current d z.cfg.kind.value b0)
    obtain rfl := Result.ok_injective (a.symm.trans d2)
    rw [← kv, ← g]; rfl
  have va := (Dir.current_some cu).1
  obtain ⟨-, ek', vl0⟩ := Dir.mem_valid.1 va
  obtain ⟨u1, u2, u3, u4, u5, tl, tl'⟩ := periods (cfgV z.cfg) hc.period t0 t1 t2 t3 t4
  have vl : (entryV e).ValidAt z.now.val := ⟨vl0.1.trans u1, u2⟩
  have vl' : (entryV e).ValidAt z.later.val := ⟨vl0.1.trans u3, u4⟩
  have ur : requestUrl (cfgV z.cfg) (consV d).listed.uri = .ok (vV url) := by
    obtain ⟨_, a, g⟩ := WP.spec_imp_exists (request_url_spec z.cfg hc d.listed.uri.deref)
    obtain rfl := Result.ok_injective (a.symm.trans d5)
    rw [← bv, bv_deref] at g; exact g.symm
  have nm : bare (bv z.host) = bytesV hn.val := by
    obtain ⟨_, a, g⟩ := WP.spec_imp_exists (bare_spec z.host)
    obtain rfl := Result.ok_injective (a.symm.trans n3)
    exact g.symm
  have li : L.list (vV z.list) (cfgV z.cfg).window z.now.val = .ok (consV d) := by
    obtain ⟨_, a, g⟩ := WP.spec_imp_exists (c_list z.cfg z.list.deref z.now)
    obtain rfl := Result.ok_injective (a.symm.trans d1)
    rw [deref_val'] at g; exact g.symm
  have ll : (vV z.list).length ≤ maxList := by simpa [bytesV, maxList] using d0
  have yc : (cfgV z.cfg).cells[z.cell.val]? = some (cellV y) := by simp [cfgV, y1]
  have ym := List.mem_of_getElem? yc
  let ch : Challenge := ⟨k.value, bytesV z.site.issuer.val, [], bytesV z.site.origin_info.val⟩
  have ec : ∀ t, (originV z.site).challengeAt t 0 = ch := fun t => by
    simp only [Origin.challengeAt, k3]; simp [originV, o3, ch]
  have tg : z.site.kind.tagged = k.tagged := congrArg Kind.tagged o2
  have xs : Tok.Allowed k (originV z.site).exts z.ext ∧ Tok.Allowed k (listV z.allowed.val) z.ext := by
    unfold Tok.Allowed
    cases t : k.tagged
    · simp [Scene.ext, tg, t]
    · obtain ⟨a, g⟩ := ex t
      obtain ⟨y, l, q⟩ := List.exists_cons_of_ne_nil g
      exact ⟨by simp [Scene.ext, tg, t, originV, q], by simpa using a⟩
  obtain ⟨r, f1, f2⟩ := offer_written z.site z.later wf
  obtain ⟨r', f3, f4⟩ := val_of_spec (offer_spec z.site z.later)
  obtain rfl : r = r' := Option.some.inj (f1.symm.trans f3)
  rcases r with x | _
  swap; · exact absurd ⟨by rw [k3]; exact ek', vl'⟩ (f4.2 (entryV e) (by simp [originV, entriesV, d3]))
  obtain ⟨field, f5, f6⟩ := f2 x rfl
  obtain ⟨x1, ⟨e', x2, -, -, x3⟩, x4, x5⟩ := f4
  obtain rfl : e' = e := by simpa [d3] using x2
  have ox : Tok.offerV x = ⟨ch, some (ref), none, z.ext⟩ := by
    simp only [Tok.offerV, x1, ec, x3, x4, x5, o3]; simp [d4, Scene.ext, originV]
  have ow : Tok.Offer.WF ⟨ch, some (ref), none, z.ext⟩ := ⟨ec 0 ▸ wf.challengeAt _ _, by simp, by
    have := xs.1
    unfold Tok.Allowed at this
    split at this
    · exact .inr ⟨wf.exts _ this, k, (kind_iff _ _).2 ⟨k1 ▸ hc.kind, rfl⟩, ‹_›⟩
    · exact .inl this⟩
  have of : L.readOffers (bv field.deref) = [⟨ch, some (ref), z.ext⟩] := by
    rw [bv_deref, f6, ox]
    exact congrArg (List.map offerOf) (readOffers_text ow (text_le _ ow rfl (by
      rintro _ ⟨⟩; rw [← d4]; simpa using short_of_ok wf.keys e' (by simp [d3])) rfl))
  have al : L.allows ch.info (bv z.host) = true := by
    obtain ⟨_, a, g⟩ := WP.spec_imp_exists (c_allows z.site.origin_info.deref z.host (by
      simpa [ch] using ow.1.2.2.2.2.2))
    obtain rfl := Result.ok_injective (a.symm.trans n2)
    rw [deref_val'] at g; exact (L_allows ..).2 (g.1 rfl)
  let o : Client.Offer := ⟨ch, some ref, z.ext⟩
  let i := (cfgV z.cfg).cells.findIdx (serves (cfgV z.cfg) o)
  have il : i < (cfgV z.cfg).cells.length :=
    List.findIdx_lt_length_of_exists ⟨_, ym, by simp [serves, cellV, o, ch, y2, y3]⟩
  have iy : (cfgV z.cfg).cells.getD i ⟨[], []⟩ = cellV y := by
    have sv := List.findIdx_getElem (w := il)
    have ok := (hc.cells.2 _ (List.getElem_mem il)).2
    have ok' := (hc.cells.2 _ ym).2
    rw [List.getD_eq_getElem _ _ il]
    change serves _ _ (cfgV z.cfg).cells[i] = true at sv
    generalize (cfgV z.cfg).cells[i] = u at sv ok
    obtain ⟨u, x⟩ := u
    simp only [serves, decide_eq_true_eq, o, ch] at sv
    simp only [cellV, vV_eq, y2, y3, sv.1] at ok' ⊢
    congr 1
    rcases sv.2 with t | t | t
    · simp only [t, Bool.false_eq_true, if_false] at ok ok'; exact ok.trans ok'.symm
    · split at ok'
      · rw [t] at ok'; exact absurd ok'.length.1 (by simp)
      · rw [if_neg ‹_›] at ok; exact ok.trans t.symm
    · exact t
  have cs : choose (cfgV z.cfg) [o] (bv z.host) = .ok i := by
    have : fits (cfgV z.cfg) o (bv z.host) = .ok i := by
      unfold fits
      dsimp only
      rw [if_neg (by simp [o, ch, k1]), if_neg (by
        rintro (q | q | q)
        exacts [q (by simp [o, ch, cfgV, n1]), q rfl, Bool.noConfusion (al.symm.trans q)]), if_pos il]
    unfold choose
    rw [if_neg, first, this]
    rintro (⟨l, hl, q⟩ | q)
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hl
      exact q (n4 y hy)
    · rw [L_bare, nm] at q; exact n5 (by simpa [bytesV] using q)
  have dg : digest (cfgV z.cfg) (cellV y) = sha256 ch.enc := by
    simp only [digest, k1, ch, cellV, y2, n1]; rfl
  let p : Plan := ⟨1, z.now.val, z.cell.val, till (cfgV z.cfg) z.now.val, some (entryV e'), vV url, sha256 ch.enc, z.ext⟩
  have st : (start (cfgV z.cfg) {} 0 (bv field.deref) (bv z.host) z.later.val : Nx) =
      ({ shown := true }, .takeRead ⟨0, z.later.val, i, till (cfgV z.cfg) z.later.val, none, [], sha256 ch.enc, z.ext⟩, .readW) := by
    unfold start
    rw [of]
    simp only [show (⟨ch, some ref, z.ext⟩ : Client.Offer) = o from rfl, cs, plan, iy, dg]
    simp [cellV, y3]
  have st1 : (start (cfgV z.cfg) {} 1 (bv (Visit.one z.cell)) (bv z.host) z.now.val : Nx) =
      ({}, .dueRead (blank p), .read 0) := by
    have e : bv (Visit.one z.cell) = [z.cell.bv] := by simp [bv, Visit.one, bytesV]
    have g : (cfgV z.cfg).cells.getD z.cell.val ⟨[], []⟩ = cellV y := by simp [List.getD, yc]
    unfold start
    rw [e, if_neg (by decide), if_neg (by decide), if_pos ⟨rfl, rfl, (List.getElem?_eq_some_iff.1 yc).1⟩]
    change (_, At.dueRead (plan _ 1 z.cell.val _), _) = _
    simp only [plan, g, dg]; simp [cellV, y3, p]
  have co : ∀ old new, (listed (cfgV z.cfg) {} (blank p) old new (vV z.list) : Nx) = ({}, .dueSwap p, .swap 0 old new) := by
    intro old new
    rw [listed, li]
    have la : lasting (cfgV z.cfg) (blank p) (consV d) = some (entryV e') := by
      change (Dir.current (consV d) (cfgV z.cfg).kind.value (begun (cfgV z.cfg) z.now.val)).filter _ = _
      rw [k1, show begun (cfgV z.cfg) z.now.val = b0.val from t0.symm, cu]
      exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true (tl.trans_le t3)⟩
    simp only [ur, la]; rfl
  have s : Setup z k p e' := ⟨⟨k1, k1 ▸ hc.kind, k3⟩, rfl, by
    rw [Config.count, k1]; split
    · rfl
    · exact one.resolve_left ‹_›, ⟨wf, d3, ek', vl⟩, by rw [ec], xs⟩
  have s' : Setup z.after k { p with now := z.later.val } e' :=
    ⟨s.kind, rfl, s.one, ⟨wf, d3, ek', vl'⟩, by change sha256 ch.enc = sha256 ((originV z.site).challengeAt _ 0).enc; rw [ec], xs⟩
  have tq : z.later.val < till (cfgV z.cfg) z.now.val ∧ till (cfgV z.cfg) z.now.val < till (cfgV z.cfg) z.later.val ∧
      till (cfgV z.cfg) z.now.val < 2 ^ 64 := by rw [tl]; exact ⟨t2, tl', u5⟩
  obtain ⟨m, m1, m2⟩ := WP.spec_imp_exists memory_spec
  have kk : kind.kind z.cfg.kind.value = .ok (some z.cfg.kind) := by
    obtain ⟨r, a, g⟩ := WP.spec_imp_exists (c_kind z.cfg.kind.value)
    obtain ⟨y, rfl, q⟩ := Option.map_eq_some_iff.1 (g.trans ((kind_iff _ _).2 ⟨hc.kind, rfl⟩))
    have inj : ∀ x y : kind.Kind, kindV x = kindV y → x = y := by
      rintro ⟨⟩ ⟨⟩ q
      simpa only [kindV, Kind.mk.injEq, kind.Kind.mk.injEq, ← UScalar.eq_equiv] using q
    rw [a, inj y _ q]
  obtain ⟨⟨⟨pos, a⟩, m'⟩, b1, b2⟩ := WP.spec_imp_exists (start_spec z.cfg hc m machine.SHOW field.deref z.host z.later)
  replace b2 : Sim z.cfg (pos, a) m' _ := b2
  rw [m2, k_auth, st] at b2
  have ne : Shape.ends a = false := ends_eq b2.2.2.1
  obtain ⟨⟨⟨pos1, a1⟩, m1'⟩, b3, b4⟩ := WP.spec_imp_exists (start_spec z.cfg hc m machine.REFILL (Visit.one z.cell) z.host z.now)
  replace b4 : Sim z.cfg (pos1, a1) m1' _ := b4
  rw [m2, k_refill, st1] at b4
  have ne1 : Shape.ends a1 = false := ends_eq b4.2.2.1
  refine ⟨hc, p, e', s, d4, rfl, ll, co, rfl, rfl, ⟨a1,
    ⟨z.cfg, m1', pos1, z.now, ⟨code, z.secret, none, .new _, 0#usize, false, .Fault⟩⟩, _, ⟨rfl, rfl, b4, fun _ => rfl⟩,
    rfl, rfl, rfl, fun n st lv recs => ?_⟩, s', a,
    ⟨z.cfg, m', pos, z.later, ⟨code, z.secret, none, .new _, 0#usize, false, .Fault⟩⟩, _, _, _, ⟨rfl, rfl, b2, fun _ => rfl⟩,
    ⟨tq, rfl, rfl⟩, fun nx lv recs => ?_⟩
  · simp only [visits, engine.new, lift, bind_tc_ok, kk, cd, if_true, c1, m1, val_ok, engine.begin,
      engine.clear, b3, uncurry, val_enter, ne1, Bool.false_eq_true, if_false]
  · simp only [visit, Scene.after, f1, f5, engine.new, lift, bind_tc_ok, kk, cd, if_true, c1, m1, val_ok, Option.elim, engine.begin,
      engine.clear, b1, uncurry, val_enter, ne, Bool.false_eq_true, if_false]

include hc in
/-- Stored tokens are shown one by one. -/
theorem spends {k p e} (s : Setup z k p e) {b} (hb : σ.ev ek b) (vf : Tests S H b)
    {a} {c : engine.Client K St} {en m q} (h : Here z a c (m, .takeRead q, .readW) en)
    (hq : (q.now < p.till ∧ p.till < q.till ∧ p.till < 2 ^ 64) ∧ q.digest = p.digest ∧ q.ext = p.ext)
    (hv : ∀ nx lv recs, visit I J z sk pk nx lv recs = run I J z sk pk nx lv 20 (.ok (a, c)) recs) (n) {seen st}
    (op : Open z.now seen st) (ls : seen.length + n ≤ 100) : Spends z p e S H b n seen (shows I J z sk ek pk n st false) := by
  induction n generalizing seen st with
  | zero =>
    intro recs v l _ ht _ _ _ _
    obtain ⟨r, r1, r2⟩ := val_of_spec (read_times_spec (recs 3#u8).deref)
    rw [← bv, bv_deref, ← vV_eq, ht, Rec.readTimes_enc ⟨by simp, by simp⟩] at r2
    obtain ⟨u, rfl, hu⟩ := Option.map_eq_some_iff.1 r2
    simp only [shows, r1]
    simp [show u.val = [] by simpa using hu]
  | succ n ih =>
    intro recs v l w ht lv ll g nd
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_length_eq_add_one ll
    have k1 := s.kind.1
    have live : ∀ y ∈ x :: l, q.Live (cfgV z.cfg).kind.value y ∧ q.Takes y := fun y hy => by
      obtain ⟨_, _, rfl, -⟩ := g y hy
      exact ⟨⟨rfl, hq.1.1⟩, hq.1.2.1, hq.2.1.symm, hq.2.2.symm⟩
    have ok : Rec.WalletOk (v, (x :: l).map Cred.row) := by
      refine ⟨by dsimp only; omega, by rw [List.length_map]; omega, ?_⟩
      simp only [List.forall_mem_map]
      intro y hy
      obtain ⟨_, _, rfl, a1, a2, -⟩ := g y hy
      exact ⟨⟨(kinds_bounds _ hc.kind).1, a1, by
        change p.digest.length = 32; rw [s.digest]; exact length_sha256 _, length_sha256 _, a2⟩, hq.2.2 ▸ h.sim.2.2.2,
        hq.1.2.2⟩
    have dw : decWallet (Wallet.bytes ⟨v, x :: l⟩) = some ⟨v, x :: l⟩ := by
      rw [decWallet, Wallet.bytes, Rec.readWallet_enc ok, Option.map_some, List.map_map]
      exact congrArg (fun t => some (⟨v, t⟩ : Wallet Bytes Bytes)) (List.map_id _)
    have ln : (Wallet.bytes ⟨v, x :: l⟩).length ≤ maxRecord := (Rec.length_encWallet ok).trans (by simp [maxRecord])
    have pk' : pick (cfgV z.cfg).kind.value q (x :: l) = (some x, l) := by
      rw [pick, if_neg (not_not.2 (live x (by simp)).1), if_pos (live x (by simp)).2,
        List.filter_eq_self.2 fun y hy => decide_eq_true (live y (by simp [hy])).1]
    rw [shows, hv]
    generalize hx : (fun (h : Option Cl.V) first recs => (h.bind (accepts J z ek st)).elim (PMF.pure false)
      fun st => shows I J z sk ek pk n st first recs) = nx
    obtain ⟨a, c, r1, h⟩ := h.read (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) hc 19 recs 2#u8 rfl
    replace h := h.to (y := (m, .takeSwap x, .swapW (vV (recs 2#u8)) ⟨v + 1, l⟩)) (by
      simp only [After, BEvent.typed, BEvent.wallet, w, if_pos ln, dw, step, Event.toWallet,
        if_pos (show v < top by rw [top]; omega), orStop, pk', Option.elim])
    obtain ⟨a, c, u, hu, r2, h⟩ := h.swap (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) hc 18 recs 2#u8 rfl
    obtain ⟨y, hy, r3⟩ := h.header (I := I) (J := J) (sk := sk) (pk := pk) (nx := nx) (lv := false) 17 _ (y := x.header) rfl
    rw [r1, r2, r3, ← hx]
    obtain ⟨n₀, _, rfl, a1, a2, a3⟩ := g x (by simp)
    obtain ⟨st', t, op'⟩ := s.accepts σ hb vf a1 a2 hy a3 op (by omega) fun q =>
      (List.nodup_cons.1 nd).1 (List.mem_append_right _ q)
    simp only [Option.bind_some, t, Option.elim]
    exact ih op' (by simp; omega) _ (v + 1) l (by rw [Function.update_self, hu])
      (by rw [Function.update_of_ne (by decide), ht]) (by omega) (by simpa using ll) (List.forall_mem_cons.1 g).2
      (List.perm_middle.nodup_iff.2 nd)

omit hc in
include ρ in
/-- **Correctness.** The visits fail at most as often as a checked session of the OPRF on their inputs, or if two
nonces are equal. -/
theorem visit_le {k b} (ag : Agree z k (S.ref b)) (hs : σ.sk sk b) (hb : σ.ev ek b) (vf : Tests S H b)
    (sz : Sized I J sk pk code k) (cd : UScalar.cast .U8 z.cfg.kind.value = code)
    {st} (op : Open z.later [] st) :
    visits I J z sk ek pk k.outputs st true (fun _ => .new _) false ≤
      (z.inputs k (S.ref b)).bind (fun xs => (S.checked b (vV pk) z.ext xs).eval H) false + clash k := by
  obtain ⟨hc, p, e, s, d4, pe, ll, co, px, pd, ⟨a, c, en, h, e0, e2, e3, hr⟩, s', _, _, _, _, _, h', hq, hv⟩ :=
    begins (I := I) (J := J) (sk := sk) (ek := ek) (pk := pk) ag cd
  have k1 := s.kind.1
  have up := (kinds_bounds k s.kind.2.1).2.2.1
  have sp : Spends z p e S H b k.outputs [] (shows I J z.after sk ek pk k.outputs st false) :=
    spends (z := z.after) hc σ s' hb vf h' hq hv k.outputs op (by simp; omega)
  rw [hr]
  refine (from_start hc ρ σ s hs sp sz d4 pe ll co ag.asks.1 h e0 e2 e3).trans_eq ?_
  congr 1
  rw [Scene.inputs, nonces, PMF.bind_map, PMF.bind_map]
  refine congrArg (fun f => (PMF.bind _ f) false) (funext fun x => ?_)
  simp only [Function.comp_apply, chunks, List.length_ofFn, List.map_map, Nat.mul_div_cancel_left _ (show 0 < 32 by omega)]
  rw [px]
  congr 3
  funext i
  simp only [Function.comp_apply, Inp.bytes, Inp.token, inp, k1, L_sha, pd, d4]

end Sylvanite.Impl.Tok.Visit
