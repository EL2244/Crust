import Sylvanite.Witness.Answered
/-! The premises of `correct` and `fault` on keys and faults are met on the code, in each suite and under some hash function:
by a generated key that answers, by its public key in each form, and by a change of one stored word of that key. -/
open Aeneas Aeneas.Std sylvanite_core Result ENNReal
namespace Sylvanite.Witness.PremFault
open Final Impl Impl.Api Impl.Code Impl.Sum Answered
open Sylvanite.Comp hiding pure bind

theorem session {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) {ok t xs} (o : ok t xs)
    (h : true ∈ ((S.honest ok fun _ _ => pure (t, xs)).eval H).support) :
    ∃ s l sk pk l₀ ck l₁ req st l₂ resp, (l, some (sk, pk)) ∈ ((S.keyGen s).eval H).support ∧
      (l₀, some ck) ∈ ((S.validate pk (some (S.ref sk))).eval H).support ∧
      (l₁, some (req, st)) ∈ ((S.blind ck t xs).eval H).support ∧
      (l₂, some resp) ∈ ((S.blindEval sk t req).eval H).support := by
  simp only [Scheme.honest, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨s, -, ⟨l, k⟩, hk, h⟩ := h
  rcases k with _ | ⟨sk, pk⟩
  · simp at h
  simp only [pure_bind, o, if_true, Scheme.checked, Scheme.session, Scheme.request, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨r, ⟨⟨l₁, q⟩, ⟨⟨l₀, ck⟩, hv, hb⟩, hr⟩, h⟩ := h
  rcases q with _ | ⟨req, st⟩
  · obtain rfl : r = _ := by simpa using hr
    simp at h
  rcases ck with _ | ck
  · simp at hb
  simp only [map_eq_pure_bind, eval_bind, PMF.mem_support_bind_iff] at hb
  obtain ⟨⟨l', q⟩, hb, e⟩ := hb
  obtain ⟨-, rfl⟩ : l₁ = [l₀, l'] ∧ some (req, st) = q := by simpa using e
  simp only [eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨⟨l₂, p⟩, hp, hr⟩ := hr
  cases p with
  | none =>
    obtain rfl : r = _ := by simpa using hr
    simp at h
  | some resp => exact ⟨s, l, sk, pk, l₀, ck, l', req, st, l₂, resp, hk, hv, hb, hp⟩

theorem on₂_some {α ε} {f : Api.Str → Api.Str → Result (core.result.Result α ε)} {a b l y}
    (h : (l, some y) = plain (on₂ f a b)) : ∃ a b, f a b = ok (.Ok y) := by
  unfold on₂ at h
  cases e : slice a <;> cases e' : slice b <;> rw [e, e'] at h
  iterate 3 cases h
  exact ⟨_, _, shown_some (f := fun _ => true) h⟩

theorem of_map {Q α β : Type} {R : Q → Type} {H : ∀ q, R q} {f : α → β} {c : Comp Q R α} {y} (h : y ∈ ((f <$> c).eval H).support) :
    ∃ x, y = f x := by
  simp only [map_eq_pure_bind, eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨x, -, h⟩ := h
  exact ⟨x, (PMF.mem_support_pure_iff ..).1 h⟩

/-- A generated server that answers a request, and a validated key under which Blind succeeds. -/
theorem honest (s : SuiteId) : ∃ O, letI := Hashing.oracle O; let id := s.row.rust.id
    (∃ seed srv pk req info r, api.Server.generate id seed = good (srv, pk) ∧ srv.blind_evaluate req info = good r) ∧
    ∃ b ref key xs info rnd req st, api.PublicKey.validate id b ref = good key ∧ key.blind xs info rnd = good (req, st) := by
  have al : s.row.Allowed [] (List.replicate s.row.P.nMain []) := ⟨by simp, fun _ => rfl, by simp, by simp⟩
  obtain ⟨O, h⟩ := below (lt_of_le_of_lt ((Claim.live s).2.1 false Hashing.oracle
    (fun _ _ => pure ([], List.replicate s.row.P.nMain [])) 0 (2 ^ 42) (fun _ _ => .pure ..) le_rfl) (small s))
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨seed, l, srv, pk, l₀, ck, l₁, req, st, l₂, resp, hk, hv, hb, he⟩ := session _ O al (by
    rw [PMF.mem_support_iff]
    intro z
    have := PMF.tsum_coe ((Scheme.honest (s.row.api false (Hashing.oracle O)) s.row.Allowed
      fun _ _ => pure ([], List.replicate s.row.P.nMain [])).eval O)
    rw [tsum_fintype, Fintype.sum_bool, z, zero_add] at this
    exact h.ne this)
  obtain ⟨-, -, -, ⟨-, -, A, -⟩, -⟩ := (Claim.correct s).1 O
  constructor
  · replace hk : (l, some (srv, pk)) = plain ((slice seed).map (apiCalls s.row.rust.id false).generate) :=
      (PMF.mem_support_pure_iff ..).1 hk
    obtain ⟨x, hx⟩ : ∃ x, (l, some (srv, pk)) = shown (fun _ => true) ((apiCalls s.row.rust.id false).generate x) := by
      cases h : slice seed <;> rw [h] at hk
      · cases hk
      · exact ⟨_, hk⟩
    obtain ⟨t, q, hq⟩ := on₂_some (f := (apiCalls s.row.rust.id false).blindEval srv) ((PMF.mem_support_pure_iff ..).1 he)
    obtain ⟨r, er, -⟩ := of_andThen hq
    have g := shown_some hx
    dsimp only [withDigest] at g
    split at g; swap; · cases ok_injective g
    obtain ⟨⟨k, pk'⟩, ek, g⟩ := of_andThen g
    obtain ⟨sk, es, g⟩ := of_bind g
    obtain ⟨srv', g', e'⟩ := of_andThen g
    cases ok_injective e'
    obtain ⟨_, _, _, _, sk', _, _, -, -, -, -, -, -, -, -, -, es', el, -⟩ := A k pk' ⟨_, .inl ek⟩
    cases ok_injective (es.symm.trans es')
    cases ok_injective (g'.symm.trans el)
    exact ⟨_, _, _, q, t, r, ek, er⟩
  · obtain ⟨b, r, hv⟩ := on₂_some (f := fun pk r => (apiCalls s.row.rust.id false).validate pk (some r))
      ((PMF.mem_support_pure_iff ..).1 hv)
    obtain ⟨ref, -, hv⟩ := of_andThen hv
    obtain ⟨rnd, hb⟩ := of_map (f := (apiCalls s.row.rust.id false).blindOn ck [] _) hb
    unfold Calls.blindOn at hb
    split at hb; swap; · cases hb
    have g := shown_some hb
    dsimp only [withDigest] at g
    split at g; swap; · cases ok_injective g
    obtain ⟨⟨_, _⟩, g, -⟩ := of_andThen g
    exact ⟨b, ref, ck, _, _, _, _, _, hv, g⟩

/-- A server from a generator: it loads, the check is on, the decryption key is not empty, and it answers `req` with `r`. -/
structure Live {O} [Hashing O] (s : SuiteId) (cx : params_ctx.Ctx) (srv : api.Server) (req info : Api.Str) (r : Buf) : Prop where
  ctx : params_ctx.Ctx.new s.row.rust = ok cx
  generated : ∃ pk, Generated s.row.rust.id srv pk
  server : IsServer cx srv
  check : srv.check = true
  words : srv.second.val ≠ []
  answers : srv.blind_evaluate req info = good r

theorem live (s : SuiteId) : ∃ O, letI := Hashing.oracle O; ∃ cx srv req info r, Live s cx srv req info r := by
  obtain ⟨O, ⟨seed, srv, pk, req, info, r, g, er⟩, -⟩ := honest s
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨-, ⟨_, _, cx', e', -, -, wf, L, R, -⟩, -, ⟨⟨cx, e, hs, -, -, -, S, -⟩, -, A, -⟩, -⟩ := (Claim.correct s).1 O
  have : cx' = cx := ok_injective (e'.symm.trans e)
  subst cx'
  obtain ⟨_, _, _, _, sk, _, _, -, -, -, -, -, -, -, -, -, -, el, -⟩ := A srv pk ⟨_, .inl g⟩
  obtain ⟨o, eo, el⟩ := of_bind ((S.load sk.deref).symm.trans (hs ▸ el))
  cases o with
  | Err _ => cases ok_injective el
  | Ok key =>
    cases ok_injective el
    obtain ⟨o, eo', h, -⟩ := WP.spec_imp_exists (R.loadSk sk.deref)
    cases ok_injective (eo.symm.trans eo')
    obtain ⟨k, h, -⟩ := h key rfl
    have n : s.row.P.m * s.row.P.n * s.row.P.N ≠ 0 := by cases s <;> decide
    exact ⟨cx, _, req, info, r, e, ⟨pk, _, .inl g⟩, ⟨_, key, true, eo, rfl⟩, rfl,
      fun z => n (h.st.len.symm.trans (congrArg List.length z)), er⟩

/-- One seed serves all three generators. -/
theorem generators (s : SuiteId) : ∃ O, letI := Hashing.oracle O; let id := s.row.rust.id
    ∃ seed ref srv pk, api.Server.generate id seed = good (srv, pk) ∧ api.Server.from_seed id seed = good (srv, pk) ∧
      api.Server.from_seed_expecting id seed ref = good (srv, pk) ∧ Generated id srv pk ∧
      IsSrv id srv ∧ IsSrv id { srv with check := false } := by
  obtain ⟨O, ⟨seed, srv, pk, -, -, -, g, -⟩, -⟩ := honest s
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨-, -, -, ⟨⟨cx, -, hs, -, -, -, S, -⟩, -, A, -⟩, -⟩ := (Claim.correct s).1 O
  have G : Generated s.row.rust.id srv pk := ⟨_, .inl g⟩
  obtain ⟨_, _, _, _, sk, _, _, -, -, -, -, -, -, -, -, -, -, el, -⟩ := A srv pk G
  obtain ⟨o, eo, el⟩ := of_bind ((S.load sk.deref).symm.trans (hs ▸ el))
  cases o with
  | Err _ => cases ok_injective el
  | Ok key =>
    have I : IsServer cx srv := ⟨_, key, true, eo, by cases ok_injective el; rfl⟩
    obtain ⟨ref, -, hr⟩ := WP.spec_imp_exists (S.keyRef srv I)
    refine ⟨seed, ref, srv, pk, g, ?_, ?_, G, ⟨srv, .inr ⟨pk, G⟩, .inl rfl⟩, ⟨srv, .inr ⟨pk, G⟩, .inr (S.skip srv)⟩⟩
    · have := S.fromSeed seed
      rw [hs] at this; exact this.trans g
    · have := S.fromSeedExpecting seed ref
      rw [hs] at this hr; rw [g] at this; exact this.trans ((bind_ok ..).trans (if_pos hr))

/-- Each of the three constructors returns a key, and Blind succeeds under such a key. -/
theorem keys (s : SuiteId) : ∃ O, letI := Hashing.oracle O; let id := s.row.rust.id
    (∃ pk short ref key key', api.PublicKey.validate_any id pk = good key ∧ api.PublicKey.validate id pk ref = good key ∧
      api.PublicKey.from_short id short ref = good key' ∧ IsKey id key ∧ IsKey id key') ∧
    ∃ key xs info rnd req st, IsKey id key ∧ key.blind xs info rnd = good (req, st) := by
  obtain ⟨O, ⟨seed, srv, pk, -, -, -, g, -⟩, b, ref, key, xs, info, rnd, req, st, v, h⟩ := honest s
  refine ⟨O, ?_, key, xs, info, rnd, req, st, .inr (.inl ⟨b, ref, v⟩), h⟩
  let _ := Hashing.oracle O
  obtain ⟨-, -, -, ⟨-, -, A, -⟩, -⟩ := (Claim.correct s).1 O
  obtain ⟨r, k, short, k', -, -, -, -, -, -, v₁, v₂, -, v₃, -⟩ := A srv pk ⟨_, .inl g⟩
  exact ⟨_, _, r, k, k', v₂, v₁, v₃, .inl ⟨_, v₂⟩, .inr (.inr ⟨_, _, v₃⟩)⟩

/-! ### One bit of one stored word -/

def flipBit (x : U64) : U64 := ⟨x.bv ^^^ 1#64⟩
theorem flipBit_ne (x : U64) : x.bv ≠ (flipBit x).bv := fun e => by
  have h : x.bv ^^^ 0#64 = x.bv ^^^ 1#64 := BitVec.xor_zero.trans e
  exact absurd (BitVec.xor_right_inj _ |>.1 h) (by decide)

/-- The lowest bit of the first word flips. -/
def flip (v : alloc.vec.Vec U64) : alloc.vec.Vec U64 :=
  .from (v.val.modifyHead flipBit) (by rw [List.length_modifyHead]; exact v.property)

theorem one_left {α β} [Sum.Words α] [Sum.Words β] {a a' : α} (b : β) (h : OneWord a a') : OneWord (a, b) (a', b) := by
  obtain ⟨p, x, y, q, h1, h2, n⟩ := h
  exact ⟨p, x, y, q ++ Sum.Words.words b, by show Sum.Words.words a ++ _ = _; simp [h1], by show Sum.Words.words a' ++ _ = _; simp [h2], n⟩

theorem one_right {α β} [Sum.Words α] [Sum.Words β] (a : α) {b b' : β} (h : OneWord b b') : OneWord (a, b) (a, b') := by
  obtain ⟨p, x, y, q, h1, h2, n⟩ := h
  exact ⟨Sum.Words.words a ++ p, x, y, q, by show _ ++ Sum.Words.words b = _; simp [h1], by show _ ++ Sum.Words.words b' = _; simp [h2], n⟩

theorem one_ne {α} [Sum.Words α] {a b : α} (h : OneWord a b) : a ≠ b := by
  obtain ⟨p, x, y, q, h1, h2, n⟩ := h
  rintro rfl
  exact n (List.cons.inj (List.append_cancel_left (h1.symm.trans h2))).1

theorem head_one {l : List U64} (h : l ≠ []) : OneWord l (l.modifyHead flipBit) := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨[.ofNat 64 (t.length + 1)], _, _, t.flatMap Sum.Words.words, rfl, rfl, flipBit_ne x⟩

theorem flip_one {v : alloc.vec.Vec U64} (h : v.val ≠ []) : OneWord v (flip v) := by
  show OneWord v.val (flip v).val
  rw [flip, alloc.vec.Vec.from_val]; exact head_one h

/-- The server after the flip in its first copy of the decryption key, and in its second. -/
def hitFirst (k : api.Server) : api.Server := { k with key := { k.key with st := flip k.key.st } }
def hitSecond (k : api.Server) : api.Server := { k with second := flip k.second }

/-- The check value after the flip. -/
def hitCheck (c : Check) : Check := .from (c.val.modifyHead flipBit) (by rw [List.length_modifyHead]; exact c.property)
theorem hitCheck_ne (c : Check) : hitCheck c ≠ c := fun e => by
  have n : c.val ≠ [] := List.ne_nil_of_length_pos (by rw [c.property]; decide)
  refine one_ne (head_one n) ?_
  conv_lhs => rw [← e, hitCheck, Array.from_val]

/-- A response with another length. -/
def other (r : Buf) : Buf := if r.length = 0 then .from [0#u8] (by simp; scalar_tac) else .new _
theorem other_ne (r : Buf) : other r ≠ r := fun e => by
  have := congrArg (·.val.length) e
  unfold other at this
  split at this <;> rename_i h
  · rw [show r.val.length = 0 from h] at this; simp at this
  · exact h (this.symm.trans (by simp))
theorem other_ne_id : other ≠ id := fun e => other_ne (.new _) (congrFun e _)

section
variable {O} [Hashing O] {s cx srv req info r} (L : Live s cx srv req info r)
include L

theorem Live.copies : srv.key.st = srv.second := by
  obtain ⟨_, _, _, -, rfl⟩ := L.server; rfl

theorem Live.oneWord : OneWord srv (hitFirst srv) ∧ OneWord srv (hitSecond srv) :=
  ⟨one_right srv.cx (one_right srv.key.key.kid (one_right srv.key.key.mx
      (one_left (srv.key.ek, srv.second, srv.sk, srv.check) (flip_one (L.copies ▸ L.words))))),
    one_right srv.cx (one_right srv.key.key.kid (one_right srv.key.key.mx (one_right srv.key.st
      (one_right srv.key.ek (one_left (srv.sk, srv.check) (flip_one L.words))))))⟩

theorem Live.damaged : ¬ Damaged srv ∧ Damaged (hitFirst srv) ∧ Damaged (hitSecond srv) :=
  ⟨L.server.whole, ⟨L.check, fun e => one_ne (flip_one L.words) (e.symm.trans (congrArg flip L.copies))⟩,
    ⟨L.check, fun e => one_ne (flip_one L.words) (L.copies.symm.trans e)⟩⟩

theorem Live.tolerant : Tolerant cx (sizesN s.row.rust) := by
  obtain ⟨_, e, T⟩ := (Claim.fault s (O := O)).1.1
  cases ok_injective (L.ctx.symm.trans e); exact T

/-- A lasting change at each of the three times, with both computations wrong at the first two; the first two give Fault
where the faultless server answers. -/
theorem Live.lasting : let k := hitFirst srv
    Api.Hit.Lasting ⟨k, k, other, other⟩ srv .early ∧ Api.Hit.Lasting ⟨srv, k, other, other⟩ srv .late ∧
      Api.Hit.Lasting ⟨srv, srv, id, id⟩ srv .past ∧
      faulty srv ⟨k, k, other, other⟩ req info = bad .Fault ∧ faulty srv ⟨srv, k, other, other⟩ req info = bad .Fault ∧
      faulty srv ⟨srv, srv, id, id⟩ req info = good r := by
  intro k
  have d := L.damaged
  have T := L.tolerant
  refine ⟨d.2.1, ⟨d.1, d.2.1⟩, rfl, ?_, ?_, by rw [T.shape, L.answers]⟩
  · refine (T.single srv _ req info L.server L.check (.inl d.2.1)).resolve_left fun e => ?_
    rw [T.lasting srv ⟨k, _, other, other⟩ .early req info L.server L.check d.2.1, L.answers, told] at e
    split at e <;> cases ok_injective e
  · refine (T.single srv _ req info L.server L.check (.inr (.inl d.2.1))).resolve_left fun e => ?_
    rw [T.lasting srv ⟨srv, k, other, other⟩ .late req info L.server L.check ⟨d.1, d.2.1⟩, L.answers, told] at e
    split at e
    · obtain ⟨o, -, e⟩ := of_bind e
      cases o <;> cases ok_injective e
    · cases ok_injective e

/-- A fault for each of the four cases of `Single`, each of which gives Fault; two wrong computations on equal copies meet no case. -/
theorem Live.single : let k := hitSecond srv
    (∀ x ∈ [Api.Hit.mk k srv other other, ⟨srv, k, other, other⟩, ⟨srv, srv, id, other⟩, ⟨srv, srv, other, id⟩],
      x.Single ∧ faulty srv x req info = bad .Fault) ∧
    ¬ Damaged srv ∧ other ≠ id ∧ ¬ Api.Hit.Single ⟨srv, srv, other, other⟩ := by
  intro k
  have d := L.damaged
  have T := L.tolerant
  have w := T.wrong srv other req info r L.server L.check L.answers
  rw [if_neg (other_ne r)] at w
  refine ⟨?_, d.1, other_ne_id, by simp [Api.Hit.Single, d.1, other_ne_id]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨.inl d.2.2, ?_⟩, ⟨.inr (.inl d.2.2), ?_⟩, ⟨.inr (.inr (.inl rfl)), w.2⟩, .inr (.inr (.inr rfl)), w.1⟩
  · refine (T.single srv _ req info L.server L.check (.inl d.2.2)).resolve_left fun e => ?_
    rw [T.lasting srv ⟨k, _, other, other⟩ .early req info L.server L.check d.2.2, L.answers, told] at e
    split at e <;> cases ok_injective e
  · refine (T.single srv _ req info L.server L.check (.inr (.inl d.2.2))).resolve_left fun e => ?_
    rw [T.lasting srv ⟨srv, k, other, other⟩ .late req info L.server L.check ⟨d.1, d.2.2⟩, L.answers, told] at e
    split at e
    · obtain ⟨o, -, e⟩ := of_bind e
      cases o <;> cases ok_injective e
    · cases ok_injective e

/-- The code with a wrong computation from move 2 on meets `RightOrFault`; a client gets one answer, then Fault. -/
theorem Live.rightOrFault :
    let inner := fun i (q : Api.Str × Api.Str) => faulty srv ⟨srv, srv, if i < 2 then id else other, id⟩ q.1 q.2
    Fault.RightOrFault (bad .Fault) (fun _ q => srv.blind_evaluate q.1 q.2) inner ∧
      Fault.view (bad .Fault) inner (fun v => if v.length % 2 = 0 then .start (req, info) else .finish (v.length / 2)) 4 =
        [none, some (good r), none, some (bad .Fault)] := by
  intro inner
  have T := L.tolerant
  have a : inner 1 (req, info) = good r := by show faulty srv ⟨srv, srv, id, id⟩ req info = _; rw [T.shape, L.answers]
  have b : inner 3 (req, info) = bad .Fault :=
    (T.wrong srv other req info r L.server L.check L.answers).1.trans (if_neg (other_ne r))
  have n : (good r : Api.Out Buf) ≠ bad .Fault := fun e => nomatch ok_injective e
  refine ⟨fun i q => T.single srv _ q.1 q.2 L.server L.check (.inr (.inr (.inr rfl))), ?_⟩
  simp [Fault.view, Fault.play, Fault.step, a, b, n]

/-- A flip in the key and a flip in the stored check value each meet the comparison, the intact pair does not, and
a change that lands between the two comparisons gives Fault in place of the right response. -/
theorem Live.changed : ∃ c, sum.server srv = ok c ∧
    Meets sum.server srv c (hitFirst srv) c ∧ Meets sum.server srv c srv (hitCheck c) ∧ ¬ Meets sum.server srv c srv c ∧
    (∀ x ∈ [Sum.Hit.mk srv (hitFirst srv) c c (good r : Api.Out Buf), ⟨srv, srv, c, hitCheck c, good r⟩,
        ⟨hitSecond srv, hitSecond srv, c, c, good r⟩],
      x.Changed sum.server srv c ∧ x.reply sum.server (bad .Fault) = bad .Fault) ∧
    Sum.Hit.reply ⟨srv, srv, c, c, good r⟩ sum.server (bad .Fault) = good r := by
  have C := (Claim.fault s (O := O)).2.1.1.1
  obtain ⟨c, e⟩ := C.total srv
  have m₁ : Meets sum.server srv c (hitFirst srv) c := .inl ⟨C.one _ _ L.oneWord.1, rfl⟩
  have m₂ : Meets sum.server srv c srv (hitCheck c) := .inr ⟨e, hitCheck_ne c⟩
  have m₃ : Meets sum.server srv c (hitSecond srv) c := .inl ⟨C.one _ _ L.oneWord.2, rfl⟩
  refine ⟨c, e, m₁, m₂, fun h => h.elim (·.1 rfl) (·.2 rfl), ?_, C.quiet srv c _ _ e⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨.inr m₁, C.lasting srv c _ _ e (.inr m₁)⟩, ⟨.inr m₂, C.lasting srv c _ _ e (.inr m₂)⟩,
    .inl m₃, C.lasting srv c _ _ e (.inl m₃)⟩

/-- The premise of `Joined`, with its three cases in one run: no fault before move 2, one wrong computation before move 4,
a changed word from then on. -/
theorem Live.joined : ∃ c, sum.server srv = ok c ∧
    let x := fun i (q : Api.Str × Api.Str) => if i < 2 then Sum.Hit.mk srv srv c c (srv.blind_evaluate q.1 q.2)
      else if i < 4 then ⟨srv, srv, c, c, faulty srv ⟨srv, srv, other, id⟩ q.1 q.2⟩
      else ⟨srv, hitFirst srv, c, c, (hitFirst srv).blind_evaluate q.1 q.2⟩
    ∀ i q, (x i q).Changed sum.server srv c ∨
      (∃ k : api.Server, Sum.Words.words k = Sum.Words.words srv ∧ (x i q).result = k.blind_evaluate q.1 q.2) ∨
      ∃ y : Api.Hit, y.Single ∧ (x i q).result = faulty srv y q.1 q.2 := by
  obtain ⟨c, e, m, -⟩ := L.changed
  refine ⟨c, e, fun i q => ?_⟩
  dsimp only
  split
  · exact .inr (.inl ⟨srv, rfl, rfl⟩)
  split
  · exact .inr (.inr ⟨_, .inr (.inr (.inr rfl)), rfl⟩)
  · exact .inl (.inr m)
end

/-- An evaluator that loads, and the same with one stored word of its PRF key changed, which meets the comparison. -/
theorem evaluator (s : SuiteId) : ∃ O, letI := Hashing.oracle O
    ∃ b ev k c, api.Evaluator.load s.row.rust.id b = good ev ∧ sum.evaluator ev = ok c ∧
      OneWord ev { ev with ek := { ev.ek with k } } ∧ Meets sum.evaluator ev c { ev with ek := { ev.ek with k } } c := by
  obtain ⟨O, ⟨seed, srv, pk, -, -, -, g, -⟩, -⟩ := honest s
  refine ⟨O, ?_⟩
  let _ := Hashing.oracle O
  obtain ⟨-, ⟨_, _, cx', e', -, -, wf, L, R, -⟩, -, ⟨⟨cx, e, hs, -, -, -, -, E⟩, -, A, -⟩, -⟩ := (Claim.correct s).1 O
  have : cx' = cx := ok_injective (e'.symm.trans e)
  subst cx'
  obtain ⟨_, _, _, _, _, b, ev, -, -, -, -, -, -, -, -, -, -, -, -, el, -⟩ := A srv pk ⟨_, .inl g⟩
  obtain ⟨o, eo, el'⟩ := of_bind ((E.load b.deref).symm.trans (hs ▸ el))
  cases o with
  | Err _ => cases ok_injective el'
  | Ok ek =>
  obtain ⟨o, eo', h₁, h₂⟩ := WP.spec_imp_exists (R.loadEk b.deref)
  cases ok_injective (eo.symm.trans eo')
  obtain ⟨kid, k, hk⟩ := h₁ ⟨_, rfl⟩
  obtain ⟨_, ⟨⟩, rep⟩ := h₂ kid k hk
  obtain ⟨x, t, hx⟩ := List.exists_cons_of_length_eq_add_one rep.k.len
  obtain ⟨y, u, hy⟩ := List.exists_cons_of_length_eq_add_one (l := x.v.val) (n := 23) x.v.property
  let y' : U32 := ⟨y.bv ^^^ 1#32⟩
  let x' : fp.Fp 24#usize := ⟨.from (y' :: u) (by have := x.v.property; rw [hy] at this; exact this)⟩
  let k' : alloc.vec.Vec (fp.Fp 24#usize) := .from (x' :: t) (by have := ek.k.property; rw [hx] at this; exact this)
  have o₁ : OneWord x x' := by
    show OneWord x.v.val x'.v.val
    rw [hy, Array.from_val]
    refine ⟨[.ofNat 64 (u.length + 1)], _, _, u.flatMap Sum.Words.words, rfl, rfl, fun c => ?_⟩
    have h : y.bv ^^^ 0#32 = y.bv ^^^ 1#32 := BitVec.xor_zero.trans (by simpa using congrArg (·.setWidth 32) c)
    exact absurd (BitVec.xor_right_inj _ |>.1 h) (by decide)
  have o₂ : OneWord ek.k k' := by
    show OneWord ek.k.val k'.val
    rw [hx, alloc.vec.Vec.from_val]
    obtain ⟨p, a, a', q, h1, h2, n⟩ := o₁
    exact ⟨.ofNat 64 (t.length + 1) :: p, a, a', q ++ t.flatMap Sum.Words.words,
      by show _ :: List.flatMap _ _ = _; simp [h1], by show _ :: List.flatMap _ _ = _; simp [h2], n⟩
  obtain rfl : (⟨cx, ek⟩ : api.Evaluator) = ev := by cases ok_injective el'; rfl
  have o : OneWord (⟨cx, ek⟩ : api.Evaluator) ⟨cx, { ek with k := k' }⟩ := one_right cx (one_right ek.kid o₂)
  have C := (Claim.fault s (O := O)).2.1.1.2
  obtain ⟨c, ec⟩ := C.total ⟨cx, ek⟩
  exact ⟨_, _, k', c, el, ec, o, .inl ⟨C.one _ _ o, rfl⟩⟩

end Sylvanite.Witness.PremFault
