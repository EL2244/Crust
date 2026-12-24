import Sylvanite.Proof.Impl.Final.Api
import Sylvanite.Proof.Impl.ReduceTable
import Sylvanite.Proof.Math.Cost.LayerKit
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Math.Cost.DriveRule
import Sylvanite.Proof.Impl.WireBytes
import Sylvanite.Proof.Impl.NizkList
import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Spec.Final.Simulator
import Sylvanite.Gen.Reduce.Guess
/-! What the functions of code/reduce/src/guess.rs compute. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Guess
open Final Bridge Code Cost Api Trie Table
open Leak.Bound (All vals vals_ins)

abbrev v8 (v : alloc.vec.Vec U8) : Bytes := bytesV v.val

theorem field {m : RMsg} {l} (h : ofMsg m = l) (i : ℕ) (hi : i < m.val.length) :
    bytesV (m.val[i]).val = l.getD i [] := by subst h; simp [ofMsg, hi]

theorem reply_spec (l a b k) : layer.reply l a b k ⦃ m => ofMsg m = [v8 l,
    [flag a.isSome, flag b.isSome, 0, flag k], (a.map v8).getD [], (b.map v8).getD []] ⦄ :=
  Layer.reply_spec ..

theorem num_spec (n : U128) : layer.num n ⦃ v => bytesV v.val = num n.val ⦄ := Layer.num_spec n

@[step] theorem clone8 (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ r => r = v ⦄ := by
  rw [clone_vec_eq _ (fun _ => rfl)]; simp

@[step] theorem zero_spec : guess.zero ⦃ v => v8 v = [0] ⦄ := by
  unfold guess.zero; step; simp_all [v8, bytesV]

@[step] theorem nothing_spec : guess.nothing ⦃ m => ofMsg m = Reply.enc {} ⦄ := by
  unfold guess.nothing
  exact WP.spec_mono (reply_spec ..) fun _ h => h.trans rfl

/-- The server's part of `Calls.Meets`. -/
structure Own (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) where
  sk : api.Server → S.SK → Prop
  generate : ∀ s, bv s ∈ S.seed.support → ∃ o, Val hashFn (S.keyGen (bv s)) (0, o) ∧
    Gives (fun a b => sk a.1 b.1 ∧ a.2 = b.2) ((apiCalls id false).generate s) o
  names : ∀ a b, sk a b → (apiCalls id false).secret a = S.secret b ∧ (apiCalls id false).ref a = S.ref b
  blindEval : ∀ a b t r, sk a b → ∃ o, Val hashFn (S.blindEval b (bv t) (bv r)) (0, o) ∧
    Gives Eq ((apiCalls id false).blindEval a t r) o
  verify : ∀ a b t x y, sk a b → ∃ v, Val hashFn (S.verify b (bv t) (bv x) (bv y)) (0, v) ∧
    (apiCalls id false).verify a t x y = .ok v

def Own.fresh {id S body spent} (M : (apiCalls id false).Meets S hashFn body spent) : Own id S.fresh :=
  ⟨M.sk, M.generate, M.names, M.blindEval, M.verify⟩

variable {id : U8} {S : Scheme Bytes (RB Bytes Block) ℕ} (M : Own id S) (T : Api.Total id)

/-- The string loads as a server that stands for `b`. -/
def Stored (sk : Slice U8) (b : S.SK) : Prop := ∃ srv, api.Server.load id sk = good srv ∧ M.sk srv b

theorem bytesOf_ok {α} (v : α → List U8) (a) : bytesOf v (.ok a) = bytesV (v a) := by
  rw [bytesOf, value_ok]; rfl

include T

theorem make_spec (w : Slice U64) (hw : w.length = num(digestWords)) (d : Digest) (hd : List.ofFn d = wordsV w.val)
    (hs : encD d ∈ S.seed.support) :
    guess.make id w ⦃ r => ∃ o, Val hashFn (S.keyGen (encD d)) (0, o) ∧ Option.Rel
      (fun a b => Stored M a.1.deref b.1 ∧ v8 a.2.1 = b.2 ∧ v8 a.2.2 = S.ref b.1) r o ⦄ := by
  unfold guess.make
  step with digest_at_spec w hw.ge as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have e : bv b.to_slice = encD d := by
    rw [List.take_of_length_le (by simp [wordsV, hw]), ← hd] at ha
    rw [ha] at hb; simpa [bv, encD] using hb
  obtain ⟨o, v, g⟩ := M.generate b.to_slice (e ▸ hs)
  rw [e] at v
  have w48 : (apiCalls id false).generate b.to_slice = andThen (api.Server.generate id b) fun k =>
      Std.bind (api.Server.to_bytes k.1) fun sk =>
        mapOk (fun srv => (srv, bytesV k.2.val)) (api.Server.load id sk.deref) := by
    simp only [withDigest]
    rw [dif_pos (by simp)]
    have : Array.make num(digestBytes)#usize b.to_slice.val (by simp) = b := by ext1; simp
    simp only [this, Bool.false_eq_true, if_false]
  rw [w48] at g
  obtain ⟨⟨s0, pk⟩ | x, e0⟩ := (T.generate b).1 <;> rw [e0] at g ⊢ <;> rw [Std.bind_tc_ok]
  · obtain ⟨sk, e1⟩ := (T.server s0 ⟨s0, .inr ⟨pk, b, .inl e0⟩, .inl rfl⟩).2.2.1
    rw [andThen_ok, e1, bind_ok'] at g
    show WP.spec (s0.to_bytes >>= _) _
    rw [e1, Std.bind_tc_ok]
    obtain ⟨s1 | x, e2⟩ := T.load sk.deref <;> rw [e2] at g ⊢ <;> rw [Std.bind_tc_ok]
    · obtain ⟨r, e3⟩ := (T.server s1 ⟨s1, .inl ⟨_, e2⟩, .inl rfl⟩).1
      dsimp only
      rw [e3, Std.bind_tc_ok]
      step as ⟨s2, h2⟩
      step as ⟨v2, h3⟩
      rcases g with ⟨_, g, -⟩ | ⟨a', b', g, rfl, h, h'⟩ <;> rw [mapOk, andThen_ok] at g <;>
        cases Result.ok_injective g
      refine ⟨_, v, .some ⟨⟨_, e2, h⟩, h', ?_⟩⟩
      rw [← (M.names _ _ h).2]
      show _ = bytesOf _ _
      rw [e3, bytesOf_ok]
      show bytesV v2.val = _
      rw [show v2.val = v2.slice.val from rfl, ← h3, h2]; simp
    · rcases g with ⟨_, -, rfl⟩ | ⟨a', b', g, -⟩
      · exact (WP.spec_ok _).2 ⟨_, v, .none⟩
      · rw [mapOk, andThen_err] at g; cases Result.ok_injective g
  · rcases g with ⟨_, -, rfl⟩ | ⟨a', b', g, -⟩
    · exact (WP.spec_ok _).2 ⟨_, v, .none⟩
    · rw [andThen_err] at g; cases Result.ok_injective g

theorem evaluated_spec {s} (hs : IsSrv id s) (msg : RMsg) {j t r} (hm : ofMsg msg = [j, t, r]) :
    guess.evaluated s msg ⦃ x => ∀ b, M.sk s b → Val hashFn (S.blindEval b t r) (0, x.map v8) ⦄ := by
  unfold guess.evaluated
  have l : msg.val.length = 3 := by simpa [ofMsg] using congrArg List.length hm
  step as ⟨v, hv⟩
  step as ⟨v1, hv1⟩
  have e1 : bv v.deref = r := by rw [bv, dval, hv]; exact field hm 2 (by omega)
  have e2 : bv v1.deref = t := by rw [bv, dval, hv1]; exact field hm 1 (by omega)
  obtain ⟨x | x, e⟩ := ((T.server s hs).2.2.2.2.2 v.deref v1.deref).1 <;>
    rw [e, Std.bind_tc_ok] <;> refine (WP.spec_ok _).2 fun b hb => ?_ <;>
    obtain ⟨o, h, g⟩ := M.blindEval s b v1.deref v.deref hb <;> rw [e1, e2] at h <;>
    change Gives _ (mapOk _ _) _ at g <;> rw [e, mapOk] at g <;>
    rcases g with ⟨_, g, rfl⟩ | ⟨_, _, g, rfl, rfl⟩ <;> simp only [andThen_ok, andThen_err] at g <;>
    cases Result.ok_injective g <;> exact h

theorem test_spec {s} (hs : IsSrv id s) (msg : RMsg) {j t x y} (hm : ofMsg msg = [j, t, x, y]) :
    guess.test id s msg ⦃ v => ∀ b, M.sk s b → Val hashFn (S.verify b t x y) (0, v) ⦄ := by
  unfold guess.test
  have l : msg.val.length = 4 := by simpa [ofMsg] using congrArg List.length hm
  obtain ⟨ek, e0⟩ := (T.server s hs).2.2.2.1
  rw [e0, Std.bind_tc_ok]
  have k : ∀ b t x y, M.sk s b → ∃ v, Val hashFn (S.verify b (bv t) (bv x) (bv y)) (0, v) ∧
      Std.bind (api.Evaluator.load id ek.deref) (fun
        | .Ok ev => api.Evaluator.verify ev x t y
        | .Err _ => .fail .panic) = .ok v := fun b t x y hb => by
    obtain ⟨v, h, g⟩ := M.verify s b t x y hb
    refine ⟨v, h, Eq.trans ?_ g⟩
    show _ = Std.bind (evaluator id s) _
    rw [evaluator, e0, bind_ok']; rfl
  dsimp only
  obtain ⟨ev | er, e⟩ := (T.evaluator ek.deref).1 <;> rw [e, Std.bind_tc_ok] <;> dsimp only
  · step as ⟨v1, h1⟩
    step as ⟨v2, h2⟩
    step as ⟨v3, h3⟩
    obtain ⟨c, ec⟩ := (((T.evaluator _).2 ev e).2 v1.deref v2.deref).2 v3.deref
    rw [ec]
    refine (WP.spec_ok _).2 fun b hb => ?_
    obtain ⟨v, h, g⟩ := k b v2.deref v1.deref v3.deref hb
    rw [e, bind_ok'] at g
    dsimp only at g
    cases Result.ok_injective (ec.symm.trans g)
    have e1 : bv v1.deref = x := by rw [bv, dval, h1]; exact field hm 2 (by omega)
    have e2 : bv v2.deref = t := by rw [bv, dval, h2]; exact field hm 1 (by omega)
    have e3 : bv v3.deref = y := by rw [bv, dval, h3]; exact field hm 3 (by omega)
    rwa [e1, e2, e3] at h
  · refine (WP.spec_ok _).2 fun b hb => ?_
    obtain ⟨v, -, g⟩ := k b ek.deref ek.deref ek.deref hb
    rw [e, bind_ok'] at g
    exact absurd g (by simp)

/-- The calls that name a key and that the layer answers. -/
def Keyed : Srv → Option ℕ
  | .corrupt j | .upkeep j | .eval j .. | .check j .. => some j
  | _ => none

/-- The answer of the server `b` with public key `pk`. -/
def Answers (b : S.SK) (pk : Bytes) : ∀ q : Srv, q.Ans ℕ → Prop
  | .corrupt _, r => r = some (S.secret b)
  | .upkeep _, r => r = ([0], some pk)
  | .eval _ t x, r => ∃ o, Val hashFn (S.blindEval b t x) (0, o) ∧ r = ([0], o)
  | .check _ t x y, r => ∃ v, Val hashFn (S.verify b t x y) (0, v) ∧ r = ([0], v)
  | _, _ => False

theorem own_spec (sk pk : Slice U8) (q : Srv) {j} (hq : Keyed q = some j) (msg : RMsg)
    (hm : ofMsg msg = (srvMsg q).2) : guess.own id sk pk (srvMsg q).1 msg ⦃ m => ∀ b, Stored M sk b →
      ∃ r, Answers b (bv pk) q r ∧ ofMsg m = (Reply.of q r).enc ⦄ := by
  have one : ∀ {s s' : api.Server}, api.Server.load id sk = .ok (.Ok s) →
      api.Server.load id sk = good s' → s' = s := fun e e' => by
    cases Result.ok_injective (e.symm.trans e'); rfl
  have no : ∀ {x q}, api.Server.load id sk = .ok (.Err x) → guess.nothing ⦃ m => ∀ b, Stored M sk b →
      ∃ r, Answers b (bv pk) q r ∧ ofMsg m = (Reply.of q r).enc ⦄ := fun e =>
    WP.spec_mono nothing_spec fun _ _ b ⟨_, e', _⟩ => by cases Result.ok_injective (e.symm.trans e')
  cases q <;> cases hq <;> simp only [srvMsg] at hm ⊢ <;> unfold guess.own
  · rw [if_neg (by decide)]
    obtain ⟨s | x, e⟩ := T.load sk <;> rw [e, Std.bind_tc_ok] <;> dsimp only
    swap; · exact no e
    obtain ⟨v, ev⟩ := (T.server s ⟨s, .inl ⟨_, e⟩, .inl rfl⟩).2.2.1
    rw [guess.loaded, if_pos rfl, ev, Std.bind_tc_ok]
    refine WP.spec_mono (reply_spec ..) fun m h b ⟨s', e', hb⟩ => ⟨_, rfl, h.trans ?_⟩
    cases one e e'
    rw [← (M.names _ _ hb).1]
    show _ = Reply.enc { a := some (bytesOf _ _) }
    rw [ev, bytesOf_ok]; rfl
  · rw [if_pos rfl]
    step as ⟨v, hv⟩
    step as ⟨v1, h1⟩
    refine WP.spec_mono (reply_spec ..) fun m h b _ => ⟨_, rfl, h.trans ?_⟩
    simp [Reply.enc, Reply.of, hv, bv, flag]; rw [h1]; rfl
  · rw [if_neg (by decide)]
    obtain ⟨s | x, e⟩ := T.load sk <;> rw [e, Std.bind_tc_ok] <;> dsimp only
    swap; · exact no e
    rw [guess.loaded, if_neg (by decide), if_pos rfl]
    step as ⟨v, hv⟩
    step with evaluated_spec M T ⟨s, .inl ⟨_, e⟩, .inl rfl⟩ msg hm as ⟨o, ho⟩
    refine WP.spec_mono (reply_spec ..) fun m h b ⟨s', e', hb⟩ => ?_
    cases one e e'
    exact ⟨_, ⟨_, ho b hb, rfl⟩, h.trans (by cases o <;> simp [Reply.enc, Reply.of, hv, flag])⟩
  · rw [if_neg (by decide)]
    obtain ⟨s | x, e⟩ := T.load sk <;> rw [e, Std.bind_tc_ok] <;> dsimp only
    swap; · exact no e
    rw [guess.loaded, if_neg (by decide), if_neg (by decide)]
    step as ⟨v, hv⟩
    step with test_spec M T ⟨s, .inl ⟨_, e⟩, .inl rfl⟩ msg hm as ⟨o, ho⟩
    refine WP.spec_mono (reply_spec ..) fun m h b ⟨s', e', hb⟩ => ?_
    cases one e e'
    exact ⟨_, ⟨_, ho b hb, rfl⟩, h.trans (by cases o <;> simp [Reply.enc, Reply.of, hv, flag])⟩

omit T in
/-- The strings are those of a server that stands for `b`. -/
def Held (k : guess.Kept) (b : S.SK) : Prop := ∃ srv, (api.Server.load id k.sk.deref = good srv ∧
  srv.to_bytes = .ok k.sk) ∧ M.sk srv b ∧ srv.evaluation_key = .ok k.ek

omit T in
/-- A loaded server keeps the string from which it was loaded. -/
def Keeps (id : U8) : Prop :=
  ∀ (sk : alloc.vec.Vec U8) s, api.Server.load id sk.deref = good s → s.to_bytes = .ok sk

theorem mint_spec (hk : Keeps id) (w : Slice U64) (hw : w.length = num(digestWords)) (d : Digest)
    (hd : List.ofFn d = wordsV w.val) (hs : encD d ∈ S.seed.support) :
    guess.mint id w ⦃ r => ∃ o, Val hashFn (S.keyGen (encD d)) (0, o) ∧ Option.Rel
      (fun a b => Held M a.1 b.1 ∧ v8 a.1.pk = b.2 ∧ v8 a.2 = S.ref b.1) r o ⦄ := by
  unfold guess.mint
  step with make_spec M T w hw d hd hs as ⟨r, o, v, hr⟩
  cases hr with
  | none => exact (WP.spec_ok _).2 ⟨_, v, .none⟩
  | @some a b hr =>
    obtain ⟨sk, pk, rf⟩ := a
    obtain ⟨⟨s, e, h1⟩, h2, h3⟩ := hr
    obtain ⟨ek, e4⟩ := (T.server s ⟨s, .inl ⟨_, e⟩, .inl rfl⟩).2.2.2.1
    show WP.spec (api.Server.load id sk.deref >>= _) _
    rw [e, good, Std.bind_tc_ok]
    dsimp only
    rw [e4, Std.bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, v, .some ⟨⟨s, ⟨e, hk _ _ e⟩, h1, e4⟩, h2, h3⟩⟩

theorem tested_spec (key : guess.Kept) (msg : RMsg) {j t x y} (hm : ofMsg msg = [j, t, x, y]) :
    guess.tested id key.ek.deref msg ⦃ v => ∀ b, Held M key b → Val hashFn (S.verify b t x y) (0, v) ⦄ := by
  unfold guess.tested
  have l : msg.val.length = 4 := by simpa [ofMsg] using congrArg List.length hm
  have k : ∀ b t x y, Held M key b → ∃ v, Val hashFn (S.verify b (bv t) (bv x) (bv y)) (0, v) ∧
      Std.bind (api.Evaluator.load id key.ek.deref) (fun
        | .Ok ev => api.Evaluator.verify ev x t y
        | .Err _ => .fail .panic) = .ok v := fun b t x y ⟨s, _, hb, e0⟩ => by
    obtain ⟨v, h, g⟩ := M.verify s b t x y hb
    refine ⟨v, h, Eq.trans ?_ g⟩
    show _ = Std.bind (evaluator id s) _
    rw [evaluator, e0, bind_ok']; rfl
  obtain ⟨ev | er, e⟩ := (T.evaluator key.ek.deref).1 <;> rw [e, Std.bind_tc_ok] <;> dsimp only
  · step as ⟨v1, h1⟩
    step as ⟨v2, h2⟩
    step as ⟨v3, h3⟩
    obtain ⟨c, ec⟩ := (((T.evaluator _).2 ev e).2 v1.deref v2.deref).2 v3.deref
    rw [ec]
    refine (WP.spec_ok _).2 fun b hb => ?_
    obtain ⟨v, h, g⟩ := k b v2.deref v1.deref v3.deref hb
    rw [e, bind_ok'] at g
    dsimp only at g
    cases Result.ok_injective (ec.symm.trans g)
    have e1 : bv v1.deref = x := by rw [bv, dval, h1]; exact field hm 2 (by omega)
    have e2 : bv v2.deref = t := by rw [bv, dval, h2]; exact field hm 1 (by omega)
    have e3 : bv v3.deref = y := by rw [bv, dval, h3]; exact field hm 3 (by omega)
    rwa [e1, e2, e3] at h
  · refine (WP.spec_ok _).2 fun b hb => ?_
    obtain ⟨v, -, g⟩ := k b key.ek.deref key.ek.deref key.ek.deref hb
    rw [e, bind_ok'] at g
    exact absurd g (by simp)

theorem answer_spec (k : guess.Kept) (q : Srv) {j} (hq : Keyed q = some j) (msg : RMsg)
    (hm : ofMsg msg = (srvMsg q).2) : guess.answer id k (srvMsg q).1 msg ⦃ m => ∀ b, Held M k b →
      ∃ r, Answers b (v8 k.pk) q r ∧ ofMsg m = (Reply.of q r).enc ⦄ := by
  have o := WP.spec_mono (own_spec M T k.sk.deref k.pk.deref q hq msg hm)
    fun m h b (⟨s, e, hb, _⟩ : Held M k b) => h b ⟨s, e.1, hb⟩
  rw [bv, dval] at o
  cases q <;> cases hq <;> simp only [srvMsg] at hm o ⊢ <;> unfold guess.answer
  · rw [if_pos rfl]
    step as ⟨v, hv⟩
    refine WP.spec_mono (reply_spec ..) fun m h b ⟨s, e, hb, _⟩ => ⟨_, rfl, h.trans ?_⟩
    rw [← (M.names _ _ hb).1]
    show _ = Reply.enc { a := some (bytesOf _ _) }
    rw [e.2, bytesOf_ok, hv]; rfl
  · rw [if_neg (by decide), if_neg (by decide)]; exact o
  · rw [if_neg (by decide), if_neg (by decide)]; exact o
  · rw [if_neg (by decide), if_pos rfl]
    step as ⟨v, hv⟩
    step with tested_spec M T k msg hm as ⟨o, ho⟩
    exact WP.spec_mono (reply_spec ..) fun m h b hb =>
      ⟨_, ⟨_, ho b hb, rfl⟩, h.trans (by cases o <;> simp [Reply.enc, Reply.of, hv, flag])⟩

omit T

def Fit (k : guess.Kept) : Prop := k.sk.length ≤ 2 ^ 20 ∧ k.pk.length ≤ 2 ^ 20 ∧ k.ek.length ≤ 2 ^ 20

/-- What holds of the state under every hash function; `m` more keys fit. -/
structure Wf (m : ℕ) (st : guess.State) : Prop where
  keys : Ok st.keys
  labels : Ok st.labels
  room : st.count.val + m < 2 ^ 128
  chal : st.challenge.val.length ≤ 5 ∧ ∀ v ∈ st.challenge.val, v.val.length ≤ 2 ^ 24
  vals : All Fit (vals st.keys)

/-- The state stands for these keys, labels and bit. -/
structure Holds (col : U128) (K : List Bytes) (ks : List (Option (S.SK × Bytes)))
    (ls : List (ℕ × Bytes)) (bit : Bool) (st : guess.State) : Prop where
  chal : ofMsg st.challenge = K
  told : st.told = bit
  early : bit = true → col.val < ks.length
  count : st.count.val = ks.length
  keys : ∀ j < 2 ^ 128, Option.Rel (fun v b => Held M v b.1 ∧ v8 v.pk = b.2 ∧
    Val hashFn (S.upkeep b.1) (0, some b.2)) (lookB st.keys (num j)) ks[j]?.join
  labels : ∀ j < 2 ^ 128, ∀ l, (lookB st.labels (num j ++ l)).isSome ↔ (j, l) ∈ ls

theorem join_snoc {α} (l : List (Option α)) (x : Option α) (j : ℕ) :
    (l ++ [x])[j]?.join = if j = l.length then x else l[j]?.join := by
  rcases Nat.lt_trichotomy j l.length with h | rfl | h
  · rw [List.getElem?_append_left h, if_neg h.ne]
  · simp
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h.le, if_neg h.ne']

variable {M} {col : U128} {K : List Bytes} {keys : List (Option (S.SK × Bytes))}
  {labels : List (ℕ × Bytes)} {told : Bool} {st : guess.State} {m : ℕ}

/-- A number is used up without a key. -/
theorem Holds.skip (h : Holds M col K keys labels told st) {i : U128} (hi : i.val = st.count.val + 1)
    {b} (hb : b = true → col.val ≤ keys.length) :
    Holds M col K (keys ++ [none]) labels b { st with told := b, count := i } where
  chal := h.chal
  told := rfl
  early x := by have := hb x; simp; omega
  count := by simp [hi, h.count]
  keys j hj := by
    have := h.keys j hj
    rw [join_snoc]; split_ifs with c
    · rwa [List.getElem?_eq_none c.ge] at this
    · exact this
  labels := h.labels

variable (M)
include T

theorem call_spec (q : Srv) {j} (hq : Keyed q = some j) (hj : j < 2 ^ 128) (msg : RMsg)
    (hm : ofMsg msg = (srvMsg q).2) : guess.on_call id st (srvMsg q).1 msg ⦃ x =>
      ∀ K (s : S.Servers) told, Holds M col K s.keys s.labels told st →
        Val hashFn (S.servers q s) ((Reply.dec (ofMsg x)).to q, s) ⦄ := by
  unfold guess.on_call
  have h0 : (srvMsg q).2.getD 0 [] = num j ∧ 0 < (srvMsg q).2.length := by
    cases q <;> cases hq <;> exact ⟨rfl, Nat.succ_pos _⟩
  have l : 0 < msg.val.length := by simpa [← hm, ofMsg] using h0.2
  step as ⟨v, hv⟩
  step with getB as ⟨o, ho⟩
  rw [dval, hv, field hm 0 l, h0.1] at ho
  rcases o with _ | v1
  · refine WP.spec_mono nothing_spec fun x hx K s told h => ?_
    have := h.keys j hj
    rw [← ho] at this
    have e : s.keys[j]?.join = none := by generalize s.keys[j]?.join = y at this; cases this; rfl
    have n : ∀ {β} (d : β) c, S.onKey s j d c = Pure.pure (d, s) := fun d c => by
      unfold Scheme.onKey; split
      · simp_all
      · rfl
    cases q <;> cases hq <;> simp only [Scheme.servers, n, hx] <;> rfl
  · refine WP.spec_mono (answer_spec M T _ q hq msg hm) fun x hx K s told h => ?_
    have := h.keys j hj
    rw [← ho] at this
    obtain ⟨b, e, h1, h2, h3⟩ : ∃ b, s.keys[j]?.join = some b ∧ Held M v1 b.1 ∧ v8 v1.pk = b.2 ∧
        Val hashFn (S.upkeep b.1) (0, some b.2) := by
      generalize s.keys[j]?.join = y at this; cases this; exact ⟨_, rfl, ‹_›⟩
    have n : ∀ {β} (d : β) c, S.onKey s j d c = (·, s) <$> c b.1 b.2 := fun d c => by
      unfold Scheme.onKey; rw [Option.join_eq_some_iff.1 e]
    obtain ⟨r, a, hr⟩ := hx _ h1
    rw [hr, Reply.through q r]
    swap
    · cases q <;> cases hq
      iterate 2 cases a; simp [Reply.of]
      all_goals obtain ⟨o, -, rfl⟩ := a; simp [Reply.of]
    cases q <;> cases hq <;> simp only [Scheme.servers, n, Val, Comp.eval_map]
    · cases a; exact PMF.pure_map ..
    · cases a; erw [h3]; rw [PMF.pure_map, PMF.pure_map, ← h2]
    · obtain ⟨o, a, rfl⟩ := a; erw [a]; rw [PMF.pure_map, PMF.pure_map]
    · obtain ⟨o, a, rfl⟩ := a; erw [a]; rw [PMF.pure_map, PMF.pure_map]

/-- The call goes to the challenge key. -/
def Passes (col : U128) (told : Bool) : Srv → Prop
  | .upkeep j | .eval j .. | .check j .. => j = col.val ∧ told = true
  | _ => False

theorem keyed_spec (q : Srv) {j} (hq : Keyed q = some j) (hj : j < 2 ^ 128) (msg : RMsg)
    (hm : ofMsg msg = (srvMsg q).2) (w) : guess.step id col (.Ready st) (srvMsg q).1 msg w ⦃ p a =>
      (Passes col st.told q ∧ p = .Passing st ∧ ∃ x, a = .Ask x ∧
        ofMsg x = [(srvMsg q).1.bv] :: (srvMsg q).2.drop 1) ∨
      (¬ Passes col st.told q ∧ p = .Ready st ∧ ∃ x, a = .Return x ∧
        ∀ K (s : S.Servers) told, Holds M col K s.keys s.labels told st →
          Val hashFn (S.servers q s) ((Reply.dec (ofMsg x)).to q, s)) ⦄ := by
  have c := call_spec M T (col := col) (st := st) q hq hj msg hm
  have h0 : (srvMsg q).2.getD 0 [] = num j ∧ 0 < (srvMsg q).2.length ∧ (srvMsg q).2.length < 5 := by
    cases q <;> cases hq <;> exact ⟨rfl, Nat.succ_pos _, by simp [srvMsg]⟩
  have l : 0 < msg.val.length ∧ msg.val.length < 5 := by simpa [← hm, ofMsg] using h0.2
  have pass : (srvMsg q).1 ≠ 3#u8 → (Passes col st.told q ↔ j = col.val ∧ st.told = true) := by
    cases q <;> cases hq <;> simp [srvMsg, Passes]
  have ops : (srvMsg q).1 ≠ 2#u8 ∧ (srvMsg q).1 ≠ 6#u8 ∧ ¬ (srvMsg q).1 > 7#u8 ∧
      ((srvMsg q).1 = 3#u8 → ¬ Passes col st.told q) := by
    cases q <;> cases hq <;> simp [srvMsg, Passes]
  rw [guess.step, if_neg (fun c => ops.2.2.1 (by scalar_tac)), guess.ready, if_neg ops.1, if_neg ops.2.1, if_neg ops.2.2.1]
  split
  · rename_i h3
    have h3 := pass (by simpa using h3)
    split
    · step as ⟨v, hv⟩
      step with num_spec as ⟨v1, h1⟩
      step as ⟨b, hb⟩
      have hv' : bytesV v.val = num j := by rw [hv, field hm 0 l.1, h0.1]
      have e : v.val = v1.val ↔ j = col.val :=
        ⟨fun e => num_inj hj (by scalar_tac) (by rw [← hv', e, h1]), fun e => by
          rw [← toU_bytesV v.val, ← toU_bytesV v1.val, hv', h1, e]⟩
      simp only [dval, e] at hb
      split
      · step with Layer.down_spec as ⟨x, hx⟩
        exact .inl ⟨h3.2 ⟨by simp_all, ‹_›⟩, _, rfl, hx.trans (by rw [hm])⟩
      · step with c as ⟨x, hx⟩
        exact .inr ⟨fun p => by have := (h3.1 p).1; simp_all, _, rfl, hx⟩
    · step with c as ⟨x, hx⟩
      exact .inr ⟨fun p => by have := (h3.1 p).2; simp_all, _, rfl, hx⟩
  · rename_i h3
    step with c as ⟨x, hx⟩
    exact .inr ⟨ops.2.2.2 (by simpa only [bne_iff_ne, ne_eq, not_not] using h3), _, rfl, hx⟩

omit T

/-- After the test of the label: the challenge is announced, or a seed is drawn. -/
def Keying (m : ℕ) (col : U128) (st : guess.State) (p : guess.GuessPhase) (a : act.Act) : Prop :=
  (st.count = col ∧ ∃ x i, a = .Return x ∧ ofMsg x = ofMsg st.challenge ∧ i.val = st.count.val + 1 ∧
    p = .Ready { st with told := true, count := i }) ∨
  (st.count ≠ col ∧ p = .Seeding st ∧ a = .Draw num(digestWords)#usize false)

theorem new_key_spec (h : Wf (1 + m) st) : guess.new_key col st ⦃ p a => Keying m col st p a ⦄ := by
  unfold guess.new_key params.HW
  have := h.room
  split
  · step as ⟨x, hx⟩
    · exact fun x _ => clone_vec_eq _ (fun _ => rfl) x
    step as ⟨i, hi⟩
    exact .inl ⟨‹_›, x, i, rfl, by rw [ofMsg, ofMsg, ← dval st.challenge, hx]; rfl, hi, rfl⟩
  · rw [bind_tc_ok]; exact (WP.spec_ok _).2 (.inr ⟨‹_›, rfl, rfl⟩)

theorem key_spec (h : Wf (1 + m) st) (src : Option (ℕ × Bytes))
    (hs : ∀ x ∈ src, x.1 < 2 ^ 128 ∧ x.2.length < 2 ^ 30) (msg : RMsg)
    (hm : ofMsg msg = (srvMsg (.key src)).2) (w) :
    guess.step id col (.Ready st) (srvMsg (.key src)).1 msg w ⦃ p a =>
      (∃ x i, a = .Return x ∧ ofMsg x = Reply.enc {} ∧ i.val = st.count.val + 1 ∧
        p = .Ready { st with count := i } ∧
        ∀ K keys labels told, Holds M col K keys labels told st → ∃ y ∈ src, y ∈ labels) ∨
      ∃ tr, Ok tr ∧ Keying m col { st with labels := tr } p a ∧
        ∀ K keys labels told, Holds M col K keys labels told st → (∀ y ∈ src, y ∉ labels) ∧
          Holds M col K keys (src.toList ++ labels) told { st with labels := tr } ⦄ := by
  have := h.room
  rcases src with _ | ⟨j, l⟩ <;> simp only [srvMsg] at hm ⊢ <;>
    rw [guess.step, if_neg (by decide), guess.ready, if_pos rfl, guess.on_key]
  · have : msg.val.length = 0 := by simpa [ofMsg] using hm
    rw [if_pos (by scalar_tac)]
    exact WP.spec_mono (new_key_spec h) fun o ho => .inr ⟨_, h.labels, ho, fun _ _ _ _ r => ⟨by simp, r⟩⟩
  · have len : msg.val.length = 2 := by simpa [ofMsg] using congrArg List.length hm
    obtain ⟨hj, hl⟩ := hs _ rfl
    rw [if_neg (by scalar_tac)]
    step as ⟨v, hv⟩
    step as ⟨u, hu⟩
    step as ⟨v1, h1⟩
    have e0 : bytesV v.val = num j := by rw [hv, field hm 0 (by omega)]; rfl
    have e1 : bytesV v1.val = l := by rw [h1, field hm 1 (by omega)]; rfl
    have l0 : v.val.length = 16 := by simpa [bytesV] using congrArg List.length e0
    have l1 : v1.val.length = l.length := by simpa [bytesV] using congrArg List.length e1
    step with extend_u8 u v1.deref (by rw [hu, dval]; scalar_tac) as ⟨k, hk⟩
    have ek : bytesV k.val = num j ++ l := by
      rw [hk, ← e0, ← e1, hu]; simp [bytesV]
    step with getB as ⟨o, ho⟩
    rw [dval, ek] at ho
    by_cases c0 : o.isSome = true <;> [erw [if_pos c0]; erw [if_neg c0]]
    · step as ⟨i, hi⟩
      step as ⟨x, hx⟩
      exact .inl ⟨x, i, rfl, hx, hi, rfl, fun _ _ _ _ r => ⟨_, rfl, (r.labels j hj l).1 (by simp_all)⟩⟩
    · step with setB _ _ _ h.labels as ⟨tr, t1, t2⟩
      refine WP.spec_mono (new_key_spec ⟨h.keys, t1, h.room, h.chal, h.vals⟩) fun o' ho' =>
        .inr ⟨_, t1, ho', fun _ _ _ _ r => ⟨?_, { r with labels := fun j' hj' l' => ?_ }⟩⟩
      · rintro _ ⟨⟩ c; have := (r.labels j hj l).2 c; simp_all
      · rw [t2, ek]
        split_ifs with c
        · obtain ⟨a, rfl⟩ := List.append_inj c (by simp)
          simp [num_inj hj' hj a]
        · rw [r.labels j' hj']
          have : (j', l') ≠ (j, l) := fun e => c (by cases e; rfl)
          simp [this]

include T in
theorem seeding_spec (hk : Keeps id) (h : Wf (1 + m) st) (op msg) (w : alloc.vec.Vec U64) (hw : w.val.length = num(digestWords))
    (d : Digest) (hd : List.ofFn d = wordsV w.val) (hs : encD d ∈ S.seed.support)
    (up : ∀ b pk, Val hashFn (S.keyGen (encD d)) (0, some (b, pk)) →
      Val hashFn (S.upkeep b) (0, some pk))
    (hl : ∀ x, guess.mint id w.deref = .ok (some x) → Fit x.1) :
    guess.step id col (.Seeding st) op msg w ⦃ p a => ∃ st' x o, p = .Ready st' ∧ Wf m st' ∧
      a = .Return x ∧ Val hashFn (S.keyGen (encD d)) (0, o) ∧
      ofMsg x = (Reply.of (.key none) ([0], o.map fun k => (k.2, S.ref k.1))).enc ∧
      ∀ K keys labels told, Holds M col K keys labels told st →
        Holds M col K (keys ++ [o]) labels told st' ⦄ := by
  have := h.room
  rw [guess.step, guess.seeded]
  obtain ⟨r, er, o, v, hr⟩ := WP.spec_imp_exists
    (mint_spec M T hk w.deref (by simp [hw]) d (by rw [dval, hd]) hs)
  rw [er, Std.bind_tc_ok]
  cases hr with
  | none =>
    step as ⟨i, hi⟩
    step as ⟨z, hz⟩
    step with reply_spec as ⟨x, hx⟩
    refine ⟨_, x, none, rfl, ⟨h.keys, h.labels, by dsimp only; omega, h.chal, h.vals⟩, rfl, v,
      hx.trans (by simp [Reply.enc, Reply.of, hz, flag]), fun _ _ _ _ r => ?_⟩
    have := r.skip hi fun b => (r.early b).le
    rwa [← r.told] at this ⊢
  | @some a b hr =>
    obtain ⟨kp, rf⟩ := a
    obtain ⟨h1, h2, h3⟩ := hr
    step as ⟨z, hz⟩
    step as ⟨pk', hp⟩
    step with reply_spec as ⟨x, hx⟩
    step with num_spec as ⟨n, hn⟩
    obtain ⟨tr, et, t1, t2⟩ := WP.spec_imp_exists (setB _ n kp h.keys)
    erw [et, Std.bind_tc_ok]
    step as ⟨i, hi⟩
    refine ⟨_, x, some b, rfl, ⟨t1, h.labels, by dsimp only; omega, h.chal,
      Leak.of_spec (set_eq _ n kp) et ▸ vals_ins _ (hl _ er) h.vals 0⟩, rfl, v,
      hx.trans (by simp [Reply.enc, Reply.of, hz, flag, hp, ← h2, ← h3]), fun _ keys _ _ r =>
        { r with early := fun b => by have := r.early b; simp; omega
                 count := by simp [hi, r.count]
                 keys := fun j hj => ?_ }⟩
    rw [t2, hn, join_snoc, r.count]
    by_cases c : j = keys.length
    · rw [if_pos c, if_pos (by rw [c])]; exact .some ⟨h1, h2, up _ _ v⟩
    · rw [if_neg c, if_neg fun e => c (num_inj hj (by rw [← r.count]; omega) e)]; exact r.keys j hj

end Sylvanite.Impl.Guess
