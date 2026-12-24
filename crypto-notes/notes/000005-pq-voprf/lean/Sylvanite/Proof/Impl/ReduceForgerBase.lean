import Sylvanite.Proof.Impl.ReduceForgerDefs
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Impl.WireBytes
/-!
Specifications of the small functions of books.rs and forger.rs, the injectivity of the trie keys, the monotonicity of
the invariants, and `value` against the specification's random function.
-/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme Trie Table Privacy

@[simp] theorem len_bytesV (l : List U8) : (bytesV l).length = l.length := List.length_map _
theorem bytesV_app (a b : List U8) : bytesV (a ++ b) = bytesV a ++ bytesV b := List.map_append

theorem clone8 (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
  clone_vec_eq _ (fun _ => rfl) v
@[step] theorem clone8_spec (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ r => r = v ⦄ := by simp [clone8]
theorem to_vec8 (s : Slice U8) : alloc.slice.Slice.to_vec core.clone.CloneU8 s ⦃ r => r.val = s.val ⦄ :=
  WP.spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) (by rintro r rfl; rfl)
theorem extend8 (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ :=
  extend_gen _ (fun _ => rfl) v s h

@[step] theorem join_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    books.join a b ⦃ r => r.val = a.val ++ b.val ⦄ := by
  unfold books.join
  step with to_vec8 as ⟨k, hk⟩
  exact WP.spec_mono (extend8 k b (by rw [hk]; exact h)) fun r e => by rw [e, hk]

@[step] theorem pair_spec (i t : Slice U8) (h : i.val.length + 16 + t.val.length ≤ Usize.max) :
    books.pair i t ⦃ r => bv r = bs i ++ num t.val.length ++ bs t ∧
      r.val.length = i.val.length + 16 + t.val.length ⦄ := by
  unfold books.pair
  step as ⟨n, hn⟩
  step as ⟨v, hv⟩
  have lv : v.val.length = 16 := by simpa [Layer.str] using congrArg List.length hv
  step with join_spec i v.deref (by simp [lv]; omega) as ⟨k, hk⟩
  refine WP.spec_mono (extend8 k t (by rw [hk]; simp [lv]; omega)) fun r e => ⟨?_, by simp [e, hk, lv]; omega⟩
  have : n.val = t.val.length := by
    rw [hn, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le t.len.hBounds (Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with c | c <;> simp [UScalarTy.numBits, c])))
  rw [bv, e, hk, bytesV_app, bytesV_app, dval, ← this, ← hv]; rfl

@[step] theorem member_spec (t k) : books.member t k ⦃ b => b = (lookB t (bs k)).isSome ⦄ := by
  unfold books.member
  step with getB as ⟨o, ho⟩
  rw [← ho]; cases o <;> simp

theorem rand_spec (t) (ht : Ok t) (k : alloc.vec.Vec U8) (w : Slice U64) (hw : w.val.length = num(digestWords)) :
    books.rand t k w ⦃ t' y => Ok t' ∧ (lookB t (bv k) = some y ∧ t' = t ∨ lookB t (bv k) = none ∧
      bv y = Hash.bytes (wordsV w.val) ∧ y.val.length = num(digestBytes) ∧
      ∀ b, lookB t' b = if b = bv k then some y else lookB t b) ⦄ := by
  unfold books.rand
  step with getB as ⟨o, ho⟩
  rw [dval] at ho
  cases o with
  | some y => simp only [clone8, bind_tc_ok]; exact (WP.spec_ok _).2 ⟨ht, .inl ⟨ho.symm, rfl⟩⟩
  | none =>
    step with words_to_bytes_spec' as ⟨y, hy⟩
    simp only [clone8, bind_tc_ok]
    step with setB _ _ _ ht as ⟨t1, h1, h2⟩
    have hy : bv y = Hash.bytes (wordsV w.val) := by simpa [bytesV] using hy
    refine ⟨h1, .inr ⟨ho.symm, hy, ?_, h2⟩⟩
    have := congrArg List.length hy
    rw [len_bytesV, Hash.length_bytes] at this
    simp [this, wordsV, hw]

@[step] theorem one_spec (x) : forger.one x ⦃ m => m.val = [x] ⦄ := by
  unfold forger.one; step; simp_all
@[step] theorem two_spec (x y) : forger.two x y ⦃ m => m.val = [x, y] ⦄ := by
  unfold forger.two; step; step; simp_all
theorem copy_eq (m) : forger.copy m = .ok m := clone_vec_eq _ (fun _ => clone8 _) m

/-! ### Keys of the tries -/

theorem pairKey_app {i i' t t' x x'} (h : Fit i t) (h' : Fit i' t')
    (e : pairKey i t ++ x = pairKey i' t' ++ x') : i = i' ∧ t = t' ∧ x = x' := by
  simp only [pairKey, List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e (by simp)
  obtain ⟨b, e⟩ := List.append_inj e (by simp)
  exact ⟨num_inj h.1 h'.1 a, List.append_inj e (num_inj h.2 h'.2 b)⟩

theorem pairKey_inj {i i' t t'} (h : Fit i t) (h' : Fit i' t') :
    pairKey i t = pairKey i' t' ↔ (i, t) = (i', t') :=
  ⟨fun e => by
    obtain ⟨rfl, rfl, -⟩ := pairKey_app (x := []) (x' := []) h h' (by simpa using e); rfl,
   fun e => by cases e; rfl⟩

theorem tripleKey_inj {p p' : Triple} (h : Fit p.1 p.2.1) (h' : Fit p'.1 p'.2.1) :
    tripleKey p = tripleKey p' ↔ p = p' :=
  ⟨fun e => by
    obtain ⟨a, b, c⟩ := pairKey_app h h' e
    exact Prod.ext a (Prod.ext b c), fun e => by rw [e]⟩

variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {u : U128}

theorem KeysWf.mono {c c' k} (h : KeysWf c k) (e : c ≤ c') : KeysWf c' k :=
  { h with given := h.given.trans e }

theorem StWf.mono {c c' s} (h : StWf K c s) (e : c ≤ c') : StWf K c' s :=
  { h with
    keys := h.keys.mono e, started := h.started.trans e
    cnt := fun b n x => (h.cnt b n x).trans e
    paid := fun b n x => (h.paid b n x).trans (Nat.mul_le_mul_left _ e) }

theorem Φ.mono {made m m' f o} (e : m ≤ m') (h : Φ K u made m' f o) : Φ K u made m f o := by
  obtain ⟨s, c, a, b, d, r⟩ := h
  exact ⟨s, c, a, b, by omega, r⟩

theorem fine (hf : Few K u) {s op} (hk : Keeps K u s op) {c m w} (hc : c < 2 ^ 111) (hs : Wf K u c s)
    (hi : In op m w s) : ((forgerProgram cx u).code s op m w).Fine Env.fuel :=
  ⟨(forgerProgram cx u).seq s op m w, code_total fun O => hk c m w O hc hs hi, fun O => hf c s op m w O hc hs hi⟩

/-- The value of the random function. -/
theorem value_spec {c s} (h : StWf K c s) (k : alloc.vec.Vec U8) (w : Slice U64) (hw : w.val.length = num(digestWords)) :
    forger.value s k w ⦃ s' y => StWf K c s' ∧ y.val.length = num(digestBytes) ∧ ∃ t', s' = { s with «fun» := { s.fun with table := t' } } ∧
      (lookB s.fun.table (bv k) = some y ∧ t' = s.fun.table ∨ lookB s.fun.table (bv k) = none ∧
        bv y = Hash.bytes (wordsV w.val) ∧ ∀ b, lookB t' b = if b = bv k then some y else lookB s.fun.table b) ⦄ := by
  unfold forger.value
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h.ok
  step with rand_spec _ a6 k w hw as ⟨t', y, h1, h2⟩
  rcases h2 with ⟨e, rfl⟩ | ⟨e, b, l, g⟩
  · exact ⟨h, h.table _ _ e, _, rfl, .inl ⟨e, rfl⟩⟩
  · refine ⟨{ h with ok := ⟨a1, a2, a3, a4, a5, h1, a7⟩, table := fun x z hz => ?_ }, l, _, rfl, .inr ⟨e, b, g⟩⟩
    rw [g] at hz
    split at hz
    · cases hz; exact l
    · exact h.table _ _ hz

theorem wordLaw_ofFn (n) : wordLaw n = (PMF.uniformOfFintype (Fin n → Word)).map List.ofFn := by
  induction n with
  | zero =>
    rw [show (List.ofFn : (Fin 0 → Word) → _) = Function.const _ [] from funext fun _ => rfl, PMF.map_const]
    rfl
  | succ n ih =>
    rw [wordLaw, ih, ← uniform_map_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Word), uniform_prod]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.consEquiv, List.ofFn_succ]

/-- What `value` does to the specification's function, on the words `ws`. -/
def randAt (p : Triple) (f : Fn) (ws : List Word) : Bytes × Fn :=
  match f.table.get p with
  | some y => (y, f)
  | none => (Hash.bytes ws, { f with table := ⟨p, Hash.bytes ws⟩ :: f.table })

theorem rand_eq (K : ClientCode cx S L X E ε) (p f) : S.rand p f = (wordLaw num(digestWords)).map (randAt p f) := by
  unfold Scheme.rand randAt
  cases e : f.table.get p with
  | some y => rw [ro_of_some _ e, PMF.pure_map]; exact (PMF.map_const ..).symm
  | none =>
    rw [ro_of_none _ e, K.out, wordLaw_ofFn]
    simp only [PMF.map_comp]; rfl

/-- `value` keeps the representation. -/
theorem Rep.value {made s f} (h : Rep K made s f) {p : Triple} (hp : Fit p.1 p.2.1) {y t' ws}
    (e : lookB s.fun.table (tripleKey p) = some y ∧ t' = s.fun.table ∨
      lookB s.fun.table (tripleKey p) = none ∧ bv y = Hash.bytes ws ∧
        ∀ b, lookB t' b = if b = tripleKey p then some y else lookB s.fun.table b) :
    bv y = (randAt p f.fn ws).1 ∧ Rep K made { s with «fun» := { s.fun with table := t' } }
      { f with fn := (randAt p f.fn ws).2 } := by
  have g := h.table p hp
  unfold randAt
  rcases e with ⟨a, rfl⟩ | ⟨a, b, c⟩ <;> rw [a] at g <;> rw [← g]
  · exact ⟨rfl, h⟩
  · refine ⟨b, { h with table := fun q hq => ?_ }⟩
    dsimp only [Option.map]
    rw [c]
    by_cases x : q = p
    · subst x; simp [b]
    · rw [if_neg (mt (tripleKey_inj hq hp).1 x), Log.get_cons_ne x]; exact h.table q hq

end Sylvanite.Impl.Forger
