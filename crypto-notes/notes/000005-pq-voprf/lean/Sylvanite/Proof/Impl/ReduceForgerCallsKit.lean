import Sylvanite.Proof.Impl.ReduceForgerDefs
import Sylvanite.Proof.Impl.ReduceLayer
import Sylvanite.Proof.Impl.WireBytes
import Sylvanite.Proof.Math.Sampler.Basic
/-! Small functions of books.rs and forger.rs, and one step under the driver. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Calls
open Final Cost Scheme Trie Table Privacy

theorem idx (m : RMsg) (i : Usize) {b : Bytes} (h : (ofMsg m)[i.val]? = some b) :
    alloc.vec.Vec.index_usize m i ⦃ v =>
      bytesV v.val = b ∧ v.val.length = b.length ⦄ := by
  simp only [ofMsg, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨v, h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  step as ⟨x, hx⟩
  simp [hx, bytesV]

theorem len_ofMsg (m : RMsg) : (ofMsg m).length = m.val.length := by simp [ofMsg]
theorem len_bytesV (l : List U8) : (bytesV l).length = l.length := by simp [bytesV]
theorem clone8 (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v = .ok v :=
  clone_vec_eq _ (fun _ => rfl) v
theorem umax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem join_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    books.join a b ⦃ k => bytesV k.val = bytesV a.val ++ bytesV b.val ∧
      k.val.length = a.val.length + b.val.length ⦄ := by
  unfold books.join
  step as ⟨k, hk⟩
  have hk : k.val = a.val := by rw [hk]; rfl
  apply WP.spec_mono (extend_u8 k b (by rwa [hk]))
  intro r hr; simp [hr, hk, bytesV]

theorem pair_spec (a t : Slice U8) {i} (ha : bytesV a.val = num i) (ht : t.val.length < 2 ^ 30) :
    books.pair a t ⦃ k => bytesV k.val = pairKey i (bytesV t.val) ∧ k.val.length = 32 + t.val.length ⦄ := by
  have := umax
  have la : a.val.length = 16 := by rw [← len_bytesV, ha, length_num]
  unfold books.pair
  step as ⟨n, hn⟩
  have hn : n.val = t.val.length := by rw [hn]; simp; omega
  step as ⟨v, hv⟩
  have lv : v.val.length = 16 := by rw [← len_bytesV]; exact (congrArg _ hv).trans (length_num _)
  step with join_spec a v.deref (by rw [dval]; omega) as ⟨k, hk, lk⟩
  simp only [dval] at hk lk
  apply WP.spec_mono (extend_u8 k t (by omega))
  intro r hr
  refine ⟨?_, by simp [hr]; omega⟩
  rw [hr, pairKey, len_bytesV, ← hn, ← hv, ← ha]
  simp only [bytesV, List.map_append] at hk ⊢
  rw [hk]; rfl

theorem member_spec (t) (k : Slice U8) : books.member t k ⦃ b => b = (lookB t (bytesV k.val)).isSome ⦄ := by
  unfold books.member
  step with getB as ⟨o, ho⟩
  rw [← ho]; cases o <;> simp

theorem count_spec (t) (k : Slice U8) :
    books.count t k ⦃ n => n.val = ((lookB t (bytesV k.val)).map (·.val)).getD 0 ⦄ := by
  unfold books.count
  step with getB as ⟨o, ho⟩
  rw [← ho]; cases o <;> simp

theorem has_ok (m : RMsg) (h : ReplyOk (ofMsg m)) (i : Usize) (hi : i.val < 4) :
    layer.has m i ⦃ b => b = decide (((ofMsg m).getD 1 []).getD i.val 0 = 1) ⦄ := by
  obtain ⟨-, h4, hf⟩ := h
  unfold layer.has
  step with idx m 1#usize (b := (ofMsg m).getD 1 []) (by
    simp [List.getD, List.getElem?_eq_getElem (show 1 < (ofMsg m).length by omega)]) as ⟨v, hv, lv⟩
  step as ⟨u, hu⟩
  rw [← hv, hu]
  have : i.val < v.val.length := by omega
  simp [bytesV, List.getD, this, U8.eq_equiv_bv_eq]

theorem idle_spec : forger.idle ⦃ m => ofMsg m = Reply.enc {} ⦄ := by
  unfold forger.idle
  step as ⟨m, hm⟩
  rw [hm]; rfl

theorem answer_spec {β} (x : Option (alloc.vec.Vec U8)) (ok : Bool) (k : RMsg → Result β) (Q : β → Prop)
    (hk : ∀ m, ofMsg m = Reply.enc ⟨[0], x.map bv, none, none, ok⟩ → k m ⦃ r => Q r ⦄) :
    (do let l ← forger.leak 1#usize 0#u32; let m ← layer.reply l x none ok; k m) ⦃ r => Q r ⦄ := by
  have : forger.leak 1#usize 0#u32 ⦃ l => bv l = [0] ⦄ := by
    unfold forger.leak
    step as ⟨l, hl⟩
    simp [bv, bytesV, hl]
  step with this as ⟨l, hl⟩
  step as ⟨m, hm⟩
  apply hk
  rw [hm, Layer.reply_enc]
  cases x <;> simp [Layer.str, hl] <;> exact hl

theorem point_spec (m : RMsg) {i t x rest} (h : ofMsg m = num i :: t :: x :: rest) (ht : t.length < 2 ^ 30)
    (hx : x.length < 2 ^ 30) : forger.point m 2#usize ⦃ k => bytesV k.val = tripleKey (i, t, x) ⦄ := by
  have := umax
  unfold forger.point
  step with idx m 0#usize (b := num i) (by simp [h]) as ⟨a, ha, _⟩
  step with idx m 1#usize (b := t) (by simp [h]) as ⟨b, hb, lb⟩
  step with pair_spec a.deref b.deref (i := i) (by rwa [dval]) (by rw [dval]; omega) as ⟨p, hp, lp⟩
  step with idx m 2#usize (b := x) (by simp [h]) as ⟨y, hy, ly⟩
  simp only [dval] at hp lp
  apply WP.spec_mono (join_spec p.deref y.deref (by simp only [dval]; omega))
  intro r hr
  rw [hr.1, dval, dval, hp, hb, hy]; rfl

/-! ### Keys -/

theorem num_app {i j : ℕ} (hi : i < 2 ^ 128) (hj : j < 2 ^ 128) {a b : Bytes} :
    num i ++ a = num j ++ b ↔ i = j ∧ a = b :=
  ⟨fun h => (List.append_inj h (by simp)).imp (num_inj hi hj) id, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem triple_inj {p q : Triple} (hp : Fit p.1 p.2.1) (hq : Fit q.1 q.2.1) :
    tripleKey p = tripleKey q ↔ p = q := by
  refine ⟨fun h => ?_, congrArg _⟩
  obtain ⟨i, t, x⟩ := p
  obtain ⟨j, u, y⟩ := q
  simp only [tripleKey, pairKey, List.append_assoc] at h
  obtain ⟨e0, h1⟩ := (num_app hp.1 hq.1).1 h
  obtain ⟨e, h2⟩ := (num_app hp.2 hq.2).1 h1
  obtain ⟨rfl, rfl⟩ := List.append_inj h2 e
  cases e0
  rfl

theorem pair_inj {i j t u} (hp : Fit i t) (hq : Fit j u) : pairKey i t = pairKey j u ↔ (i, t) = (j, u) := by
  have := triple_inj (p := (i, t, [])) (q := (j, u, [])) hp hq
  simpa [tripleKey] using this

theorem num_iff {i j : ℕ} (hi : i < 2 ^ 128) (hj : j < 2 ^ 128) : num i = num j ↔ i = j :=
  ⟨num_inj hi hj, congrArg _⟩

/-! ### The invariant -/
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {c : ℕ} {s : forger.St} {u : U128}

theorem stWf_mono (h : StWf K c s) {c'} (e : c ≤ c') : StWf K c' s :=
  { h with
    keys := { h.keys with given := h.keys.given.trans e }
    cnt := fun b n x => (h.cnt b n x).trans e
    paid := fun b n x => (h.paid b n x).trans (Nat.mul_le_mul_left _ e)
    started := h.started.trans e }

theorem replyOk_of {l f a b : Bytes} (hl : l.length ≤ 2 ^ 24) (hf : f.length = 4) (ha : a.length ≤ 2 ^ 24)
    (hb : b.length ≤ 2 ^ 24) : ReplyOk [l, f, a, b] := by
  refine ⟨⟨by simp, ?_⟩, by simp, hf, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) <;> omega
  · simp only [size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

theorem replyOk_clip (r : Reply) (h : r.outs = none) : ReplyOk (Cost.clip r.enc) := by
  rw [Reply.enc, h]
  exact replyOk_of (List.length_take_le ..) (by simp) (List.length_take_le ..) (List.length_take_le ..)

theorem replyOk_idle : ReplyOk (Reply.enc {}) := replyOk_of (by simp) rfl (by simp) (by simp)

theorem replyOk_one {x : Option Bytes} (h : ∀ y ∈ x, y.length ≤ 2 ^ 24) (ok) :
    ReplyOk (Reply.enc ⟨[0], x, none, none, ok⟩) :=
  replyOk_of (by simp) rfl (by cases x; exacts [by simp, h _ rfl]) (by simp)

/-- One step that is not routed, from its specification under `H`. -/
theorem step_to (hF : Few K u) {s op} (hK : Keeps K u s op) (hc : c < 2 ^ 111) (hw : Wf K u c s)
    {m ws m' w} (hm : toMsg m = some m') (hws : toVec (u64s ws) = some w) (hi : In op m' w s) {H}
    {Q : forger.ForgerPhase × act.Act → Prop}
    (hs : @forger.step (Hasher.oracle H) cx u s op m' w ⦃ r => Q r ⦄) :
    ∃ o, Q o ∧ ∀ n, Eqv (fix H ((layerEnv (forgerProgram cx u) srvBelow).go (forgerProgram cx u) (n + 1) s
      false (op, m) ws)) (next (forgerProgram cx u) srvBelow H n (some o)) := by
  obtain ⟨o, e, q⟩ := WP.spec_imp_exists hs
  exact ⟨o, q, fun n => go_step (forgerProgram cx u) srvBelow hm hws
    ⟨(forgerProgram cx u).seq _ _ _ _, code_total fun O => hK c m' w O hc hw hi,
      fun O => hF c s op m' w O hc hw hi⟩ e⟩

/-- The words of a digest, as bytes, are a uniform digest. -/
theorem words_digest : (wordLaw num(digestWords)).map Hash.bytes = uniformDigest := by
  have h : ∀ n, wordLaw n = (PMF.uniformOfFintype (Fin n → Word)).map List.ofFn := by
    intro n
    induction n with
    | zero => exact ((congrArg (PMF.map · _) (funext fun _ => List.ofFn_zero)).trans (PMF.map_const ..)).symm
    | succ n ih =>
      rw [wordLaw, ih, ← uniform_map_equiv (Fin.consEquiv fun _ => Word), uniform_prod]
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.consEquiv]
  rw [h, PMF.map_comp]; rfl

end Sylvanite.Impl.Forger.Calls
