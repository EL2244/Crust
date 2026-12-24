import Sylvanite.Proof.Impl.ReduceForgerSessCode
/-! The steps that serve sessions keep the invariant. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce ENNReal

namespace Sylvanite.Impl.Forger.Sess
open Final Cost Scheme Trie Table
variable {cx : params_ctx.Ctx} {S : Scheme Bytes (fun _ => Block) ℕ} {L : S.Last} {X : S.ClientSim}
  {E : S.Echo X} {ε : ℝ≥0∞} {K : ClientCode cx S L X E ε} {c : ℕ} {s : forger.St} {u : U128}
  {whole : Bool} {m : RMsg} {op : U8}

theorem blend_self (pub) (O : Bytes → Block) : blend pub O O = O := funext fun b => by simp [blend]

theorem size_enc (r : Reply) : size r.enc =
    r.leak.length + (r.a.getD []).length + (r.b.getD []).length + size (r.outs.getD []) + 8 := by
  simp [size, Reply.enc]; omega

theorem step_ready (O) (hf : s.forgery = none) (w) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) op m w = @forger.call (Hasher.oracle O) cx s op m := by
  simp only [forger.step, forger.ready, hf]

theorem step_request (O) (hf : s.forgery = none) (w) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) (sessionOp whole) m w =
      @forger.on_request (Hasher.oracle O) cx s m whole := by
  rw [step_ready O hf]; cases whole <;> rfl

theorem step_finish (O) (hf : s.forgery = none) (w) :
    @forger.step (Hasher.oracle O) cx u (.Ready s) 10#u8 m w = forger.on_finish s m := by
  rw [step_ready O hf]; rfl

theorem Ends.wf {l r} (h : StWf K c s) (x : Ends whole s l r) (hl : l.length ≤ 4) :
    Wf K u (c + 1) r.1 ∧ ∃ s' a, r = (.Ready s', .Return a) ∧ size (ofMsg a) ≤ 137 := by
  obtain ⟨s', a, rfl, x, e⟩ := x
  exact ⟨x.wf h, s', a, rfl, by rw [e, size_enc]; simp [size]; omega⟩

theorem keeps_request (hf : s.forgery = none) : Keeps K u (.Ready s) (sessionOp whole) := by
  intro c m w O hc h hi
  have hi : IsCall (sessionOp whole) m := hi.resolve_right (by cases whole <;> simp [sessionOp])
  obtain ⟨i, t, sh, xs, hm⟩ := isSess_of hi
  have b : bump (sessionOp whole) (.Ready s) = 1 := by cases whole <;> rfl
  rw [step_request O hf, b]
  refine WP.spec_mono (on_request_spec O h hc hm) fun r hr => ?_
  have fin : ∀ {l}, Ends whole s l r → l.length ≤ 4 →
      Wf K u (c + 1) r.1 ∧ Next u (sessionOp whole) m (.Ready s) r := fun x hl => by
    obtain ⟨w, s', a, rfl, e⟩ := x.wf (u := u) h hl
    exact ⟨w, by omega, by cases whole <;> simp [sessionOp], fun _ => e⟩
  split at hr
  · exact fin hr (by simp)
  obtain ⟨_ | ck, -, hr⟩ := hr
  · exact fin hr (by simp)
  rcases hr with ⟨-, hr⟩ | ⟨key, tw, g, rfl, h1, h2, h3, -⟩
  · exact fin hr (by simp)
  · exact ⟨⟨wf_mono h (by omega), hi, h3, ⟨_, h1⟩, ⟨g, by rw [hm.msg]; exact h2⟩, by simp⟩,
      by simp [rank], by cases whole <;> simp [Edge, sessionOp], by simp [load], rfl, rfl⟩

theorem tag_of {i t sh xs} (hm : IsSess whole m i t sh xs) : ∃ v, m.val[1]? = some v ∧ bv v = t := by
  have : (ofMsg m)[1]? = some t := by rw [hm.msg]; rfl
  simpa [ofMsg] using this

theorem keeps_trying {key tw a} : Keeps K u (.Trying s m whole key tw a) op := by
  intro c m' w O hc ⟨h, hi, hl, ⟨ck, hk⟩, ⟨g, hg⟩, ha⟩ _
  obtain ⟨i, t, sh, xs, hm⟩ := isSess_of hi
  obtain ⟨v, hv, ev⟩ := tag_of hm
  rw [hm.msg] at hg
  obtain ⟨p, -, hp⟩ := K.blind O key ck v.deref tw g hk (by rw [bs_deref, ev]; exact hg)
  have := hp O O (Near.refl O)
  rw [blend_self] at this
  refine WP.spec_mono (trying_spec (whole := whole) O h hc hv key tw a ha this) ?_
  rintro o ⟨_ | ⟨req, d⟩, ⟨x, -, hx⟩, hr⟩
  · dsimp only at hr
    split at hr
    · obtain ⟨n, hn, rfl⟩ := hr
      exact ⟨⟨wf_mono h (by simp), hi, hl, ⟨_, hk⟩, ⟨g, by rw [hm.msg]; exact hg⟩, by omega⟩,
        by simp only [rank]; omega, trivial, by simp [load], rfl, rfl⟩
    · obtain ⟨w, s', a, rfl, e⟩ := hr.wf (u := u) h (by simp)
      exact ⟨w, by omega, trivial⟩
  · obtain ⟨n, hn, rfl⟩ := hr
    cases hx with
    | some y => exact ⟨⟨wf_mono h (by simp), hi, hl, ⟨_, hk⟩, by omega, y.2.1, _, y.2.2⟩,
        by simp only [rank]; omega, trivial, by simp [load], rfl, trivial⟩

theorem keeps_made {key a req d} : Keeps K u (.Made s m whole key a req d) op := by
  intro c m' w O hc ⟨h, hi, hl, ⟨ck, hk⟩, ha, hr, st, hd⟩ _
  obtain ⟨i, t, sh, xs, hm⟩ := isSess_of hi
  refine WP.spec_mono (blinded_spec O h hc hm hk a ha req hr hd) ?_
  rintro o ⟨resp, s₁, -, l, hn, ho⟩
  have lr : req.val.length < 2 ^ 24 := hr
  have h1 := hn.wf h
  cases whole
  · obtain ⟨s₂, ans, rfl, x, e⟩ := ho
    exact ⟨x.wf h1 (by rintro _ ⟨⟩; exact ⟨_, hd⟩), by rw [e, size_enc]; simp [size]; omega, trivial⟩
  · obtain ⟨b, -, ans, ho⟩ := ho
    cases b <;> obtain ⟨rfl, e⟩ := ho
    · exact ⟨wf_mono h1 (by simp), by rw [e, size_enc]; simp [size]; omega, trivial⟩
    · refine ⟨⟨wf_mono h1 (by simp), hi, hl, ?_, ⟨_, rfl, e⟩, _, hd⟩, by simp [rank], trivial, by simp [load],
        rfl, rfl⟩
      rw [e]
      refine ⟨⟨by simp [Reply.enc], ?_⟩, by simp [Reply.enc], by simp [Reply.enc],
        by rw [size_enc]; simp [size]; omega⟩
      simp [Reply.enc]; omega

theorem pick_total (O) : @dummy.pick (Hasher.oracle O) cx ⦃ r => ∃ x, K.Src r x ⦄ := by
  obtain ⟨p, -, hp⟩ := K.pick
  have := hp O O
  rw [blend_self] at this
  exact WP.spec_mono this fun _ ⟨x, _, h⟩ => ⟨x, h⟩

theorem keeps_picking {ans d} : Keeps K u (.Picking s m ans d) op := by
  intro c m' w O _ ⟨h, hi, hl, h1, h2, h3⟩ _
  unfold forger.step
  refine WP.spec_bind (pick_total (K := K) O) fun r hr => (WP.spec_ok _).2 ?_
  exact ⟨⟨h, hi, hl, h1, h2, h3, hr⟩, by simp [rank], trivial, by simp [load], rfl, trivial⟩

theorem keeps_opening : Keeps K u (.Opening s m) op := by
  intro c m' w O _ ⟨h, hi⟩ _
  unfold forger.step
  refine WP.spec_bind (pick_total (K := K) O) fun r hr => (WP.spec_ok _).2 ?_
  exact ⟨⟨h, hi, hr⟩, by simp [rank], trivial, by simp [load], rfl, trivial⟩

theorem size_outs {ans : RMsg} {r : Reply} (h : ReplyOk (ofMsg ans)) (e : ofMsg ans = r.enc) {ys : List Bytes}
    (hy : size ys ≤ 2 ^ 20) : size (Reply.enc { r with outs := some ys }) ≤ 2 ^ 27 := by
  have := h.2.2.2
  rw [e, size_enc] at this
  rw [size_enc]; simp only [Option.getD_some]; omega

theorem keeps_closing {ans d src} : Keeps K u (.Closing s m ans d src) op := by
  intro c m' w O _ ⟨h, hi, hl, h1, ⟨r, hr, e⟩, ⟨st, hd⟩, x, hx⟩ _
  obtain ⟨i, t, sh, xs, hm⟩ := isSess_of (whole := true) hi
  refine WP.spec_mono (closing_spec (s := s) O hm e hr hd hx) fun o ho => ?_
  have hl' : m.length = 3 + xs.length := by
    refine (len_ofMsg m).symm.trans ?_; rw [hm.msg]; simp [sessMsg]; omega
  split at ho
  · split at ho
    · subst ho
      have : 0 < xs.length := List.length_pos_iff.2 ‹_›
      exact ⟨⟨h, hi, hl, h1, ⟨r, hr, e⟩, by simp only [hl']; simpa using this, by simp, by simp⟩,
        by simp [rank], trivial, by simp [load], rfl, rfl⟩
    · obtain ⟨a, rfl, ha⟩ := ho
      exact ⟨h, ha ▸ size_outs h1 e (by simp [size]), trivial⟩
  · subst ho
    exact ⟨h, h1.2.2.2.trans (by norm_num), trivial⟩

theorem field_short {i t sh xs} (hm : IsSess true m i t sh xs) {j : ℕ} (hj : j < m.length) :
    ∃ x, (ofMsg m)[j]? = some x ∧ x.length < 2 ^ 30 := by
  have : j < (ofMsg m).length := by rwa [len_ofMsg]
  refine ⟨_, List.getElem?_eq_getElem this, ?_⟩
  have hx := List.getElem_mem this
  generalize (ofMsg m)[j] = x at hx
  rw [hm.msg] at hx
  simp only [sessMsg, if_true, List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  exacts [by simp, hm.tag, by simp, hm.inputs x hx]

theorem size_48 {ys : RMsg} (h : ∀ y ∈ ys.val, y.length = num(digestBytes)) : size (ofMsg ys) = num(digestBytes + 1) * ys.length := by
  simp only [size, ofMsg, List.map_map, alloc.vec.Vec.length]
  rw [List.map_congr_left (g := fun _ => num(digestBytes + 1)) fun y hy => by simpa [bytesV] using h y hy]
  simp [mul_comm]

theorem keeps_outs {ans ys j} : Keeps K u (.Outs s m ans ys j) op := by
  intro c m' w O _ ⟨h, hi, hl, h1, ⟨r, hr, e⟩, hj, hy, h48⟩ hw
  obtain ⟨i, t, sh, xs, hm⟩ := isSess_of (whole := true) hi
  obtain ⟨x, hx, lx⟩ := field_short hm hj
  refine WP.spec_mono (out_spec h hm hl e hr j hx lx hy w.deref (by simpa [Slice.length, In] using hw)) ?_
  rintro o ⟨s', y, ys', j', hv, hys, hj', ho⟩
  have l48 : ∀ z ∈ ys'.val, z.length = num(digestBytes) := by
    obtain ⟨_, -, ly, -⟩ := hv
    simp only [hys, List.mem_append, List.mem_singleton]
    rintro z (hz | rfl); exacts [h48 z hz, ly]
  have ly : ys'.length ≤ j'.val := by simp only [alloc.vec.Vec.length, hys] at hy ⊢; simp; omega
  split at ho
  · subst ho
    exact ⟨⟨hv.wf h, hi, hl, h1, ⟨r, hr, e⟩, ‹_›, ly, l48⟩, by simp only [rank]; omega, trivial,
      by simp [load], rfl, rfl⟩
  · obtain ⟨a, rfl, ha⟩ := ho
    exact ⟨hv.wf h, ha ▸ size_outs h1 e (by rw [size_48 l48]; omega), trivial⟩

theorem keeps_finish (hf : s.forgery = none) : Keeps K u (.Ready s) 10#u8 := by
  intro c m w O hc h hi
  have hi : IsCall 10#u8 m := hi.resolve_right (by simp)
  obtain ⟨j, r, hm⟩ := isFin_of hi
  rw [step_finish O hf]
  refine WP.spec_mono (on_finish_spec hm) fun o ho => ?_
  have h' : StWf K c s := h
  split at ho
  · obtain ⟨a, rfl, e⟩ := ho
    exact ⟨h', by rw [e, size_enc]; simp [size], by simp, by simp⟩
  · obtain ⟨a, rfl, e⟩ := ho
    exact ⟨h', by rw [e, size_enc]; simp [size], by simp, by simp⟩
  · subst ho
    exact ⟨⟨h', hi⟩, by simp [rank], rfl, by simp [load], rfl, rfl⟩

theorem keeps_finishing {src} : Keeps K u (.Finishing s m src) op := by
  intro c m' w O hc ⟨h, hi, x, hx⟩ _
  obtain ⟨j, r, hm⟩ := isFin_of hi
  obtain ⟨st, hd⟩ : ∃ st, ∀ d, lookB s.cl.sessions (num j) = some (some d) → K.Dm d st := by
    rcases e : lookB s.cl.sessions (num j) with _ | _ | d
    · exact ⟨K.spent, by simp⟩
    · exact ⟨K.spent, by simp⟩
    · obtain ⟨st, hs⟩ := h.sessions _ _ e
      exact ⟨st, by rintro _ ⟨⟩; exact hs⟩
  refine WP.spec_mono (finishing_spec O h hc hm hx hd) ?_
  rintro o ⟨s', a, b, rfl, g, e, -⟩
  exact ⟨g.wf h (by simp), by rw [e, size_enc]; simp [size], trivial⟩

end Sylvanite.Impl.Forger.Sess
