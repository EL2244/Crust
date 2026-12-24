import Sylvanite.Proof.Impl.ReduceServe
/-! The test of an output and the count of a forgery in the reduction. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Hash
variable {E : Env} {Ix} {s : serve.State} {k : E.S.Pub} {k₁ : Fin E.P.e → E.P.F} {t : Cost.St E.S}

theorem probe_spec (hs : E.StRep Ix s k k₁ t) (info input : Slice U8) :
    serve.probe E.cx s info input ⦃ o => match o with
      | none => ∀ (tag : E.S.H.Tag) (x : Short), bytesV info.val = tag.1.1 → bytesV input.val = x.1 →
          E.S.H.toH (E.H (.inl (.inl (.ht k.kid tag)))) = none ∨ pointOf E.C k.kid tag.1.1 x.1 = 0
      | some pt => ∃ (tag : E.S.H.Tag) (x : Short) (h : Fin E.P.e → E.P.F), bytesV info.val = tag.1.1 ∧
          bytesV input.val = x.1 ∧ E.S.H.toH (E.H (.inl (.inl (.ht k.kid tag)))) = some h ∧
          pointOf E.C k.kid tag.1.1 x.1 ≠ 0 ∧
          bytesV pt.val = encF (pointOf E.C k.kid tag.1.1 x.1 + h ⬝ᵥ k₁) ⦄ := by
  have h := E.wf
  have hk : digestV s.key.kid = k.kid := hs.key.kid
  unfold serve.probe params.MAX_INPUT_LEN
  simp only [bind_tc_ok]
  split
  · refine (WP.spec_ok _).2 fun tag _ e => ?_
    have := tag.1.2; rw [← e, length_bytesV] at this; scalar_tac
  split
  · refine (WP.spec_ok _).2 fun _ x _ e => ?_
    have := x.2; rw [← e, length_bytesV] at this; scalar_tac
  step with tweak_spec E as ⟨r, r1, r2⟩
  rw [hk] at r2
  cases r with
  | Err e =>
    rw [WP.spec_ok]
    intro tag x e1 _
    have := r2 tag e1
    split at this
    · simp at this
    · exact .inl ‹_›
  | Ok tw =>
    obtain ⟨tag, et⟩ := r1 tw rfl
    have := r2 tag et
    split at this; swap; · simp at this
    rename_i hv hh
    obtain ⟨_, c, ⟨y, hy, hy'⟩, -, -⟩ := this
    cases c
    dsimp only
    step with hpoint_spec h as ⟨r', hr⟩
    rw [et, hk] at hr
    split_ifs at hr with c
    · obtain ⟨a, rfl, ha⟩ := hr
      dsimp only
      step with fp_mul_spec h.fc hy hs.k1 as ⟨sh, hsh⟩
      rw [shift_eq hy'] at hsh
      step with fp_add_spec h.fc ha hsh as ⟨z, hz⟩
      step with encoded_spec h hz as ⟨v, hv⟩
      exact ⟨tag, ⟨_, (length_bytesV input.val).trans_lt c.1⟩, _, et, rfl, hh, c.2, hv⟩
    · obtain ⟨e, rfl⟩ := hr
      dsimp only
      rw [WP.spec_ok]
      intro t' x e1 e2
      right; by_contra c'
      rw [← e1, et, ← e2] at c'
      refine c ⟨?_, c'⟩
      have := x.2
      rwa [← e2, length_bytesV] at this

open Classical in
theorem judge_spec (hs : E.StRep Ix s k k₁ t) (info input ans : Slice U8) (out) {y : E.P.F}
    (ha : bytesV ans.val = encF y) :
    serve.judge E.cx s info input ans out ⦃ b => b = decide (y ≠ 0 ∧ E.C.hf hashFn 2 0
      [encD k.kid, bytesV info.val, bytesV input.val, encF y] = digestV out) ⦄ := by
  have h := E.wf
  have hk : digestV s.key.kid = k.kid := hs.key.kid
  unfold serve.judge
  step with encF_parse h ans as ⟨o, ho⟩
  obtain ⟨a, rfl, ha⟩ := ho y ha
  dsimp only
  step with fp_is_zero_spec h.fc ha as ⟨i, hi⟩
  split
  · have z : y ≠ 0 := by intro c; rw [if_pos c] at hi; scalar_tac
    step with output_spec h _ _ _ ha as ⟨o, ho⟩
    apply WP.spec_mono (digest_eq_spec _ _)
    intro b hb
    rw [ho, hk] at hb
    rw [Bool.eq_iff_iff, hb]; simp [z]
  · have z : y = 0 := by by_contra c; rw [if_neg c] at hi; scalar_tac
    simp [z]

omit [Hashing 𝒪] in
/-- The inputs `done` have been counted, out of `n`. -/
structure TallyRep (T : serve.Tally) (n : ℕ) (done : List Bytes) : Prop where
  ok : T.ok = true
  left : T.left.val + done.length = n
  wf : Trie.Ok T.inputs
  mem : ∀ y, (Trie.look T.inputs y).isSome ↔ bytesV y ∈ done
  nodup : done.Nodup

theorem tally_spec (hs : E.StRep Ix s k k₁ t) (info : Slice U8) (hc : t.1 (bytesV info.val) < 2 ^ 64) :
    serve.tally E.cx s info ⦃ T => if info.val.length < 65535 then
      TallyRep T (t.1 (bytesV info.val) * E.P.nMain + 1) [] else T.ok = false ⦄ := by
  have h := E.wf
  have hn := h.num.nMain
  have hs' := h.num.small
  unfold serve.tally params.MAX_INPUT_LEN
  simp only [bind_tc_ok]
  split
  · rw [WP.spec_ok, if_neg (by scalar_tac)]
  · step with count_spec as ⟨n, hn'⟩
    rw [hs.cnt] at hn'
    step as ⟨i3, h3⟩
    have e3 : i3.val = E.P.nMain := by rw [h3, ← hn]; simp; scalar_tac
    have : n.val * i3.val ≤ 2 ^ 64 * 1024 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [if_pos (by scalar_tac)]
    exact ⟨rfl, by simp [h5, h4, hn', e3], Trie.ok_empty, by simp [Trie.look_empty], .nil⟩

omit [Hashing 𝒪] in
open Classical in
theorem enter_spec {T n done} (hT : TallyRep T n done) (x : Slice U8) :
    serve.enter T x ⦃ T' => if done.length < n ∧ x.val.length < 65535 ∧ bytesV x.val ∉ done then
      TallyRep T' n (bytesV x.val :: done) else T'.ok = false ⦄ := by
  have hl := hT.left
  unfold serve.enter params.MAX_INPUT_LEN
  rw [if_pos hT.ok]
  split
  · rw [WP.spec_ok, if_neg (by scalar_tac)]
  simp only [bind_tc_ok]
  split
  · rw [WP.spec_ok, if_neg (by scalar_tac)]
  step as ⟨o, ho⟩
  have hm := hT.mem x.val
  rw [← ho] at hm
  cases o with
  | some _ => dsimp only; rw [WP.spec_ok, if_neg (by simp at hm; simp [hm])]
  | none =>
    dsimp only
    step as ⟨i2, h2⟩
    step with to_vec_gen core.clone.CloneU8 (fun _ => rfl) x as ⟨v, hv⟩
    step with Trie.set_spec _ _ _ hT.wf as ⟨r, r1, r2⟩
    rw [if_pos ⟨by scalar_tac, by scalar_tac, by simpa using hm⟩]
    refine ⟨rfl, by simp; scalar_tac, r1, fun y => ?_,
      List.nodup_cons.2 ⟨by simpa using hm, hT.nodup⟩⟩
    rw [r2, hv]
    by_cases c : y = x.val
    · simp [c]
    · rw [if_neg c, hT.mem, List.mem_cons, or_iff_right fun e => c (bytesV_inj' e)]

omit [Hashing 𝒪] in
theorem full_spec (T : serve.Tally) : serve.full T ⦃ b => b = (T.ok && decide (T.left.val = 0)) ⦄ := by
  unfold serve.full
  split
  · rw [WP.spec_ok]; simp [*]; scalar_tac
  · simp [*]

theorem begin_spec {X view} (I : E.ExtLink X view) {key a} (hk : E.KeyRep key ⟨k.kid, k.full⟩)
    (ha : Fp.Rep E.P.p a (∑ b, k₁ b)) :
    serve.begin key a ⦃ s => E.StRep I.Ix s k k₁ (fun _ => 0, fun _ _ => none, []) ⦄ := by
  unfold serve.begin
  rw [WP.spec_ok]
  exact ⟨hk, ha, I.empty, Trie.ok_empty, fun _ _ _ _ => .none, nofun, Trie.ok_empty,
    fun _ => by simp [Trie.look_empty]⟩

theorem hashed_spec {X view} (I : E.ExtLink X view) (hs : E.StRep I.Ix s k k₁ t) (b : Slice U8) (v) :
    serve.hashed E.cx s b v ⦃ s' =>
      E.StRep I.Ix s' k k₁ (t.1, t.2.1, view (bytesV b.val) (blockV v) ++ t.2.2) ⦄ := by
  unfold serve.hashed
  step with I.note _ _ b v hs.index as ⟨r, hr⟩
  exact ⟨hs.key, hs.k1, hr, hs.seenOk, hs.seen, hs.slots, hs.cntOk, hs.cnt⟩

end Sylvanite.Impl
