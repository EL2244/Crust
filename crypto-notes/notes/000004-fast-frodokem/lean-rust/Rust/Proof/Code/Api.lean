import Rust.Proof.Code.Draw
import Rust.Proof.Code.Kem
import Rust.Proof.Code.Error
import Rust.Proof.Math.AtKem

/-! The work that the methods of both modules share. -/

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [o : Outside] [Contracts] {n : Nat}

omit o in
theorem draw_suffices (set : ParamSet) : seed_len (params set) ≤ 112 ∧
    (params set).len_sec / 8 + (params set).len_salt / 8 ≤ 112 := by
  obtain ⟨l, p, e⟩ := set
  cases l <;> cases e <;> simp [params, column, seed_len]

theorem len_draw : Seq.len (draw n).bytes = 112 := by simp [draw]

/-- A private key at `set`, with its seeds. -/
def Holds (set : ParamSet) (key : fastfrodo.frodo.kem.SecretKey) (seed : Option (Seq u8)) : Prop :=
  SecretKey.wf key ∧ vParamSet key.public.set = set ∧ SecretKey.spec_seed key = seed

/-- A public key at `set`. -/
def HoldsPublic (set : ParamSet) (key : fastfrodo.frodo.kem.PublicKey) : Prop :=
  PublicKey.wf key ∧ vParamSet key.set = set

omit o in
theorem Holds.pair {set key seed} (h : Holds set key seed) :
    HoldsPublic set key.public ∧ is_loadable (params set) (skOf key) ∧
    pkOf key.public = (sk_parts (params set) (skOf key)).2.1 ∧
    ∀ s ∈ seed, Seq.len s = seed_len (params set) ∧ keygen (params set) s = (pkOf key.public, skOf key) := by
  obtain ⟨h, rfl, rfl⟩ := h
  obtain ⟨a, b, c, d⟩ := SecretKey.lemma_pair key h
  refine ⟨⟨a, rfl⟩, b, c, fun s hs => ?_⟩
  rw [Option.mem_def.1 hs] at d; exact d

theorem generate_spec (set : fastfrodo.frodo.params.ParamSet) :
    (fastfrodo.frodo.generate set).run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n))
      (fun key => Holds (vParamSet set) key (some (Seq.take (draw n).bytes (seed_len (params (vParamSet set)))))) r ⦄ := by
  unfold fastfrodo.frodo.generate fastfrodo.frodo.generate_from
  simp only [fastfrodo.Tuple.Insts.CoreOpsFunctionFnOnceTupleMut0ArrayU8112ResultTupleOpaqueError.call_once]
  running
  step; step
  step as ⟨x, _, hb⟩
  obtain ⟨a, back⟩ := x
  dsimp only at hb ⊢
  apply WP.spec_bind (draw_spec a)
  rintro ⟨⟨r, a1⟩, _⟩ ⟨hd, hr, rfl⟩
  dsimp only at hd hr ⊢
  have hs := (draw_suffices (vParamSet set)).1
  rcases r with _ | _
  · running
    step as ⟨a2, h2⟩
    step as ⟨s, h3⟩
    step as ⟨i, h4⟩
    have hv : by8 s.val = (draw n).bytes := by rw [h3, Array.val_to_slice, h2, ← hb, hd]
    have hl : s.val.length = 112 := by rw [← len_by8, hv, len_draw]
    step as ⟨x, l1, _, e1, _⟩
    obtain ⟨seed, rest⟩ := x
    dsimp only at l1 e1 ⊢
    step as ⟨f, hf⟩
    step as ⟨key, k1, k2, k3⟩
    refine ⟨hr.1, k1, k2, ?_⟩
    rw [k3, e1, by8_take _ (by omega), hv, h4]
  · simpa [OkIff, map_ok] using hr

theorem load_spec (set : fastfrodo.frodo.params.ParamSet) (bytes : Aeneas.Std.Slice U8) :
    fastfrodo.frodo.load set bytes ⦃ r => OkIff (is_loadable (params (vParamSet set)) (by8 bytes.val))
      (fun key => Holds (vParamSet set) key none ∧ skOf key = by8 bytes.val) r ⦄ := by
  unfold fastfrodo.frodo.load
  step; step
  step as ⟨r, h1, h2⟩
  rcases r with _ | key
  · step; simpa [OkIff] using h1
  · simp only [WP.spec_ok]
    exact ⟨h1.1 rfl, ⟨h2.1, h2.2.1, Option.isNone_iff_eq_none.1 h2.2.2.2⟩, h2.2.2.1⟩

theorem encapsulate_spec (set : fastfrodo.frodo.params.ParamSet) (key : fastfrodo.frodo.kem.PublicKey) (h : HoldsPublic (vParamSet set) key) :
    (fastfrodo.frodo.encapsulate set key).run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n)) (fun (ct, ss) =>
      (by8 ct.val, by8 (held ss)) = encaps_with_coins (vParamSet set) (pkOf key) (draw n).bytes ∧
      ct.val.length = ct_len (params (vParamSet set)) ∧ (held ss).length = (params (vParamSet set)).len_sec / 8) r ⦄ := by
  unfold fastfrodo.frodo.encapsulate fastfrodo.frodo.encapsulate_from
  simp only [fastfrodo.Tuple.Insts.CoreOpsFunctionFnOnceTupleMut0ArrayU8112ResultTupleOpaqueError.call_once]
  obtain ⟨hw, hset⟩ := h
  running
  step; step
  step as ⟨x, _, hb⟩
  obtain ⟨a, back⟩ := x
  dsimp only at hb ⊢
  apply WP.spec_bind (draw_spec a)
  rintro ⟨⟨r, a1⟩, _⟩ ⟨hd, hr, rfl⟩
  dsimp only at hd hr ⊢
  have hs := (draw_suffices (vParamSet set)).2
  have hp : PublicKey.spec_set key = vParamSet set := hset
  rcases r with _ | _
  · running
    step as ⟨a2, h2⟩
    step as ⟨s, h3⟩
    step as ⟨i, h4⟩
    have hv : by8 s.val = (draw n).bytes := by rw [h3, Array.val_to_slice, h2, ← hb, hd]
    have hl : s.val.length = 112 := by rw [← len_by8, hv, len_draw]
    step as ⟨x, l1, l2, e1, e2⟩
    obtain ⟨u, rest⟩ := x
    dsimp only at l1 l2 e1 e2 ⊢
    step as ⟨i1, h5⟩
    step as ⟨x, l3, _, e3, _⟩
    obtain ⟨salt, rest2⟩ := x
    dsimp only at l3 e3 ⊢
    step as ⟨i2, h6⟩
    step as ⟨ct, c1, c2⟩
    step as ⟨ss, s1⟩
    running
    step as ⟨f, hf⟩
    step as ⟨x, b11, b12⟩
    obtain ⟨b1, back1⟩ := x
    dsimp only at b11 b12 ⊢
    step as ⟨x, b21, b22⟩
    obtain ⟨b2, back2⟩ := x
    dsimp only at b21 b22 ⊢
    have q1 : Seq.len (by8 b1.val) = ct_len (params (vParamSet set)) := by rw [b11, c1]; simp [h6]
    have q2 : Seq.len (by8 b2.val) = (params (vParamSet set)).len_sec / 8 := by rw [b21, s1, h4]
    have q3 : Seq.len (by8 u.val) = (params (vParamSet set)).len_sec / 8 := by rw [← h4, ← l1]; simp
    have q4 : Seq.len (by8 salt.val) = (params (vParamSet set)).len_salt / 8 := by rw [← h5, ← l3]; simp
    running
    step with frodo.kem.encaps_spec as ⟨x, r1, r2, r3⟩
    obtain ⟨o1, o2⟩ := x
    dsimp only at r1 r2 r3 ⊢
    have t2 : by8 (held (back2 o2)) = by8 o2.val := (b22 o2 r2).symm
    refine ⟨hr.1, ?_, ?_, ?_⟩
    · rw [b12, t2, r3, hp, e3, by8_take _ (by scalar_tac), e2, by8_drop _ (by omega), e1, by8_take _ (by omega), hv, h4, h5]
      rfl
    · rw [b12, ← len_by8, r1, q1]
    · rw [← len_by8, t2, r2, q2]
  · simpa [OkIff, map_ok] using hr

omit o in
theorem expose_spec (ss : fastfrodo.frodo.SharedSecret) :
    fastfrodo.frodo.SharedSecret.expose ss ⦃ r => r.val = held ss ⦄ :=
  held_spec ss

theorem encapsulate_with_spec {R F : Type} (call : core.ops.function.FnOnce F (Aeneas.Std.Slice U8) R) (set : fastfrodo.frodo.params.ParamSet) (key : fastfrodo.frodo.kem.PublicKey)
    (kdf : F) (post : R → Prop) (h : HoldsPublic (vParamSet set) key)
    (hk : accepted (draw n) → ∀ k : Aeneas.Std.Slice U8, by8 k.val = (encaps_with_coins (vParamSet set) (pkOf key) (draw n).bytes).2 →
      k.val.length = (params (vParamSet set)).len_sec / 8 → call.call_once kdf k ⦃ post ⦄) :
    (fastfrodo.frodo.encapsulate_with call set key kdf).run n ⦃ r m => m = n + 1 ∧ OkIff (accepted (draw n)) (fun (ct, out) =>
      by8 ct.val = (encaps_with_coins (vParamSet set) (pkOf key) (draw n).bytes).1 ∧
      ct.val.length = ct_len (params (vParamSet set)) ∧ post out) r ⦄ := by
  unfold fastfrodo.frodo.encapsulate_with fastfrodo.frodo.show
  running
  step
  apply WP.spec_bind (encapsulate_spec set key h)
  rintro ⟨r, _⟩ ⟨rfl, hr⟩
  running
  rcases r with ⟨ct, ss⟩ | _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
    obtain ⟨a, b, c, d⟩ := hr
    running
    step with expose_spec as ⟨k, hk'⟩
    apply WP.spec_bind (hk a k (by rw [hk', ← b]) (by rw [hk', d]))
    intro t ht
    simp only [WP.spec_ok]
    exact ⟨rfl, a, by rw [← b], c, ht⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, OkIff, map_ok] using hr

theorem decapsulate_spec (set : fastfrodo.frodo.params.ParamSet) (key : fastfrodo.frodo.kem.SecretKey) (c : Aeneas.Std.Slice U8) {seed}
    (h : Holds (vParamSet set) key seed) :
    fastfrodo.frodo.decapsulate set key c ⦃ r => OkIff (c.val.length = ct_len (params (vParamSet set))) (fun ss =>
      by8 (held ss) = decaps (params (vParamSet set)) (by8 c.val) (skOf key) ∧
      (held ss).length = (params (vParamSet set)).len_sec / 8) r ⦄ := by
  unfold fastfrodo.frodo.decapsulate
  obtain ⟨hw, hset, _⟩ := h
  have hp : PublicKey.spec_set (SecretKey.spec_public key) = vParamSet set := hset
  step as ⟨i, h1⟩
  split
  · simp only [WP.spec_ok, OkIff]; scalar_tac
  · have hc : c.val.length = ct_len (params (vParamSet set)) := by scalar_tac
    have hs := (draw_suffices (vParamSet set)).2
    step
    step as ⟨i2, h2⟩
    step as ⟨ss, s1⟩
    step as ⟨f, hf⟩
    step as ⟨b2, back2, b21, b22⟩
    have q1 : Seq.len (by8 c.val) = ct_len (params (vParamSet set)) := by simp [hc]
    have q2 : Seq.len (by8 b2.val) = (params (vParamSet set)).len_sec / 8 := by rw [b21, s1, h2]
    step with frodo.kem.decaps_spec as ⟨o2, r1, r2⟩
    have t2 : by8 (held (back2 o2)) = by8 o2.val := (b22 o2 r1).symm
    refine ⟨hc, ?_, ?_⟩
    · rw [t2, r2, hp]; rfl
    · rw [← len_by8, t2, r1, q2]

theorem decapsulate_with_spec {R F : Type} (call : core.ops.function.FnOnce F (Aeneas.Std.Slice U8) R) (set : fastfrodo.frodo.params.ParamSet) (key : fastfrodo.frodo.kem.SecretKey)
    (c : Aeneas.Std.Slice U8) (kdf : F) (post : R → Prop) {seed} (h : Holds (vParamSet set) key seed)
    (hk : c.val.length = ct_len (params (vParamSet set)) → ∀ k : Aeneas.Std.Slice U8,
      by8 k.val = decaps (params (vParamSet set)) (by8 c.val) (skOf key) →
      k.val.length = (params (vParamSet set)).len_sec / 8 → call.call_once kdf k ⦃ post ⦄) :
    fastfrodo.frodo.decapsulate_with call set key c kdf ⦃ r =>
      OkIff (c.val.length = ct_len (params (vParamSet set))) post r ⦄ := by
  unfold fastfrodo.frodo.decapsulate_with fastfrodo.frodo.show
  step
  apply WP.spec_bind (decapsulate_spec set key c h)
  intro r hr
  rcases r with ss | _
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok]
    obtain ⟨a, b, d⟩ := hr
    step with expose_spec as ⟨k, hk'⟩
    apply WP.spec_bind (hk a k (by rw [hk', b]) (by rw [hk', d]))
    intro t ht
    simp only [WP.spec_ok]
    exact ⟨a, ht⟩
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, OkIff] using hr

end FrodoAsm.Verus.Kem
