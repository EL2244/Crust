import Sylvanite.Proof.Impl.ApiCommon
import Sylvanite.Proof.Impl.ProtoBlind
import Sylvanite.Proof.Impl.ProtoErr
/-! The client's side of the API, and evaluation-only keys. -/
open Aeneas Aeneas.Std sylvanite_core Result
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api

/-- What the proofs about the API use of a suite's context. -/
structure Ready (cx : params_ctx.Ctx) : Prop where
  suite : suites.suite cx.s.id = .ok (some cx.s)
  new : params_ctx.Ctx.new cx.s = .ok cx
  total : NoPanic cx
  kinds : ErrorKinds cx

variable {cx : params_ctx.Ctx} {n : Sizes}

@[simp] theorem via_ok {α β} (a : α) (f : α → Out β) : via (.ok (.Ok a)) f = f a := by simp [via]
@[simp] theorem via_err {α β} (e) (f : α → Out β) : via (.ok (.Err e)) f = bad (err e) := by
  simp [via, bad]

theorem Ready.context (R : Ready cx) : api.context cx.s.id = .ok (some cx) := by
  simp [api.context, R.suite, R.new]

theorem Ready.context_for_key (R : Ready cx) (L : Lengths cx n) (len : Usize) :
    api.context_for_key cx.s.id len =
      .ok (if n.minPk ≤ len.val ∧ len.val ≤ n.maxPk then some cx else none) := by
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists L.minPk
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists L.maxPk
  simp only [api.context_for_key, R.suite, R.new, ea, eb, bind_tc_ok]
  split_ifs <;> first | rfl | scalar_tac

theorem expect_eq (key r) : api.PublicKey.expect ⟨cx, key⟩ r = named cx r key := by
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists (make_ref_spec cx.s.id key.kid)
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (same_bytes_spec a.to_slice r.to_slice)
  have : b = true ↔ IsRef r cx.s.id key.kid := by
    rw [hb, Slice.eq_iff]
    simp only [Array.val_to_slice]
    exact ⟨fun e => by rwa [IsRef, ← e], fun h => by rw [ha.unique h]⟩
  simp only [api.PublicKey.expect, api.PublicKey.key_ref, ea, eb, lift, bind_tc_ok, named]
  by_cases h : b = true
  · rw [if_pos h, if_pos (this.1 h)]; rfl
  · rw [if_neg h, if_neg (mt this.2 h)]; rfl

theorem validate_any_eq (R : Ready cx) (L : Lengths cx n) (pk : Str) :
    api.PublicKey.validate_any cx.s.id pk = via (keygen.validate cx pk) fun key => good ⟨cx, key⟩ := by
  obtain ⟨r, e⟩ := R.total.validate pk
  simp only [api.PublicKey.validate_any, R.context_for_key L, bind_tc_ok, e, Slice.len_val]
  cases r with
  | Ok key => rw [if_pos (L.validate pk key e)]; simp [e, good]
  | Err x =>
    obtain rfl := R.kinds.validate pk x e
    split_ifs <;> simp [e, bad, err, widen_eq]

theorem evaluate_spec (ek x info r) : server.evaluate cx ek info x = .ok r →
    api.evaluate cx ek x info ⦃ r' => match r with
      | .Ok d => ∃ b, r' = .Ok b ∧ Same b d
      | .Err e => r' = .Err (err e) ⦄ := by
  intro e
  unfold api.evaluate
  cases r with
  | Err _ => simp [e, widen_eq]
  | Ok d =>
    simp only [e, bind_tc_ok]
    step with to_bytes_spec as ⟨b, hb⟩
    exact ⟨b, rfl, hb⟩

theorem inputs_refused (key xs info d)
    (_ : Loaded cx key) (h : xs.length ≠ cx.s.n_main.val ∨ ∃ x ∈ xs.val, 65535 ≤ x.length) :
    client.blind cx key info xs d = .ok (.Err .InvalidInput) := by
  unfold client.blind
  simp only [refuse_eq]
  split
  · rfl
  obtain ⟨x, hx, hl⟩ := h.resolve_left (by scalar_tac)
  obtain ⟨b, eb, hb⟩ := WP.spec_imp_exists (Blind.all_short_spec xs.deref)
  rw [eb, bind_tc_ok, if_neg fun a => absurd (hb.1 a x (by rwa [deref_val])) (by simpa using hl)]

theorem client_of {P} {C : Consts P} (W : Ctx.WF cx C) (R : Ready cx) (L : Lengths cx n) :
    Client cx n where
  inputsOk key count longest := by
    have : params.MAX_INPUT_LEN.val = 65535 := by unfold params.MAX_INPUT_LEN; rfl
    unfold api.PublicKey.inputs_ok
    split <;> simp only [WP.spec_ok, decide_eq_true_eq] <;> scalar_tac
  inputsRefused := inputs_refused
  validateAny := validate_any_eq R L
  validate pk r := by
    obtain ⟨x, e1, hx⟩ := WP.spec_imp_exists (Array.index_usize_spec r 0#usize (by simp))
    obtain ⟨o, e⟩ := R.total.validate pk
    simp only [api.PublicKey.validate, e1, validate_any_eq R L, e, bind_tc_ok]
    cases o with
    | Err y => obtain rfl := R.kinds.validate pk y e; simp [bad, err]
    | Ok key =>
      simp only [via_ok, good, bind_tc_ok, expect_eq]
      split
      · rename_i c
        rw [named, if_neg]; · rfl
        intro h
        have := congrArg (·[0]?) h
        simp only [bytesV, List.getElem?_map, List.getElem?_cons_zero,
          List.getElem?_eq_getElem (show 0 < r.val.length by simp), Option.map_some, Option.some.injEq] at this
        exact absurd (hx.trans (U8.bv_eq_imp_eq _ _ this)) (by simpa using c)
      · rfl
  fromShort b r := by
    obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists L.short
    obtain ⟨o, e⟩ := R.total.loadShort b
    simp only [api.PublicKey.from_short, R.suite, R.new, ea, e, bind_tc_ok]
    cases o with
    | Err y => obtain rfl := R.kinds.loadShort b y e; simp [bad, err, widen_eq]
    | Ok key =>
      have := L.loadShort b key e
      rw [if_neg (by scalar_tac)]; simp [expect_eq]
  shorten pk := by
    obtain ⟨o, e⟩ := R.total.shorten pk
    simp only [api.PublicKey.shorten, R.context_for_key L, bind_tc_ok, Slice.len_val]
    split_ifs
    · cases o <;> simp [e, good, bad, widen_eq]
    · rfl
  keyRef key := make_ref_spec _ _
  blind key xs info rnd d h := by
    simp only [api.PublicKey.blind, from_bytes_eq h, bind_tc_ok, via]
    congr 1; funext r
    rcases r with ⟨_, _⟩ | _ <;> simp [good, widen_eq]
  finalize key := finalize_fresh ⟨cx, key⟩

theorem evaluator_load_eq (R : Ready cx) (b) :
    api.Evaluator.load cx.s.id b = via (server.load_ek cx b) fun ek => good ⟨cx, ek⟩ := by
  obtain ⟨o, e⟩ := R.total.loadEk b
  cases o <;> simp [api.Evaluator.load, R.context, e, good, bad, widen_eq]

end Sylvanite.Impl.Api
