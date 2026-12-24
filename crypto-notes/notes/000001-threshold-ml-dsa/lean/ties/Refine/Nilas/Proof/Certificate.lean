import Refine.Nilas.Statement.Verifier
import Refine.Nilas.Proof.Strings

/-! # Identities, vouches and the verifier -/

namespace Refine.Nilas
open Aeneas Aeneas.Std Result ControlFlow Common Rust nilas

variable {O : Oracles} {set : ℕ} {L : Nilas.Committee Bytes}

/-! ## The outside calls -/

theorem ext_verify_spec {X : nilas.Ext} (hX : Runs X O) (s : mldsa.params.Set) (pk ctx m σ : Slice U8) :
    @ext.verify X s pk ctx m σ ⦃ b => b = (decide (ctx.val.length ≤ 255) &&
      O.verify (setNo s) (bytes pk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (bytes σ.val)) ⦄ := by
  unfold ext.verify
  rw [hX.2.2.2.2.2.2.1]
  exact (WP.spec_ok _).2 rfl

theorem ext_stock_spec {X : nilas.Ext} (hX : Runs X O) (pk ctx m σ : Slice U8) :
    @ext.verify_stock X pk ctx m σ ⦃ b => b = (decide (ctx.val.length ≤ 255) &&
      O.verify 0 (bytes pk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val)) (bytes σ.val)) ⦄ := by
  unfold ext.verify_stock
  rw [hX.2.2.2.2.2.2.2]
  exact (WP.spec_ok _).2 rfl

theorem ext_keygen_spec {X : nilas.Ext} (hX : Runs X O) (s : mldsa.params.Set) (seed : Std.Array U8 32#usize) :
    @ext.keygen X s seed ⦃ r =>
      r.map (fun k => (bytes k.1.val, bytes k.2.val)) = O.keygen (setNo s) (Rust.fixed 32 seed.val) ⦄ := by
  unfold ext.keygen
  obtain ⟨r, e, h⟩ := hX.2.2.2.2.1 s seed
  rw [e]
  exact (WP.spec_ok _).2 h

theorem ext_sign_spec {X : nilas.Ext} (hX : Runs X O) (s : mldsa.params.Set) (sk ctx m : Slice U8)
    (rnd : Std.Array U8 32#usize) : @ext.sign X s sk ctx m rnd ⦃ r => r.map (fun σ => bytes σ.val) =
      if ctx.val.length ≤ 255 then O.sign (setNo s) (bytes sk.val) (Nilas.formatted (bytes ctx.val) (bytes m.val))
        (Rust.fixed 32 rnd.val) else none ⦄ := by
  unfold ext.sign
  obtain ⟨r, e, h⟩ := hX.2.2.2.2.2.1 s sk ctx m rnd
  rw [e]
  exact (WP.spec_ok _).2 h

/-- The length of a signature, from the table of parameters. -/
theorem sig_len_spec (s : mldsa.params.Set) : mldsa.params.Set.sig_len s ⦃ r =>
    r.val = match s with | .MlDsa44 => 2420 | .MlDsa65 => 3309 | .MlDsa87 => 4627 ⦄ := by
  unfold mldsa.params.Set.sig_len mldsa.params.Set.params
  cases s <;> simp only [bind_tc_ok] <;> step*

/-- The context of vouches. -/
theorem VOUCH_bytes : bytes suite.VOUCH.val = Nilas.vouchContext := by
  unfold suite.VOUCH
  decide

/-! ## Bytes as numbers -/

theorem vals_bytes (l : List U8) : (bytes l).map Fin.val = nats l := by simp [bytes, nats]

theorem byteList_nats (l : List U8) : byteList (nats l) = bytes l := by
  simp only [byteList, nats, bytes, List.map_map]
  exact List.map_congr_left fun x _ => Fin.ext (Nat.mod_eq_of_lt x.hBounds)

/-! ## What a list holds -/

/-- Piece `j` of pieces of one length, laid end to end. -/
theorem chunk_flatten {α : Type} (n : ℕ) : ∀ (l : List (List α)), (∀ k ∈ l, k.length = n) → ∀ j < l.length,
    (l.flatten.drop (n * j)).take n = l.getD j []
  | [], _, _, h => absurd h (by simp)
  | k :: l, hl, 0, _ => by
    have := hl k (by simp)
    simp [← this]
  | k :: l, hl, j + 1, h => by
    have e := hl k (by simp)
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_append_of_le_length e.symm.le,
      List.drop_of_length_le e.le, List.nil_append, chunk_flatten n l (fun x hx => hl x (by simp [hx])) j (by simpa using h)]
    simp

theorem ListHolds.pk_len {v : list.List} (h : ListHolds O set L v) : pkLen v.set = if set = 65 then 1952 else 2592 := by
  obtain ⟨-, hs, he, -⟩ := h
  rcases hs with rfl | rfl <;> cases hv : v.set <;> simp_all [setNo, setNum, pkLen]

theorem ListHolds.length {v : list.List} (h : ListHolds O set L v) :
    v.bytes.val.length = 11 + v.n.val * pkLen v.set := by
  have hp := h.pk_len
  obtain ⟨ho, -, -, hb, hk, -, hn, -⟩ := h
  have e := congrArg List.length hb
  rw [bytes_length, encodeList] at e
  simp only [List.length_append, le_len, List.length_flatten] at e
  rw [e, hn, hp, List.map_congr_left hk, List.map_const', List.sum_replicate, ho.2.2.2.2, smul_eq_mul]

/-- The length of a vouch under the list's parameter set. -/
theorem ListHolds.sig_len {v : list.List} (h : ListHolds O set L v) :
    mldsa.params.Set.sig_len v.set ⦃ r => r.val = sigLen set ⦄ := by
  obtain ⟨-, hs, he, -⟩ := h
  refine WP.spec_mono (sig_len_spec v.set) fun r hr => ?_
  rcases hs with rfl | rfl <;> cases hv : v.set <;> simp_all [setNo, setNum, sigLen]

/-- List::key gives the committee's key of the party, and no bytes for a number outside the committee. -/
theorem ListHolds.key {v : list.List} (h : ListHolds O set L v) (p : U8) : list.List.key v p ⦃ r =>
    bytes r.val = if 1 ≤ p.val ∧ p.val ≤ L.n then L.keys.getD (p.val - 1) [] else [] ⦄ := by
  have hp := h.pk_len
  refine WP.spec_mono (key_spec v p h.length) fun r hr => ?_
  obtain ⟨ho, -, -, hb, hk, -, hn, -⟩ := h
  rw [hr, hn]
  split
  · rename_i c
    rw [hb, encodeList, ← List.drop_drop, List.drop_left' (by simp),
      chunk_flatten _ _ (fun k hk' => (hk k hk').trans hp.symm) _ (by rw [ho.2.2.2.2]; omega)]
  · rfl

theorem ListHolds.distinct {v : list.List} (h : ListHolds O set L v) :
    list.List.distinct v ⦃ b => b = true ↔ L.keys.Nodup ⦄ := by
  have hp := h.pk_len
  refine WP.spec_mono (distinct_spec v h.length) fun b hr => ?_
  obtain ⟨ho, -, -, hb, hk, -, hn, -⟩ := h
  rw [hr, hn, ← ho.2.2.2.2]
  refine iff_of_eq (congrArg _ (List.ext_getElem (by simp) fun j h1 h2 => ?_))
  rw [List.getElem_map, List.getElem_range, hb, encodeList, ← List.drop_drop, List.drop_left' (by simp),
    chunk_flatten _ _ (fun k hk' => (hk k hk').trans hp.symm) _ h2, List.getD_eq_getElem _ _ h2]

/-! ## certificate.rs -/

@[step] theorem from_seed_spec {X : nilas.Ext} (hX : Runs X O) (s : mldsa.params.Set) (seed : Std.Array U8 32#usize) :
    @certificate.Identity.from_seed X s seed ⦃ r => r.map (fun i => (bytes i.public.val, bytes i.secret.val)) =
      O.keygen (setNo s) (Rust.fixed 32 seed.val) ∧ ∀ i ∈ r, i.set = s ⦄ := by
  unfold certificate.Identity.from_seed
  have := ext_keygen_spec hX s seed
  step as ⟨o, ho⟩
  rcases o with _ | ⟨a, b⟩
  · exact (WP.spec_ok _).2 ⟨ho, by simp⟩
  · exact (WP.spec_ok _).2 ⟨ho, by simp⟩

@[step] theorem public_key_spec (i : certificate.Identity) :
    certificate.Identity.public_key i ⦃ p => bytes p.val = bytes i.public.val ⦄ := by
  unfold certificate.Identity.public_key
  exact (WP.spec_ok _).2 (by rw [deref_val])

@[step] theorem identity_sign_any_spec {X : nilas.Ext} (hX : Runs X O) (i : certificate.Identity) (ctx M : Slice U8)
    (rnd : Std.Array U8 32#usize) : @certificate.Identity.sign_any X i ctx M rnd ⦃ r =>
      match (if ctx.val.length ≤ 255 then O.sign (setNo i.set) (bytes i.secret.val)
          (Nilas.formatted (bytes ctx.val) (bytes M.val)) (Rust.fixed 32 rnd.val) else none), r with
      | some σ, .Ok v => bytes v.val = σ
      | none, .Err k => k = .Identity
      | _, _ => False ⦄ := by
  unfold certificate.Identity.sign_any
  have := ext_sign_spec hX i.set (alloc.vec.Vec.deref i.secret) ctx M rnd
  dsimp only
  step as ⟨o, ho⟩
  rw [deref_val] at ho
  rw [← ho]
  rcases o with _ | σ
  · exact (WP.spec_ok _).2 rfl
  · exact (WP.spec_ok _).2 rfl

theorem identity_sign_eq (X : nilas.Ext) (i : certificate.Identity) (ctx M : Slice U8) (rnd : Std.Array U8 32#usize) :
    @certificate.Identity.sign X i ctx M rnd =
      if bytes ctx.val = label "nilas/vouch" ∨ bytes ctx.val = label "nilas-87/vouch" then ok (.Err .Identity)
      else @certificate.Identity.sign_any X i ctx M rnd := by
  have whole {n} (a : Std.Array U8 n) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = ok a.to_slice := rfl
  have e65 : label "nilas/vouch" = bytes suite.VOUCH.to_slice.val := by unfold suite.VOUCH; decide
  have e87 : label "nilas-87/vouch" = bytes suite.OTHER_VOUCH.to_slice.val := by unfold suite.OTHER_VOUCH; decide
  unfold certificate.Identity.sign
  simp only [whole, slice_eq, bind_tc_ok, e65, e87, bytes_inj, decide_eq_true_eq]
  by_cases c₁ : ctx.val = suite.VOUCH.to_slice.val <;> by_cases c₂ : ctx.val = suite.OTHER_VOUCH.to_slice.val <;>
    simp only [c₁, c₂, if_true, if_false, or_true, true_or, or_self, ite_self]

theorem identity_sign_spec {X : nilas.Ext} (hX : Runs X O) (i : certificate.Identity) (ctx M : Slice U8)
    (rnd : Std.Array U8 32#usize)
    (free : ¬ (bytes ctx.val = label "nilas/vouch" ∨ bytes ctx.val = label "nilas-87/vouch")) :
    @certificate.Identity.sign X i ctx M rnd ⦃ r =>
      match (if ctx.val.length ≤ 255 then O.sign (setNo i.set) (bytes i.secret.val)
          (Nilas.formatted (bytes ctx.val) (bytes M.val)) (Rust.fixed 32 rnd.val) else none), r with
      | some σ, .Ok v => bytes v.val = σ
      | none, .Err k => k = .Identity
      | _, _ => False ⦄ := by
  rw [identity_sign_eq, if_neg free]
  exact identity_sign_any_spec hX i ctx M rnd

/-- The place after the terms that begin at place `a`. -/
def termsEnd (c : Bytes) (a : ℕ) : ℕ := a + 17 + (c.getD (a + 16) 0).val
/-- The terms that begin at place `a`. -/
def termsAt (c : Bytes) (a : ℕ) : Nilas.Terms :=
  ⟨number ((c.drop a).take 8), number ((c.drop (a + 8)).take 8), (c.drop (a + 17)).take (termsEnd c a - (a + 17))⟩

/-- Terms::decode, field by field. -/
theorem decode_fields_spec (x : Slice U8) (a : Usize) (h : x.val.length + 256 ≤ Usize.max) :
    certificate.Terms.decode x a ⦃ r => if x.val.length < termsEnd (bytes x.val) a.val then r = .Err .Malformed
      else ∃ τ e, r = .Ok (τ, e) ∧ e.val = termsEnd (bytes x.val) a.val ∧ terms τ = termsAt (bytes x.val) a.val ∧
        e.val = a.val + 17 + τ.note.val.length ∧ τ.note.val.length ≤ 255 ⦄ := by
  have h0 : a.val + 17 ≤ termsEnd (bytes x.val) a.val := Nat.le_add_right _ _
  unfold certificate.Terms.decode
  dsimp only
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  step as ⟨i2, h2⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  have ha : a.val + 17 ≤ x.val.length := by scalar_tac
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have e6 : i6.val = i5.val := by rw [h6]; simp
  have e5 : termsEnd (bytes x.val) a.val = a.val + 17 + i5.val := by
    rw [termsEnd, bytes_getD (by omega), h5]; simp [h4]
  have b5 : i5.val < 2 ^ 8 := i5.hBounds
  step as ⟨e, he⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  have hx : e.val ≤ x.val.length := by scalar_tac
  step as ⟨i8, h8⟩
  step as ⟨s, hs, ls⟩
  step as ⟨note, hn⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  have ln : note.val.length = i5.val := by rw [hn]; scalar_tac
  rw [if_neg (by omega)]
  refine ⟨_, _, rfl, by omega, ?_, by dsimp only; omega, by dsimp only; omega⟩
  rw [terms, termsAt]
  dsimp only
  rw [h9, h11, h10, hn, hs, bytes_slice, h8, e5, show e.val = a.val + 17 + i5.val by omega]

/-- Vouch `j` fails under the key of signer `j`. -/
def vouchFails (O : Oracles) (set : ℕ) (L : Nilas.Committee Bytes) (ctx S m vs : List U8) (j : ℕ) : Bool :=
  !(decide (ctx.length ≤ 255) && O.verify set (if 1 ≤ (nats S)[j]! ∧ (nats S)[j]! ≤ L.n then
    L.keys.getD ((nats S)[j]! - 1) [] else []) (Nilas.formatted (bytes ctx) (bytes m))
    (((bytes vs).drop (sigLen set * j)).take (sigLen set)))

@[step] theorem false_vouch_spec {X : nilas.Ext} (hX : Runs X O) (ctx : Slice U8) (v : list.List) (S m vs : Slice U8)
    (h : ListHolds O set L v) : @certificate.false_vouch X ctx v S m vs ⦃ r =>
      if 255 < S.val.length ∨ vs.val.length ≠ sigLen set * S.val.length then r.map (·.val) = some 0
      else r.map (·.val) = (List.range S.val.length).find? (vouchFails O set L ctx.val S.val m.val vs.val) ⦄ := by
  have hl := h.sig_len
  have hb : sigLen set ≤ 4627 := by unfold sigLen; split <;> omega
  unfold certificate.false_vouch
  step as ⟨len, hlen⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (.inl (by scalar_tac))]; rfl)
  have hS : S.val.length ≤ 255 := by scalar_tac
  have hm : sigLen set * S.val.length ≤ 4627 * 255 := Nat.mul_le_mul hb hS
  step as ⟨n, hn⟩
  split
  · exact (WP.spec_ok _).2 (by rw [if_pos (.inr (by rw [← hlen]; scalar_tac))]; rfl)
  have hv : vs.val.length = sigLen set * S.val.length := by rw [← hlen]; scalar_tac
  simp only [if_neg (show ¬ (255 < S.val.length ∨ vs.val.length ≠ sigLen set * S.val.length) by omega)]
  unfold certificate.false_vouch_loop
  refine Rust.index_loop _ (fun k (b : Option Usize) =>
    b.map (·.val) = (List.range k).find? (vouchFails O set L ctx.val S.val m.val vs.val)) _ 0#usize S.len none (by simp)
    (by simp) ?_ ?_
  · intro j it it' b h1 hn' hb'
    have hj : j.val < S.val.length := by simpa using h1
    unfold certificate.false_vouch_loop.body
    dsimp only
    simp only [hn', bind_tc_ok]
    rw [List.range_succ, List.find?_append, ← hb']
    rcases b with _ | b
    · have hk := h.key
      have hle : sigLen set * (j.val + 1) ≤ sigLen set * S.val.length := Nat.mul_le_mul_left _ hj
      have hle' : sigLen set * j.val ≤ sigLen set * (j.val + 1) := Nat.mul_le_mul_left _ (by omega)
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      step as ⟨p, hp⟩
      step with hk as ⟨key, hkey⟩
      step as ⟨a, ha⟩
      step as ⟨j1, hj1⟩
      step as ⟨e, he⟩
      rw [hlen] at ha; rw [hlen, hj1] at he
      step as ⟨σ, hσ, _⟩
      have hver := ext_verify_spec hX v.set key ctx m σ
      step with hver as ⟨ok1, hok⟩
      have e1 : (nats S.val)[j.val]! = p.val := by rw [nats_get _ _ hj, hp]
      have e2 : vouchFails O set L ctx.val S.val m.val vs.val j.val = !ok1 := by
        rw [vouchFails, e1, ← hkey, hok, h.2.2.1, hσ, bytes_slice, ha, he, Nat.mul_succ, Nat.add_sub_cancel_left]
      split
      · rename_i c
        exact (WP.spec_ok _).2 ⟨_, rfl, by simp [e2, c]⟩
      · rename_i c
        exact (WP.spec_ok _).2 ⟨_, rfl, by simp [e2, c]⟩
    · simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
      exact (WP.spec_ok _).2 ⟨_, rfl, by simp⟩
  · intro it it' b hn' hb'
    unfold certificate.false_vouch_loop.body
    dsimp only
    simp only [hn', bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨b, rfl, by simpa using hb'⟩

open Classical in
/-- The tests of check once the signer set, the key and the terms that end at place `e` are read. -/
def CheckTail (O : Oracles) (set : ℕ) (L : Nilas.Committee Bytes) (v : list.List) (x S pk : List U8)
    (τ : certificate.Terms) (e : ℕ) (res : core.result.Result certificate.Certified Abort) : Prop :=
  if x.length ≠ e + L.t * sigLen set then res = .Err .Malformed
  else if ¬ Rising L.n (nats S) then res = .Err .SignerSet
  else if ¬ (τ.not_before.val ≤ τ.not_after.val ∧ τ.not_after.val ≤ L.last ∧ τ.note.val.length ≤ 255) then res = .Err .Terms
  else if ∃ j < L.t, O.verify set (L.keys.getD ((nats S).getD j 0 - 1) []) (Nilas.formatted Nilas.vouchContext
      (bytes v.hash.val ++ Nilas.le 1 L.t ++ bytes S ++ bytes pk ++ (terms τ).bytes))
      (((bytes x).drop (e + sigLen set * j)).take (sigLen set)) = false then res = .Err .Vouch
  else ∃ k, res = .Ok k ∧ k.list = v.hash ∧ nats k.signers.val = nats S ∧ bytes k.pk.val = bytes pk ∧ terms k.terms = terms τ

open Classical in
/-- All tests of check, with the terms at place `a`. -/
def CheckPost (O : Oracles) (set : ℕ) (L : Nilas.Committee Bytes) (v : list.List) (x : List U8) (a : ℕ)
    (res : core.result.Result certificate.Certified Abort) : Prop :=
  if x.length < a ∨ ((bytes x).getD 0 0).val ≠ L.t then res = .Err .Malformed
  else if x.length < termsEnd (bytes x) a then res = .Err .Malformed
  else ∃ S pk τ, ((bytes x).drop 1).take L.t = bytes S ∧ ((bytes x).drop (1 + L.t)).take 1952 = bytes pk ∧
    termsAt (bytes x) a = terms τ ∧ CheckTail O set L v x S pk τ (termsEnd (bytes x) a) res

set_option maxHeartbeats 800000 in
theorem check_spec {X : nilas.Ext} (hX : Runs X O) (v : list.List) (x : Slice U8) (h : ListHolds O set L v)
    (hm : x.val.length + 256 ≤ Usize.max) (A : ℕ) (hA' : A = 1 + L.t + 1952) :
    @certificate.check X v x ⦃ res => if L.keys.Nodup then CheckPost O set L v x.val A res else res = .Err .Malformed ⦄ := by
  have hT : v.t.val = L.t := h.2.2.2.2.2.1
  have hN : v.n.val = L.n := h.2.2.2.2.2.2.1
  have hA : v.not_after.val = L.last := h.2.2.2.2.2.2.2.1
  have ht : L.t ≤ 128 := h.1.2.1.trans h.1.2.2.1
  have hP : suite.PK_LEN.val = 1952 := by unfold suite.PK_LEN; rfl
  have hl := h.sig_len
  have hb : sigLen set ≤ 4627 := by unfold sigLen; split <;> omega
  have hm' : L.t * sigLen set ≤ 128 * 4627 := Nat.mul_le_mul ht hb
  unfold certificate.check
  apply WP.spec_bind h.distinct
  intro b₀ h₀
  split
  swap
  · next c => exact (WP.spec_ok _).2 (by rw [if_neg fun d => c (h₀.2 d)])
  simp only [if_pos (h₀.1 ‹_›)]
  clear h₀
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · exact (WP.spec_ok _).2 (by rw [CheckPost, if_pos (.inl (by scalar_tac))])
  have hx : A ≤ x.val.length := by scalar_tac
  step as ⟨b0, hb0⟩
  step as ⟨n0, hn0⟩
  have e0 : ((bytes x.val).getD 0 0).val = n0.val := by rw [bytes_getD (by omega), hn0, hb0]; simp
  split
  · exact (WP.spec_ok _).2 (by rw [CheckPost, if_pos (.inr (by rw [e0]; scalar_tac))])
  have c1 : ¬ (x.val.length < A ∨ ((bytes x.val).getD 0 0).val ≠ L.t) := by rw [e0]; scalar_tac
  step as ⟨i5, h5⟩
  step as ⟨S, hS, lS⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨pk, hpk, lpk⟩
  step as ⟨i9, h9⟩
  step as ⟨a, ha⟩
  have ea : a.val = A := by omega
  have hd := decode_fields_spec x a hm
  step with hd as ⟨r, hr⟩
  clear hd
  rw [ea] at hr
  by_cases c2 : x.val.length < termsEnd (bytes x.val) A
  · rw [if_pos c2] at hr
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 (by rw [CheckPost, if_neg c1, if_pos c2]; rfl)
  rw [if_neg c2] at hr
  obtain ⟨τ, e, rfl, he, hτ, he', hn⟩ := hr
  have eS : ((bytes x.val).drop 1).take L.t = bytes S.val := by
    rw [hS, bytes_slice, h5, hT, Nat.add_sub_cancel_left]
  have epk : ((bytes x.val).drop (1 + L.t)).take 1952 = bytes pk.val := by
    rw [hpk, bytes_slice, h8, h7, h6, hP, hT, Nat.add_sub_cancel_left]
  have lS' : S.val.length = L.t := lS.trans (by rw [h5, hT]; exact Nat.add_sub_cancel_left ..)
  have lpk' : pk.val.length = 1952 := lpk.trans (by rw [h8, h7, h6, hP]; exact Nat.add_sub_cancel_left ..)
  refine WP.spec_mono (show _ ⦃ res => CheckTail O set L v x.val S.val pk.val τ e.val res ⦄ from ?_) fun res hres => by
    rw [CheckPost, if_neg c1, if_neg c2, ← he]
    exact ⟨_, _, τ, eS, epk, hτ.symm, hres⟩
  rw [← he] at c2
  clear eS epk hτ c1 he e0 hS hpk lS lpk
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step as ⟨n, hn'⟩
  step as ⟨tn, htn⟩
  step as ⟨tot, htot⟩
  rw [hn', hT] at htn
  split
  · exact (WP.spec_ok _).2 (by rw [CheckTail, if_pos (by scalar_tac)])
  have hlen : x.val.length = e.val + L.t * sigLen set := by scalar_tac
  step as ⟨b, hb1⟩
  rw [hN] at hb1
  split
  swap
  · rename_i c
    exact (WP.spec_ok _).2 (by rw [CheckTail, if_neg (not_not.2 hlen), if_pos fun r => c (hb1.2 r)])
  rename_i c
  have hR := hb1.1 c
  step as ⟨b', hb2⟩
  rw [hA] at hb2
  split
  swap
  · rename_i c
    exact (WP.spec_ok _).2 (by rw [CheckTail, if_neg (not_not.2 hlen), if_neg (not_not.2 hR), if_pos fun r => c (hb2.2 r)])
  rename_i c'
  have hF := hb2.1 c'
  step as ⟨m, hm1⟩
  step as ⟨ctx, hctx⟩
  step as ⟨vs, hvs, lvs⟩
  have hf := false_vouch_spec hX ctx v S (alloc.vec.Vec.deref m) vs h
  step with hf as ⟨o, ho⟩
  have lvs' : vs.val.length = sigLen set * S.val.length := by rw [lS', Nat.mul_comm]; scalar_tac
  rw [if_neg (by omega), lS', deref_val] at ho
  have hc : bytes ctx.val = Nilas.vouchContext := by rw [hctx, ← VOUCH_bytes]; simp
  have lc : ctx.val.length ≤ 255 := by rw [hctx]; simp
  have key : ∀ j < L.t, vouchFails O set L ctx.val S.val m.val vs.val j = true ↔
      O.verify set (L.keys.getD ((nats S.val).getD j 0 - 1) []) (Nilas.formatted Nilas.vouchContext
        (bytes v.hash.val ++ Nilas.le 1 L.t ++ bytes S.val ++ bytes pk.val ++ (terms τ).bytes))
        (((bytes x.val).drop (e.val + sigLen set * j)).take (sigLen set)) = false := by
    intro j hj
    have hj' : j < (nats S.val).length := by rw [nats_length, lS']; exact hj
    have g1 : (nats S.val)[j]! = (nats S.val)[j] := getElem!_pos (nats S.val) j hj'
    have g2 : (nats S.val).getD j 0 = (nats S.val)[j] := List.getD_eq_getElem _ _ hj'
    rw [vouchFails, g1, g2, if_pos (hR.2 _ (List.getElem_mem hj')), hc, hm1, lS', hvs, bytes_drop, List.drop_drop]
    simp [lc]
  rcases o with _ | o
  · have hall := List.find?_eq_none.1 ho.symm
    step as ⟨S', hS'⟩
    step as ⟨pk', hpk'⟩
    rw [CheckTail, if_neg (not_not.2 hlen), if_neg (not_not.2 hR), if_neg (not_not.2 hF),
      if_neg fun ⟨j, hj, hv⟩ => hall j (List.mem_range.2 hj) ((key j hj).2 hv)]
    exact ⟨_, rfl, rfl, by rw [hS'], by rw [hpk'], rfl⟩
  · have h1' := List.find?_some ho.symm
    have h2' := List.mem_range.1 (List.mem_of_find?_eq_some ho.symm)
    refine (WP.spec_ok _).2 ?_
    rw [CheckTail, if_neg (not_not.2 hlen), if_neg (not_not.2 hR), if_neg (not_not.2 hF),
      if_pos ⟨_, h2', (key _ h2').1 h1'⟩]

theorem checks (O : Oracles) (set : ℕ) (L : Nilas.Committee Bytes) : Checks O set L := by
  intro X v x hX h hm
  refine WP.spec_mono (check_spec hX v x h hm _ rfl) fun res hres => ?_
  by_cases nd : L.keys.Nodup
  swap
  · rw [if_neg nd] at hres; rw [if_pos nd]; exact hres
  rw [if_neg (not_not.2 nd)]
  simp only [bytes_length x.val]
  rw [if_pos nd, CheckPost] at hres
  by_cases c1 : x.val.length < 1 + L.t + 1952 ∨ ((bytes x.val).getD 0 0).val ≠ L.t
  · rw [if_pos c1] at hres ⊢; exact hres
  rw [if_neg c1] at hres ⊢
  have eE : 1 + L.t + 1952 + 17 + ((bytes x.val).getD (1 + L.t + 1952 + 16) 0).val =
    termsEnd (bytes x.val) (1 + L.t + 1952) := rfl
  rw [eE]
  by_cases c2 : x.val.length < termsEnd (bytes x.val) (1 + L.t + 1952)
  · rw [if_pos c2] at hres ⊢; exact hres
  rw [if_neg c2] at hres ⊢
  refine hres.elim fun S hres => hres.elim fun pk hres => hres.elim fun τ ⟨eS, epk, hτ, hres⟩ => ?_
  rw [termsAt, show 1 + L.t + 1952 + 8 = 1 + L.t + 1960 by omega,
    show 1 + L.t + 1952 + 17 = 1 + L.t + 1969 by omega] at hτ
  have e4 : (⟨τ.not_before.val, τ.not_after.val, bytes τ.note.val⟩ : Nilas.Terms) = terms τ := rfl
  have ⟨e1, e2, e3⟩ := Nilas.Terms.mk.inj (hτ.trans e4.symm)
  rw [e1, e2, e3, e4, eS, epk, vals_bytes, byteList_nats, bytes_length τ.note.val, ofFn_fixed 64 v.hash.val (by simp)]
  exact hres

theorem verifiesSignature (O : Oracles) : VerifiesSignature O := by
  intro X k now ctx M σ hX
  unfold certificate.Certified.verify
  step as ⟨b, hb⟩
  split
  · rename_i c
    refine WP.spec_mono (ext_stock_spec hX _ ctx M σ) fun r hr => ?_
    rw [hr, deref_val]
    simp [hb.1 c]
  · rename_i c
    exact (WP.spec_ok _).2 ⟨by simp, fun h => absurd (hb.2 (by tauto)) c⟩

theorem identities (O : Oracles) (set : ℕ) (L : Nilas.Committee Bytes) : Identities O set L :=
  ⟨fun _ s seed hX => from_seed_spec hX s seed, public_key_spec, fun _ i ctx M rnd hX => identity_sign_any_spec hX i ctx M rnd,
    identity_sign_eq, fun _ ctx v S m vs hX h => false_vouch_spec hX ctx v S m vs h⟩

end Refine.Nilas
