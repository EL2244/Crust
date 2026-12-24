import Rust.Challenge
import Rust.Proof.Steps

/-!
# What sequences of calls give

Each theorem takes claims of `Challenge.lean` as hypotheses, so it fails if a claim says less.
-/

open Aeneas Aeneas.Std Result fastfrodo fastfrodo.frodo FrodoRust

namespace FrodoAsm.Verus.Kem.Client

section
variable {α ε : Type} {c : Prop} {post : α → Prop} {m : Result (core.result.Result α ε)}

theorem ok_of (h : m ⦃ r => OkIff c post r ⦄) (hc : c) : ∃ x, m = ok (.Ok x) ∧ post x := by
  obtain ⟨r, e, p⟩ := WP.spec_imp_exists h
  cases r with
  | Ok x => exact ⟨x, e, p.2⟩
  | Err _ => exact absurd hc p

theorem err_of (h : m ⦃ r => OkIff c post r ⦄) (hc : ¬c) : ∃ e, m = ok (.Err e) := by
  obtain ⟨r, e, p⟩ := WP.spec_imp_exists h
  cases r with
  | Ok x => exact absurd p.1 hc
  | Err x => exact ⟨x, e⟩

theorem ok_once {m : Result (core.result.Result α ε × Nat)} {n} (h : m ⦃ r k => k = n + 1 ∧ OkIff c post r ⦄) (hc : c) :
    ∃ x, m = ok (.Ok x, n + 1) ∧ post x := by
  obtain ⟨⟨r, _⟩, e, rfl, p⟩ := WP.spec_imp_exists h
  cases r with
  | Ok x => exact ⟨x, e, p.2⟩
  | Err _ => exact absurd hc p

theorem err_once {m : Result (core.result.Result α ε × Nat)} {n} (h : m ⦃ r k => k = n + 1 ∧ OkIff c post r ⦄) (hc : ¬c) :
    ∃ e, m = ok (.Err e, n + 1) := by
  obtain ⟨⟨r, _⟩, e, rfl, p⟩ := WP.spec_imp_exists h
  cases r with
  | Ok x => exact absurd p.1 hc
  | Err x => exact ⟨x, e⟩

theorem of_ok {m : Result α} {x} (h : WP.spec m post) (e : m = ok x) : post x := by
  rwa [e, WP.spec_ok] at h

end

/-- A closure that returns its argument, and panics on another length than `n`. -/
def sized (n : Nat) : core.ops.function.FnOnce Unit (Aeneas.Std.Slice U8) (Aeneas.Std.Slice U8) :=
  ⟨fun _ k => if k.val.length = n then ok k else fail .panic⟩

theorem sized_ok {n : Nat} {k : Aeneas.Std.Slice U8} (h : k.val.length = n) :
    (sized n).call_once () k ⦃ _ => True ⦄ := by
  simp [sized, h]

/-- A closure that panics. -/
def never : core.ops.function.FnOnce Unit (Aeneas.Std.Slice U8) Unit := ⟨fun _ _ => fail .panic⟩

variable [Unspecified]

theorem cut_draw (set : ParamSet) {a b : Seq u8} (ha : Seq.len a = 112) (hb : Seq.len b = 112) :
    Seq.len (Seq.take a (seed_len (params set))) = seed_len (params set) ∧
    Seq.len (split_coins set b).1 = (params set).len_sec / 8 ∧
    Seq.len (split_coins set b).2 = (params set).len_salt / 8 := by
  obtain ⟨level, prg, e⟩ := set
  cases level <;> cases e <;> simp only [split_coins, cut, seed_len, params, column] <;> grind

namespace Standard
open Kem.Standard

/-- A key generated on one processor, a ciphertext made on a second and opened on a third give equal
secrets, if the error is inside the margin. -/
theorem round_trip (gen : Challenge.Standard.GENERATE) (pub : Challenge.Standard.ENCAPSULATION_KEY)
    (enc : Challenge.Standard.ENCAPSULATE) (dec : Challenge.Standard.DECAPSULATE) (correct : Challenge.CORRECT)
    (o₁ o₂ o₃ : Outside) (c₁ : @Contracts _ o₁) (c₂ : @Contracts _ o₂) (c₃ : @Contracts _ o₃) (alg n₁ n₂)
    (a₁ : accepted (@draw o₁ n₁)) (a₂ : accepted (@draw o₂ n₂))
    (m : noise_in_margin (params (paramSet alg)) (Seq.take (@draw o₁ n₁).bytes (seed_len (params (paramSet alg))))
      (split_coins (paramSet alg) (@draw o₂ n₂).bytes).1 (split_coins (paramSet alg) (@draw o₂ n₂).bytes).2) :
    ∃ dk ek ct ss ss', (@DecapsulationKey.generate o₁ alg).run n₁ = ok (.Ok dk, n₁ + 1) ∧
      dk.encapsulation_key = ok ek ∧
      (@EncapsulationKey.encapsulate o₂ ek).run n₂ = ok (.Ok (ct, ss), n₂ + 1) ∧
      @DecapsulationKey.decapsulate o₃ dk ct.slice = ok (.Ok ss') ∧ held ss' = held ss := by
  obtain ⟨dk, e₁, rfl, -⟩ := ok_once (@gen _ o₁ c₁ alg n₁) a₁
  have made := @Private.generate _ o₁ c₁ _ _ _ _ e₁
  obtain ⟨ek, e₂, al, -, k⟩ := WP.spec_imp_exists (pub _ _ made)
  have k := k _ rfl
  obtain ⟨⟨ct, ss⟩, e₃, x, l, -⟩ := ok_once (@enc _ o₂ c₂ ek n₂ (.of_private made e₂)) a₂
  rw [al] at x l
  obtain ⟨ss', e₄, y, -⟩ := ok_of (@dec _ o₃ c₃ dk _ ct.slice made) l
  refine ⟨dk, ek, ct, ss, ss', e₁, e₂, e₃, e₄, by8_inj ?_⟩
  obtain ⟨s, u, t⟩ := cut_draw (paramSet dk.alg) a₁.2.1 a₂.2.1
  have := correct _ _ _ _ s u t m
  simp only [k, encaps_with_coins] at this x
  rw [← x] at this
  exact y.trans this

/-- The bytes that a key gives out load again, as the same key without its seeds. -/
theorem reload (out : Challenge.Standard.EXPOSE_BYTES) (load : Challenge.Standard.FROM_BYTES) [Outside] [Contracts] {key seed}
    (h : Private key seed) : ∃ b copy, key.expose_bytes = ok b ∧
      DecapsulationKey.from_bytes key.alg b = ok (.Ok copy) ∧ Private copy none ∧ copy.alg = key.alg ∧
      skOf copy.key = skOf key.key := by
  obtain ⟨b, e, x, l⟩ := WP.spec_imp_exists (out _ _ h)
  obtain ⟨copy, e', a, y⟩ := ok_of (load key.alg b) l
  exact ⟨b, copy, e, e', .from_bytes e', a, y.trans x⟩

/-- The seed form that a key gives out loads again, as the same key with the same seeds. -/
theorem reseed (out : Challenge.Standard.EXPOSE_SEED) (pub : Challenge.Standard.ENCAPSULATION_KEY) (load : Challenge.Standard.FROM_SEED) [Outside] [Contracts]
    {key s} (h : Private key (some s)) : ∃ b copy, key.expose_seed = ok (some b) ∧
      DecapsulationKey.from_seed key.alg b = ok (.Ok copy) ∧ Private copy (some s) ∧ copy.alg = key.alg ∧
      skOf copy.key = skOf key.key := by
  obtain ⟨r, e, x, y⟩ := WP.spec_imp_exists (out _ _ h)
  obtain ⟨y, z⟩ := y s rfl
  obtain ⟨b, rfl, x'⟩ : ∃ b, r = some b ∧ by8 b.val = _ := Option.map_eq_some_iff.1 x
  obtain ⟨copy, e', a, k⟩ := ok_of (load key.alg b) (x' ▸ y)
  obtain ⟨_, -, -, -, k'⟩ := WP.spec_imp_exists (pub _ _ h)
  have made := Private.from_seed e'
  rw [x', z] at k made
  exact ⟨b, copy, e, e', made, a, by rw [k, k' s rfl]⟩

/-- A key without seeds gives out none. -/
theorem no_seed (out : Challenge.Standard.EXPOSE_SEED) {key} (h : Private key none) : key.expose_seed = ok none := by
  obtain ⟨r, e, x, -⟩ := WP.spec_imp_exists (out _ _ h)
  rw [e, Option.map_eq_none_iff.1 x]

/-- The bytes of a public key load again. -/
theorem reload_public (out : Challenge.Standard.PUBLIC_BYTES) (load : Challenge.Standard.PUBLIC_FROM_BYTES) [Outside] [Contracts] {key}
    (h : Public key) : ∃ b copy, key.bytes = ok b ∧ EncapsulationKey.from_bytes key.alg b = ok (.Ok copy) ∧
      Public copy ∧ copy.alg = key.alg ∧ pkOf copy.key = pkOf key.key := by
  obtain ⟨b, e, x, l⟩ := WP.spec_imp_exists (out _ h)
  obtain ⟨copy, e', a, y⟩ := ok_of (load key.alg b) l
  exact ⟨b, copy, e, e', .from_bytes e', a, y.trans x⟩

/-- The public key is the one inside the private key. -/
theorem public_part (pub : Challenge.Standard.ENCAPSULATION_KEY) {key seed r} (h : Private key seed)
    (e : key.encapsulation_key = ok r) : pkOf r.key = (sk_parts (params (paramSet key.alg)) (skOf key.key)).2.1 :=
  (of_ok (pub _ _ h) e).2.1

/-- A seed form of another length, or with another hash, is refused. -/
theorem seed_refused (load : Challenge.Standard.FROM_SEED) [Outside] [Contracts] (alg b)
    (h : by8 b.val ≠ seed_form (params (paramSet alg)) (Seq.take (by8 b.val) (seed_len (params (paramSet alg)))) ∨
      b.val.length ≠ seed_len (params (paramSet alg)) + (params (paramSet alg)).len_sec / 8) :
    ∃ e, DecapsulationKey.from_seed alg b = ok (.Err e) :=
  err_of (load alg b) fun x => h.elim (· x.2) (· (by simpa using x.1))

/-- Other lengths, a wrong hash and a refused draw are refused. -/
theorem refusals (gen : Challenge.Standard.GENERATE) (load : Challenge.Standard.FROM_BYTES) (pub : Challenge.Standard.PUBLIC_FROM_BYTES)
    (enc : Challenge.Standard.ENCAPSULATE) (dec : Challenge.Standard.DECAPSULATE) [Outside] [Contracts] (alg n) (b : Aeneas.Std.Slice U8) :
    let p := params (paramSet alg)
    (b.val.length ≠ sk_len p ∨ (sk_parts p (by8 b.val)).2.2.2 ≠ shake p (sk_parts p (by8 b.val)).2.1 p.len_sec ∨
      ¬in_support p (st_from_bytes p (sk_parts p (by8 b.val)).2.2.1) →
      ∃ e, DecapsulationKey.from_bytes alg b = ok (.Err e)) ∧
    (b.val.length ≠ pk_len p → ∃ e, EncapsulationKey.from_bytes alg b = ok (.Err e)) ∧
    (∀ key seed, Private key seed → b.val.length ≠ ct_len (params (paramSet key.alg)) →
      ∃ e, key.decapsulate b = ok (.Err e)) ∧
    (¬accepted (draw n) → (∃ e, (DecapsulationKey.generate alg).run n = ok (.Err e, n + 1)) ∧
      ∀ key, Public key → ∃ e, key.encapsulate.run n = ok (.Err e, n + 1)) :=
  ⟨fun h => err_of (load alg b) fun x => h.elim (· (by simpa using x.1)) (·.elim (· x.2.2) (· x.2.1)),
    err_of (pub alg b), fun _ _ h => err_of (dec _ _ b h),
    fun h => ⟨err_once (gen alg n) h, fun _ k => err_once (enc _ n k) h⟩⟩

/-- Equal draws give equal keys, ciphertexts and secrets of the stated lengths, on any two processors. -/
theorem determined (gen : Challenge.Standard.GENERATE) (enc : Challenge.Standard.ENCAPSULATE) (dec : Challenge.Standard.DECAPSULATE)
    (o o' : Outside) (c : @Contracts _ o) (c' : @Contracts _ o') {n n' m m'} (d : @draw o n = @draw o' n') :
    (∀ alg k k', (@DecapsulationKey.generate o alg).run n = ok (.Ok k, m) → (@DecapsulationKey.generate o' alg).run n' = ok (.Ok k', m') →
      k.alg = k'.alg ∧ skOf k.key = skOf k'.key) ∧
    (∀ key ct ss ct' ss', Public key → (@EncapsulationKey.encapsulate o key).run n = ok (.Ok (ct, ss), m) →
      (@EncapsulationKey.encapsulate o' key).run n' = ok (.Ok (ct', ss'), m') → ct.val = ct'.val ∧ held ss = held ss' ∧
      (held ss).length = (params (paramSet key.alg)).len_sec / 8) ∧
    ∀ key seed ct ss ss', Private key seed → @DecapsulationKey.decapsulate o key ct = ok (.Ok ss) →
      @DecapsulationKey.decapsulate o' key ct = ok (.Ok ss') → held ss = held ss' ∧
      (held ss).length = (params (paramSet key.alg)).len_sec / 8 := by
  refine ⟨fun alg k k' e e' => ?_, fun key ct ss ct' ss' h e e' => ?_, fun key _ ct ss ss' h e e' => ?_⟩
  · have ⟨_, _, a, b⟩ := of_ok (@gen _ o c alg n) e
    have ⟨_, _, a', b'⟩ := of_ok (@gen _ o' c' alg n') e'
    exact ⟨a.trans a'.symm, by rw [b, b', d]⟩
  · have ⟨_, _, a, _, l⟩ := of_ok (@enc _ o c key n h) e
    have ⟨_, _, a', _⟩ := of_ok (@enc _ o' c' key n' h) e'
    have := Prod.mk.inj (a.trans (d ▸ a'.symm))
    exact ⟨by8_inj this.1, by8_inj this.2, l⟩
  · have ⟨_, a, l⟩ := of_ok (@dec _ o c key _ ct h) e
    have ⟨_, a', _⟩ := of_ok (@dec _ o' c' key _ ct h) e'
    exact ⟨by8_inj (a.trans a'.symm), l⟩

/-- With a closure that returns its argument, the `_with` forms give what the plain ones give. They do not call a
closure on a refusal, nor on bytes of another length. -/
theorem with_forms (enc : Challenge.Standard.ENCAPSULATE) (enc' : Challenge.Standard.ENCAPSULATE_WITH) (dec : Challenge.Standard.DECAPSULATE)
    (dec' : Challenge.Standard.DECAPSULATE_WITH) [Outside] [Contracts] (n) :
    (∀ key ct ss m, Public key → key.encapsulate.run n = ok (.Ok (ct, ss), m) → ∃ ct' k,
      (key.encapsulate_with (sized (held ss).length) ()).run n = ok (.Ok (ct', k), n + 1) ∧ ct'.val = ct.val ∧
      ct'.val.length = ct_len (params (paramSet key.alg)) ∧ k.val = held ss) ∧
    (∀ key seed c ss, Private key seed → key.decapsulate c = ok (.Ok ss) → ∃ k,
      key.decapsulate_with (sized (held ss).length) c () = ok (.Ok k) ∧ k.val = held ss) ∧
    (∀ key, Public key → ¬accepted (draw n) → ∃ e, (key.encapsulate_with never ()).run n = ok (.Err e, n + 1)) ∧
    ∀ key seed c, Private key seed → c.val.length ≠ ct_len (params (paramSet key.alg)) →
      ∃ e, key.decapsulate_with never c () = ok (.Err e) := by
  refine ⟨fun key ct ss _ h e => ?_, fun key _ c ss h e => ?_, fun key h a => ?_, fun key _ c h a => ?_⟩
  · have ⟨_, a, x, _, l⟩ := of_ok (enc key n h) e
    obtain ⟨⟨ct', k⟩, e', y, l', z⟩ := ok_once (enc' key n h (sized (held ss).length) () (·.val = held ss) fun _ k b m => by
      rw [← x] at b; simp [sized, m, l, by8_inj b]) a
    exact ⟨ct', k, e', by8_inj (by rw [y, ← x]), l', z⟩
  · have ⟨a, x, l⟩ := of_ok (dec key _ c h) e
    exact ok_of (dec' key _ c h (sized (held ss).length) () (·.val = held ss) fun _ k b m => by
      rw [← x] at b; simp [sized, m, l, by8_inj b]) a
  · exact err_once (enc' key n h never () (fun _ => False) fun b => absurd b a) a
  · exact err_of (dec' key _ c h never () (fun _ => False) fun b => absurd b a) a

/-- For every key, the secret of a ciphertext is that of an encapsulation which gives this ciphertext, or the
value of implicit rejection. -/
theorem accepts_only (out : Challenge.Standard.EXPOSE_BYTES) (dec : Challenge.Standard.DECAPSULATE) (c10 : Challenge.ACCEPTS_ONLY_ENCAPSULATIONS)
    [Outside] [Contracts] {key seed c ss} (h : Private key seed) (e : key.decapsulate c = ok (.Ok ss)) :
    let p := params (paramSet key.alg)
    (∃ u, Seq.len u = p.len_sec / 8 ∧ encaps p (sk_parts p (skOf key.key)).2.1 u
      (Seq.skip (by8 c.val) (packed_len p + c2_len p : Nat)) = (by8 c.val, by8 (held ss))) ∨
    by8 (held ss) = shake p (Seq.add (by8 c.val) (sk_parts p (skOf key.key)).1) p.len_sec := by
  obtain ⟨_, -, x, l⟩ := WP.spec_imp_exists (out _ _ h)
  have ⟨a, y, _⟩ := of_ok (dec key _ c h) e
  rw [x] at l
  rw [y]
  exact c10 _ _ _ l.1 l.2.2 (by simpa using a)

/-- The lengths of the draft's tables, for the first and the last name. -/
theorem lengths (sets : Challenge.Standard.SETS) (len : Challenge.Standard.LENGTHS) (alg : Challenge.Standard.ALGORITHM) :
    FRODO_640_AES.decapsulation_key_len ⦃ r => r.val = 19888 ⦄ ∧
    FRODO_640_AES.encapsulation_key_len ⦃ r => r.val = 9616 ⦄ ∧
    FRODO_1344_SHAKE.ciphertext_len ⦃ r => r.val = 21696 ⦄ ∧
    FRODO_1344_SHAKE.shared_secret_len ⦃ r => r.val = 32 ⦄ ∧
    FRODO_1344_SHAKE.seed_form_len ⦃ r => r.val = 144 ⦄ ∧
    (∀ key : DecapsulationKey, key.algorithm = ok key.alg) ∧ ∀ key : EncapsulationKey, key.algorithm = ok key.alg := by
  simp only [Challenge.Standard.SETS, List.map, List.cons.injEq] at sets
  have a := len FRODO_640_AES
  have b := len FRODO_1344_SHAKE
  rw [sets.1] at a
  rw [sets.2.2.2.2.2.1] at b
  refine ⟨a.1, a.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2, fun key => ?_, fun key => ?_⟩
  · obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (alg.1 key); exact e
  · obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (alg.2 key); exact e

/-- A generated key is that of KeyGen on the first bytes of the draw. -/
theorem generated (gen : Challenge.Standard.GENERATE) [Outside] [Contracts] {alg key n m}
    (e : (DecapsulationKey.generate alg).run n = ok (.Ok key, m)) :
    skOf key.key = (keygen (params (paramSet alg)) (Seq.take (draw n).bytes (seed_len (params (paramSet alg))))).2 :=
  (of_ok (gen alg n) e).2.2.2

/-- A key and two encapsulations under it use three successive draws. -/
theorem three_draws (gen : Challenge.Standard.GENERATE) (pub : Challenge.Standard.ENCAPSULATION_KEY)
    (enc : Challenge.Standard.ENCAPSULATE) [Outside] [Contracts] {alg n dk ek a b c x y}
    (e₁ : (DecapsulationKey.generate alg).run n = ok (.Ok dk, a)) (e : dk.encapsulation_key = ok ek)
    (e₂ : ek.encapsulate.run a = ok (.Ok x, b)) (e₃ : ek.encapsulate.run b = ok (.Ok y, c)) :
    let pk := (keygen (params (paramSet alg)) (Seq.take (draw n).bytes (seed_len (params (paramSet alg))))).1
    c = n + 3 ∧ by8 x.1.val = (encaps_with_coins (paramSet alg) pk (draw (n + 1)).bytes).1 ∧
      by8 y.1.val = (encaps_with_coins (paramSet alg) pk (draw (n + 2)).bytes).1 := by
  obtain ⟨rfl, -, rfl, -⟩ := of_ok (gen alg n) e₁
  have made := Private.generate e₁
  obtain ⟨al, -, k⟩ := of_ok (pub _ _ made) e
  obtain ⟨rfl, -, p, -⟩ := of_ok (enc ek _ (.of_private made e)) e₂
  obtain ⟨rfl, -, q, -⟩ := of_ok (enc ek _ (.of_private made e)) e₃
  rw [al] at p q
  simp only [k _ rfl]
  exact ⟨trivial, congrArg Prod.fst p, congrArg Prod.fst q⟩

/-- The closure sees bytes of the length of a secret. -/
theorem with_length (enc : Challenge.Standard.ENCAPSULATE_WITH) (dec : Challenge.Standard.DECAPSULATE_WITH) [Outside] [Contracts] (n) :
    (∀ key, Public key → accepted (draw n) →
      ∃ x, (key.encapsulate_with (sized ((params (paramSet key.alg)).len_sec / 8)) ()).run n = ok (.Ok x, n + 1)) ∧
    ∀ key seed c, Private key seed → c.val.length = ct_len (params (paramSet key.alg)) →
      ∃ x, key.decapsulate_with (sized ((params (paramSet key.alg)).len_sec / 8)) c () = ok (.Ok x) :=
  ⟨fun key h a => (ok_once (enc key n h _ () (fun _ => True) fun _ k _ m => sized_ok m) a).imp fun _ => (·.1),
    fun key _ c h a => (ok_of (dec key _ c h _ () (fun _ => True) fun _ k _ m => sized_ok m) a).imp fun _ => (·.1)⟩

/-- All six names are of this family, and no two denote one set. -/
theorem names (sets : Challenge.Standard.SETS) :
    let l := [FRODO_640_AES, FRODO_640_SHAKE, FRODO_976_AES,
      FRODO_976_SHAKE, FRODO_1344_AES, FRODO_1344_SHAKE].map paramSet
    l.Nodup ∧ ∀ s ∈ l, s.ephemeral = false := by
  rw [show List.map _ _ = _ from sets]; decide

/-- A copy of a public key is a public key with the same bytes. -/
theorem cloned (copy : Challenge.Standard.PUBLIC_CLONE) {key} (h : Public key) : ∃ r,
    EncapsulationKey.Insts.CoreCloneClone.clone key = ok r ∧ Public r ∧ r.alg = key.alg ∧ pkOf r.key = pkOf key.key := by
  obtain ⟨r, e, p⟩ := WP.spec_imp_exists (copy _ h)
  exact ⟨r, e, .clone h e, p⟩

end Standard

namespace Ephemeral
open Kem.Ephemeral

/-- A key generated on one processor, a ciphertext made on a second and opened on a third give equal
secrets, if the error is inside the margin. -/
theorem round_trip (gen : Challenge.Ephemeral.GENERATE) (pub : Challenge.Ephemeral.ENCAPSULATION_KEY_BYTES) (load : Challenge.Ephemeral.PUBLIC_FROM_BYTES)
    (enc : Challenge.Ephemeral.ENCAPSULATE) (dec : Challenge.Ephemeral.DECAPSULATE) (correct : Challenge.CORRECT)
    (o₁ o₂ o₃ : Outside) (c₁ : @Contracts _ o₁) (c₂ : @Contracts _ o₂) (c₃ : @Contracts _ o₃) (alg n₁ n₂)
    (a₁ : accepted (@draw o₁ n₁)) (a₂ : accepted (@draw o₂ n₂))
    (m : noise_in_margin (params (paramSet alg)) (Seq.take (@draw o₁ n₁).bytes (seed_len (params (paramSet alg))))
      (split_coins (paramSet alg) (@draw o₂ n₂).bytes).1 (split_coins (paramSet alg) (@draw o₂ n₂).bytes).2) :
    ∃ dk pk ek ct ss ss', (@ephemeral.DecapsulationKey.generate o₁ alg).run n₁ = ok (.Ok dk, n₁ + 1) ∧
      dk.encapsulation_key_bytes = ok pk ∧ @ephemeral.EncapsulationKey.from_bytes o₂ alg pk = ok (.Ok ek) ∧
      (@ephemeral.EncapsulationKey.encapsulate o₂ ek).run n₂ = ok (.Ok (ct, ss), n₂ + 1) ∧
      @ephemeral.DecapsulationKey.decapsulate o₃ dk ct.slice = ok (.Ok ss') ∧ held ss' = held ss := by
  obtain ⟨dk, e₁, rfl, -⟩ := ok_once (@gen _ o₁ c₁ alg n₁) a₁
  have made := @Private.generate _ o₁ c₁ _ _ _ _ e₁
  obtain ⟨pk, e₂, -, l, k⟩ := WP.spec_imp_exists (pub _ _ made)
  obtain ⟨ek, e₂', al, b⟩ := ok_of (@load _ o₂ c₂ dk.alg pk) l
  have k := b ▸ k _ rfl
  obtain ⟨⟨ct, ss⟩, e₃, x, l, -⟩ := ok_once (@enc _ o₂ c₂ ek n₂ (@Public.from_bytes _ o₂ c₂ _ _ _ e₂')) a₂
  rw [al] at x l
  obtain ⟨ss', e₄, y, -⟩ := ok_of (@dec _ o₃ c₃ dk _ ct.slice made) l
  refine ⟨dk, pk, ek, ct, ss, ss', e₁, e₂, e₂', e₃, e₄, by8_inj ?_⟩
  obtain ⟨s, u, t⟩ := cut_draw (paramSet dk.alg) a₁.2.1 a₂.2.1
  have := correct _ _ _ _ s u t m
  simp only [k, encaps_with_coins] at this x
  rw [← x] at this
  exact y.trans this

/-- The bytes that a key gives out load again, as the same key without its seeds. -/
theorem reload (out : Challenge.Ephemeral.EXPOSE_BYTES) (load : Challenge.Ephemeral.FROM_BYTES) [Outside] [Contracts] {key seed}
    (h : Private key seed) : ∃ b copy, key.expose_bytes = ok b ∧
      ephemeral.DecapsulationKey.from_bytes key.alg b = ok (.Ok copy) ∧ Private copy none ∧ copy.alg = key.alg ∧
      skOf copy.key = skOf key.key := by
  obtain ⟨b, e, x, l⟩ := WP.spec_imp_exists (out _ _ h)
  obtain ⟨copy, e', a, y⟩ := ok_of (load key.alg b) l
  exact ⟨b, copy, e, e', .from_bytes e', a, y.trans x⟩

/-- The public bytes are those inside the private ones. -/
theorem public_part (pub : Challenge.Ephemeral.ENCAPSULATION_KEY_BYTES) {key seed r} (h : Private key seed)
    (e : key.encapsulation_key_bytes = ok r) : by8 r.val = (sk_parts (params (paramSet key.alg)) (skOf key.key)).2.1 :=
  (of_ok (pub _ _ h) e).1

/-- Other lengths, a wrong hash and a refused draw are refused. -/
theorem refusals (gen : Challenge.Ephemeral.GENERATE) (load : Challenge.Ephemeral.FROM_BYTES) (pub : Challenge.Ephemeral.PUBLIC_FROM_BYTES)
    (enc : Challenge.Ephemeral.ENCAPSULATE) (dec : Challenge.Ephemeral.DECAPSULATE) [Outside] [Contracts] (alg n) (b : Aeneas.Std.Slice U8) :
    let p := params (paramSet alg)
    (b.val.length ≠ sk_len p ∨ (sk_parts p (by8 b.val)).2.2.2 ≠ shake p (sk_parts p (by8 b.val)).2.1 p.len_sec ∨
      ¬in_support p (st_from_bytes p (sk_parts p (by8 b.val)).2.2.1) →
      ∃ e, ephemeral.DecapsulationKey.from_bytes alg b = ok (.Err e)) ∧
    (b.val.length ≠ pk_len p → ∃ e, ephemeral.EncapsulationKey.from_bytes alg b = ok (.Err e)) ∧
    (∀ key seed, Private key seed → b.val.length ≠ ct_len (params (paramSet key.alg)) →
      ∃ e, key.decapsulate b = ok (.Err e)) ∧
    (¬accepted (draw n) → (∃ e, (ephemeral.DecapsulationKey.generate alg).run n = ok (.Err e, n + 1)) ∧
      ∀ key, Public key → ∃ e, key.encapsulate.run n = ok (.Err e, n + 1)) :=
  ⟨fun h => err_of (load alg b) fun x => h.elim (· (by simpa using x.1)) (·.elim (· x.2.2) (· x.2.1)),
    err_of (pub alg b), fun _ _ h => err_of (dec _ _ b h),
    fun h => ⟨err_once (gen alg n) h, fun _ k => err_once (enc _ n k) h⟩⟩

/-- Equal draws give equal keys, ciphertexts and secrets of the stated lengths, on any two processors. -/
theorem determined (gen : Challenge.Ephemeral.GENERATE) (enc : Challenge.Ephemeral.ENCAPSULATE) (dec : Challenge.Ephemeral.DECAPSULATE)
    (o o' : Outside) (c : @Contracts _ o) (c' : @Contracts _ o') {n n' m m'} (d : @draw o n = @draw o' n') :
    (∀ alg k k', (@ephemeral.DecapsulationKey.generate o alg).run n = ok (.Ok k, m) → (@ephemeral.DecapsulationKey.generate o' alg).run n' = ok (.Ok k', m') →
      k.alg = k'.alg ∧ skOf k.key = skOf k'.key) ∧
    (∀ key ct ss ct' ss', Public key → (@ephemeral.EncapsulationKey.encapsulate o key).run n = ok (.Ok (ct, ss), m) →
      (@ephemeral.EncapsulationKey.encapsulate o' key).run n' = ok (.Ok (ct', ss'), m') → ct.val = ct'.val ∧ held ss = held ss' ∧
      (held ss).length = (params (paramSet key.alg)).len_sec / 8) ∧
    ∀ key seed ct ss ss', Private key seed → @ephemeral.DecapsulationKey.decapsulate o key ct = ok (.Ok ss) →
      @ephemeral.DecapsulationKey.decapsulate o' key ct = ok (.Ok ss') → held ss = held ss' ∧
      (held ss).length = (params (paramSet key.alg)).len_sec / 8 := by
  refine ⟨fun alg k k' e e' => ?_, fun key ct ss ct' ss' h e e' => ?_, fun key _ ct ss ss' h e e' => ?_⟩
  · have ⟨_, _, a, b⟩ := of_ok (@gen _ o c alg n) e
    have ⟨_, _, a', b'⟩ := of_ok (@gen _ o' c' alg n') e'
    exact ⟨a.trans a'.symm, by rw [b, b', d]⟩
  · have ⟨_, _, a, _, l⟩ := of_ok (@enc _ o c key n h) e
    have ⟨_, _, a', _⟩ := of_ok (@enc _ o' c' key n' h) e'
    have := Prod.mk.inj (a.trans (d ▸ a'.symm))
    exact ⟨by8_inj this.1, by8_inj this.2, l⟩
  · have ⟨_, a, l⟩ := of_ok (@dec _ o c key _ ct h) e
    have ⟨_, a', _⟩ := of_ok (@dec _ o' c' key _ ct h) e'
    exact ⟨by8_inj (a.trans a'.symm), l⟩

/-- With a closure that returns its argument, the `_with` forms give what the plain ones give. They do not call a
closure on a refusal, nor on bytes of another length. -/
theorem with_forms (enc : Challenge.Ephemeral.ENCAPSULATE) (enc' : Challenge.Ephemeral.ENCAPSULATE_WITH) (dec : Challenge.Ephemeral.DECAPSULATE)
    (dec' : Challenge.Ephemeral.DECAPSULATE_WITH) [Outside] [Contracts] (n) :
    (∀ key ct ss m, Public key → key.encapsulate.run n = ok (.Ok (ct, ss), m) → ∃ ct' k,
      (key.encapsulate_with (sized (held ss).length) ()).run n = ok (.Ok (ct', k), n + 1) ∧ ct'.val = ct.val ∧
      ct'.val.length = ct_len (params (paramSet key.alg)) ∧ k.val = held ss) ∧
    (∀ key seed c ss, Private key seed → key.decapsulate c = ok (.Ok ss) → ∃ k,
      key.decapsulate_with (sized (held ss).length) c () = ok (.Ok k) ∧ k.val = held ss) ∧
    (∀ key, Public key → ¬accepted (draw n) → ∃ e, (key.encapsulate_with never ()).run n = ok (.Err e, n + 1)) ∧
    ∀ key seed c, Private key seed → c.val.length ≠ ct_len (params (paramSet key.alg)) →
      ∃ e, key.decapsulate_with never c () = ok (.Err e) := by
  refine ⟨fun key ct ss _ h e => ?_, fun key _ c ss h e => ?_, fun key h a => ?_, fun key _ c h a => ?_⟩
  · have ⟨_, a, x, _, l⟩ := of_ok (enc key n h) e
    obtain ⟨⟨ct', k⟩, e', y, l', z⟩ := ok_once (enc' key n h (sized (held ss).length) () (·.val = held ss) fun _ k b m => by
      rw [← x] at b; simp [sized, m, l, by8_inj b]) a
    exact ⟨ct', k, e', by8_inj (by rw [y, ← x]), l', z⟩
  · have ⟨a, x, l⟩ := of_ok (dec key _ c h) e
    exact ok_of (dec' key _ c h (sized (held ss).length) () (·.val = held ss) fun _ k b m => by
      rw [← x] at b; simp [sized, m, l, by8_inj b]) a
  · exact err_once (enc' key n h never () (fun _ => False) fun b => absurd b a) a
  · exact err_of (dec' key _ c h never () (fun _ => False) fun b => absurd b a) a

/-- For every key, the secret of a ciphertext is that of an encapsulation which gives this ciphertext, or the
value of implicit rejection. -/
theorem accepts_only (out : Challenge.Ephemeral.EXPOSE_BYTES) (dec : Challenge.Ephemeral.DECAPSULATE) (c10 : Challenge.ACCEPTS_ONLY_ENCAPSULATIONS)
    [Outside] [Contracts] {key seed c ss} (h : Private key seed) (e : key.decapsulate c = ok (.Ok ss)) :
    let p := params (paramSet key.alg)
    (∃ u, Seq.len u = p.len_sec / 8 ∧ encaps p (sk_parts p (skOf key.key)).2.1 u
      (Seq.skip (by8 c.val) (packed_len p + c2_len p : Nat)) = (by8 c.val, by8 (held ss))) ∨
    by8 (held ss) = shake p (Seq.add (by8 c.val) (sk_parts p (skOf key.key)).1) p.len_sec := by
  obtain ⟨_, -, x, l⟩ := WP.spec_imp_exists (out _ _ h)
  have ⟨a, y, _⟩ := of_ok (dec key _ c h) e
  rw [x] at l
  rw [y]
  exact c10 _ _ _ l.1 l.2.2 (by simpa using a)

/-- The lengths of the draft's tables, for the first and the last name. -/
theorem lengths (sets : Challenge.Ephemeral.SETS) (len : Challenge.Ephemeral.LENGTHS) (alg : Challenge.Ephemeral.ALGORITHM) :
    ephemeral.EFRODO_640_AES.decapsulation_key_len ⦃ r => r.val = 19888 ⦄ ∧
    ephemeral.EFRODO_640_AES.encapsulation_key_len ⦃ r => r.val = 9616 ⦄ ∧
    ephemeral.EFRODO_1344_SHAKE.ciphertext_len ⦃ r => r.val = 21632 ⦄ ∧
    ephemeral.EFRODO_1344_SHAKE.shared_secret_len ⦃ r => r.val = 32 ⦄ ∧
    (∀ key : ephemeral.DecapsulationKey, key.algorithm = ok key.alg) ∧ ∀ key : ephemeral.EncapsulationKey, key.algorithm = ok key.alg := by
  simp only [Challenge.Ephemeral.SETS, List.map, List.cons.injEq] at sets
  have a := len ephemeral.EFRODO_640_AES
  have b := len ephemeral.EFRODO_1344_SHAKE
  rw [sets.1] at a
  rw [sets.2.2.2.2.2.1] at b
  refine ⟨a.1, a.2.1, b.2.2.1, b.2.2.2, fun key => ?_, fun key => ?_⟩
  · obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (alg.1 key); exact e
  · obtain ⟨_, e, rfl⟩ := WP.spec_imp_exists (alg.2 key); exact e

/-- A generated key is that of KeyGen on the first bytes of the draw. -/
theorem generated (gen : Challenge.Ephemeral.GENERATE) [Outside] [Contracts] {alg key n m}
    (e : (ephemeral.DecapsulationKey.generate alg).run n = ok (.Ok key, m)) :
    skOf key.key = (keygen (params (paramSet alg)) (Seq.take (draw n).bytes (seed_len (params (paramSet alg))))).2 :=
  (of_ok (gen alg n) e).2.2.2

/-- The closure sees bytes of the length of a secret. -/
theorem with_length (enc : Challenge.Ephemeral.ENCAPSULATE_WITH) (dec : Challenge.Ephemeral.DECAPSULATE_WITH) [Outside] [Contracts] (n) :
    (∀ key, Public key → accepted (draw n) →
      ∃ x, (key.encapsulate_with (sized ((params (paramSet key.alg)).len_sec / 8)) ()).run n = ok (.Ok x, n + 1)) ∧
    ∀ key seed c, Private key seed → c.val.length = ct_len (params (paramSet key.alg)) →
      ∃ x, key.decapsulate_with (sized ((params (paramSet key.alg)).len_sec / 8)) c () = ok (.Ok x) :=
  ⟨fun key h a => (ok_once (enc key n h _ () (fun _ => True) fun _ k _ m => sized_ok m) a).imp fun _ => (·.1),
    fun key _ c h a => (ok_of (dec key _ c h _ () (fun _ => True) fun _ k _ m => sized_ok m) a).imp fun _ => (·.1)⟩

/-- All six names are of this family, and no two denote one set. -/
theorem names (sets : Challenge.Ephemeral.SETS) :
    let l := [ephemeral.EFRODO_640_AES, ephemeral.EFRODO_640_SHAKE, ephemeral.EFRODO_976_AES,
      ephemeral.EFRODO_976_SHAKE, ephemeral.EFRODO_1344_AES, ephemeral.EFRODO_1344_SHAKE].map paramSet
    l.Nodup ∧ ∀ s ∈ l, s.ephemeral = true := by
  rw [show List.map _ _ = _ from sets]; decide

end Ephemeral

/-- The accessors give the bytes that the claims speak of. -/
theorem outputs (h : Challenge.OUTPUTS) (ct : Ciphertext) (ss : SharedSecret) :
    (∃ r, Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref ct = ok r ∧ r.val = ct.val) ∧
    (∃ r, Ciphertext.Insts.CoreCloneClone.clone ct = ok r ∧ r.val = ct.val) ∧
    ∃ r, SharedSecret.expose ss = ok r ∧ r.val = held ss :=
  ⟨WP.spec_imp_exists (h.1 ct), WP.spec_imp_exists (h.2.1 ct), WP.spec_imp_exists (h.2.2 ss)⟩

/-- Outside the margin the secret is that of implicit rejection, unless a second message gives the ciphertext. -/
theorem outside_margin (h : Challenge.FAILS_OUTSIDE_MARGIN) : lemma_fails_outside_margin := h

end FrodoAsm.Verus.Kem.Client
