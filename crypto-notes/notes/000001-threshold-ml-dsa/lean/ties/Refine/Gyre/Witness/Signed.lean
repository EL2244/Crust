import Fips204.Proof.Derived.Reads
import Fips204.Proof.Derived.Values
import Refine.Gyre.Witness.Ball
import Refine.Gyre.Witness.Closed
import Refine.Gyre.Witness.KeyA
import Refine.Gyre.Witness.KeyB
import Refine.Gyre.Witness.KeyC
import Refine.Gyre.Witness.KeyD
import Refine.Gyre.Witness.Real
/-! # Honest runs of the code store a key and sign, with no premise but the word size

Lean's kernel runs ML-DSA-87 on four seeds and four texts, KeyGen of ML-DSA-65 on one seed, ExpandA on the zero seed and SampleInBall
on one commitment hash. -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Common gyre Rust
open _root_.Gyre _root_.Gyre.Party
open Fips204.Twin (bnd)

theorem le_used : bnd.Le Mldsa.used := by unfold Fips204.Bound.Le; decide
theorem in_contexts {p : String} (hp : p ∈ ["gyre/link", "gyre/hello", "gyre/header", "gyre/certificate"]) :
    ∃ c ∈ contexts, formatted (text p) (zeros 64) = 0 :: Fips204.integerToBytes c.length 1 ++ c ++ .replicate 64 0 := by
  refine ⟨text p, ?_, by simp [formatted, zeros, Party.byte, Fips204.integerToBytes]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide +kernel
theorem one_key {n b : ℕ} (h : keyCheck n b = true) : ∃ k : Bytes × Bytes, (k.1.getD 0 0).val = b ∧
    (∃ ξ, Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used ξ = some (k.1, k.2)) ∧
    ∀ p ∈ ["gyre/link", "gyre/hello", "gyre/header", "gyre/certificate"],
      (Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used k.2 (formatted (text p) (zeros 64)) (zeros 32)).isSome := by
  obtain ⟨pk, sk, e, first, s⟩ := keyCheck_spec h
  refine ⟨(pk, sk), first, ⟨_, Fips204.keyGenInternal_keeps _ _ _ le_used _ e⟩, fun p hp => ?_⟩
  obtain ⟨c, hc, ec⟩ := in_contexts hp
  obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 (s c hc)
  rw [ec]
  exact Option.isSome_iff_exists.2 ⟨σ, Fips204.signInternal_keeps _ _ _ _ _ le_used _ eσ⟩
/-- Four keys of ML-DSA-87 sign the four texts. -/
theorem signers : ∃ vk sk, Signers vk sk := by
  obtain ⟨a, a0, a1⟩ := one_key keyA_check
  obtain ⟨b, b0, b1⟩ := one_key keyB_check
  obtain ⟨c, c0, c1⟩ := one_key keyC_check
  obtain ⟨d, d0, d1⟩ := one_key keyD_check
  have ne {x y : Bytes} {m n : ℕ} (hx : (x.getD 0 0).val = m) (hy : (y.getD 0 0).val = n) (h : m ≠ n) : x ≠ y :=
    fun e => h (hx ▸ hy ▸ e ▸ rfl)
  refine ⟨fun i => ([a, a, b, c, d].getD i a).1, fun i => ([a, a, b, c, d].getD i a).2, ?_, fun i hi => ?_⟩
  · show [a.1, b.1, c.1, d.1].Nodup
    simp [ne a0 b0, ne a0 c0, ne a0 d0, ne b0 c0, ne b0 d0, ne c0 d0]
  · have : i ∈ [1, 2, 3, 4] := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    exacts [a1, b1, c1, d1]
theorem pack_zero (b n : ℕ) (v : Fin n → ℕ) (h : ∀ i, v i = 0) : bitPack b v = .replicate (n * b / 8) 0 := by
  simp only [bitPack, h, zero_mul, Finset.sum_const_zero, Nat.zero_div]
  exact List.ofFn_const ..
theorem zero_ends : Ends 0 := by
  obtain ⟨A, e⟩ := Option.isSome_iff_exists.1 zero_expands
  unfold Ends
  rw [show List.ofFn (0 : Rho) = .replicate 32 0 from List.ofFn_const ..]
  exact Option.isSome_iff_exists.2 ⟨A, Fips204.expandA_keeps _ _ _ le_used _ e⟩
/-- The bytes are a public key that KeyGen_internal of ML-DSA-65 gives, and the first byte of its `t₁` is not zero. -/
def Generated (pk : Bytes) : Prop :=
  (∃ ξ sk, Fips204.keyGenInternal Fips204.ml65 Fips204.real Mldsa.used ξ = some (pk, sk)) ∧ pk.getD 32 0 ≠ 0
/-- Such a key is a draw of the model's key generation, and SampleInBall ends on its commitment to zero high bits. -/
theorem real_key : ∃ k : Circuit.KeyDraw, let pk := (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode
    Ends k.2.2 ∧ Generated pk ∧ (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used
      (take 48 (H (take 64 (H (take 64 (H pk) ++ [0, 0])) ++ w1Encode 0)))).isSome := by
  obtain ⟨pk, sk, e, ne, ball⟩ := real_facts
  replace e : Fips204.keyGenInternal Fips204.ml65 Fips204.real Mldsa.used (seed 0) = some (pk, sk) :=
    Fips204.keyGenInternal_keeps _ _ _ le_used _ e
  have e' := e
  rw [Fips204.keyGenInternal_eq, Fips204.keyPart] at e'
  generalize hx : Fips204.real.h _ 128 = x at e'
  have lx : (Fips204.part x 0 32).length = 32 := by
    rw [Fips204.part, List.length_take, List.length_drop, ← hx, Fips204.Xof.h, List.length_ofFn]; rfl
  obtain ⟨_, e', e1⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨A, hA, e'⟩ := Option.bind_eq_some_iff.1 e'
  obtain ⟨s, hs, e'⟩ := Option.bind_eq_some_iff.1 e'
  obtain rfl := Option.some.inj e'
  obtain ⟨rho, hr⟩ : ∃ rho : Rho, List.ofFn rho = Fips204.part x 0 32 :=
    ⟨fun i => (Fips204.part x 0 32)[i.val]'(by rw [lx]; exact i.2),
      List.ext_getElem (by rw [List.length_ofFn, lx]) fun _ _ _ => List.getElem_ofFn _⟩
  rw [← hr] at hA e1
  let K : Fips204.Derived.Key := ⟨rho, A, s.1, s.2⟩
  have hp : K.pk = pk := (Prod.mk.inj (Option.some.inj e1)).1
  obtain ⟨r1, r2⟩ := (Fips204.Main.ranges Fips204.ml65 (.inr (.inl rfl)) Fips204.real Mldsa.used _).2.1 s hs
  have b1 (i) : (Fips204.toVec s.1 i).natAbs ≤ 4 := (Fips204.norm_le _ _).1 r1 _ _
  have b2 (i) : (Fips204.toVec s.2 i).natAbs ≤ 4 := (Fips204.norm_le _ _).1 r2 _ _
  let k : Circuit.KeyDraw := (fun i => ⟨(Fips204.toVec s.1 i + 4).toNat, by have := b1 i; omega⟩,
    fun i => ⟨(Fips204.toVec s.2 i + 4).toNat, by have := b2 i; omega⟩, rho)
  have hk : k.key = K.s := Prod.ext (funext fun i => by have := b1 i; simp only [k, K, Circuit.KeyDraw.key, Fips204.Derived.Key.s]; omega)
    (funext fun i => by have := b2 i; simp only [k, K, Circuit.KeyDraw.key, Fips204.Derived.Key.s]; omega)
  have enc : (PK.of (k.2.2, E k.2.2) (image (E k.2.2) k.key)).encode = pk := by
    rw [hk, show E k.2.2 = K.a.2 from Main.expands.1 rho A hA, K.image_eq, ← hp]; exact K.encode_eq
  refine ⟨k, ?_⟩
  dsimp only
  rw [enc, w1Encode_form, pack_zero _ _ _ fun i => by simp, Fips204.take_out _ (by omega), Fips204.take_out _ (by omega), Fips204.take_out _ (by omega)]
  obtain ⟨c, ec⟩ := Option.isSome_iff_exists.1 ball
  exact ⟨Option.isSome_iff_exists.2 ⟨A, hA⟩, ⟨⟨_, _, e⟩, ne⟩, Option.isSome_iff_exists.2 ⟨c, Fips204.sampleInBall_keeps _ _ _ le_used _ ec⟩⟩

/-- **An honest run of the code signs.** At 3 of 4 with short masks, under a key that KeyGen gives, the translated coordinator and
members lock a batch, take the empty message and reach a signature that Verify_internal of FIPS 204 accepts under the task's key.
The seed, matrix and `t` that the code computes with are those of a short secret of that key, and the members hold shares of its `s₁`.
The hash tables and the KEM are chosen, and the nonce of the proof's run is zero. -/
theorem signs (w : Words64) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧
    ∃ me task link fresh held, task.committee.t.val = 3 ∧ task.committee.keys.val.length = 4 ∧ task.form = .Short ∧
      ∃ g ∈ task.sharing, Generated (bytes g.key.encoded.val) ∧
      (∃ k : Circuit.KeyDraw, KeyIs g.key k.2.2 (image (E k.2.2) k.key) ∧ Shared O k me task link fresh held) ∧
      ∃ (none' : Slice U8) (n n' : ℕ), none'.val = [] ∧
      ∃ s ∈ Run.start me task link fresh held [1, 2, 3, 4], ∃ y ∈ Run.drive me n s, y.1 = .Ready ∧ ∃ z ∈ Run.ask y.2 none' none', z.1 = true ∧
        ∃ e ∈ Run.drive me n' z.2, ∃ b k, e.1 = .Signature b k ∧
          Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (bytes g.key.encoded.val) [0, 0] (bytes b.val) = some true := by
  obtain ⟨vk, sk, h⟩ := signers
  obtain ⟨k, hE, hG, ball⟩ := real_key
  obtain ⟨m, hm⟩ : ∃ m : Slice U8, m.val = [] := ⟨(alloc.vec.Vec.new U8).deref, by simp [Rust.deref_val]⟩
  have e0 : formatted (bytes m.val) (bytes m.val) = [0, 0] := by rw [hm]; rfl
  obtain ⟨X, O, a, me, task, link, fresh, held, t, l, ⟨f, sh⟩, ⟨g, eg, hg⟩, σ, n, n', ct, -, s, es, y, ey, y1, z, ez, z1, e, ee, fin⟩ :=
    signs_closed w h hE m m (by simp [hm]) (by simp [hm])
  rw [e0] at ct fin
  exact ⟨X, O, a, me, task, link, fresh, held, t, l, f, g, eg, hg.encoded ▸ hG, ⟨k, hg, sh⟩, m, n, n', hm, s, es, y, ey, y1, z, ez, z1, e, ee,
    hg.encoded ▸ fin (ct ▸ ball)⟩
/-- **An honest run of the code stores a key.** -/
theorem stores (w : Words64) : ∃ (_ : gyre.Ext) (O : Oracles), Answers O ∧ ∃ g : Sharing, ∀ i ∈ [1, 2, 3, 4], ∃ id x a σ x', Reached id x ∧
    online.Member.take_share x .Nothing = .ok (some (a, σ), x') ∧ SharingIs a.sharing g ∧ a.party.val = i :=
  have ⟨_, _, h⟩ := signers
  stores_closed w h
end Refine.Gyre.Witness
