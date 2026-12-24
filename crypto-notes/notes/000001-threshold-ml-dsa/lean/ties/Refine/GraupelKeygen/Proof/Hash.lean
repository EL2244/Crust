import Refine.GraupelKeygen.Proof.HashStreams
/-! # The laws on hashes hold for the crates' own code -/
noncomputable section
namespace Refine.GraupelKeygen.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust
open Refine.Graupel (ascii)
open Refine.Graupel.Hash (two xof hashBytes parts ascii_short start_read matrixAt)
open Fips204.Keccak (sha3)
open graupel_keygen_hash

/-- The standard functions, beside the other calls of U. -/
def standard (U : Outside) : Outside :=
  { U with
    committee := fun T o keys => sha "graupel/committee" (two T :: two keys.length :: le 8 o :: keys)
    pairHalf := fun s a b c low high => Mldsa.read (kmac s "graupel/keygen/pair" [two a, two b, c, low, high]) 0 32
    matrix := matrixAt
    half := fun seed kind n p => valueAt p (xof "graupel/uniform-half" [seed, kind, two n, le 4 p])
    projection := onCoin "graupel/keygen/projection"
    claim := fun sid coin c p => valueAt p (onCoin "graupel/keygen/claim" sid coin c)
    forms := fun sid coin => valueAt _ (onCoin "graupel/keygen/forms" sid coin 0)
    keyId := fun x => sha "graupel/key" [x]
    storedKey := fun k sid low high => Mldsa.read (kmac k "graupel/stored" [sid, two low, two high]) 0 32
    record := fun x keys => sha "graupel/record" [x, keys]
    coinKey := fun hk h r => Mldsa.read (kmac hk "graupel/coin-key" [h, r]) 0 32 }
theorem matrix_is (ρ : Rho) : ∀ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ), matrixAt ρ = Fips204.toMat A := by
  obtain ⟨m, -, -, h⟩ := spec_imp_exists (Graupel.Hash.matrix_spec (arr 32#usize ρ))
  rwa [show Rust.fixed 32 (arr 32#usize ρ).val = ρ from fixed_arr 32#usize ρ,
    show bytes (arr 32#usize ρ).val = List.ofFn ρ from bytes_arr 32#usize ρ] at h
theorem standard_is (U : Outside) : Standard (standard U) := by
  constructor
  case matrix => intro ρ; simp only [standard]; exact matrix_is ρ
  all_goals intros; simp only [standard]
theorem full_mut {N : Usize} (a : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = .ok (a.to_slice, fun s => a.from_slice s) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]

theorem hashes (U : Outside) (K : graupel_keygen.Ext) : @Hashes (own K) (standard U) := by
  refine @Hashes.mk (own K) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t o keys hl hk
    refine spec_mono (GraupelReshare.Hash.committee_spec t o keys (by simp only [Slice.length]; omega) fun k h => by
      simp only [alloc.vec.Vec.length, hk k h]; omega) fun d hd => ?_
    rw [hd]; simp [standard, sha, owned]
  · intro s a b c low high hs ha hb hl hh
    show hash.pair_key_half s a b c low high ⦃ _ ⦄
    unfold hash.pair_key_half
    step as ⟨z, ez⟩
    step with pair_key_part_spec s a b c low high hs ha hb hl hh as ⟨t, ht⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    change WP.spec (core.array.Array.index_mut _ z.val () >>= _) _
    rw [full_mut]
    simp only [bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : z.val.to_slice.val.length = 32 := by simp
    rw [Array.from_slice_val _ _ (by rw [ly, ls]; rfl), hy, ls]
    rfl
  · intro ρ
    show graupel_hash.hash.matrix ρ ⦃ _ ⦄
    simp only [standard]
    exact spec_mono (Graupel.Hash.matrix_spec ρ) fun _ h => h.1
  · intro seed kind n p count hs hk hn hp hc
    show hash.half seed kind n p count ⦃ _ ⦄
    have big := chain_fine _ (List.mem_cons_of_mem _ hp)
    unfold hash.half graupel_keygen_hash.graupel.hash.uniform_half
    step with new_spec as ⟨p0, q0⟩
    step with with_spec _ seed q0 (by simp) rfl (by simp [hs]) as ⟨p1, q1⟩
    step with with_spec _ kind q1 (by simp) rfl (by rw [bytes_length]; omega) as ⟨p2, q2⟩
    step with core_number_spec _ (show n.val < 2 ^ 16 by omega) as ⟨a, ha⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ q2 (by simp) ((array_bytes _ e1).trans ha) (by simp [two]) as ⟨p3, q3⟩
    step as ⟨i, ei⟩
    step as ⟨a1, ea⟩
    step as ⟨s2, e2⟩
    have e : bytes s2.val = le 4 p.val := by
      have : i.val = p.val := by rw [ei]; simp; omega
      rw [array_bytes _ e2, ea, ← this]; exact toLE_bytes 4 i.bv
    step with with_spec _ _ q3 (by simp) e (by simp) as ⟨p4, q4⟩
    step with cshake_spec graupel_keygen_hash.graupel.hash.label.UNIFORM_HALF _ "graupel/uniform-half" q4 (by unfold graupel_keygen_hash.graupel.hash.label.UNIFORM_HALF; decide) (by decide) as ⟨t, ht⟩
    exact below_spec t count p ht (by omega)
  · intro sid coin x k n hc hx hk hn
    show hash.projection_row sid coin k n ⦃ _ ⦄
    unfold hash.projection_row
    step as ⟨v, ev⟩
    step with coin_stream_spec hash.label.PROJECTION "graupel/keygen/projection" (by unfold hash.label.PROJECTION; decide) (by decide) sid coin x hc hx k
      (by omega) as ⟨t, ht⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : v.slice.val.length = 15360 := (congrArg List.length ev).trans (List.length_replicate.trans hn)
    refine hy.trans ?_
    rw [ls, ← start_read]
    simp only [standard, MoulinUnaided.Wire.Stream.first]
    exact congrArg List.ofFn (funext fun _ => rfl)
  · intro sid coin x c count p hc hx hn _ hp
    show hash.claim_weights sid coin c count p ⦃ _ ⦄
    have big := chain_fine _ hp
    unfold hash.claim_weights
    step with coin_stream_spec hash.label.CLAIM "graupel/keygen/claim" (by unfold hash.label.CLAIM; decide) (by decide) sid coin x hc hx c (by omega) as ⟨t, ht⟩
    exact below_spec t count p ht (by omega)
  · intro sid coin x count hc hx _
    show hash.form_weights sid coin count ⦃ _ ⦄
    unfold hash.form_weights
    step with coin_stream_spec hash.label.FORMS "graupel/keygen/forms" (by unfold hash.label.FORMS; decide) (by decide) sid coin x hc hx 0#usize
      (by decide) as ⟨t, ht⟩
    step with (show moulin_core.field.P ⦃ r => r.val = Moulin.P ⦄ by
      unfold moulin_core.field.P moulin_core.field.Q; step*) as ⟨p, hp⟩
    refine spec_mono (below_spec t count p ht (by rw [hp]; decide)) fun v hv => ?_
    rw [MoulinUnaided.Wire.Holding, hv, hp, upTo, upTo, List.map_map]
    rfl
  · exact fun x hx => Graupel.Hash.key_id x (by simp only [Slice.length]; omega)
  · intro key sid low high hk hl hh
    show graupel_reshare_hash.hash.stored_pair_key key sid low high ⦃ _ ⦄
    unfold graupel_reshare_hash.hash.stored_pair_key
    step with GraupelReshare.Hash.new_spec as ⟨p0, q0⟩
    step as ⟨s0, e0⟩
    step with GraupelReshare.Hash.with_spec _ _ q0 (by simp) (array_bytes _ e0) (by simp) as ⟨p1, q1⟩
    step with GraupelReshare.Hash.number_spec _ (show low.val < 2 ^ 16 by omega) as ⟨a1, n1⟩
    step as ⟨s1, e1⟩
    step with GraupelReshare.Hash.with_spec _ _ q1 (by simp) ((array_bytes _ e1).trans n1) (by simp [two]) as ⟨p2, q2⟩
    step with GraupelReshare.Hash.number_spec _ (show high.val < 2 ^ 16 by omega) as ⟨a2, n2⟩
    step as ⟨s2, e2⟩
    step with GraupelReshare.Hash.with_spec _ _ q2 (by simp) ((array_bytes _ e2).trans n2) (by simp [two]) as ⟨p3, q3⟩
    have e : bytes graupel_reshare_hash.hash.label.STORED.val = ascii "graupel/stored" := by unfold graupel_reshare_hash.hash.label.STORED; decide
    step with kmac_any key _ p3 _ (by omega) q3 e (ascii_short e (by decide)) as ⟨t, ht⟩
    refine spec_mono (GraupelReshare.Hash.bytes_spec 32#usize t ht) fun v hv => ?_
    rw [hv, start_read]; rfl
  · intro x c hx hc
    show graupel_reshare_hash.hash.record x c ⦃ _ ⦄
    unfold graupel_reshare_hash.hash.record
    have e : bytes graupel_reshare_hash.hash.label.RECORD.val = ascii "graupel/record" := by unfold graupel_reshare_hash.hash.label.RECORD; decide
    have := ascii_short e (by decide)
    step as ⟨x0, h0⟩
    step as ⟨x1, h1⟩
    step as ⟨x2, h2⟩
    step as ⟨x3, h3⟩
    step as ⟨d, hd⟩
    rw [hd, e]
    simp only [standard, sha, sha3, Refine.Mldsa.read, Nat.zero_add, Fips204.Keccak.sponge_eq_spongeP, hashBytes, Graupel.Hash.parts, List.flatMap_cons,
      List.nil_append, List.flatMap_nil, List.append_nil, List.append_assoc]
  · intro k handle record hk
    show graupel_reshare_hash.hash.reshare_coin_key k handle record ⦃ _ ⦄
    unfold graupel_reshare_hash.hash.reshare_coin_key
    step as ⟨z, ez⟩
    step with GraupelReshare.Hash.new_spec as ⟨p0, q0⟩
    step as ⟨s1, e1⟩
    step with GraupelReshare.Hash.with_spec _ _ q0 (by simp) (array_bytes _ e1) (by simp) as ⟨p1, q1⟩
    step as ⟨s2, e2⟩
    step with GraupelReshare.Hash.with_spec _ _ q1 (by simp) (array_bytes _ e2) (by simp) as ⟨p2, q2⟩
    have e : bytes graupel_reshare_hash.hash.label.RESHARE_COIN_KEY.val = ascii "graupel/coin-key" := by
      unfold graupel_reshare_hash.hash.label.RESHARE_COIN_KEY; decide
    step with kmac_any k _ p2 _ (by omega) q2 e (ascii_short e (by decide)) as ⟨t, ht⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    change WP.spec (core.array.Array.index_mut _ z.val () >>= _) _
    rw [full_mut]
    simp only [bind_tc_ok]
    step as ⟨t', y, ly, hy, _⟩
    have ls : z.val.to_slice.val.length = 32 := by simp
    rw [Array.from_slice_val _ _ (by rw [ly, ls]; rfl), hy, ls]
    rfl
end Refine.GraupelKeygen.Hash
namespace Refine.GraupelKeygen
theorem hashes : Hash.Claim :=
  ⟨fun U => ⟨Hash.standard U, Hash.standard_is U, rfl, fun K => ⟨Hash.hashes U K, fun h => @Kems.mk (Hash.own K) _ h.1 h.2 h.3 h.4 h.5,
    fun h word key sid i j dg count pad hw hk hi hj hc => Hash.point_spec word key sid i j dg count _ _ hw
      (by have := congrArg List.length hw; rw [Rust.bytes, List.length_map] at this; rw [this]; cases pad <;> decide) hk hi hj hc
      (h pad _ _ _ _ _ (by rw [Rust.bytes, List.length_map, hk]) hi hj),
    fun h => @Forms.mk (Hash.own K) _ h.1 h.2 h.3 h.4 h.5 h.6⟩⟩, Hash.point_spec⟩
end Refine.GraupelKeygen
