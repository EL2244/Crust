import Refine.Seed.Witness.Returns
import Refine.Seed.Witness.Sign
import Refine.Seed.Proof.Hash
import Refine.Seed.Proof.Session.Deal

/-! # The code as it runs meets the premises

The hashes are their translated bodies, and ML-DSA is the translated crate mldsa behind the calls of src/ext.rs. Three
facts stay premises: ML-KEM returns (KemReturns), the outputs of SHAKE hold enough values below 3329 (Streams), since the
loops that read them have no bound, and the digest of the empty part is not that of zero bytes (Apart). -/

noncomputable section
namespace Refine.Seed.Witness

open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust

/-- The outside calls of both crates, with ML-KEM from kem. -/
abbrev running (kem : varve_keys.Ext) : varve_keys.Ext := Hash.withBodies { kem with
  ext_lasting_pair := varve_sign.ext.lasting_pair, ext_phase_pair := varve_sign.ext.phase_pair
  ext_lasting_key := varve_sign.ext.lasting_key, ext_phase_key := varve_sign.ext.phase_key
  ext_sign := varve_sign.ext.sign, ext_verify := varve_sign.ext.verify }

/-- Under each label that gives values, each output of cSHAKE256 holds 2^32 candidates below 3329, and each output of
SHAKE128 holds 256. No proof of this is known. An output is periodic, so it fails only if all candidates of its period
are 3329 or more. -/
def Streams : Prop := (∀ s ∈ ["draw", "pad", "stream", "weigh"], ∀ x, ∃ c, (Hash.sample (Hash.H s x) (2 ^ 32) c).isSome) ∧
  ∀ x, ∃ c, (Hash.sample (Fips204.Keccak.shake128 x) 256 c).isSome

/-- The digest of the empty part differs from those of 1 to 2^29 zero bytes. No proof of this is known; for a random
function it fails with chance at most 2^-355. -/
def Apart : Prop := ∀ m, 0 < m → m ≤ 2 ^ 29 →
  Hash.first 48 (Hash.H "part" []) ≠ Hash.first 48 (Hash.H "part" (List.replicate m 0))

theorem filled {x : Result (alloc.vec.Vec U16)} {f n N} (h : Hash.GivesValues x f n) (hn : n ≤ N)
    (hf : ∃ c, (Hash.sample f N c).isSome) : x ⦃ v => v.length = n ∧ Reduced v.val ⦄ := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨l, hl⟩ : ∃ l, Hash.sample f n c = some l := by
    unfold Hash.sample at hc ⊢
    dsimp only at hc ⊢
    split_ifs at hc with g
    · exact ⟨_, if_pos (hn.trans g)⟩
    · cases hc
  obtain ⟨h1, h2, -⟩ := Hash.claim.2.2.2.2.2.2.2.1 _ _ _ _ hl
  refine spec_mono (h.2 c l hl) fun v e => ?_
  subst e
  exact ⟨by simpa using h1, fun y hy => h2 _ (List.mem_map_of_mem hy)⟩
theorem fills {x : Usize → Result (alloc.vec.Vec U16)} {f} (h : ∀ n, Hash.GivesValues (x n) f n.val)
    (hf : ∃ c, (Hash.sample f (2 ^ 32) c).isSome) : Fills x := fun n hn => filled (h n) hn hf

theorem ends {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ P ⦄) : Ends x := spec_mono h fun _ _ => trivial

theorem hashes_run (kem : varve_keys.Ext) (hs : Streams) : @HashesReturn (running kem) := by
  obtain ⟨-, ⟨d1, d2, d3, d4, d5, d6, d7⟩, ⟨e1, e2, e3, e4, e5, e6, e7⟩, ⟨t1, t2, t3, t4, t5, t6, t7⟩,
    ⟨b1, b2, b3, b4, b5, b6⟩, ⟨s1, s2, s3, s4, s5⟩, -⟩ := Hash.claim
  letI := running kem
  exact {
    part := fun _ => ends (e2 _), post := fun _ _ _ => ends (e3 ..), node := fun _ _ => ends (t6 ..)
    leaf := fun _ _ _ => ends (t5 ..), root := fun _ _ => ends (t7 ..), capsules := fun _ => ends (t4 _)
    run := fun _ _ => ends (e1 ..), counted := fun _ _ => ends (e6 ..), listed := fun _ _ => ends (e7 ..)
    process := fun _ _ _ _ => ends (d7 ..), drawKey := fun _ _ _ _ _ => ends (d1 ..)
    drawWide := fun _ _ _ _ _ => ends (d2 ..), drawValues := fun _ _ _ _ _ => fills (d3 _ _ _ _ _) (hs.1 _ (by simp) _)
    key := fun _ _ _ _ _ => ends (t1 ..), pad := fun _ _ _ _ _ => fills (t2 _ _ _ _ _) (hs.1 _ (by simp) _)
    stream := fun _ _ _ _ _ => fills (e4 _ _ _ _ _) (hs.1 _ (by simp) _)
    weigh := fun _ _ _ _ => fills (e5 _ _ _ _) (hs.1 _ (by simp) _)
    sid := fun _ _ => ends (d4 ..), own := fun _ => ends (d6 _), kemSeed := fun _ => ends (d5 _)
    tag := fun _ _ _ _ _ _ h => ends (s1 _ _ _ _ _ _ (lt_of_le_of_lt h (by norm_num)))
    mask := fun _ _ => ends (s2 ..), reject := fun _ _ _ => ends (s3 ..), keyHash := fun _ => ends (s4 _)
    keyLeaf := fun _ _ _ => ends (b4 ..), keysRoot := fun _ _ _ => ends (b5 ..)
    seed := fun _ _ _ => ends (t3 ..), batch := fun _ _ _ => ends (b1 ..), go := fun _ _ => ends (b2 ..)
    read := fun _ => ends (b3 _), shown := fun _ _ => ends (b6 ..), matrix := fun _ _ _ => filled (s5 ..) le_rfl (hs.2 _) }

theorem pairs_run (kem : varve_keys.Ext) (set) (s) {expand}
    (he : ∀ pk, Mldsa.Filled (Mldsa.par set) (bytes pk.val) → expand pk = mldsa.verify.PublicKey.expand set pk) :
    varve_sign.ext.pair set s ⦃ r => ∀ y ∈ r, @Pairs (running kem).toExt expand (Mldsa.par set).sigLen y ⦄ := by
  refine spec_mono (pair_spec set s) ?_
  rintro r h ⟨⟨k, set'⟩, pk⟩ hy
  obtain ⟨rfl, f, sk, made, e⟩ := h _ hy
  obtain ⟨v, -, ev, -⟩ := Mldsa.Witness.expands made
  refine ⟨signing_ok e, v, (he _ f).trans ev, fun c m r σ es => ?_⟩
  obtain ⟨h1, s0, h2⟩ := post (sign_spec _ c m r (signing_ok e)) es σ rfl
  exact ⟨h1, (Mldsa.Witness.accepts_expanded made ev e c m s0 _ (.repeat _ 0#u8) (.repeat _ 0#u8) r).1 h2⟩

theorem signs_run (kem : varve_keys.Ext) : @SignReturns (running kem).toExt :=
  @SignReturns.mk (running kem).toExt (fun s => lengths.2.2.1 ▸ pairs_run kem .MlDsa65 s fun pk f => (lasting_eq pk).trans (if_pos f))
    (fun s => lengths.2.2.2.1 ▸ pairs_run kem .MlDsa87 s fun _ _ => rfl) lasting_spec
    (fun b => lengths.2.1 ▸ key_spec .MlDsa87 b)
    (fun k c m r h => spec_mono (sign_spec k c m r h) fun _ g σ hσ => (g σ hσ).1.trans_lt (lengths.2.2.2.2 _)) verify_spec

theorem apart_run (kem : varve_keys.Ext) (ha : Apart) : @PartsApart (running kem).toExt := by
  obtain ⟨-, -, ⟨-, part, -⟩, -⟩ := Hash.claim
  intro e z a he h0 hm hz ea ez
  have a1 := post (part e) ea
  have a2 := post (part z) ez
  rw [List.eq_nil_of_length_eq_zero (l := e.val) he] at a1
  rw [List.eq_replicate_of_mem hz, show bytes (List.replicate z.val.length 0#u8) = List.replicate z.val.length 0 by
    simp [bytes, byte]] at a2
  exact ha _ h0 hm (a1.symm.trans a2)

/-- The code as it runs meets the premises on outside calls, all but those on what ML-KEM computes and that of Setup.Places on the hash tr, if ML-KEM returns,
the streams hold values and the empty part stands apart. -/
theorem bodies_meet (kem : varve_keys.Ext) (hk : @KemReturns kem.toExt) (hs : Streams) (ha : Apart) :
    @Premises (running kem) :=
  @premises (running kem) (hashes_run kem hs) (@KemReturns.mk (running kem).toExt hk.1 hk.2 hk.3 hk.4 hk.5) (signs_run kem)
    (apart_run kem ha)

end Refine.Seed.Witness
