import Refine.ChainBoard.Witness.Run
import Refine.ChainBoard.Proof.Real
import Refine.Chain.Witness.Vectors.Check
/-! # A member signs an entry under a key from a seed, on the crates' own ML-DSA -/
noncomputable section
namespace Refine.ChainBoard.Witness
section
open Fips204 Fips204.Witness Fips204.Twin Refine.Chain.Witness.Vectors
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The seed gives pk, and one of the first three attempts of Sign on the formatted message M passes. -/
def answers (seed pk M : Bytes) : Bool := now zetasN fun Z => keyT ml65 Z seed fun A pk' sk => same pk' pk &&
  Twin.hash (part sk 64 64 ++ M) 64 fun mu => prepared ml65 Z A sk mu (.replicate 32 0) fun f => loop 5 f (fun _ => true) 3 0
theorem found {n : ℕ} (hn : n ≤ 814) {sk M A x} (hA : expandA ml65 real bnd (part sk 0 32) = some A)
    (hx : attempts ml65 (tryAt ml65 A sk (real.h (part sk 64 64 ++ M) 64) (.replicate 32 0)) n 0 = some x) :
    signInternal ml65 real .least sk M (.replicate 32 0) = some (encode ml65 x) := by
  let b : Bound := { bnd with tries := n }
  have hb : expandA ml65 real b (part sk 0 32) = some A := hA
  have ea : attempt ml65 real b = attempt ml65 real bnd := rfl
  have es : signInternal ml65 real b sk M (.replicate 32 0) = some (encode ml65 x) := by
    simp only [tryAt, skDecode] at hx
    simp only [signInternal, signMu, skDecode, hb, ea, show b.tries = n from rfl, hx, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, encode]
  exact signInternal_keeps _ _ _ b _ ⟨le_least.1, le_least.2.1, le_least.2.2.1, hn⟩ _ es
theorem answers_spec {seed pk M : Bytes} (h : answers seed pk M = true) : ∃ sk,
    keyGen ml65 real Mldsa.used seed = some (pk, sk) ∧ (signInternal ml65 real Mldsa.used sk M (.replicate 32 0)).isSome := by
  have hp : Fips204.Stock ml65 := .inr (.inl rfl)
  have more : Bound.least.Le Mldsa.used := by simp [Bound.Le, Bound.least, Mldsa.used]
  rw [answers, now_eq] at h
  obtain ⟨A, pk', sk, e, hA, h⟩ := key_spec hp h
  rw [Bool.and_eq_true, Twin.hash_eq] at h
  obtain rfl := same_spec h.1
  obtain ⟨f, t, hf⟩ := prepared_spec hp h.2
  obtain ⟨x, hx, -⟩ := loop_spec (p := ml65) hf 3 _ t
  have k := (Fips204.monotone _ _ _ [] [] [] []).1 _ _ more _ (keyGenInternal_keeps _ _ _ le_least _ e)
  beta_reduce at k
  refine ⟨sk, k, ?_⟩
  have g := signInternal_keeps _ _ _ _ _ more _ (found (by decide) hA hx)
  beta_reduce at g
  rw [g]; rfl
/-- The message on the first post of party 1, in a session whose name is all zeros. -/
def told : Bytes := List.replicate 48 0 ++ [0, 0, 1, 0, 1, 1, 0, 0, 0, 100] ++ List.replicate 48 1
theorem answered : answers seedA1 keyA1 (0 :: 22 :: Consensus.ascii "simplex-prepared/entry" ++ told) = true := by decide +kernel
theorem key_filled : Mldsa.Filled ml65 keyA1 := (Mldsa.filled_iff ..).2 (by decide +kernel)
theorem seed_length : seedA1.length = 32 := by simp [seedA1, hex, integerToBytes]
end

open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_prepared Spec Rust Proof Refine.Mldsa varve_sign

theorem pair_gives (seed : Array U8 32#usize) {pk sk} (h : Fips204.keyGen Fips204.ml65 Fips204.real used (bytes seed.val) = some (pk, sk))
    (hf : Filled Fips204.ml65 pk) : ext.pair .MlDsa65 seed ⦃ r => ∃ y ∈ r, y.1.2 = .MlDsa65 ∧ y.1.1.set = .MlDsa65 ∧ IsSigning y.1.1 sk ⦄ := by
  unfold ext.pair
  step as ⟨i, hi⟩
  step as ⟨p0, hpk, lpk⟩
  step as ⟨j, hj⟩
  step as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  obtain ⟨⟨b, p, s⟩, e, h1, -, h3⟩ := spec_imp_exists (Mldsa.refines.2.1 .MlDsa65 seed p0.slice v.slice)
  show (mldsa.sign.keygen .MlDsa65 seed p0.slice v.slice >>= _) ⦃ _ ⦄
  rw [e, bind_tc_ok]
  obtain rfl : b = true := h1.2 ⟨⟨lpk.trans hi, lv.trans hj⟩, by rw [show par .MlDsa65 = Fips204.ml65 from rfl, h]; rfl⟩
  show (mldsa.listed.filled .MlDsa65 (alloc.vec.Vec.deref ⟨p⟩) >>= _) ⦃ _ ⦄
  rw [show alloc.vec.Vec.deref ⟨p⟩ = p by simp [alloc.vec.Vec.deref]]
  obtain rfl : pk = bytes p.val := (Prod.mk.inj (Option.some.inj (h.symm.trans (h3 rfl)))).1
  refine spec_bind (filled_spec .MlDsa65 p) fun f e' => ?_
  obtain rfl : f = true := e'.trans (decide_eq_true hf)
  show (mldsa.sign.SigningKey.expand .MlDsa65 (alloc.vec.Vec.deref ⟨s⟩) >>= _) ⦃ _ ⦄
  obtain ⟨vk, key, -, e2, -, k⟩ := Mldsa.Witness.expands ⟨_, _, e⟩
  rw [show alloc.vec.Vec.deref ⟨s⟩ = s by simp [alloc.vec.Vec.deref], e2]
  simp only [bind_tc_ok, branch_some]
  obtain rfl : sk = bytes s.val := (Prod.mk.inj (Option.some.inj (h.symm.trans (h3 rfl)))).2
  exact (spec_ok _).2 ⟨_, rfl, rfl, (((spec_ok _).1 (e2 ▸ (Mldsa.refines.2.2.2.1 .MlDsa65 s).2)).2 key rfl).1, k⟩

theorem sign_gives {k sk} (hk : IsSigning k sk) (hs : k.set = .MlDsa65) (c m : Slice U8) (rnd : Array U8 32#usize)
    (h : (Fips204.sign Fips204.ml65 Fips204.real used sk (bytes m.val) (bytes c.val) (bytes rnd.val)).join.isSome) :
    ext.sign (k, .MlDsa65) c m rnd ⦃ r => r.isSome ⦄ := by
  unfold ext.sign
  show (mldsa.params.Set.sig_len .MlDsa65 >>= _) ⦃ _ ⦄
  step as ⟨i, hi⟩
  step as ⟨v, hv, lv⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  obtain ⟨⟨b, s⟩, e, h1, -⟩ := spec_imp_exists
    (Mldsa.refines.2.2.2.2.1 k sk hk c m (.repeat _ 0#u8) (.repeat _ 0#u8) rnd v.slice).1
  show (mldsa.sign.SigningKey.sign k c m rnd v.slice >>= _) ⦃ _ ⦄
  rw [e, bind_tc_ok]
  obtain rfl : b = true := h1.2 ⟨by rw [hs]; exact lv.trans hi, by rw [hs]; exact h⟩
  exact (spec_ok (some (⟨s⟩ : alloc.vec.Vec U8))).2 rfl

theorem signing [chain_prepared.Ext] {H} (hH : CallsAre H) (R : Refine.Seed.Witness.SignReturns) (hw : Wide)
    (own : varve.ext.lasting_pair = ext.lasting_pair ∧ varve.ext.sign = ext.sign) : Signing := by
  obtain ⟨sk, e, hs⟩ := answers_spec answered
  obtain ⟨seed, es⟩ : ∃ a : Array U8 32#usize, bytes a.val = Chain.Witness.Vectors.seedA1 :=
    ⟨.from (unbytes _) (by simpa using seed_length), by simp⟩
  obtain ⟨_, ep, ⟨⟨k, _⟩, pk⟩, rfl, rfl, h1, h2⟩ := spec_imp_exists (pair_gives seed (by rw [es]; exact e) key_filled)
  replace ep : varve.ext.lasting_pair seed = ok (some ((k, .MlDsa65), pk)) := by rw [own.1]; exact ep
  obtain ⟨-, v, ev, -⟩ := Real.got (R.lasting seed) ep _ rfl
  have hv := (Real.got (R.lastingKey _) ev _ rfl).2
  let id : varve.setup.Identity := ⟨(k, .MlDsa65), .repeat _ 0#u8, .repeat _ 0#u8⟩
  let coins : Array U8 32#usize := .repeat _ 0#u8
  have em : message (four v) (entry (posted 1#u8 1#u8 1#u8)) = told.map (·.val) := by
    rw [posted_entry]
    simp only [message, four, Array.repeat_val]
    decide +kernel
  obtain ⟨m, hm⟩ : ∃ m : Slice U8, bytes m.val = told :=
    ⟨.from (unbytes told) (by have := usize_big; rw [unbytes_length]; exact le_trans (by decide) this), by simp⟩
  have nb (l : List U8) : nats l = (bytes l).map (·.val) := by simp [nats, bytes]
  have ec : bytes board.CONTEXT.val = Consensus.ascii "simplex-prepared/entry" :=
    List.map_injective_iff.2 Fin.val_injective ((nb _).symm.trans (context_nats.trans (by decide)))
  obtain ⟨σ, eσ, hσ⟩ := spec_imp_exists (sign_gives h2 h1 board.CONTEXT m coins (by
    rw [ec, hm, show bytes coins.val = .replicate 32 0 by simp [coins, bytes]; rfl, Fips204.sign, if_neg (by decide)]
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
    rw [show Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes (Consensus.ascii "simplex-prepared/entry").length 1 ++
      Consensus.ascii "simplex-prepared/entry" ++ told = 0 :: 22 :: Consensus.ascii "simplex-prepared/entry" ++ told from by decide +kernel, hs]
    rfl))
  have g := Real.got (hH.1.2.2.1 id.signing board.CONTEXT m coins ⟨_, h2⟩) (by rw [own.2]; exact eσ)
  rw [context_nats, nb, hm, ← em] at g
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (sign_spec hH.1 (posted 1#u8 1#u8 1#u8) (four v) id coins ⟨_, h2⟩)
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 hσ
  rw [if_pos (by rw [posted_entry]; rfl), ← g] at hx
  obtain ⟨e', rfl, he'⟩ := Option.map_eq_some_iff.1 hx
  have listed : ∀ x ∈ (entry (posted 1#u8 1#u8 1#u8)).place,
      ((nats (four v).keys.parties.val).idxOf? x.2.2).bind ((four v).keys.keys.val[·]?) = some v := by
    rw [posted_entry]; rintro _ ⟨⟩; simp [four, nats, List.idxOf?, List.findIdx?_cons]
  have au := (Real.passes hH R hw seed _ pk v _ id _ coins e' (four_set hv) ep ev rfl listed ex).1
  have A := authentic_spec hH (four_set hv) e'
  rw [au, spec_ok] at A
  have A := A.1 rfl
  let st : alloc.sync.Arc varve.setup.Setup := ⟨four v⟩
  obtain ⟨o, eo, e0, f0⟩ := spec_imp_exists ((boards_claim hw H hH ⟨noRoots, none⟩ (by simp)).2 2#u64 (height 0) false (some st) (blocks 0)
    (by rintro _ ⟨⟩; exact four_set hv) (by decide) (by simp))
  have m0 : (boardOf H ⟨noRoots, none⟩).step (2#u64).val (height 0).val false ((some st).map fun st => rulesOf st.val H) (record (blocks 0)) =
      some ⟨{}, some (Session.start (rulesOf (four v) H) 10)⟩ := by
    simp [Board.step, boardOf, record, blocks, block, noRoots, roots, st]; rfl
  rw [m0] at e0
  obtain ⟨b, rfl, eb⟩ := Option.map_eq_some_iff.1 e0
  have es : b.session.map (session H) = some (Session.start (rulesOf (four v) H) 10) := congrArg Board.session eb
  obtain ⟨c, hc, ec'⟩ := Option.map_eq_some_iff.1 es
  obtain ⟨o, e1, e2, -⟩ := spec_imp_exists ((boards_claim hw H hH b (fun x hx => (f0 b rfl x hx).1)).2 2#u64 (height 1) false none (block [e'])
    (by simp) (by decide) (by rw [hc]; rintro _ ⟨⟩; have : c.since.val = 10 := congrArg Session.since ec'; rw [this]; decide))
  have ad : (Session.start (rulesOf (four v) H) 10).Admits (entry e') := by
    rw [he', posted_entry]
    refine ⟨?_, ?_, rfl, ?_, ?_⟩
    · rintro _ ⟨⟩; refine ⟨rfl, rfl, le_rfl, ?_, ?_⟩ <;> simp [Session.start, rulesOf, four]
    · simp [Session.Done, Session.start]
    · simp [Session.Follows, Session.start, Steps.named]
    · simp [Session.start, rulesOf, maxHead, Steps.named] <;> omega
  have : (o.map (boardOf H)).isSome := by
    rw [e2, eb]
    have ap : ((Session.start (rulesOf (four v) H) 10).apply 11 (entry e')).isSome := by
      unfold Session.apply
      rw [if_pos ⟨ad, A⟩, he', posted_entry]; rfl
    obtain ⟨s1, hs1⟩ := Option.isSome_iff_exists.1 ap
    have h11 : (height 1).val = 11 := by decide
    have cl : ({ Session.start (rulesOf (four v) H) 10 with closed := none } : Session) = Session.start (rulesOf (four v) H) 10 := rfl
    simp [Board.step, record, block, noRoots, roots, Session.block, h11, cl, hs1]
  obtain ⟨b', rfl⟩ := Option.isSome_iff_exists.1 (by simpa using this : o.isSome)
  exact ⟨seed, _, pk, v, four v, id, _, coins, e', four_set hv, ep, ev, rfl, listed, by rw [posted_entry]; rfl, ex, au,
    b, b', ⟨four_set hv, rfl, eo⟩, e1⟩

theorem signs : Signs := fun hw kem =>
  let ⟨_, hH⟩ := Real.calls_met kem
  @signing (running kem) _ hH (Refine.Seed.Witness.signs_run kem) hw ⟨rfl, rfl⟩

end Refine.ChainBoard.Witness
