import Refine.ChainLinks.Witness.Run
import Refine.Chain.Witness.Vectors.Run.SignA2
/-! The game's session accepts, the check before release refuses, and the hedge is formed, under keys from seeds. -/
noncomputable section
namespace Refine.ChainLinks.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common _root_.Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open mldsa chain_handshake chain_links chain_links.identity Refine.Chain.Witness.Vectors Refine.Handshake.Witness
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev lv := MlDsa65.Insts.Chain_linksIdentityLevel

/-- A dialer with a key from a seed takes a SynAck, and on the same message the game's session accepts the same key. -/
theorem game_accepts : letI := calls
    ∃ a d pk sk sD msg out y st st', PrivateKey.new lv a = ok d ∧ IsPrivate .MlDsa65 d (bytes a.val) pk sk ∧
    steps.dial_end (whole lv) (d, false) sD msg = ok (.Ok out) ∧ (∀ s ∈ st.sessions, ¬ s.accepted) ∧
    let x := bytes msg.val
    answer (setting toy false) 5 0 (signer (fun x => (signed sk x).getD []) 0) (boxOf (setting toy false) (pure y)) none
      (.synAck 0 (x.take 1701) ((x.drop 1701).take 3309) (x.drop (1701 + 3309))) st = pure (some (bytes out.1.val), st') ∧
    Accepts st' 0 (key out.2) := by
  letI := calls
  obtain ⟨kL, eL, gL⟩ := answers_spec ((framed_label 24 listenerLabel _ 18 rfl (by decide)).symm ▸ whole_listener)
  obtain ⟨kD, eD, gD⟩ := answers_spec ((framed_label 24 dialerLabel _ 16 rfl (by decide)).symm ▸ whole_dialer)
  have hl := refines.1.2.1
  obtain ⟨a, d, d', ea, r1, h1, r2, h2⟩ := made hl (by simp [seedA0, Fips204.Witness.hex, integerToBytes]) eD fillA0
  obtain ⟨b, l, l', eb, r3, h3, r4, h4⟩ := made hl (by simp [seedA1, Fips204.Witness.hex, integerToBytes]) eL fillA1
  obtain ⟨ns, e1, -⟩ := slice [24] (by simp)
  have l1 : ns.val.length ≤ cap := by rw [← bytes_length, e1]; decide
  have la : keyA1.length = 1952 ∧ keyA0.length = 1952 := by decide +kernel
  obtain ⟨peer, e2, -⟩ := slice keyA1 (by omega)
  have aD := ((wraps _ _ _ _ _ _ hl).1 d h1).1
  have z (N : Usize) : bytes (zeros N).val = List.replicate N.val 0 := by
    unfold zeros; rw [Array.repeat_val, bytes, List.map_replicate]; rfl
  have pub (s) : (composite toy).pub s = List.replicate 1701 0 := by
    show bytes (zeros 1568#usize).val ++ bytes (zeros 133#usize).val = _
    rw [z, z]; exact (List.replicate_add 1568 133 _).symm
  have ct (e c) : ((composite toy).enc e c).1 = List.replicate 1701 0 := by
    show bytes (zeros 1568#usize).val ++ bytes (zeros 133#usize).val = _
    rw [z, z]; exact (List.replicate_add 1568 133 _).symm
  have bd (s e c) : body keyA1 keyA0 = keyA1 ++ keyA0 ++ (composite toy).pub s ++ ((composite toy).enc e c).1 := by
    rw [pub, ct, body, List.append_assoc _ (List.replicate 1701 0), ← List.replicate_add]
  obtain ⟨f2, -, a3, -⟩ := Refine.Handshake.refines calls toy _ (whole lv) (d, false) _ _ outside aD
  obtain ⟨⟨sD, fl⟩, -, hs, -⟩ := spec_imp_exists (f2 ns peer ⟨zeros _, zeros _, 0#u64⟩ l1 (by rw [← bytes_length, e2, la.1]; decide))
  simp only [e1, e2] at hs
  generalize seedOf _ = seed at hs
  obtain ⟨k, synAck, ack, c1, c2, c3⟩ := Channels.honestRun (composite toy) derive (form .MlDsa65 false keyA0 kD) (form .MlDsa65 false keyA1 kL) [24] seed
    [] _ (la.2.trans la.1.symm) (toy_valid _) (toy_opens _ _) (right _ _) (bd _ _ _) (passes h3.made h3.filled gL) (passes h1.made h1.filled gD)
  have tk : synAck.take 1701 = List.replicate 1701 0 ∧ synAck.length ≤ 10000 := by
    refine ⟨?_, ?_⟩
    · unfold listenStart at c1
      split at c1
      · cases c1
      · split at c1
        · cases c1
        rw [← (Prod.mk.inj (Prod.mk.inj (Except.ok.inj c1)).2).2, List.append_assoc, ct, List.take_left' (List.length_replicate ..)]
    · rw [(Refine.ChainLinks.frames.2.2.2 calls toy _ derive [24] _ seed [] k synAck outside).2.1 ⟨_, c2⟩]
      simp only [form, par]; decide +kernel
  obtain ⟨msg, em, -⟩ := slice synAck tk.2
  have gs : (signature .MlDsa65 kD ([24] ++ dialerLabel) (keyA1 ++ keyA0 ++ (composite toy).pub seed ++ synAck.take 1701)).isSome := by
    rw [tk.1, pub, List.append_assoc _ (List.replicate 1701 0), ← List.replicate_add]; exact gD
  obtain ⟨r, r5, h5⟩ := spec_imp_exists (a3 sD _ _ _ msg hs fun _ _ => by rw [em]; exact gs)
  rw [em] at h5
  obtain ⟨⟨ak, kk⟩, rfl, -, -⟩ := same_ok (c2 ▸ h5 :)
  let s : Session := ⟨0, true, [24], keyA0, keyA1, (composite toy).pub seed, seed, none, none, none, False, False, False⟩
  let st : Channels.State := ⟨[keyA0, keyA1], [], [], [s], none, False⟩
  let y : Channels.Blocks := (key (zeros _), key (zeros _), List.Vector.replicate 98 0)
  have p := (((Refine.ChainLinks.codeRunsGame _ _ _).1 d h1 calls toy 5 0 0 none st outside rfl).2.2.2 y 0 s msg rfl rfl
    (by simp [s, Channels.«name», setting]) rfl (fun f => f)).1 sD rfl hs rfl
    (by show (signed kD (frame _ _)).isSome; rw [← (isGame toy false keyA0 kD).2, em]; exact gs)
  rw [r5, spec_ok] at p
  obtain ⟨p1, p2⟩ := p
  obtain ⟨st', q1, q2⟩ := p2 (by by_contra w; cases p1 w)
  exact ⟨a, d, _, kD, sD, msg, _, y, st, st', r1, ea ▸ h1, r5, by simp [st, s], q1, (q2 _).2 ⟨_, rfl, rfl⟩⟩

def M : Bytes := Refine.Chain.Witness.Vectors.signed digest0 2 vote9
theorem mis : Fips204.Witness.verifies ml65 keyA1 M final9By2 [] false = true := by decide +kernel
theorem cut : M = 115 :: (M.tail.take 115 ++ M.drop 116) ∧ (M.tail.take 115).length = 115 ∧ (M.drop 116).length ≤ 100 ∧
  keyA1.length = 1952 := by decide +kernel

/-- The check before release: both halves have their lengths and Sign answers, but they do not belong together, so nothing
leaves and the mark is set. -/
theorem halves_apart : ∃ (me : PrivateKey MlDsa65) (pk sk : Bytes) (ns m : Slice U8), Holds .MlDsa65 me pk sk ∧
    pk.length = 1952 ∧ (signature .MlDsa65 sk (bytes ns.val) (bytes m.val)).isSome ∧
    PrivateKey.signed lv me false ns m = ok (none, true) := by
  obtain ⟨sk, e, hs⟩ := Gives.cons (.last signA2.1) (.nil signA2.1)
  have hs := (Fips204.monotone _ _ _ _ _ _ []).2.1 _ _ more _ (hs _ (List.mem_singleton.2 rfl))
  have hv := (Fips204.monotone _ _ _ _ _ _ []).2.2.1 _ _ more _ (Fips204.Witness.verifies_spec (par_stock .MlDsa65) mis)
  beta_reduce at hs hv
  have hl := refines.1.2.1
  obtain ⟨a, me, -, -, -, hm, -⟩ := made hl (by simp [seedA2, Fips204.Witness.hex, integerToBytes]) e (by rw [filled_iff]; decide +kernel)
  obtain ⟨ns, e1, s1⟩ := slice (M.tail.take 115) (by rw [cut.2.1]; omega)
  obtain ⟨m, e2, s2⟩ := slice (M.drop 116) (by have := cut.2.2.1; omega)
  obtain ⟨k, e3, -⟩ := slice keyA1 (by rw [cut.2.2.2]; omega)
  have fr : Refine.ChainLinks.framed (bytes ns.val) (bytes m.val) = M := by
    rw [e1, e2, Refine.ChainLinks.framed, cut.2.1, Channels.varint, if_pos (by omega)]
    exact cut.1.symm
  have sg : signature .MlDsa65 sk (bytes ns.val) (bytes m.val) = some final9By2 := by
    rw [signature, fr]; exact congrArg Option.join hs
  let bad : PrivateKey MlDsa65 := ⟨{ me.val with «public» := keyOn MlDsa65 ⟨k⟩ }⟩
  have hb : Holds .MlDsa65 bad keyA1 sk := ⟨hm.set_eq, hm.signing, e3, cached_keyOn _ _⟩
  have no : released .MlDsa65 keyA1 sk (bytes ns.val) (bytes m.val) = none := by
    rw [released, sg, Option.filter_eq_none_iff]
    intro s es
    cases es
    simp only [decide_eq_true_eq, Valid, fr]
    rw [hv]; simp
  obtain ⟨⟨o, f⟩, r, hr⟩ := spec_imp_exists (((refines.2 _ lv _ hl).2.2.1 keyA1 sk false ns m s1 s2).1 bad hb)
  simp only [no, underMark, Bool.false_eq_true, if_false, Prod.mk.injEq, Option.map_eq_none_iff, Option.isNone_none] at hr
  exact ⟨bad, keyA1, sk, ns, m, hb, cut.2.2.2, by rw [sg]; rfl, by rw [r, hr.1, hr.2]⟩

theorem hedge1 : Refine.ChainLinks.Witness.answers seedA1 keyA1 (14 :: ascii "pq-links/hedge") = true := by decide +kernel

/-- The premise of the clause on the hedge is met by a key of the crate, in both forms. -/
theorem hedge_returns : ∃ a me other x y, PrivateKey.new lv a = ok me ∧
    NamedKey.Insts.CoreConvertFromPrivateKey.from lv me = ok other ∧
    frames.hedge (whole lv) (me, false) = ok x ∧ frames.hedge (named lv) (other, false) = ok y := by
  have f : Refine.ChainLinks.framed (ascii "pq-links/hedge") [] = 14 :: ascii "pq-links/hedge" := by
    rw [Refine.ChainLinks.framed, Channels.varint]; decide +kernel
  obtain ⟨k, e, w⟩ := answers_spec (f.symm ▸ hedge1)
  have hl := refines.1.2.1
  obtain ⟨a, me, other, -, r1, h1, r2, h2⟩ := made hl (by simp [seedA1, Fips204.Witness.hex, integerToBytes]) e fillA1
  obtain ⟨x, r3, -⟩ := spec_imp_exists ((Refine.ChainLinks.frames.1 _ _ _ _ _ ((wraps _ _ _ _ _ _ hl).1 me h1).1).1 w)
  obtain ⟨y, r4, -⟩ := spec_imp_exists ((Refine.ChainLinks.frames.1 _ _ _ _ _ ((wraps _ _ _ _ _ _ hl).2 other h2).1).1 w)
  exact ⟨a, me, other, x, y, r1, r2, r3, r4⟩

/-- The premises of the clause on other uses are met in both forms, and the reply is the game's signature. -/
theorem other_met : ∃ (seed pk sk : Bytes) (d : PrivateKey MlDsa65) (d' : NamedKey MlDsa65) (ns x : Slice U8)
    (r r' : alloc.vec.Vec U8) (s : Bytes), IsPrivate .MlDsa65 d seed pk sk ∧ IsNamed .MlDsa65 d' seed pk sk ∧
    ns.val.length ≤ 4 * cap ∧ x.val.length ≤ 4 * cap ∧ ¬ (listenerLabel <:+ bytes ns.val ∨ dialerLabel <:+ bytes ns.val) ∧
    (whole lv).sign (d, false) ns x = ok r ∧ (named lv).sign (d', false) ns x = ok r' ∧
    signed sk (frame (bytes ns.val) (bytes x.val)) = some s ∧ bytes r.val = s ∧ bytes r'.val = pk ++ s := by
  letI := calls
  have f : Refine.ChainLinks.framed (ascii "pq-links/hedge") [] = 14 :: ascii "pq-links/hedge" := by
    rw [Refine.ChainLinks.framed, Channels.varint]; decide +kernel
  obtain ⟨k, e, w⟩ := answers_spec (f.symm ▸ hedge1)
  have hl := refines.1.2.1
  obtain ⟨a, me, other, -, r1, h1, r2, h2⟩ := made hl (by simp [seedA1, Fips204.Witness.hex, integerToBytes]) e fillA1
  obtain ⟨ns, e1, -⟩ := slice (ascii "pq-links/hedge") (by decide)
  obtain ⟨x, e2, -⟩ := slice [] (by simp)
  have l1 : ns.val.length ≤ 4 * cap := by rw [← bytes_length, e1]; decide
  have l2 : x.val.length ≤ 4 * cap := by rw [← bytes_length, e2]; decide
  have free : ¬ (listenerLabel <:+ bytes ns.val ∨ dialerLabel <:+ bytes ns.val) := by rw [e1]; decide
  have hs : (signed k (frame (bytes ns.val) (bytes x.val))).isSome := by
    rw [← (isGame toy false keyA1 k).2, e1, e2]; exact w
  obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 hs
  let st : Channels.State := ⟨[keyA1], [], [], [], none, False⟩
  let y : Channels.Blocks := (key (zeros _), key (zeros _), List.Vector.replicate 98 0)
  obtain ⟨r, q1, s, p1, p2⟩ := spec_imp_exists (((Refine.ChainLinks.codeRunsGame _ _ _).1 me h1 calls toy 0 0 0 none st outside rfl).1 y ns x l1 l2 free hs)
  obtain ⟨r', q2, s', p3, p4⟩ := spec_imp_exists (((Refine.ChainLinks.codeRunsGame _ _ _).2 other h2 calls toy 0 0 0 none st outside rfl).1 y ns x l1 l2 free hs)
  simp only [Channels.answer, if_neg free, Channels.signer, if_true, map_pure, eg, Option.getD_some] at p1 p3
  have z1 := Option.some.inj (Prod.mk.inj (Prog.ret.inj p1)).1
  have z2 := Option.some.inj (Prod.mk.inj (Prog.ret.inj p3)).1
  refine ⟨_, keyA1, k, me, other, ns, x, r, r', g, h1, h2, l1, l2, free, q1, q2, eg, ?_, ?_⟩
  · rw [p2, ← z1]; simp [Channels.wrap, setting]
  · rw [p4, ← z2]; simp [Channels.wrap, setting]

end Refine.ChainLinks.Witness
