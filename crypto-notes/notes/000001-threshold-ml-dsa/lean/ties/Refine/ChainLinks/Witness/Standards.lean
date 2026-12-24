import Refine.ChainLinks.Witness.Run
import Refine.Chain.Statement
/-! The theorems on the standards speak of the suites of the crates. -/
noncomputable section
namespace Refine.ChainLinks.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common _root_.Consensus Channels Fips204 Refine.Mldsa Refine.Handshake
open Refine.Chain.Witness.Vectors Refine.Handshake.Witness
set_option maxRecDepth 100000

/-- The test on listed keys. -/
def listed (pk : Bytes) : Bool := decide (Filled ml65 pk)

/-- The suites of the crates are the standards' suite after the test on listed keys. In each form, two keys of this suite
pass the test, both sign their strings, and the run completes under stand-ins for ML-KEM and P-521. -/
def StandardsApply : Prop :=
  (∀ rnd, Refine.Chain.screened rnd = (standard used rnd).afterTest listed) ∧
  (∀ P d, (setting P d).toSuite = (standard used deterministic).afterTest listed) ∧
  ∀ d, let G := setting toy d
    ∃ kD ∈ G.keygen.support, ∃ kL ∈ G.keygen.support, kD.1 ≠ kL.1 ∧ listed kD.1 ∧ listed kL.1 ∧ ∃ ns seed coins b,
      (signed kL.2 (frame (ns ++ listenerLabel) b)).isSome ∧ (signed kD.2 (frame (ns ++ dialerLabel) b)).isSome ∧
      Runs G.toKem G.kdf (identity toy d kD.1 kD.2) (identity toy d kL.1 kL.2) ns seed coins b
/-- Under the key of zeros the standards' suite passes a signature, and the suites of the crates pass none. -/
def BlankApart : Prop := let pk : Bytes := .replicate 1952 0
  (∃ m sig, (standard used deterministic).verify pk m sig) ∧
  ∀ rnd m sig, screened.verify pk m sig = false ∧ (Refine.Chain.screened rnd).verify pk m sig = false

theorem drawn {P d seed k} (l : seed.length = 32) (e : keyGen ml65 Fips204.real .least seed = some k) :
    k ∈ (setting P d).keygen.support := by
  replace e := (Fips204.monotone _ _ _ [] [] [] []).1 _ _ more _ e
  beta_reduce at e
  refine (PMF.mem_support_map_iff ..).2 ⟨fun i => seed[i.val]'(i.2.trans_eq l.symm), PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [show List.ofFn (fun i : Fin 32 => seed[i.val]'(i.2.trans_eq l.symm)) = seed from List.ext_getElem (by simp [l]) fun _ _ _ => by rw [List.getElem_ofFn], e]
  rfl

theorem completes_of {d ns kD kL} (eD : keyGen ml65 Fips204.real .least seedA0 = some (keyA0, kD))
    (eL : keyGen ml65 Fips204.real .least seedA1 = some (keyA1, kL))
    (gL : (signature .MlDsa65 kL (ns ++ listenerLabel)
      (body (form .MlDsa65 d keyA1 kL).«name» (form .MlDsa65 d keyA0 kD).«name»)).isSome)
    (gD : (signature .MlDsa65 kD (ns ++ dialerLabel)
      (body (form .MlDsa65 d keyA1 kL).«name» (form .MlDsa65 d keyA0 kD).«name»)).isSome) :
    let G := setting toy d
    ∃ kD ∈ G.keygen.support, ∃ kL ∈ G.keygen.support, kD.1 ≠ kL.1 ∧ listed kD.1 ∧ listed kL.1 ∧ ∃ ns seed coins b,
      (signed kL.2 (frame (ns ++ listenerLabel) b)).isSome ∧ (signed kD.2 (frame (ns ++ dialerLabel) b)).isSome ∧
      Runs G.toKem G.kdf (identity toy d kD.1 kD.2) (identity toy d kL.1 kL.2) ns seed coins b := by
  intro G
  have mD : (keyA0, kD) ∈ G.keygen.support := drawn (by simp [seedA0, Fips204.Witness.hex, integerToBytes]) eD
  have mL : (keyA1, kL) ∈ G.keygen.support := drawn (by simp [seedA1, Fips204.Witness.hex, integerToBytes]) eL
  have ne : keyA0 ≠ keyA1 ∧ keyA0 ≠ [] ∧ keyA1 ≠ [] := by decide +kernel
  have tD : listed keyA0 := decide_eq_true fillA0
  have tL : listed keyA1 := decide_eq_true fillA1
  simp only [(isGame toy d _ _).1, (isGame toy d [] _).2] at gL gD
  have z (N : Usize) : bytes (zeros N).val = List.replicate N.val 0 := by
    unfold zeros; rw [Array.repeat_val, bytes, List.map_replicate]; rfl
  have pub (s) : (composite toy).pub s = List.replicate 1701 0 := by
    show bytes (zeros 1568#usize).val ++ bytes (zeros 133#usize).val = _
    rw [z, z]; exact (List.replicate_add 1568 133 _).symm
  have ct (e c) : ((composite toy).enc e c).1 = List.replicate 1701 0 := by
    show bytes (zeros 1568#usize).val ++ bytes (zeros 133#usize).val = _
    rw [z, z]; exact (List.replicate_add 1568 133 _).symm
  have bd (l d' : Bytes) : body l d' = l ++ d' ++ (composite toy).pub [] ++ ((composite toy).enc ((composite toy).pub []) []).1 := by
    rw [pub, ct, body, List.append_assoc _ (List.replicate 1701 0), ← List.replicate_add]
  have sg (k x) (h : (signed k x).isSome) : some ((signed k x).getD []) ∈ (G.sign k x).support := by
    obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 h
    rw [stockRefines.2.2.1 toy d k x, e]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  have len : (if G.digests then ml65.pkLen + ml65.sigLen else ml65.sigLen) = if d then 5261 else 3309 := by
    cases d <;> decide
  have run := honestRunOnStandards used deterministic listed G rfl _ mD _ mL ne.2.1 ne.2.2 tD tL
    (fun x => (signed kD x).getD []) (fun x => (signed kL x).getD []) ns [] [] _ (toy_valid _) (toy_opens _ _)
    (right _ _) (bd _ _) (sg _ _ gL) (sg _ _ gD)
  rw [len] at run
  exact ⟨_, mD, _, mL, ne.1, tD, tL, ns, [], [], _, gL, gD, run⟩

theorem standards_apply : StandardsApply := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, fun d => ?_⟩
  have nm : ∀ k, labelled "pq-links/name" k = nameOf k := fun _ => rfl
  have n1 := named_listener
  have n2 := named_dialer
  rw [labelledT_eq (by decide), labelledT_eq (by decide), nm, nm] at n1 n2
  obtain ⟨kL, eL, w1⟩ := answers_spec ((framed_label 24 listenerLabel _ 18 rfl (by decide)).symm ▸ whole_listener)
  obtain ⟨kD, eD, w2⟩ := answers_spec ((framed_label 24 dialerLabel _ 16 rfl (by decide)).symm ▸ whole_dialer)
  obtain ⟨kL', eL', w3⟩ := answers_spec ((framed_label 23 listenerLabel _ 18 rfl (by decide)).symm ▸ n1)
  obtain ⟨kD', eD', w4⟩ := answers_spec ((framed_label 23 dialerLabel _ 16 rfl (by decide)).symm ▸ n2)
  obtain rfl : kL = kL' := (Prod.mk.inj (Option.some.inj (eL.symm.trans eL'))).2
  obtain rfl : kD = kD' := (Prod.mk.inj (Option.some.inj (eD.symm.trans eD'))).2
  cases d with
  | false => exact completes_of (ns := [24]) eD eL (by simpa only [form, Bool.false_eq_true, if_false] using w1) (by
      simpa only [form, Bool.false_eq_true, if_false] using w2)
  | true => exact completes_of (ns := [23]) eD eL (by simpa only [form, if_true] using w3) (by simpa only [form, if_true] using w4)

/-- The challenge for a commitment of zeros, then z = 0 and no hints. -/
def blankSignature : Bytes :=
  Fips204.Witness.hex 48 0x6b9b99b48f99be4eb7f6ae13960a022f7c96f5c02ae618e336bb14b730482196ad79d5e5e5b270c00bb7eecdccefad2e ++
    (List.replicate 640 [0, 0, 8, 0, 128]).flatten ++ List.replicate 61 0
theorem blank_passes : Fips204.Witness.verifies ml65 (.replicate 1952 0) [0] blankSignature [] true = true := by
  decide +kernel
theorem blank_apart : BlankApart := by
  unfold BlankApart
  intro pk
  have f : ¬ Filled ml65 pk := by rw [filled_iff]; decide +kernel
  have e := (Fips204.monotone ml65 Fips204.real pk [0] blankSignature [] []).2.2.1 _ _ more _
    (Fips204.Witness.verifies_spec (.inr (.inl rfl)) blank_passes)
  beta_reduce at e
  refine ⟨⟨[0, 0, 0], blankSignature, @decide_eq_true _ (Classical.propDecidable _) ⟨[], [0], rfl, e⟩⟩, fun rnd m sig => ⟨?_, ?_⟩⟩
  · simp only [screened, f, decide_false, Bool.false_and]
  · simp only [Refine.Chain.screened, f, decide_false, Bool.false_and]

end Refine.ChainLinks.Witness
