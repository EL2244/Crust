import Refine.Graupel.Proof.HashBase
/-! # The collision-resistant hash -/
noncomputable section
namespace Refine.Graupel.Hash
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Finset
open Fips204.Keccak hiding State
open Refine.Mldsa (Took Gives)
open graupel_hash ControlFlow
theorem dig_bytes (d : Str 64#usize) : bytes d.val = List.ofFn (dig d) := (ofFn_fixed 64 _ (by simp)).symm
theorem party_spec (i : U8) (c : Usize) (j : Party) (e : c = UScalar.cast .Usize i) (h : Names i j) :
    hash.number c ⦃ a => bytes a.val = party j ⦄ := by
  have : c.val = j.val + 1 := by rw [e, ← h]; simp
  exact spec_mono (number_spec c (by omega)) fun a ha => by rw [ha, this, party]
theorem batch_loop_spec (l : Slice (Str 64#usize)) (p : wire.Parts) (a : Bytes) (hl : l.length ≤ 8) (h : Holds p ([] ++ [a])) :
    hash.batch_loop ⟨0#usize, l.len⟩ l p ⦃ q => Holds q (a :: (l.val.map dig).map List.ofFn) ⦄ := by
  unfold hash.batch_loop
  refine index_loop _ (fun k q => Holds q (a :: ((l.val.take k).map dig).map List.ofFn)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro k it it' q hk e hq
    simp only [hash.batch_loop.body, e, bind_tc_ok]
    have hk' : k.val < l.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step as ⟨s, hs⟩
    step with part_spec _ _ hq (by have : l.val.length ≤ 8 := hl; simp; omega) (show bytes s.val = _ by rw [hs, to_slice_val, dig_bytes]) (by simp) as ⟨q', h'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hk', List.map_append, List.map_append, ← hd]; exact h'
  · intro it it' q e hq
    simp only [hash.batch_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hq⟩
theorem lock_loop_spec (l : Std.Array (Str 64#usize) 5#usize) (p : wire.Parts) (a : Bytes) (h : Holds p ([] ++ [a])) :
    hash.lock_ciphertexts_loop ⟨0#usize, 5#usize⟩ l p ⦃ q => Holds q (a :: (l.val.map dig).map List.ofFn) ⦄ := by
  have hl : l.val.length = 5 := by simp
  unfold hash.lock_ciphertexts_loop
  refine index_loop _ (fun k q => Holds q (a :: ((l.val.take k).map dig).map List.ofFn)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro k it it' q hk e hq
    simp only [hash.lock_ciphertexts_loop.body, e, bind_tc_ok]
    have hk' : k.val < l.val.length := by scalar_tac
    step as ⟨d, hd⟩
    step as ⟨s, hs⟩
    step with with_spec _ _ hq (by simp) (show bytes s.val = _ by rw [hs, to_slice_val, dig_bytes]) (by simp) as ⟨q', h'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hk', List.map_append, List.map_append, ← hd]; exact h'
  · intro it it' q e hq
    simp only [hash.lock_ciphertexts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hq⟩
theorem bodies_le {t : Task} {x : Bodies} (h : Shaped t x) : (bodiesBytes t x).length ≤ 2 ^ 24 := by
  have h1 := card_le' t.signers; have h2 := t.extra.2
  have : 7 * (t.extra.val + 1) * (64 * #t.signers + 2688) ≤ 56 * (64 * 128 + 2688) := Nat.mul_le_mul (by omega) (by omega)
  rw [bodiesBytes_length h]; omega
theorem byParty_le {I : Finset Attempt} {S : Finset Party} {x : Attempt → ByParty Opener}
    (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) : (byParty x).length ≤ 2 ^ 24 := by
  have : 48 * #I * #S ≤ 48 * 56 * 128 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (card_le' I)) (card_le' S)
  rw [byParty_length h]; omega
theorem shaped_inj {t t' : Task} {x : Bodies} (hn : t.signers.Nonempty) (hn' : t'.signers.Nonempty) (h : Shaped t x)
    (h' : Shaped t' x) : t = t' := by
  have key (a j) : j ∈ t.signers ∧ t.Has a ↔ j ∈ t'.signers ∧ t'.Has a := ((h a).1 j).symm.trans ((h' a).1 j)
  have z (s : Task) : s.Has 0 := by simp [Task.Has]
  have last (s : Task) : s.Has ⟨7 * s.extra + 6, by have := s.extra.2; omega⟩ := by simp only [Task.Has]; omega
  obtain ⟨j, hj⟩ := hn; obtain ⟨j', hj'⟩ := hn'
  have a := ((key _ j).1 ⟨hj, last t⟩).2
  have b := ((key _ j').2 ⟨hj', last t'⟩).2
  simp only [Task.Has] at a b
  have e1 : t.signers = t'.signers := Finset.ext fun i => by simpa [z] using key 0 i
  have e2 : t.extra = t'.extra := Fin.ext (by omega)
  cases t; cases t'; simp_all
theorem bodies_input {E : Evaluator} (v : Digest) {t : Task} {x : Bodies} (hn : t.signers.Nonempty) (h : Shaped t x) :
    ("graupel/view-bodies", [List.ofFn v, numbers t.signers, bodiesBytes t x]) ∈ hashInput (E := E) (.bodies v x) := by
  have e : ∃ t : Task, t.signers.Nonempty ∧ Shaped t x := ⟨t, hn, h⟩
  rw [hashInput, dif_pos e, ← shaped_inj hn e.choose_spec.1 h e.choose_spec.2]; rfl
theorem request_input {E : Evaluator} (v : Digest) (I : Finset Attempt) (μ : Str 64#usize) :
    ("graupel/opening-view", [List.ofFn v, attemptBytes I, List.ofFn (dig μ)]) ∈ hashInput (E := E) (.request v I (bytes μ.val)) := by
  rw [hashInput, if_pos (by simp), dig_bytes]; rfl
theorem openers_input {E : Evaluator} (v : Digest) {I : Finset Attempt} {S : Finset Party} {x : Attempt → ByParty Opener}
    (hI : I.Nonempty) (hS : S.Nonempty) (h : ∀ a, On (fun j => j ∈ S ∧ a ∈ I) (x a)) :
    ("graupel/view-openers", [List.ofFn v, attemptBytes I, numbers S, byParty x]) ∈ hashInput (E := E) (.openers v x) := by
  obtain ⟨a0, ha⟩ := hI; obtain ⟨j0, hj⟩ := hS
  have e1 : ({a | ∃ j, (x a j).isSome} : Finset Attempt) = I := Finset.ext fun a => by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, c⟩ => ((h a j).1 c).2, fun c => ⟨j0, (h a j0).2 ⟨hj, c⟩⟩⟩
  have e2 : ({j | ∃ a, (x a j).isSome} : Finset Party) = S := Finset.ext fun j => by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, c⟩ => ((h a j).1 c).1, fun c => ⟨a0, (h a0 j).2 ⟨c, ha⟩⟩⟩
  simp only [hashInput, e1, e2]
  rw [if_pos h]; rfl

theorem hashes {E : Evaluator} (F : HashInput E → Digest) (H : StandardHash F) : Hashes own F where
  task x handle t e := by
    show hash.task x ⦃ _ ⦄
    unfold hash.task
    step with new_spec as ⟨p0, h0⟩
    step with with_spec _ _ h0 (by simp) e ((taskBytes_le _ _).trans (by norm_num)) as ⟨p1, h1⟩
    refine spec_mono (sha3_spec _ _ "graupel/task" h1 (by unfold hash.label.TASK; decide) (by decide)) fun d hd => ?_
    rw [H _ _ rfl, dig, Rust.fixed, hd]; rfl
  session tid s c coin L g1 g2 := by
    show hash.session tid s c coin ⦃ _ ⦄
    unfold hash.session
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) g1 ((numbers_le _).trans (by norm_num)) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) g2 ((row_entries_le _).trans (by norm_num)) as ⟨p3, h3⟩
    step as ⟨s4, e4⟩
    step with with_spec _ _ h3 (by simp) (show bytes s4.val = _ by rw [e4, to_slice_val, dig_bytes]) (by simp) as ⟨p4, h4⟩
    refine spec_mono (sha3_spec _ _ "graupel/session" h4 (by unfold hash.label.SESSION; decide) (by decide)) fun d hd => ?_
    rw [H _ _ rfl, dig, Rust.fixed, hd]; rfl
  batch sid l hl := by
    show hash.batch sid l ⦃ _ ⦄
    unfold hash.batch
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with part_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with batch_loop_spec l p1 _ hl h1 as ⟨p2, h2⟩
    refine spec_mono (sha3_spec _ _ "graupel/batch" h2 (by unfold hash.label.BATCH; decide) (by decide)) fun d hd => ?_
    rw [H _ _ rfl, dig, Rust.fixed, hd]
  view_bodies rid s y t x ht hx g1 g2 := by
    show hash.view_bodies rid s y ⦃ _ ⦄
    unfold hash.view_bodies
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) g1 ((numbers_le _).trans (by norm_num)) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) g2 (bodies_le hx) as ⟨p3, h3⟩
    refine spec_mono (sha3_spec _ _ "graupel/view-bodies" h3 (by unfold hash.label.VIEW_BODIES; decide) (by decide)) fun d hd => ?_
    rw [H _ _ (bodies_input _ ht hx), dig, Rust.fixed, hd]; rfl
  opening_view view l μ I e := by
    show hash.opening_view view l μ ⦃ _ ⦄
    unfold hash.opening_view
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) e ((attemptBytes_le _).trans (by norm_num)) as ⟨p2, h2⟩
    step as ⟨s3, e3⟩
    step with with_spec _ _ h2 (by simp) (show bytes s3.val = _ by rw [e3, to_slice_val, dig_bytes]) (by simp) as ⟨p3, h3⟩
    refine spec_mono (sha3_spec _ _ "graupel/opening-view" h3 (by unfold hash.label.OPENING_VIEW; decide) (by decide)) fun d hd => ?_
    rw [H _ _ (request_input _ _ _), dig, Rust.fixed, hd]; rfl
  view_openers view l s y I S x hI hS hx g1 g2 g3 := by
    show hash.view_openers view l s y ⦃ _ ⦄
    unfold hash.view_openers
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) g1 ((attemptBytes_le _).trans (by norm_num)) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) g2 ((numbers_le _).trans (by norm_num)) as ⟨p3, h3⟩
    step with with_spec _ _ h3 (by simp) g3 (byParty_le hx) as ⟨p4, h4⟩
    refine spec_mono (sha3_spec _ _ "graupel/view-openers" h4 (by unfold hash.label.VIEW_OPENERS; decide) (by decide)) fun d hd => ?_
    rw [H _ _ (openers_input _ hI hS hx), dig, Rust.fixed, hd]; rfl
  view_values view l y v g1 g2 := by
    show hash.view_values view l y ⦃ _ ⦄
    unfold hash.view_values
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) g1 ((attemptBytes_le _).trans (by norm_num)) as ⟨p2, h2⟩
    step with with_spec _ _ h2 (by simp) g2 (by have := valuesBytes_length v; have := entries_le v; omega) as ⟨p3, h3⟩
    refine spec_mono (sha3_spec _ _ "graupel/view-values" h3 (by unfold hash.label.VIEW_VALUES; decide) (by decide)) fun d hd => ?_
    rw [H _ _ rfl, dig, Rust.fixed, hd]; rfl
  ciphertext x y ct g1 g2 := by
    show hash.ciphertext x y ⦃ _ ⦄
    unfold hash.ciphertext
    step with new_spec as ⟨p0, h0⟩
    step with with_spec _ _ h0 (by simp) g1 (by rw [ringBytes_length]; norm_num) as ⟨p1, h1⟩
    step with with_spec _ _ h1 (by simp) g2 (by rw [ringBytes_length]; norm_num) as ⟨p2, h2⟩
    refine spec_mono (sha3_spec _ _ "graupel/ciphertext" h2 (by unfold hash.label.CIPHERTEXT; decide) (by decide)) fun d hd => ?_
    rw [H _ _ rfl, dig, Rust.fixed, hd]; rfl
  half x c g := by
    show hash.ciphertext_half x ⦃ _ ⦄
    unfold hash.ciphertext_half
    step with new_spec as ⟨p0, h0⟩
    step with with_spec _ _ h0 (by simp) g (by rw [ringBytes_length]; norm_num) as ⟨p1, h1⟩
    refine spec_mono (sha3_spec _ _ "graupel/ciphertext-half" h1 (by unfold hash.label.CIPHERTEXT_HALF; decide) (by decide)) fun d hd => ?_
    rw [H _ _ rfl, dig, Rust.fixed, hd]; rfl
  lock v l halves g := by
    show hash.lock_ciphertexts v l ⦃ _ ⦄
    unfold hash.lock_ciphertexts
    step with new_spec as ⟨p0, h0⟩
    step as ⟨s1, e1⟩
    step with with_spec _ _ h0 (by simp) (show bytes s1.val = _ by rw [e1, to_slice_val, dig_bytes]) (by simp) as ⟨p1, h1⟩
    step with lock_loop_spec l p1 _ h1 as ⟨p2, h2⟩
    refine spec_mono (sha3_spec _ _ "graupel/lock-ciphertexts" h2 (by unfold hash.label.LOCK_CIPHERTEXTS; decide) (by decide)) fun d hd => ?_
    rw [H _ _ rfl, dig, Rust.fixed, hd, g]

theorem key_id (x : Slice U8) (hx : x.length ≤ 2 ^ 24) :
    own.hash_key_id x ⦃ d => bytes d.val = sha3 64 (hashBytes ("graupel/key", [bytes x.val])) ⦄ := by
    show hash.key_id x ⦃ _ ⦄
    unfold hash.key_id
    step with new_spec as ⟨p0, h0⟩
    step with with_spec _ _ h0 (by simp) rfl (by simpa using hx) as ⟨p1, h1⟩
    exact sha3_spec _ _ "graupel/key" h1 (by unfold hash.label.KEY; decide) (by decide)

theorem report : Reports own fun x => fix 64 (sha3 64 (hashBytes ("graupel/report", [x]))) := by
    intro x hx
    show hash.report x ⦃ _ ⦄
    unfold hash.report
    step with new_spec as ⟨p0, h0⟩
    step with with_spec _ _ h0 (by simp) rfl (by simpa using hx) as ⟨p1, h1⟩
    refine spec_mono (sha3_spec _ _ "graupel/report" h1 (by unfold hash.label.REPORT; decide) (by decide)) fun d hd => ?_
    rw [dig, Rust.fixed, hd]; simp
end Refine.Graupel.Hash
