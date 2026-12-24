import Refine.MoulinMajorityFull.Main.BaseField
import Refine.MoulinMajorityFull.Main.BaseFips
import Refine.MoulinMajorityFull.Main.BaseWitness
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWeighSpec
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.FipsEval
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Sponge
import Refine.MoulinMajorityFull.Proof.SpongeRead
import Refine.MoulinMajorityFull.Proof.StreamSpent
import Shared.Games.Base.Mean
/-! # The claims on hash.rs and fips.rs hold -/
open Rust
open MoulinMajority moulin_majority_full_hash.hash
noncomputable section
namespace Refine.MoulinMajorityFull.Base
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Refine.MoulinMajorityFull.Code Refine.MoulinMajorityFull.Keccak

theorem eq_of {α : Type} {x : Result α} {a : α} (h : x ⦃ r => r = a ⦄) : x = ok a := by
  obtain ⟨r, e, rfl⟩ := spec_imp_exists h
  exact e

theorem standard_is (X : Tables) : Standard (standard X) :=
  ⟨standard_hash X, standard_g X, standard_prf X, standard_shake256 X, standard_shake128 X, fun rho => by
    simp only [Common.ExpandA.expandA, Fips.ev_each, map_eq_pure_bind, Fips.ev_bind]; rfl⟩
theorem has_standard : HasStandard := ⟨⟨zeroExt⟩, fun X => ⟨standardExt X, standard_is _, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem length_of_ofFn {l : List U8} {n} {f : Fin n → Fin 256} (h : bytes l = .ofFn f) : l.length = n := by
  simpa using congrArg List.length h
theorem source_code (new hedge : Slice U8) (calls : U64) (h1 : Fits new.val) (h2 : Fits hedge.val) :
    Starts (seeded new hedge calls) 136#usize
      (cshake256 [] (_root_.MoulinMajority.label "source") (encode [bytes new.val, bytes hedge.val, _root_.MoulinMajority.le 8 calls.val])) := by
  unfold Starts Gives seeded
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (cshake_spec _ (by simp only [Named, Rust.toStr, Slice.from_val, List.length_take]; exact (Nat.min_le_right ..).trans_lt (by decide +kernel)) _ ?_) fun s h =>
    spec_mono (cshake_finish (labelled_ne _) h) fun t ⟨f, e⟩ => ⟨f, ?_⟩
  · simpa [AllFit, Array.make, Fits] using ⟨h1, h2⟩
  · rw [e, (spells_toStr "source" (by decide +kernel)).labelled, ← u64_to_le]
    simp only [Array.val_to_slice, Array.make, Array.from_val, parts, List.map_cons, List.map_nil]
theorem sourced : Sourced := fun X l h new hedge calls purpose h1 h2 h3 h4 e1 e2 e3 fits hX => by
  refine spec_mono (source_code new hedge calls ((length_of_ofFn e1).trans_lt (by decide)) fits) fun s ⟨f, e⟩ => ⟨f, ?_⟩
  rw [e1, e2, ok.injEq] at e
  have h5 : (h.aim purpose.val).Gives := h4
  have e4 : (h.aim purpose.val).fresh.1 = some (encode [.ofFn (h.tape 0), h.hedge, _root_.MoulinMajority.le 8 calls.val]) := by
    rw [e3]; simp only [Host.fresh, if_pos h5]; rfl
  simp only [link.line.Line.fresh, link.line.Line.bare, Line.fresh, Line.onHost, e4, h1, h2, h3, X.calls.g_eq,
    Option.isNone_some, Bool.false_and, Bool.false_eq_true, if_false]
  rw [hX, e]; rfl
theorem standards : Standards := by
  let X := standardExt zeroExt
  have S : Standard X.toTables := standard_is _
  obtain ⟨⟨d1, d2, d3⟩, ⟨s1, s2, s3, -, -, -⟩, -⟩ := sponged X
  have g s y : X.calls.g s y = cshake256 [] s y := X.calls.g_eq ▸ S.g s y
  have p k s y : X.calls.prf k s y = kmacxof256 k y s := X.calls.prf_eq ▸ S.prf k s y
  refine ⟨fun p => ?_, fun l p a b => (d1 l p a b (S.hash _)).trans (digestOf_eq X (S.hash _)),
    fun l p a b => (d2 l p a b (S.hash _)).trans (digestOf_eq X (S.hash _)),
    fun l y a => (d3 l y a (S.hash _)).trans (digestOf_eq X (S.hash _)),
    fun l x a b => g .. ▸ s1 l x a b (S.g ..),
    fun k l x a b c => g .. ▸ s2 k l x a b c (S.g ..), fun k l x a b c => p .. ▸ s3 k l x a b c (S.prf ..), source_code,
    fun x => ⟨spec_mono (shake_code 136#usize rate136 x) fun _ h => ⟨h.1, by rewrite [shake256_form]; exact congrArg ok h.2.symm⟩,
      spec_mono (shake_code 168#usize (by unfold Rate; decide) x) fun _ h => ⟨h.1, by rewrite [shake128_form]; exact congrArg ok h.2.symm⟩⟩,
    fun _ rate t h => spec_mono h fun s ⟨f, e⟩ => ⟨f, ?_⟩, fun _ _ out h => fill_flows h out, fun N _ _ h => bytes_flows N h⟩
  · induction p with
    | nil => rfl
    | cons s p ih => rw [List.flatMap_cons, encodeString_eq, ← ih, ← encode_append]; rfl
  · have e : hash.opened rate t = Keccak.read s := by simpa using e
    have : rate.val = s.held.val.length := by
      have := congrArg (fun x : hash.Stream => x.held.val.length) e
      simpa [hash.opened, Keccak.read] using this
    exact e ▸ opened_is rate (by have := f.2.1; have := f.2.2.2.1; omega) t

theorem oracles (X : Rust.Ext) : Oracles X :=
  ⟨fun _ _ p h => eq_of (hash_spec h p), fun _ _ p h => eq_of (hash_owned_spec h p),
    fun _ _ y _ h e => eq_of (hash_encoded_parts h y e),
    fun _ _ y h => eq_of (hash_long_spec h y), fun _ _ p h => g_spec h p, fun k _ _ p h => g_under_spec k h p,
    fun k _ _ p h => prf_spec k h p, fun p => ⟨shake256_spec p, shake128_spec p⟩, four_new_spec, four_of_spec⟩
theorem encodings : Encodings :=
  ⟨encode_spec', encode_owned_spec', spans_most_spec, spans_spec, spans_as_spec, fun _ _ _ => Decodes.game,
    fun a b _ => Code.of_spec a b, digest_spec⟩
theorem draws (X : Rust.Ext) : Draws X :=
  ⟨fun _ _ => Opens.at, fun _ _ out h => fill_spec h out, fun N _ _ h => bytes_spec N h,
    fun _ _ _ n h hn => ⟨h.first hn, h.past n⟩, fun _ _ out h => words_four_spec h out,
    fun N _ _ _ m bits h a b c => ⟨draw_spent N h m bits a b c, draw_spec N h m bits a b c⟩,
    fun L _ _ w h => value_spec L h rfl rfl w,
    fun L streams count into starts adds g w a b c d e f i => ⟨fun u => draws_into_spent L w streams count into starts adds g a b c u d e f i,
      fun u => draws_into_spec L w streams count into starts adds g a b c u d e f i⟩⟩
open Refine.MoulinMajorityFull.Fips in
theorem products : Products :=
  ⟨fun _ _ _ => ntt_spec, fun _ _ _ => inverse_ntt_spec, fun _ _ _ c j c' j' h => entry_spec h c j c' j',
    fun _ _ _ _ _ h v => ⟨apply_spec h v, times_spec h v⟩, fun _ _ => Fips.of_spec, fun _ _ _ _ _ h => challenge_times_spec h,
    fun _ _ _ _ _ h t => Fips.new_spec h t, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
open Refine.MoulinMajorityFull.Fips in
theorem steps (X : Rust.Ext) : Steps X :=
  ⟨expand_spec, fun ct h => ⟨ball_spec ct h, sample_spec ct h⟩, fun mu _ _ => ctilde_spec mu, fun _ _ _ _ => tr_spec,
    fun _ _ _ _ M h => mu_spec h M, fun _ _ _ _ M sig h => verifies_spec h M sig, fun _ _ _ => rfl,
    fun _ _ _ _ mu c _ _ _ _ h full hz hx h1 => signature_spec h mu c full hz hx h1⟩
theorem fields : Fields :=
  ⟨⟨fpLaws, kpElemLaws, rfl, rfl, rfl, rfl, rfl⟩, ⟨fqLaws, kqElemLaws, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨fpLaws, lpElemLaws, rfl, rfl, rfl, rfl, rfl⟩, ⟨fqLaws, lqElemLaws, rfl, rfl, rfl, rfl, rfl⟩,
    fun L _ _ _ _ _ A r a b h8 hr h => weigh_spec L A (Nat.pos_of_ne_zero fun e => by
      subst e; exact zero_ne_one (A.coords.injective (Subsingleton.elim ..))) h8 r a b hr
      (fun x m => h x (List.mem_append_left _ m)) fun x m => h x (List.mem_append_right _ m),
    residue_spec, spread_spec, phase_spec⟩
theorem others : Others :=
  ⟨fp_reduce_sum_spec, fp_times_spec, fp_centred_spec, ⟨fun a => eq_of (fp_value_spec a), fun a => eq_of (fq_value_spec a)⟩,
    ⟨fp_pow_spec, fq_pow_spec⟩, kp_of_spec, kp_scale_spec, kp_matrix_spec, kp_under_spec,
    fun v h => spec_mono (inverse_roots_spec v h) fun _ e => ⟨e.2, e.1.trans (List.map_congr_left fun x _ => by
      unfold invRootOf; split <;> rfl)⟩⟩
theorem decoded : Decoded := fun _ => sigOf_sigEncode
end Refine.MoulinMajorityFull.Base
