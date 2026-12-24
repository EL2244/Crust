import Refine.Nunatak.Proof.Signer.Views
import Refine.Nunatak.Proof.Signer.Bytes
import Refine.Nunatak.Proof.Signer.ProvingBase
import Refine.Nunatak.Proof.Party.Marks
/-! # Small parts of the two proofs of the exchange -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine Prove
open Aeneas.Std.WP

/-- What the proofs of src/proof.rs and the relations of src/adder.rs give. -/
structure Proofs [nunatak.Ext] : Prop where
  laws : Check.GfLaws
  proves : Check.Proves Check.gfReading nunatak.field.Gf256.Insts.NunatakFieldFieldU8
  relations : Relations
theorem levels_eq : (nunatak.params.LEVELS : Usize).val = 5 := by simp [nunatak.params.LEVELS]
theorem eq_levels (i : Usize) : i = nunatak.params.LEVELS ↔ i.val = 5 :=
  ⟨fun e => e ▸ levels_eq, fun e => UScalar.eq_of_val_eq (e.trans levels_eq.symm)⟩
theorem coin_of_spec (i : Usize) (v : Slice U8) (z) (hv : v.val.length = 32) : coin_of i v z ⦃ c =>
    if i.val = 0 then ∃ s, c = .Weights s ∧ s.val = v.val else c = .Point z ⦄ := by
  unfold coin_of
  split
  · rename_i e
    step as ⟨s, back, hs, hb⟩
    step as ⟨s1, h1⟩
    rw [if_pos (by simp [e])]
    exact ⟨_, rfl, by simp [hb, h1, hv]⟩
  · rename_i e
    simp only [spec_ok]
    rw [if_neg fun x => e (by scalar_tac)]
    trivial
theorem coin_bytes_point [nunatak.Ext] (T : Proofs) (z) :
    coin_bytes (.Point z) ⦃ r => ∃ a, r = .Ok a ∧ bytes a.val = fieldBytes (gf z) ⦄ := by
  unfold coin_bytes
  step as ⟨s, back, hs, hb⟩
  refine spec_bind (T.laws.1.to_bytes z s trivial (by simp [hs]; rfl)) fun s1 h1 => ?_
  have l : s1.val.length = 32 := by
    have := congrArg List.length h1
    rw [(T.laws.1.code _).1] at this
    exact (List.length_map _).symm.trans this
  simp only [spec_ok]
  exact ⟨_, rfl, by rw [← show bytes s1.val = fieldBytes (gf z) from h1]; simp [hb, l]⟩
theorem ofNat_five {k : ℕ} (h : k < 5) : Fin.ofNat 5 k = ⟨k, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
theorem fieldAt_self (e : GF) : fieldAt (fieldBytes e) 0 = e := by simpa using fieldAt_fieldBytes (y := []) e
theorem peer_coins (f : Fixed S I P x) : IsCoins x.peer_coins ((I.seedD I.sid).coins I.other) :=
  ⟨by rw [f.coins.1]; exact fieldAt_self _, f.coins.2⟩
theorem kept_refl (x : nunatak.engine.Signer) : Kept x x := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem element_of {D v D'} (h : cut 32 D = .ok (v, D')) : element D = .ok (fieldAt v 0, D') := by
  simp only [element, run_map, h]
theorem element_err {D e} (h : cut 32 D = .error e) : element D = .error e := by simp only [element, run_map, h]
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem vals_at (m : LevelVals gfField) (p : Fin 128) : Check.Field.vals gfField m p = m p := dif_pos p.isLt
theorem flag_byte (b : Bool) : bytes [UScalar.cast_fromBool .U8 b] = flag b := by cases b <;> rfl
theorem enc_length (e : GF) : (fieldBytes e).length = 32 := by simp [fieldBytes]
theorem flat_length (n : ℕ) (g : ℕ → GF) : ((List.range n).flatMap fun i => fieldBytes (g i)).length = 32 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [enc_length]; omega
theorem first_sum : (I.firstTables P st).1.sum = signerSlots I.rq.plan := by rw [first_shape, signer_slots]
theorem second_sum (j) : (I.secondTables st j).1.sum = signerSlots I.rq.plan := by rw [second_shape, signer_slots]
theorem gives_pad {s f} {c : Prop} [Decidable c] :
    Mldsa.Gives s f (Check.place gfR f 0 (if c then 1 else 0)) ↔ Mldsa.Gives s f (if c then 32 else 0) := by
  rw [place_gf]; split <;> rfl
theorem part_congr {p : nunatak.adder.Part} {w : ℕ} {r r' : ℕ → List (List Adder.Bit × Adder.Bit)} (h : IsPart p w r) (hw : 0 < w)
    (e : ∀ c < 64 * w, r' c = r c) : IsPart p w r' := by
  unfold IsPart at *
  rw [e 0 (by omega)]
  exact ⟨h.1, h.2.1, fun c hc => e c hc ▸ h.2.2 c hc⟩
/-- The second verifier's part of signer j's proof on one side, once its openings are done. -/
theorem part_peer (T : Relations) {side e planes d} (first : Bool) (j : Protocol.Signer) (hj : signerOf first = j)
    (sh : shape side = (modelSide side).shape) (a : EvalAt I P st side e ((modelSide side).n - 3))
    (g : GotAt I st (modelSide side) planes d) (hd : (modelSide side).n - 3 ≤ d) (w₀ : 0 < sideWords I (modelSide side))
    (w₁ : sideWords I (modelSide side) < 2 ^ 20) : nunatak.adder.signer_peer side first e.r e.opened planes ⦃ p =>
      IsPart p (sideWords I (modelSide side)) (flat (modelSide side) fun k c => Adder.signerRel₂ (modelSide side).shape j
        (I.indices st _ k c).2 (I.openedOn st _ k c) (I.sentOn st false _ k c)) ⦄ := by
  obtain ⟨⟨r, hr, A⟩, -, -, o⟩ := a
  have n : (shape side).n = (modelSide side).n := by rw [sh]; rfl
  refine spec_mono (T.signerPeer side _ first e.r e.opened planes r w₁ A.known A.opened (n ▸ g.1)) fun p hp =>
    part_congr hp w₀ fun c hc => ?_
  rw [sh, hj, hr]
  refine signerRel₂_congr _ _ _ (fun q a b => ?_) fun q a b => ?_
  · rw [byPlace, if_pos a, (o c hc).2 _ (by omega), show 3 + (q - 3) = q by omega]; rfl
  · rw [byPlace, if_pos a, g.2 c hc _ (by omega), show 3 + (q - 3) = q by omega]; rfl

end Refine.Nunatak.Engine.Exchange
