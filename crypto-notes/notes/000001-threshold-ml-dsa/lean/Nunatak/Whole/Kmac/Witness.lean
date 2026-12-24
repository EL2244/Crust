import Nunatak.Whole.Kmac.Proof.Join
import Nunatak.Engine.Keygen.Witness.Field
import Nunatak.Engine.Witness.Labels
/-! # Witnesses and controls for the step to KMAC

The premise on the field is met by the design's reading. The step from records to bytes fails for a program that reads the other
entry of an answer, and the terms under many keys and under one key see a weak function in place of KMAC. -/
noncomputable section
namespace Nunatak.Whole.Kmac.Witness
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels (Sure sure_map under_keeps_none)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- **The design's reading of its field**: the map from eleven values below `q` to the element with these coefficients, that of `x^0`
first, is a bijection, and the field has more than `2^16` elements. -/
theorem crate_reading : (∃ ι : (Fin 11 → Fq) ≃ Keygen.Witness.design.E,
    ∀ v, ι v = ∑ t : Fin 11, v t • (AdjoinRoot.root (Polynomial.X ^ 11 - Polynomial.C (2 : ZMod q))) ^ t.val) ∧
    2 ^ 16 < Fintype.card Keygen.Witness.design.E := by
  let pb := AdjoinRoot.powerBasis Keygen.Witness.poly_ne
  have hd : pb.dim = 11 := Keygen.Witness.natDegree_poly
  let b := pb.basis.reindex (finCongr hd)
  refine ⟨⟨b.equivFun.symm.toEquiv, fun v => ?_⟩, Keygen.Witness.design_card.2⟩
  show b.equivFun.symm v = _
  rw [Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [b, pb]
variable {G : Keygen.FieldQ} {L : ℕ} (d : (Fin 11 → Fq) ≃ G.E)
/-- One call at the name `x`, and a test of the first bit of the pair key in key generation's record against `b`. -/
def look (x : Keygen.Name) (b : ZMod 2) :
    Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) Prop :=
  (fun y => y.2.pair 0 = b) <$> call (R := Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) (.inr ((), x))
/-- That test at the name of a batch, against the fixed entry, which no game reads there. -/
def peek : Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) Prop :=
  look (.inl 0) ((Classical.arbitrary (Keygen.KRec G)).pair 0)
theorem random_half (x b) : Env.closed.Pr (aside (fun _ => unif (Raw L × Keygen.KRec G)) (look x b)) = 1 / 2 := by
  let flip : Raw L × Keygen.KRec G → Raw L × Keygen.KRec G := fun v => (v.1, { v.2 with pair := fun i => v.2.pair i + 1 })
  have inv : ∀ v, flip (flip v) = v := fun v => by simp only [flip, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero]
  have half : mean (unif (Raw L × Keygen.KRec G)) (fun v => ind (v.2.pair 0 = b)) = 2⁻¹ := by
    have a := mean_unif_equiv (⟨flip, flip, inv, inv⟩ : _ ≃ _) fun v => ind (v.2.pair 0 = b)
    have e := mean_ind_add_not (unif (Raw L × Keygen.KRec G)) fun v => v.2.pair 0 = b
    have c : ∀ x b : ZMod 2, x + 1 = b ↔ ¬ x = b := by decide
    simp only [Equiv.coe_fn_mk, flip, c] at a
    rw [a, ← two_mul] at e
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at e)
  rw [Env.pr_eq_mean]
  simp only [aside, look, mean_lawWith_map, mean_lawWith_serve, lawWith_call,
    under_keeps_none _ _ (T := fun _ : Unit × Keygen.Name => (none : Option (Raw L × Keygen.KRec G))) rfl, mean_map, half, mean_const]
  simp
theorem sure_half {F : PairKey → Keygen.Name → Raw L × Keygen.KRec G} {x b} (h : ∀ k, (F k x).2.pair 0 = b) :
    prfMany Env.closed F (look x b) = 1 / 2 := by
  have one : Env.closed.Pr (Prod.fst <$> (look x b).serve (underKeys F) fun _ => none) = 1 := by
    refine Labels.Sure.pr ?_ _
    unfold look
    rw [serve_map, serve_call]
    simp only [underKeys, Functor.map_map]
    exact sure_map _ fun _ => h _
  rw [prfMany, one, random_half]; norm_num
/-- **The joined records are no PRF as one record**: one call tells them from random ones, for every `K` and `kg`. -/
theorem told (K : PairKey → Bytes × ℕ → Fin 256) (kg : PairKey → Keygen.Str64 → Keygen.KRec G) :
    prfMany Env.closed (joint L K kg) peek = 1 / 2 := sure_half fun _ => rfl
/-- **The term of that call is 0**, for every `K`. -/
theorem peek_term (K : PairKey → Bytes × ℕ → Fin 256) : term (L := L) d K peek = 0 := by
  have t : Sure (toKmac (L := L) d true (peek (G := G))) := by
    unfold toKmac peek look
    rw [serve_map, serve_call]
    simp only [answer, Functor.map_map]
    exact sure_map _ fun _ => .inl (by simp [Kmac.readAt])
  have f : Sure (Not <$> toKmac (L := L) d false (peek (G := G))) := by
    unfold toKmac peek look
    rw [serve_map, serve_call]
    simp only [answer, Functor.map_map]
    exact sure_map _ fun _ => by simp [Kmac.readAt, FitsAt]
  have t0 : prfMany Env.closed K (toKmac (L := L) d true (peek (G := G))) = 0 :=
    sub_eq_zero.2 (((t.under _ _).pr _).trans ((t.under _ _).pr _).symm)
  have n : ∀ D : Prog (Empty ⊕ Unit × Bytes × ℕ) (Two (fun _ => Unit) fun _ => Fin 256) Prop,
      prfMany Env.closed K (Not <$> D) = - prfMany Env.closed K D := fun D => by
    unfold prfMany
    rw [serve_map, Functor.map_map, ← Functor.map_map Prod.fst Not, Env.pr_not, aside_map, Env.pr_not]
    ring
  have f0 : prfMany Env.closed K (Not <$> toKmac (L := L) d false (peek (G := G))) = 0 :=
    sub_eq_zero.2 (((f.under _ _).pr _).trans ((f.under _ _).pr _).symm)
  rw [n, neg_eq_zero] at f0
  rw [term, t0, f0, max_self]
/-- **That call is not blind**, so the step from records to bytes rests on `Blind`. -/
theorem peek_not_blind (d : (Fin 11 → Fq) ≃ G.E) : (peek (G := G) (L := L)).via masking ≠ peek := fun h => by
  have := term_le d (fun _ _ => 0) (n := 0) h (by exact ⟨le_rfl, fun _ => trivial⟩)
  rw [told, peek_term] at this
  norm_num at this
/-- **The term sees a weak function.** Take a function whose first byte on the stream of the pair key at the name 0 is zero under each
key. A blind program with one call has a term of at least `1/2 - 2^-307`. -/
theorem weak_caught (K : PairKey → Bytes × ℕ → Fin 256) (hK : ∀ k, K k (input 0 .pair 0, 0) = 0) :
    (look (G := G) (L := L) (.inr 0) 0).via masking = look (.inr 0) 0 ∧ 1 / 2 - 1 / 2 ^ 307 ≤ term (L := L) d K (look (.inr 0) 0) := by
  have := term_le d K (n := 1) (D := look (G := G) (L := L) (.inr 0) 0) rfl ⟨by simp [atRun], fun _ => trivial⟩
  rw [sure_half fun k => by simp [joint, design, recordOf, Labels.bitsAt, Nunatak.Adder.bit, hK]] at this
  have a := (le_abs_self _).trans this
  push_cast at a
  exact ⟨rfl, by linarith⟩
/-- With one handle, every program uses one key at most. -/
theorem handles_unit {X Y : Type} (n : ℕ) (p : Prog (Empty ⊕ Unit × X) (Two (fun _ => Unit) fun _ => Y) Prop) (s : Finset Unit) :
    Handles (n + 1) p s := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih =>
    rcases x with e | y
    · exact e.elim
    exact ⟨(Finset.card_le_univ _).trans (by simp), fun r => ih r _⟩
theorem term_unit (K : PairKey → Bytes × ℕ → Fin 256) (n : ℕ)
    (S : Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) Prop) :
    term d K S = oneKey K (n + 1) (toKmac d · S) := oneKey_eq K (S := (toKmac d · S)) fun _ => handles_unit n _ _
/-- **The term under one key sees that function too.** -/
theorem oneKey_weak (K : PairKey → Bytes × ℕ → Fin 256) (hK : ∀ k, K k (input 0 .pair 0, 0) = 0) :
    1 / 2 - 1 / 2 ^ 307 ≤ oneKey K 1 (toKmac (L := L) d · (look (G := G) (.inr 0) 0)) :=
  (weak_caught d K hK).2.trans_eq (term_unit d K 0 _)
/-- **The term under one key is 0 at `peek`**, for every `K` and every count of keys from one on. At the name of a batch the test of the
samplers cannot fire, and `Witness.Names` has the controls at the name of a run. -/
theorem oneKey_peek (K : PairKey → Bytes × ℕ → Fin 256) (n : ℕ) : oneKey K (n + 1) (toKmac (L := L) d · (peek (G := G))) = 0 :=
  (term_unit d K n peek).symm.trans (peek_term d K)
/-- **The count of keys counts**: a program that calls two handles does not meet the bound of one key. -/
theorem handles_counts : ¬ Handles (O := Empty) (RO := fun _ => Unit) (H := Bool) (X := Unit) (Y := Unit) 1
    (.ask (.inr (true, ())) fun _ => .ask (.inr (false, ())) fun _ => .ret True) ∅ := by
  rintro ⟨-, h⟩
  have := (h ()).1
  simp at this
/-- **The samplers have no cap.** At the function that gives 255 everywhere, the stream of the dealt values holds no candidate to keep,
and the record holds the next candidate, `2^23 - 1`, reduced modulo `q`. -/
theorem stuck (k : PairKey) (s : Keygen.Str64) :
    ¬ Labels.belowQ.Finds (fun _ => 255) 0 ∧ (design d (fun _ _ => 255) k s).dealt 0 = (8388607 : ℕ) :=
  ⟨by rintro ⟨t, h⟩; simp [Labels.belowQ, Labels.low23, q] at h, by simp [design, recordOf, Labels.residue, Labels.low23]⟩
/-- **The sizes of the queries** at `L = 350,053`: `2^27` bytes for a delivery, `2^31.3` for a run, `2^29.4` for a record of a batch,
`2^36.5` for 138 of them, and `2^100.5` for `2^64` times as many. A name has 22 or 2,514 streams. -/
theorem sizes : let r := 5123456 + 2050 * 350053
    (2 ^ 27 < 500 * 270656 ∧ (500 * 270656) ^ 10 < 2 ^ 271) ∧ (2 ^ 313 < (10000 * 270656) ^ 10 ∧ (10000 * 270656) ^ 10 < 2 ^ 314) ∧
      (2 ^ 294 < r ^ 10 ∧ r ^ 10 < 2 ^ 295) ∧ (2 ^ 365 < (138 * r) ^ 10 ∧ (138 * r) ^ 10 < 2 ^ 366) ∧
      (2 ^ 1005 < (2 ^ 64 * 138 * r) ^ 10 ∧ (2 ^ 64 * 138 * r) ^ 10 < 2 ^ 1006) ∧
      ∑ l : Label, l.items = 22 ∧ ∑ l : Labels.Label, l.items + 2 * 1025 = 2514 := by
  decide +kernel
/-- **Further figures.** Six samplers in each of 500 records give less than `2^-307`, and three terms at a solver's work `2^128` lie between `2^-127`
and `2^-126`. At pads of `2^20` bytes a record of a batch has `2^31` bytes, 138 of them `2^38.1`, and the bound of `Total` at `2^64` asks is
`2^102.1`. At `L = 350,053` that bound is `2^100.5`. -/
theorem figures : let r := 5123456 + 2050 * 2 ^ 20
    let t (r : ℕ) := 10000 * 270656 + r * (138 * 2 ^ 64 + 2)
    6 * 500 * 2 ^ 307 < 2 ^ 320 ∧ (2 ^ 256 < 3 * 2 ^ 128 * 2 ^ 127 ∧ 3 * 2 ^ 128 * 2 ^ 126 < 2 ^ 256) ∧ r = 2154704256 ∧
      (2 ^ 310 < r ^ 10 ∧ r ^ 10 < 2 ^ 311) ∧ (2 ^ 381 < (138 * r) ^ 10 ∧ (138 * r) ^ 10 < 2 ^ 382) ∧
      (2 ^ 1021 < t r ^ 10 ∧ t r ^ 10 < 2 ^ 1022) ∧
      2 ^ 1005 < t (5123456 + 2050 * 350053) ^ 10 ∧ t (5123456 + 2050 * 350053) ^ 10 < 2 ^ 1006 := by
  decide +kernel
end Nunatak.Whole.Kmac.Witness
