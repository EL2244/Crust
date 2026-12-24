import Nunatak.Whole.Bytes.Kmac.Proof.Transfer
import Nunatak.Whole.Kmac.Witness
import Nunatak.Engine.Keygen.Witness.Wire
import Nunatak.Engine.Keygen.Witness.WireCode
/-! # Witnesses and controls for the step to KMAC on the byte game

The premises are met at the design's sizes, and honest parties finish the byte game at the design's records. The step from
records to bytes fails for a program that reads a fixed entry, and the terms under many keys and under one key see a function
that is weak on the links' label. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac.Witness
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels (Sure sure_map under_keeps_none)
open Nunatak.Whole.Kmac (oneKey oneKey_eq)
open Nunatak.Whole.Kmac.Witness (handles_unit)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- **The premises on the field and the code are met together at the design's sizes.** -/
theorem met : Nonempty ((Fin 11 → Fq) ≃ Keygen.Witness.design.E) ∧ 2 ^ 16 < Fintype.card Keygen.Witness.design.E ∧
    Nonempty (Keygen.Wire.Code Keygen.Witness.design 34529) :=
  ⟨⟨Whole.Kmac.Witness.crate_reading.1.choose⟩, Whole.Kmac.Witness.crate_reading.2, ⟨Keygen.Wire.Witness.code_at_design.choose⟩⟩
variable {G : Keygen.FieldQ} {L L' : ℕ} (ι : (Fin 11 → Fq) ≃ G.E)
/-- **Honest parties finish the byte game at the design's records**, but for the failures of ML-KEM. -/
theorem plays (κ : Keygen.Kem) (D : Keygen.Wire.Code G L') (nm Mac) (K : PairKey → Bytes × ℕ → Fin 256) (c expandA roles) :
    1 - 3 * κ.fails ≤ Keygen.Wire.realPr D nm Mac (joint L K (design L' ι K)) c expandA
      (Keygen.Wire.Witness.control (κ := κ) D nm Mac (joint L K (design L' ι K)) c expandA roles) :=
  Keygen.Wire.Witness.bytesComplete G κ (Raw L) L' D nm Mac _ expandA c roles
/-- One call at the name `x`, and a test of the first bit of one key of the links' MAC against `b`. -/
def look (x : Keygen.Name) (b : ZMod 2) :
    Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) Prop :=
  (fun y => y.1.2.1 (2, 0) 0 = b) <$> call (R := Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) (.inr ((), x))
/-- That test at the name of a batch, against the fixed entry, which no game reads there. -/
def peek : Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) Prop :=
  look (.inl 0) ((Classical.arbitrary (Keygen.Wire.Link L')).1 (2, 0) 0)
theorem random_half (x b) : Env.closed.Pr (aside (fun _ => unif (Both L L' × Keygen.KRec G)) (look x b)) = 1 / 2 := by
  let flip : Both L L' × Keygen.KRec G → Both L L' × Keygen.KRec G := fun v => ((v.1.1, (fun p i => v.1.2.1 p i + 1, v.1.2.2)), v.2)
  have inv : ∀ v, flip (flip v) = v := fun v => by simp only [flip, add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero]
  have half : mean (unif (Both L L' × Keygen.KRec G)) (fun v => ind (v.1.2.1 (2, 0) 0 = b)) = 2⁻¹ := by
    have a := mean_unif_equiv (⟨flip, flip, inv, inv⟩ : _ ≃ _) fun v => ind (v.1.2.1 (2, 0) 0 = b)
    have e := mean_ind_add_not (unif (Both L L' × Keygen.KRec G)) fun v => v.1.2.1 (2, 0) 0 = b
    have c : ∀ x b : ZMod 2, x + 1 = b ↔ ¬ x = b := by decide
    simp only [Equiv.coe_fn_mk, flip, c] at a
    rw [a, ← two_mul] at e
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at e)
  rw [Env.pr_eq_mean]
  simp only [aside, look, mean_lawWith_map, mean_lawWith_serve, lawWith_call,
    under_keeps_none _ _ (T := fun _ : Unit × Keygen.Name => (none : Option (Both L L' × Keygen.KRec G))) rfl, mean_map, half, mean_const]
  simp
theorem sure_half {F : PairKey → Keygen.Name → Both L L' × Keygen.KRec G} {x b} (h : ∀ k, (F k x).1.2.1 (2, 0) 0 = b) :
    prfMany Env.closed F (look x b) = 1 / 2 := by
  have one : Env.closed.Pr (Prod.fst <$> (look x b).serve (underKeys F) fun _ => none) = 1 := by
    refine Labels.Sure.pr ?_ _
    unfold look
    rw [serve_map, serve_call]
    simp only [underKeys, Functor.map_map]
    exact sure_map _ fun _ => h _
  rw [prfMany, one, random_half]; norm_num
/-- **The step rests on `Blind`.** One call that reads the links' fixed entry at the name of a batch tells the design's records from
random ones with advantage 1/2, and its term is 0, for every `K`. -/
theorem peek_term (K : PairKey → Bytes × ℕ → Fin 256) :
    prfMany Env.closed (joint L K (design L' ι K)) peek = 1 / 2 ∧ term (L := L) (L' := L') ι K peek = 0 := by
  have t : Sure (toKmac (L := L) (L' := L') ι true (peek (G := G))) := by
    unfold toKmac peek look
    rw [serve_map, serve_call]
    simp only [answer, Functor.map_map]
    exact sure_map _ fun _ => .inl (by simp [Kmac.readAt])
  have f : Sure (Not <$> toKmac (L := L) (L' := L') ι false (peek (G := G))) := by
    unfold toKmac peek look
    rw [serve_map, serve_call]
    simp only [answer, Functor.map_map]
    exact sure_map _ fun _ => by simp [Kmac.readAt, FitsAt]
  have t0 : prfMany Env.closed K (toKmac (L := L) (L' := L') ι true (peek (G := G))) = 0 :=
    sub_eq_zero.2 (((t.under _ _).pr _).trans ((t.under _ _).pr _).symm)
  have n : ∀ S : Prog (Empty ⊕ Unit × Bytes × ℕ) (Two (fun _ => Unit) fun _ => Fin 256) Prop,
      prfMany Env.closed K (Not <$> S) = - prfMany Env.closed K S := fun S => by
    unfold prfMany
    rw [serve_map, Functor.map_map, ← Functor.map_map Prod.fst Not, Env.pr_not, aside_map, Env.pr_not]
    ring
  have f0 : prfMany Env.closed K (Not <$> toKmac (L := L) (L' := L') ι false (peek (G := G))) = 0 :=
    sub_eq_zero.2 (((f.under _ _).pr _).trans ((f.under _ _).pr _).symm)
  rw [n, neg_eq_zero] at f0
  exact ⟨sure_half fun _ => rfl, by rw [term, t0, f0, max_self]⟩
/-- **The term sees a function that is weak on the links' label.** Take a function whose first byte on the stream of one key of the
links' MAC at the name 0 is zero under each key. A blind program with one call has a term of at least `1/2 - 2^-307`. -/
theorem weak_link_caught (K : PairKey → Bytes × ℕ → Fin 256) (hK : ∀ k, K k (input 0 false (2, 0), 0) = 0) :
    (look (G := G) (L := L) (L' := L') (.inr 0) 0).via masking = look (.inr 0) 0 ∧
      1 / 2 - 1 / 2 ^ 307 ≤ term (L := L) (L' := L') ι K (look (.inr 0) 0) := by
  have := term_le ι K (n := 1) (D := look (G := G) (L := L) (L' := L') (.inr 0) 0) rfl
    ⟨by simp [Whole.Kmac.atRun], fun _ => trivial⟩
  rw [sure_half fun k => by simp [joint, design, linksOf, Labels.bitsAt, Nunatak.Adder.bit, hK]] at this
  have a := (le_abs_self _).trans this
  push_cast at a
  exact ⟨rfl, by linarith⟩
theorem term_unit (K : PairKey → Bytes × ℕ → Fin 256) (n : ℕ)
    (S : Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) Prop) :
    term ι K S = oneKey K (n + 1) (toKmac ι · S) := oneKey_eq K (S := (toKmac ι · S)) fun _ => handles_unit n _ _
/-- **The term under one key sees that function too.** -/
theorem weak_link_one_key (K : PairKey → Bytes × ℕ → Fin 256) (hK : ∀ k, K k (input 0 false (2, 0), 0) = 0) :
    1 / 2 - 1 / 2 ^ 307 ≤ oneKey K 1 (toKmac (L := L) (L' := L') ι · (look (.inr 0) 0)) :=
  (weak_link_caught ι K hK).2.trans_eq (term_unit ι K 0 _)
/-- **The term under one key is 0 at `peek`**, for every `K` and every count of keys from one on. At the name of a batch the test of the
samplers cannot fire, and `Witness.Names` has the controls at a name of key generation. -/
theorem oneKey_peek (K : PairKey → Bytes × ℕ → Fin 256) (n : ℕ) :
    oneKey K (n + 1) (toKmac (L := L) (L' := L') ι · (peek (G := G))) = 0 :=
  (term_unit ι K n peek).symm.trans (peek_term ι K).2
/-- **The sizes of the queries** at `L' = 34,529`: 1,203,803 bytes for a record, below `2^30.2` for a delivery and below `2^34.5` for a run. -/
theorem sizes : let r := 270656 + 864 + 27 * 34529
    r = 1203803 ∧ (2 ^ 301 < (1000 * r) ^ 10 ∧ (1000 * r) ^ 10 < 2 ^ 302) ∧ 2 ^ 344 < (20000 * r) ^ 10 ∧ (20000 * r) ^ 10 < 2 ^ 345 := by
  decide +kernel
/-- **Further figures.** Six samplers in each of 1,000 records give less than `2^-307`, and 31 terms at a solver's work `2^128` lie between
`2^-124` and `2^-123`. At `L' = 65,536` a record has 2,040,992 bytes and a run asks for less than `2^35.3`. The bound of `Total` at `2^64` asks is `2^100.5`
at the pads of 34,529 and 350,053 bytes, and `2^102.1` at those of 65,536 and `2^20` bytes. -/
theorem figures : let r := 270656 + 864 + 27 * 65536
    let t (L L' : ℕ) := (270656 + 864 + 27 * L') * 20000 + (5123456 + 2050 * L) * (138 * 2 ^ 64 + 2)
    6 * 1000 * 2 ^ 307 < 2 ^ 320 ∧ (2 ^ 256 < 31 * 2 ^ 128 * 2 ^ 124 ∧ 31 * 2 ^ 128 * 2 ^ 123 < 2 ^ 256) ∧ r = 2040992 ∧
      (2 ^ 352 < (20000 * r) ^ 10 ∧ (20000 * r) ^ 10 < 2 ^ 353) ∧
      (2 ^ 1005 < t 350053 34529 ^ 10 ∧ t 350053 34529 ^ 10 < 2 ^ 1006) ∧
      2 ^ 1021 < t (2 ^ 20) 65536 ^ 10 ∧ t (2 ^ 20) 65536 ^ 10 < 2 ^ 1022 := by
  decide +kernel
end Nunatak.Whole.Bytes.Kmac.Witness
