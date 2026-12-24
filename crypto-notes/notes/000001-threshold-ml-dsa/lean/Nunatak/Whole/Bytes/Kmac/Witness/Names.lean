import Nunatak.Whole.Bytes.Kmac.Witness
import Nunatak.Whole.Kmac.Witness.Names
/-! # Controls at the names of batches and of runs, on the byte game

These are the controls of `Whole.Kmac.Witness.Names` for the solver that also reads the links' keys and pads. They are programs with
one call. -/
noncomputable section
namespace Nunatak.Whole.Bytes.Kmac.Witness
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels (Sure sure_map under_keeps_none each_unkeyed)
open Nunatak.Whole.Kmac (oneKey atRun back)
open Nunatak.Whole.Kmac.Witness (byteAt byteAt_rawOf byte_mass WithinAt)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {L L' : ℕ} (ι : (Fin 11 → Fq) ≃ G.E)

/-- One call at the name `s` of a batch, and a test of the byte at the place `u` against zero. -/
def lookByte (s : Sid) (u : Whole.Kmac.Places L (.inl 0)) :
    Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) Prop :=
  (fun y => byteAt y.1.1 u = 0) <$> call (R := Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) (.inr ((), .inl s))
/-- **The term under one key sees a weak byte of a batch.** Take any name of a batch and any place of its seeds' streams or of its
pads, and a function that is zero there under each key. A program with one call has a term of at least `255 / 256`. -/
theorem batch_caught (K : PairKey → Bytes × ℕ → Fin 256) (s : Sid) (u : Whole.Kmac.Places L (.inl 0))
    (hK : ∀ k, K k (address s u) = 0) : 255 / 256 ≤ oneKey K 1 (toKmac (L := L) (L' := L') ι · (lookByte (G := G) s u)) := by
  have := term_le ι K (n := 0) (D := lookByte (G := G) (L := L) (L' := L') s u) rfl ⟨by simp [atRun], fun _ => trivial⟩
  have one : Env.closed.Pr (Prod.fst <$> (lookByte (G := G) s u).serve (underKeys (joint L K (design L' ι K))) fun _ => none) = 1 := by
    refine Labels.Sure.pr ?_ _
    unfold lookByte
    rw [serve_map, serve_call]
    simp only [underKeys, Functor.map_map]
    exact sure_map _ fun _ => (byteAt_rawOf ..).trans (hK _)
  have rnd : Env.closed.Pr (aside (fun _ => unif (Both L L' × Keygen.KRec G)) (lookByte (G := G) s u)) = 1 / 256 := by
    have half := byte_mass (Equiv.prodAssoc (Raw L) (Keygen.Wire.Link L') (Keygen.KRec G)) u
    simp only [Equiv.prodAssoc_apply] at half
    rw [Env.pr_eq_mean]
    simp only [aside, lookByte, mean_lawWith_map, mean_lawWith_serve, lawWith_call,
      under_keeps_none _ _ (T := fun _ : Unit × Keygen.Name => (none : Option (Both L L' × Keygen.KRec G))) rfl, mean_map, half,
      mean_const]
    simp
  rw [prfMany, one, rnd, term_unit ι K 0] at this
  have a := (le_abs_self _).trans this
  push_cast at a
  rw [zero_div, add_zero] at a
  linarith
/-- One call at the name `s` of key generation, whose answer is not read. -/
def touch (s : Keygen.Str64) : Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) Prop :=
  (fun _ => True) <$> call (R := Two (fun _ => Unit) fun _ => Both L L' × Keygen.KRec G) (.inr ((), .inr s))
theorem touch_term (K : PairKey → Bytes × ℕ → Fin 256) (s : Keygen.Str64) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 / 2 ^ 307 ∧
    term (L := L) (L' := L') ι K (touch s) = max 0 ((mean (unif PairKey) fun k => ind (¬ WithinAt K k s)).toReal - x) := by
  have t : Sure (toKmac (L := L) (L' := L') ι true (touch (G := G) s)) := by
    unfold toKmac touch
    rw [serve_map, serve_call]
    simp only [answer, Functor.map_map]
    exact sure_map _ fun _ => .inl (by simp)
  have t0 : prfMany Env.closed K (toKmac (L := L) (L' := L') ι true (touch (G := G) s)) = 0 :=
    sub_eq_zero.2 (((t.under _ _).pr _).trans ((t.under _ _).pr _).symm)
  refine ⟨Env.closed.Pr (aside (fun _ => unif (Fin 256)) (toKmac (L := L) (L' := L') ι false (touch (G := G) s))),
    ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [Env.pr_eq_mean]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun w _ => ?_)
    simp only [aside, toKmac, mean_lawWith_map, mean_lawWith_serve]
    have := random ι Env.closed.answer (D := touch (G := G) (L := L) (L' := L') s) (Q := 1000 * 1) ⟨by simp [atRun], fun _ => trivial⟩
      (False, fun _ => none, w) (fun _ => none, w) ⟨rfl, id, fun _ _ => ⟨fun _ _ => rfl, fun _ h => absurd h (by simp)⟩⟩
      (fun r => ind ((r.1 ↔ false) ∨ r.2.1)) (fun r => ind (¬ r.1)) (fun _ => ind_le_one _)
      fun r r' h => ind_mono fun a => by simpa [h.1] using a.resolve_right h.2
    rw [one_mul] at this
    refine this.trans ?_
    rw [show (touch (G := G) (L := L) (L' := L') s).via masking = touch s from rfl, touch, mean_lawWith_map]
    simp only [not_true, ind_neg id, mean_const, zero_add]
    simpa using loss 1
  rw [term, t0, prfMany, Env.pr_eq_mean]
  congr 3
  refine (mean_congr _ fun w _ => ?_).trans (mean_const _ _)
  simp only [toKmac, touch, mean_lawWith_map, mean_lawWith_serve, lawWith_call]
  have : Nonempty (Places L L' (.inr s)) := ⟨.inl ⟨.pair, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩
  rw [answer_inr, each_unkeyed _ K Fintype.card_pos _ rfl, PMF.map_comp, mean_map]
  refine mean_congr _ fun k _ => ind_congr ?_
  simp only [comp_apply]
  rw [back fun u => K k (addressAt (L := L) (L' := L') (.inr s) u)]
  simp [FitsAt, WithinAt, addressAt]
/-- **The test of the samplers is exact.** Take a call at a name of key generation that reads no answer. Its term under one key is 0 for
a function whose samplers keep within the bytes read under each key, and at least `1 - 2^-307` for one whose samplers run past them under
each key. `Whole.Kmac.Witness.within_met` meets both premises. -/
theorem touch_tests (K : PairKey → Bytes × ℕ → Fin 256) (s : Keygen.Str64) (n : ℕ) :
    let t := oneKey K (n + 1) (toKmac (L := L) (L' := L') ι · (touch (G := G) s))
    ((∀ k, WithinAt K k s) → t = 0) ∧ ((∀ k, ¬ WithinAt K k s) → 1 - 1 / 2 ^ 307 ≤ t) := by
  obtain ⟨x, h, h', e⟩ := touch_term (L := L) (L' := L') ι K s
  refine ⟨fun hK => ?_, fun hK => ?_⟩
  · rw [← term_unit, e, mean_congr _ (g' := fun _ => 0) fun k _ => ind_neg (not_not.2 (hK k)), mean_const]
    exact max_eq_left (by simpa)
  · rw [← term_unit, e, mean_congr _ (g' := fun _ => 1) fun k _ => ind_pos (hK k), mean_const]
    exact le_max_of_le_right (by rw [ENNReal.toReal_one]; linarith)
/-- **Sizes beside the queries.** With three asks that read seeds for each call of a batch, as the tie to the code counts them, the bound
of `Total` lies just under `2^103.7` for `2^64` calls and `2^59.7` for `2^20` calls, at pads of 65,536 and `2^20` bytes. The 69 records of 723,665,253 bytes (at pads of 34,529 and 350,053 bytes) that a solver against the MAC may draw for
each of `2^64` asks hold `2^99.5` bytes. A name of key generation has 76 streams. -/
theorem beside : let t (b : ℕ) := (270656 + 864 + 27 * 65536) * 20000 + (5123456 + 2050 * 2 ^ 20) * (138 * (3 * b) + 2)
    let r := 69 * 2 ^ 64 * 723665253
    (2 ^ 1036 < t (2 ^ 64) ^ 10 ∧ t (2 ^ 64) ^ 10 < 2 ^ 1037) ∧ (2 ^ 596 < t (2 ^ 20) ^ 10 ∧ t (2 ^ 20) ^ 10 < 2 ^ 597) ∧ (2 ^ 995 < r ^ 10 ∧ r ^ 10 < 2 ^ 996) ∧
      ∑ l : Whole.Kmac.Label, l.items + 2 * Fintype.card Keygen.Wire.Place = 76 := by
  decide +kernel
end Nunatak.Whole.Bytes.Kmac.Witness
