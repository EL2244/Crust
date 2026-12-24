import Nunatak.Whole.Kmac.Witness
import Nunatak.Whole.Kmac.Witness.Solvers
/-! # Controls at the names of batches and of runs, and the solvers' own draws

The term under one key sees a function in place of KMAC that is weak at any byte of a batch's seeds or pads. At the name of a run,
the solver's test of the samplers adds nothing for a function whose samplers keep within the bytes read, and it fires for a function
whose samplers run past them. These controls are programs with one call. The file also shows what a solver draws itself at a call
of the weights oracle. -/
noncomputable section
namespace Nunatak.Whole.Kmac.Witness
open Classical Function Common Common.Channels Nunatak.Protocol Nunatak.Engine
open Nunatak.Engine.Labels (Sure sure_map under_keeps_none each_unkeyed)
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {L : ℕ} (d : (Fin 11 → Fq) ≃ G.E)

/-! ## The name of a batch -/
/-- The byte of a batch's record at a place of a seed's stream or of a pad. -/
def byteAt (v : Raw L) : Places L (.inl 0) → Fin 256
  | .inl u => v.1 u
  | .inr (i, j, t) => v.2 i j t
theorem byteAt_rawOf (K : PairKey → Bytes × ℕ → Fin 256) (k s u) : byteAt (rawOf L K k s) u = K k (address s u) := by
  rcases u with u | ⟨i, j, t⟩ <;> rfl
/-- A uniform record holds a given byte at a given place with chance `1 / 256`. -/
theorem byte_mass {V : Type} [Fintype V] [Nonempty V] {W : Type} (e : V ≃ Raw L × W) (u : Places L (.inl 0)) :
    mean (unif V) (fun v => ind (byteAt (e v).1 u = 0)) = (Fintype.card (Fin 256) : ℝ≥0∞)⁻¹ :=
  point_mass (fun v => byteAt (e v).1 u)
    (fun a v => e.symm ((fun u => (e v).1.1 u + a, fun i j t => (e v).1.2 i j t + a), (e v).2))
    (fun _ _ => by rw [e.apply_symm_apply]; rcases u with u | ⟨i, j, t⟩ <;> rfl) (fun a v => by simp) 0
/-- One call at the name `s` of a batch, and a test of the byte at the place `u` against zero. -/
def lookByte (s : Sid) (u : Places L (.inl 0)) :
    Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) Prop :=
  (fun y => byteAt y.1 u = 0) <$> call (R := Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) (.inr ((), .inl s))
/-- **The term under one key sees a weak byte of a batch.** Take any name of a batch and any place of its seeds' streams or of its
pads, and a function that is zero there under each key. A program with one call has a term of at least `255 / 256`. -/
theorem batch_caught (K : PairKey → Bytes × ℕ → Fin 256) (s : Sid) (u : Places L (.inl 0)) (hK : ∀ k, K k (address s u) = 0) :
    255 / 256 ≤ oneKey K 1 (toKmac (L := L) d · (lookByte (G := G) s u)) := by
  have := term_le d K (n := 0) (D := lookByte (G := G) (L := L) s u) rfl ⟨by simp [atRun], fun _ => trivial⟩
  have one : Env.closed.Pr (Prod.fst <$> (lookByte (G := G) s u).serve (underKeys (joint L K (design d K))) fun _ => none) = 1 := by
    refine Labels.Sure.pr ?_ _
    unfold lookByte
    rw [serve_map, serve_call]
    simp only [underKeys, Functor.map_map]
    exact sure_map _ fun _ => (byteAt_rawOf ..).trans (hK _)
  have rnd : Env.closed.Pr (aside (fun _ => unif (Raw L × Keygen.KRec G)) (lookByte (G := G) s u)) = 1 / 256 := by
    have half := byte_mass (Equiv.refl (Raw L × Keygen.KRec G)) u
    simp only [Equiv.refl_apply] at half
    rw [Env.pr_eq_mean]
    simp only [aside, lookByte, mean_lawWith_map, mean_lawWith_serve, lawWith_call,
      under_keeps_none _ _ (T := fun _ : Unit × Keygen.Name => (none : Option (Raw L × Keygen.KRec G))) rfl, mean_map, half, mean_const]
    simp
  rw [prfMany, one, rnd, term_unit d K 0] at this
  have a := (le_abs_self _).trans this
  push_cast at a
  rw [zero_div, add_zero] at a
  linarith

/-! ## The name of a run -/
/-- One call at the name `s` of a run, whose answer is not read. -/
def touch (s : Keygen.Str64) : Prog (Empty ⊕ Unit × Keygen.Name) (Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) Prop :=
  (fun _ => True) <$> call (R := Two (fun _ => Unit) fun _ => Raw L × Keygen.KRec G) (.inr ((), .inr s))
/-- The samplers of the record keep within the bytes that the solver reads under the key `k` at the name `s`. -/
def WithinAt (K : PairKey → Bytes × ℕ → Fin 256) (k : PairKey) (s : Keygen.Str64) : Prop :=
  Within (streamsOf fun u => K k (input s u.1 u.2.1, u.2.2))
theorem touch_term (K : PairKey → Bytes × ℕ → Fin 256) (s : Keygen.Str64) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 / 2 ^ 307 ∧
    term (L := L) d K (touch s) = max 0 ((mean (unif PairKey) fun k => ind (¬ WithinAt K k s)).toReal - x) := by
  have t : Sure (toKmac (L := L) d true (touch (G := G) s)) := by
    unfold toKmac touch
    rw [serve_map, serve_call]
    simp only [answer, Functor.map_map]
    exact sure_map _ fun _ => .inl (by simp)
  have t0 : prfMany Env.closed K (toKmac (L := L) d true (touch (G := G) s)) = 0 :=
    sub_eq_zero.2 (((t.under _ _).pr _).trans ((t.under _ _).pr _).symm)
  refine ⟨Env.closed.Pr (aside (fun _ => unif (Fin 256)) (toKmac (L := L) d false (touch (G := G) s))), ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [Env.pr_eq_mean]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun w _ => ?_)
    simp only [aside, toKmac, mean_lawWith_map, mean_lawWith_serve]
    have := random d Env.closed.answer (D := touch (G := G) (L := L) s) (Q := 500 * 1) ⟨by simp [atRun], fun _ => trivial⟩
      (False, fun _ => none, w) (fun _ => none, w) ⟨rfl, id, fun _ _ => ⟨fun _ _ => rfl, fun _ h => absurd h (by simp)⟩⟩
      (fun r => ind ((r.1 ↔ false) ∨ r.2.1)) (fun r => ind (¬ r.1)) (fun _ => ind_le_one _)
      fun r r' h => ind_mono fun a => by simpa [h.1] using a.resolve_right h.2
    rw [one_mul] at this
    refine this.trans ?_
    rw [show (touch (G := G) (L := L) s).via masking = touch s from rfl, touch, mean_lawWith_map]
    simp only [not_true, ind_neg id, mean_const, zero_add]
    simpa using loss 1
  rw [term, t0, prfMany, Env.pr_eq_mean]
  congr 3
  refine (mean_congr _ fun w _ => ?_).trans (mean_const _ _)
  simp only [toKmac, touch, mean_lawWith_map, mean_lawWith_serve, lawWith_call]
  have : Nonempty (Places L (.inr s)) := ⟨⟨.pair, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩
  rw [answer_inr, each_unkeyed _ K Fintype.card_pos _ rfl, PMF.map_comp, mean_map]
  refine mean_congr _ fun k _ => ind_congr ?_
  simp only [comp_apply]
  rw [back fun u => K k (addressAt (L := L) (.inr s) u)]
  simp [FitsAt, WithinAt, addressAt]
/-- **The test of the samplers adds nothing where they keep within the bytes.** For a function whose samplers do so under each key at
the name of a run, the term under one key of a call at that name that reads no answer is 0. -/
theorem touch_within (K : PairKey → Bytes × ℕ → Fin 256) (s : Keygen.Str64) (hK : ∀ k, WithinAt K k s) (n : ℕ) :
    oneKey K (n + 1) (toKmac (L := L) d · (touch (G := G) s)) = 0 := by
  obtain ⟨x, h, -, e⟩ := touch_term (L := L) d K s
  rw [← term_unit, e, mean_congr _ (g' := fun _ => 0) fun k _ => ind_neg (not_not.2 (hK k)), mean_const]
  exact max_eq_left (by simpa)
/-- **The test of the samplers fires where they run past the bytes.** For a function whose samplers do so under each key at the name
of a run, that term is at least `1 - 2^-307`. -/
theorem touch_past (K : PairKey → Bytes × ℕ → Fin 256) (s : Keygen.Str64) (hK : ∀ k, ¬ WithinAt K k s) (n : ℕ) :
    1 - 1 / 2 ^ 307 ≤ oneKey K (n + 1) (toKmac (L := L) d · (touch (G := G) s)) := by
  obtain ⟨x, -, h, e⟩ := touch_term (L := L) d K s
  rw [← term_unit, e, mean_congr _ (g' := fun _ => 1) fun k _ => ind_pos (hK k), mean_const]
  exact le_max_of_le_right (by rw [ENNReal.toReal_one]; linarith)
theorem fits_all {R : Labels.Rule} {f : Labels.Flow} (h : ∀ i, R.keeps f i) (n : ℕ) : R.Fits f 0 n := by
  have z (i) : R.refused f i = 0 := by
    unfold Labels.Rule.refused
    split
    exacts [(Nat.find_eq_zero _).2 (h _), rfl]
  have p (m : ℕ) : R.place f 0 m = R.width * m := by
    unfold Labels.Rule.place
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ih, z]; ring
  exact ⟨fun k _ => ⟨0, h _⟩, by rw [p, zero_add]; exact Nat.mul_le_mul_left _ (by unfold Labels.tries; omega)⟩
theorem not_fits {R : Labels.Rule} {f : Labels.Flow} {n : ℕ} (hn : 0 < n ∧ 0 < R.width)
    (h : ∀ t < Labels.tries n, ¬ R.keeps f (0 + R.width * t)) : ¬ R.Fits f 0 n := by
  rintro ⟨find, le⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have f₀ : R.Finds f 0 := find 0 hn.1
  have far : Labels.tries (n + 1) ≤ R.refused f 0 := by
    unfold Labels.Rule.refused
    rw [dif_pos f₀]
    exact (Nat.le_find_iff f₀ _).2 h
  have up := id_le_iterate_of_id_le (f := fun j => j + R.width * (R.refused f j + 1)) (fun j => Nat.le_add_right _ _) n
    (0 + R.width * (R.refused f 0 + 1))
  have := up.trans le
  simp only [id, zero_add] at this
  have := Nat.le_of_mul_le_mul_left this hn.2
  omega
/-- **Both premises are met**: the first by the function that gives zero everywhere, and the second by the one that gives 255. -/
theorem within_met (k : PairKey) (s : Keygen.Str64) : WithinAt (fun _ _ => 0) k s ∧ ¬ WithinAt (fun _ _ => 255) k s := by
  constructor
  · have z : (streamsOf fun _ => 0) = fun _ _ _ => 0 := by funext l n i; simp [streamsOf]
    unfold WithinAt
    rw [z]
    refine ⟨fits_all (fun i => ?_) _, fits_all (fun i => ?_) _, fits_all (fun i => ?_) _, fun _ _ => fits_all (fun i => ?_) _⟩ <;>
      simp [Labels.below, Labels.belowQ, Labels.masked, Labels.low23, q]
  rintro ⟨-, h, -⟩
  refine not_fits (by decide) (fun t ht => ?_) h
  have b (j : ℕ) (hj : j < 3) : streamsOf (fun _ => 255) .dealt 0 (3 * t + j) = 255 :=
    dif_pos ⟨by decide, by show _ < 3 * Labels.tries 11264; omega⟩
  show ¬ Labels.low23 (streamsOf (fun _ => 255) .dealt 0) (0 + 3 * t) < q
  have b₀ := b 0 (by omega)
  rw [add_zero] at b₀
  rw [zero_add, Labels.low23, b₀, b 1 (by omega), b 2 (by omega)]
  decide

/-! ## The solvers' own draws -/
/-- **A call of the weights oracle costs a whole vector.** The batches answer a first call of that oracle by one draw of a vector of
`2^24` elements of the field of the checks. -/
theorem weights_drawn [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac) (C : Wire.Code F M L)
    (Fw : PairKey → Sid → Wire.Record F M L) (c : Party) (O : Type) (RO : O → Type) (a s piece keys) (x : F.E) :
    (∃ k, batches c Fw H expandA C (O := O) (RO := RO) a s piece keys
      (call (R := Two RO (BatchReply F M (.plain H expandA))) (.inr (.inl (.inr (.weights x))))) = .draw (unif (Weights F)) k) ∧
    Fintype.card (Weights F) = Fintype.card F.E ^ 2 ^ 24 :=
  ⟨⟨_, rfl⟩, by simp only [Weights, relCap, Fintype.card_fun, Fintype.card_fin]⟩
/-- **The solvers' work at `2^128` such calls**: `2^157` bytes, or between `2^149` and `2^150` blocks of 136 bytes. At that work three terms
`T / 2^256` sum to between `2^-98` and `2^-97` by bytes and between `2^-105` and `2^-104` by blocks, and 31 terms to between `2^-95` and
`2^-94`, and between `2^-102` and `2^-101`. -/
theorem work : let T := 2 ^ 128 * (2 ^ 24 * 32)
    let T' := 2 ^ 128 * (2 ^ 24 * 32 / 136)
    T = 2 ^ 157 ∧ (2 ^ 149 < T' ∧ T' < 2 ^ 150) ∧ (2 ^ 256 < 3 * T * 2 ^ 98 ∧ 3 * T * 2 ^ 97 < 2 ^ 256) ∧
      (2 ^ 256 < 3 * T' * 2 ^ 105 ∧ 3 * T' * 2 ^ 104 < 2 ^ 256) ∧ (2 ^ 256 < 31 * T * 2 ^ 95 ∧ 31 * T * 2 ^ 94 < 2 ^ 256) ∧
      2 ^ 256 < 31 * T' * 2 ^ 102 ∧ 31 * T' * 2 ^ 101 < 2 ^ 256 := by
  decide +kernel
end Nunatak.Whole.Kmac.Witness
