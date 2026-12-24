import Pingo.Robust.Proof.Owner.Hides
import Pingo.Robust.Proof.Owner.Sound
import Pingo.Seeds.Proof.Piece
import Common.Tools.RingSlots

/-! # The owner's polynomial: the numbers of the design, honest runs, and what fails without a condition -/
noncomputable section
namespace Pingo.Robust.Witness.Owner
open Finset Function Classical Common Seeds Robust.Owner Robust.Proof.Owner Setting
open Seeds.Witness (seventeen)
open scoped Polynomial ENNReal

/-- The game of `Sound`, won if the value is false and the set of places that pass meets `K`. The claim has `K J := d + 1 ≤ #J`. -/
def game {W F : Type} {n d : ℕ} [Field F] (π : Places n F) (D : Drawn W F d) (K : Finset (Fin n) → Prop)
    (A : Prog (W × F) (fun _ => F) (W × F × (Fin d → F))) : Prog (W × F) (fun _ => F) Prop := do
  let (w, g, a) ← A; let χ ← call (w, g)
  pure ((D.Δ w).eval 0 ≠ 0 ∧ K {j | zeroed π a j = D.term π w g χ j})

/-- The chance that `SoundSum` bounds. -/
def sumChance {V W F : Type} {n d T : ℕ} [Field F] (π : Places n F) (D : Drawn W F d) (ν : PMF F)
    (A : Prog (Hash V W F T) Hash.Ans ((V × (Fin T → W × F)) × (Fin d → F))) : ℝ :=
  (Env.random (R := Hash.Ans) fun | .inl _ => ν | .inr _ => indep fun _ => ν).Pr do
    let (v, a) ← A; let u ← call (R := Hash.Ans) (.inr v); let χ ← each T fun p => call (R := Hash.Ans) (.inl (v.2 p))
    pure ((∃ p, (D.Δ (v.2 p).1).eval 0 ≠ 0) ∧ d + 1 ≤ #{j | zeroed π a j = ∑ p, u p * D.term π (v.2 p).1 (v.2 p).2 (χ p) j})

lemma sumChance_le {V W F : Type} {n d T : ℕ} [Field F] (π : Places n F) (D : Drawn W F d) {ν : PMF F} {γ : ℝ} (hν : ∀ x, (ν x).toReal ≤ γ)
    {A : Prog (Hash V W F T) Hash.Ans ((V × (Fin T → W × F)) × (Fin d → F))} {k : ℕ} (h : Law.Calls (fun _ => true) A k) :
    sumChance π D ν A ≤ (k + T + 1) * γ := by
  refine le_of_eq_of_le ?_ (soundSum n d T V W F π D ν γ A k hν h)
  unfold sumChance
  congr 2
  funext x
  cases x <;> rfl

/-! ## The numbers of the design -/

/-- A field with `q⁸` elements. -/
abbrev Ext := GaloisField q 8
instance : Fintype Ext := Fintype.ofFinite _
lemma card_ext : Fintype.card Ext = q ^ 8 := by rw [← Nat.card_eq_fintype_card, GaloisField.card q 8 (by norm_num)]

/-- The party numbers 1 to 25 in this field. -/
def parties : Places 25 Ext where
  x j := (j.val + 1 : ℕ)
  inj a b e := Fin.ext (Nat.succ_injective (CharP.natCast_injOn_Iio Ext q (by simp [q]; omega) (by simp [q]; omega) e))
  ne j e := absurd (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff Ext q _).1 e)) (by simp [q]; omega)

/-- **Settings exist** at both sizes: eight corrupt places and an honest owner of each summary and mask. -/
theorem settings (W M F : Type) [Zero F] :
    (∃ S : Setting W M F 17 8, #S.corrupt = 8 ∧ ∀ u, S.owner u ∉ S.corrupt) ∧
    ∃ S : Setting W M F 25 16, #S.corrupt = 8 ∧ ∀ u, S.owner u ∉ S.corrupt :=
  ⟨⟨⟨Iio 8, fun _ => 8, 0⟩, by simp, by simp⟩, ⟨Iio 8, fun _ => 8, 0⟩, by simp, by simp⟩

/-- **Lemma B over a signer set of 17.** With eight corrupt places one coefficient is free, and pieces of 255 bits cost `19 · 2⁻²⁵⁵`. -/
theorem blinds_signers (C : Finset (Fin 17)) (hC : #C = 8) (p : Fin 17) (hp : p ∉ C) (known : Sets 17 8 → ZMod prime) :
    statDist ((unif (Sets 17 8 → Bits)).map fun t => coeffs seventeen (without p (mixSets C known (reduced ∘ t))))
      (through seventeen 8 C (seventeen.point (without p known))) ≤ 19 / 2 ^ 255 := by
  simpa [hC] using blindsNear 17 8 _ _ seventeen C p known reduced _ hp hC.le (by norm_num) Seeds.Proof.fieldPiece.1

/-- **Lemma B over all 25 parties**, at degree 16 with at most eight corrupt. -/
theorem blinds_parties (C : Finset (Fin 25)) (hC : #C ≤ 8) (p : Fin 25) (hp : p ∉ C) (known : Sets 25 16 → Ext) :
    (unif (Sets 25 16 → Ext)).map (fun t => coeffs parties (without p (mixSets C known t))) =
      through parties 16 C (parties.point (without p known)) :=
  blinds 25 16 _ parties C p known hp (by omega) (by norm_num)

/-- **Soundness over a signer set of 17.** Nine places pass on a false value with chance at most `(k + 1) 2⁻²⁵⁴` after `k` calls. -/
theorem sound_signers {W : Type} (D : Drawn W (ZMod prime) 8)
    (A : Prog (W × ZMod prime) (fun _ => ZMod prime) (W × ZMod prime × (Fin 8 → ZMod prime))) (k : ℕ) (h : Law.Calls (fun _ => true) A k) :
    (Env.random fun _ => piece reduced).Pr (game seventeen D (9 ≤ #·) A) ≤ (k + 1) * (1 / 2 ^ 254) :=
  sound 17 8 W _ seventeen D _ _ A k (fun x => by simpa using ENNReal.toReal_mono (by simp) (Seeds.Proof.fieldPiece.2 x)) h

/-- **The same for a sum over 17 owners**: `(k + 18) 2⁻²⁵⁴`. -/
theorem sum_signers {V W : Type} (D : Drawn W (ZMod prime) 8) (A) (k : ℕ) (h : Law.Calls (fun _ => true) A k) :
    sumChance (V := V) (T := 17) seventeen D (piece reduced) A ≤ (k + 18) * (1 / 2 ^ 254) :=
  (sumChance_le seventeen D (γ := 1 / 2 ^ 254)
    (fun x => by simpa using ENNReal.toReal_mono (by simp) (Seeds.Proof.fieldPiece.2 x)) h).trans_eq (by push_cast; ring)

/-- **Hiding over all 25 parties**: `m/q⁸` for `m` tests. -/
theorem hides_parties {W M α : Type} [Fintype W] [Fintype M] (S : Setting W M Ext 25 16) (hC : #S.corrupt ≤ 8)
    (A : Prog (Call W M Ext 25) (Call.Ans 16) α) (m : ℕ) (h : Law.Calls Call.tests A m) :
    statDist ((S.real parties id).law A) ((S.simulated parties).law A) ≤ m / q ^ 8 := by
  simpa [card_ext] using hides 25 16 W M _ α parties S A m (by omega) (by norm_num) h

/-- **Tests with no showing over a signer set of 17**: `m · 2⁻²⁵⁴` for `m` tests. -/
theorem unshown_signers {W M α : Type} [Fintype W] [Fintype M] (S : Setting W M (ZMod prime) 17 8) (hC : #S.corrupt ≤ 8)
    (A : Prog (Call W M (ZMod prime) 17) (Call.Ans 8) α) (m : ℕ) (h : Law.Calls Call.tests A m) :
    ((S.real seventeen reduced).start.bind fun u => (lawWith (S.real seventeen reduced).answer A u).map (·.2.2.2)) True ≤
      m * (1 / 2 ^ 254) :=
  unshown 17 8 W M _ _ α seventeen S reduced _ A m hC (by norm_num) Seeds.Proof.fieldPiece.2 h

/-! ## Soundness -/
variable {W M F B α : Type} {n d : ℕ} [Field F] (π : Places n F)

lemma pr_one {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {p : Prog Z V Prop}
    (h : ∀ r ∈ (lawWith (ro ν) p fun _ => none).support, r.1) : (Env.random ν).Pr p = 1 := by
  rw [Env.pr_eq_mean, ← ENNReal.toReal_one]
  exact congrArg _ ((mean_pure _ _).trans ((mean_congr _ fun r hr => ind_pos (h r hr)).trans (mean_const _ _)))

lemma again {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {z : Z} {T : Tab V} {x y : V z × Tab V}
    (hx : x ∈ (lawWith (ro ν) (call z) T).support) (hy : y ∈ (lawWith (ro ν) (call z) x.2).support) : y.1 = x.1 :=
  Option.some.inj ((read_call hy).symm.trans (extends_run hy _ _ (read_call hx)))

/-- **The event of `Sound` can occur.** An owner with `Δ = 1` and `Γ = 0` that guesses `χ` passes everywhere with the mass of its guess. -/
theorem false_value_passes (hn : d + 1 ≤ n) (ν : PMF F) (c : F) :
    let D : Drawn Unit F d := ⟨1, 0, fun _ => ⟨Polynomial.degree_one_le.trans (Nat.cast_nonneg d), bot_le⟩⟩
    (Env.random fun _ => ν).Pr (game π D (d + 1 ≤ #·) (pure ((), c, 0))) = (ν c).toReal := by
  intro D
  rw [Env.pr_eq_mean, ← mean_ind_eq ν c]
  refine congrArg _ ((mean_pure _ _).trans ((mean_lawWith_call_seq ..).trans ?_))
  refine (congrArg (mean · _) (ro_none _ rfl)).trans ((mean_map ..).trans ?_)
  refine mean_congr _ fun χ _ => (mean_pure _ _).trans (ind_congr ?_)
  by_cases e : χ = c
  · simpa [D, Drawn.term, zeroed, e] using hn
  · simp [D, Drawn.term, zeroed, e, Ne.symm (sub_ne_zero.2 e)]

/-- **Control: `d` places do not bind the owner.** For any false value and any set of at most `d` places, one call is enough to pass at all of them. -/
theorem few_places_pass (D : Drawn W F d) (ν : PMF F) (w : W) (hw : (D.Δ w).eval 0 ≠ 0) (J : Finset (Fin n)) (hJ : #J ≤ d)
    {K : Finset (Fin n) → Prop} (hK : ∀ J', J ⊆ J' → K J') :
    ∃ A, Law.Calls (fun _ => true) A 1 ∧ (Env.random fun _ => ν).Pr (game π D K A) = 1 := by
  choose a ha using fun χ => exists_zeroed π hJ (D.term π w 0 χ)
  refine ⟨call (w, 0) >>= fun χ => pure (w, 0, a χ), ⟨le_rfl, fun _ => trivial⟩, pr_one fun r hr => ?_⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x, hx', hx⟩ := mem_lawWith_seq.1 hx
  obtain rfl := mem_lawWith_pure.1 hx
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  exact ⟨hw, hK _ fun j hj => mem_filter.2 ⟨mem_univ _, again hx' hy ▸ ha _ j hj⟩⟩

/-- **Control: eight places of 17 pass on a false value** with certainty, where nine pass with chance `2 · 2⁻²⁵⁴` at most. -/
theorem eight_places_pass (D : Drawn W (ZMod prime) 8) (w : W) (hw : (D.Δ w).eval 0 ≠ 0) :
    ∃ A, Law.Calls (fun _ => true) A 1 ∧ (Env.random fun _ => piece reduced).Pr (game seventeen D (8 ≤ #·) A) = 1 :=
  few_places_pass seventeen D _ w hw (Iio 8) (by simp) fun _ h => le_trans (by simp) (card_le_card h)

/-- **Control: in a tie over all 25 parties the nine honest signers of a set are too few.** A false tie of degree 16 passes at any nine places, and at any 16. -/
theorem signers_alone_pass (D : Drawn W Ext 16) (w : W) (hw : (D.Δ w).eval 0 ≠ 0) (J : Finset (Fin 25)) (hJ : #J = 9 ∨ #J = 16) :
    ∃ A, Law.Calls (fun _ => true) A 1 ∧ (Env.random fun _ => unif Ext).Pr (game parties D (J ⊆ ·) A) = 1 :=
  few_places_pass parties D _ w hw J (by omega) fun _ => id

/-- **Control: `χ` must come after `g₀`.** If the oracle reads the summary alone, a false value passes at every place after one call. -/
theorem early_factor_passes (D : Drawn W F d) (ν : PMF F) (w : W) (hw : (D.Δ w).eval 0 ≠ 0) :
    ∃ A : Prog W (fun _ => F) (W × F × (Fin d → F)), Law.Calls (fun _ => true) A 1 ∧ (Env.random fun _ => ν).Pr (do
      let (w, g, a) ← A; let χ ← call w
      pure ((D.Δ w).eval 0 ≠ 0 ∧ ∀ j, zeroed π a j = D.term π w g χ j)) = 1 := by
  refine ⟨call w >>= fun χ => pure (w, χ * (D.Δ w).eval 0 + (D.Γ w).eval 0, upper d (Polynomial.C χ * D.Δ w + D.Γ w)),
    ⟨le_rfl, fun _ => trivial⟩, pr_one fun r hr => ?_⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x, hx', hx⟩ := mem_lawWith_seq.1 hx
  obtain rfl := mem_lawWith_pure.1 hx
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨hw, fun j => ?_⟩
  simp [zeroed_upper π (degree_mul_add _ (D.low w).1 (D.low w).2), Drawn.term, again hx' hy]

/-! ## Blinds -/

/-- With `d + 1` places one set misses the owner, and it holds all other places. -/
lemma point_void (π : Places (d + 1) F) {p j : Fin (d + 1)} (hj : j ≠ p) (t : Sets (d + 1) d → F) : π.point (without p t) j = 0 := by
  refine sum_eq_zero fun U hU => ?_
  have u : U.1 = univ.erase j := eq_of_subset_of_card_le (subset_erase.2 ⟨subset_univ _, (mem_filter.1 hU).2⟩) (by simp [U.2])
  rw [without, if_pos (by simp [u, hj.symm]), mul_zero]

/-- **Control: Lemma B fails with `n = d + 1` places.** The point of each place but the owner's is zero. -/
theorem blinds_fail [Fintype F] (π : Places (d + 1) F) (p j : Fin (d + 1)) (hj : j ≠ p) (known : Sets (d + 1) d → F) :
    (unif (Sets (d + 1) d → F)).map (fun t => coeffs π (without p (mixSets ∅ known t))) ≠ through π d ∅ (π.point (without p known)) := by
  intro e
  have m : Fin.cons 1 0 ∈ (through π d ∅ (π.point (without p known))).support := by
    simp [through, given]
  rw [← e] at m
  obtain ⟨t, -, ht⟩ := (PMF.mem_support_map_iff _ _ _).1 m
  have := (Seeds.Proof.fixes _ d F π (without p (mixSets ∅ known t))).1 j
  rw [ht, passes_cons, point_void π hj] at this
  simp [zeroed] at this

/-! ## Showings and tests -/
variable (S : Setting W M F n d)

/-- The list with one term, of weight 1, for the summary `w` with `g₀` and `χ`. -/
def only (w : W) (m : M) (g χ : F) : Fin n → Option (Item W M F) :=
  fun p => if p = S.owner (.inl w) then some ⟨w, g, χ, 1, 0, m, 0⟩ else none

lemma tests_only {w : W} {m : M} {j : Fin n} (hj : j ∉ S.corrupt) (hw : S.owner (.inl w) ∉ S.corrupt)
    (hm : S.owner (.inr m) = S.owner (.inl w)) (g χ : F) : S.Tests j (only S w m g χ) := by
  refine ⟨hj, fun p i hi => ?_⟩
  obtain ⟨rfl, rfl⟩ : p = S.owner (.inl w) ∧ ⟨w, g, χ, 1, 0, m, 0⟩ = i := by simpa [only] using hi
  exact ⟨hw, rfl, hm, one_ne_zero⟩

lemma sum_only (w : W) (m : M) (g χ : F) (f : Item W M F → F) : ∑ p, (only S w m g χ p).elim 0 f = f ⟨w, g, χ, 1, 0, m, 0⟩ := by
  rw [sum_eq_single (S.owner (.inl w)) (fun p _ h => by simp [only, h]) (by simp)]
  simp [only]

/-- Has the owner show, and goes on with what it sent. -/
def shown (w : W) (s : Scene M F) (χ : F → F) (k : F → (Fin d → F) → Prog (Call W M F n) (Call.Ans d) Prop) :
    Prog (Call W M F n) (Call.Ans d) Prop := .ask (.show w s χ) fun a => a.elim (.ret False) fun a => k a.1 a.2

/-- Has the owner show, and has place `j` test the sent point plus `c`, with the factor `χ + e`. -/
def probe (w : W) (s : Scene M F) (χ : F → F) (j : Fin n) (e c : F) : Prog (Call W M F n) (Call.Ans d) Prop :=
  shown w s χ fun g a => .ask (.test j (only S w s.mask g (χ g + e)) (zeroed π a j + c)) .ret

/-- The protocol with the rule `ok` for showings. If `shut` holds, each test fails that reads a summary with no showing. -/
def laxStep (ok : (W → Option M) → W → Scene M F → Prop) (shut : Prop) (P : W ⊕ M → F[X]) :
    (x : Call W M F n) → (W → Option (Scene M F)) × Prop → x.Ans d × (W → Option (Scene M F)) × Prop
  | .value m, r => stepOf S π P (.value m) r
  | .show w s χ, r => if ok (fun w => (r.1 w).map (·.mask)) w s then
      (some ((P (.inl w)).eval 0, upper d (Polynomial.C (χ ((P (.inl w)).eval 0)) * checkOf (P (.inr s.mask)) s + P (.inl w))),
        update r.1 w (some s), r.2)
    else (none, r)
  | .test j x y, r => ((stepOf S π P (.test j x y) r).1 ∧ ¬ (shut ∧ ∃ p, ∃ i ∈ x p, r.1 i.sm = none), r)

variable [Fintype W] [Fintype M] [Fintype B] [Nonempty B] (fe : B → F)
/-- The environment of this protocol. -/
def lax (ok : (W → Option M) → W → Scene M F → Prop) (shut : Prop) : Env (Call W M F n) (Call.Ans d) where
  σ := (W ⊕ M → Sets n d → F) × (W → Option (Scene M F)) × Prop
  start := (S.real π fe).start
  answer x u := .pure ((laxStep π S ok shut (S.poly π u.1) x u.2).1, u.1, (laxStep π S ok shut (S.poly π u.1) x u.2).2)

lemma lax_law (ok shut) (A : Prog (Call W M F n) (Call.Ans d) α) : (lax π S fe ok shut).law A =
    (Subgaussian.pi (first S π fe)).bind fun P =>
      (lawWith (fun x r => .pure (laxStep π S ok shut P x r)) A (fun _ => none, False)).map fun z => z.1 :=
  tape_run S π fe _ _ A fun a _ => a

/-- **With the rule of the statement this is the protocol.** -/
theorem lax_real (A : Prog (Call W M F n) (Call.Ans d) α) : (lax π S fe S.Shows False).law A = (S.real π fe).law A := by
  refine (lax_law ..).trans (.trans ?_ (real_run S π fe A fun a _ => a).symm)
  congr 1
  funext P
  refine (congrArg (PMF.map _) (lawWith_abs (h := fun x r => .pure (stepOf S π P x r)) (fun r => (r.1, False)) (fun x r => ?_) A
    (fun _ => none, False)).symm).trans (PMF.map_comp _ _ _)
  rw [PMF.pure_map]
  cases x with
  | value m => rfl
  | «show» w s χ => by_cases c : S.Shows (fun w => (r.1 w).map (·.mask)) w s <;> simp only [stepOf, laxStep, c, if_true, if_false]
  | test j x y => simp only [laxStep, stepOf, false_and, not_false_iff, and_true]

/-- **If tests on summaries with no showing fail, the simulator is exact.** -/
theorem lax_exact [Fintype F] (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (A : Prog (Call W M F n) (Call.Ans d) α) :
    (lax π S id S.Shows True).law A = (S.simulated π).law A := by
  have := Seeds.Proof.excess_run (h := fun x P r => laxStep π S S.Shows True P x r) (h' := S.simulate π) (Fit := Fit S π)
    (p := fun _ => false) (q := fun _ => false) (δ := 0) (γ := 0) (fun x r b μ ⟨l, e, h⟩ => by
      subst e
      cases x with
      | value m => exact (step_value h m).mono zero_le
      | «show» w s χ => exact (step_show hC hn h w s χ).mono zero_le
      | test j x y =>
        by_cases c : ∃ p, ∃ i ∈ x p, r.1 i.sm = none
        · refine Seeds.Proof.Step.same (a := False) (r' := r) (t' := b) (fun P _ => by simp only [laxStep, c, and_true, not_true, and_false])
            (congrArg (fun a : Prop => PMF.pure (a, b)) (eq_false fun z => ?_)) ⟨l, rfl, h⟩
          obtain ⟨p, i, hi, e⟩ := c
          exact z.2.1 p i hi (by simpa [e] using h.masks i.sm)
        · intro Φ Ψ ε H
          simpa only [laxStep, stepOf, c, and_false, or_false, not_false_iff, and_true, if_false, mul_zero, add_zero] using
            step_test hC hn h j x y Φ Ψ ε H)
    (fun a _ => a) (fun a _ => a) (fun _ _ _ _ _ => rfl) A 0 0 (Seeds.Proof.calls_false A) (Seeds.Proof.calls_false A)
    (fun _ => none, False) _ _ ⟨_, rfl, fits_start hC hn⟩
  exact (lax_law ..).trans ((Seeds.Proof.eq_of_excess (this.trans (by simp))).trans (Eq.symm (by exact PMF.pure_bind _ _)))

lemma lax_map (ok shut) {A : Prog (Call W M F n) (Call.Ans d) α} {f : (W ⊕ M → F[X]) → α}
    (h : ∀ P : W ⊕ M → F[X], (∀ u, (P u).degree ≤ d) →
      ∃ r, lawWith (fun x r => .pure (laxStep π S ok shut P x r)) A (fun _ => none, False) = .pure (f P, r)) :
    (lax π S fe ok shut).law A = (Subgaussian.pi (first S π fe)).map f := by
  rw [lax_law]
  refine bind_congr_support _ fun P hP => ?_
  obtain ⟨r, e⟩ := h P fun u => by
    obtain ⟨t, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_pi hP u)
    exact e ▸ Seeds.Proof.degree_poly π _
  rw [e, PMF.pure_map]
  rfl

variable {S} {w w' : W} {m : M} {j : Fin n} (hj : j ∉ S.corrupt) (hw : S.owner (.inl w) ∉ S.corrupt)
  (hm : S.owner (.inr m) = S.owner (.inl w)) {E E' : F[X]} (hE : E.degree ≤ d ∧ E.eval 0 = 0)
include hj hw hm hE

omit [Fintype W] [Fintype M] in
lemma test_shown {ok shut} {P : W ⊕ M → F[X]} (hP : ∀ u, (P u).degree ≤ d) {r : (W → Option (Scene M F)) × Prop} {v : F}
    (hr : r.1 w = some ⟨E, m, v⟩) (χ e c : F) : laxStep π S ok shut P (.test j (only S w m ((P (.inl w)).eval 0) (χ + e))
      (zeroed π (upper d (Polynomial.C χ * checkOf (P (.inr m)) ⟨E, m, v⟩ + P (.inl w))) j + c)) r =
      (c = e * (E.eval (π.x j) + v * ((P (.inr m)).eval (π.x j) - (P (.inr m)).eval 0)), r) := by
  have k := check_whole (s := ⟨E, m, v⟩) hE.1 hE.2 ((P (.inr m)).eval 0) (upper d (P (.inr m)))
  rw [whole_upper (hP _)] at k
  have u : ¬ ∃ p, ∃ i ∈ only S w m ((P (.inl w)).eval 0) (χ + e) p, r.1 i.sm = none := by simp [only, hr]
  refine Prod.ext (propext ?_) rfl
  simp only [laxStep, stepOf, u, and_false, not_false_iff, and_true, tests_only S hj hw hm, true_and, sum_only, termOf, hr,
    Option.elim_some]
  rw [complete n d F π _ _ χ (k ▸ degree_whole _ _) (hP _) (k ▸ whole_zero _ _)]
  simp only [checkOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub]
  constructor <;> intro h <;> linear_combination h

lemma probe_law {ok shut} {v : F} (h : ok (fun _ => none) w ⟨E, m, v⟩) (χ : F → F) (e c : F) :
    (lax π S fe ok shut).law (probe π S w ⟨E, m, v⟩ χ j e c) = (Subgaussian.pi (first S π fe)).map fun P =>
      c = e * (E.eval (π.x j) + v * ((P (.inr m)).eval (π.x j) - (P (.inr m)).eval 0)) := by
  refine lax_map π S fe ok shut fun P hP => ⟨(update (fun _ => none) w (some ⟨E, m, v⟩), False), ?_⟩
  rw [probe, shown, lawWith, PMF.pure_bind, laxStep, if_pos (by exact h)]
  simp only [Option.elim_some, lawWith, PMF.pure_bind]
  rw [test_shown π hj hw hm hE hP (by simp)]

/-- **An honest owner shows and an honest place tests.** It passes on the point that was sent, and on no other. -/
theorem honest_passes {v : F} (hv : v ≠ 0) (χ : F → F) (c : F) :
    (S.real π fe).law (probe π S w ⟨E, m, v⟩ χ j 0 c) = .pure (c = 0) := by
  rw [← lax_real, probe_law π fe hj hw hm hE ⟨hw, rfl, hm, nofun, hv, hE⟩]
  simp only [zero_mul]
  exact PMF.map_const _ _

omit hE in
/-- **The event of `Unshown` can occur.** A test with no showing passes, and is noted, exactly if it guesses the point of the blind. -/
theorem unshown_reached (c : F) : ((S.real π fe).start.bind fun u =>
      (lawWith (S.real π fe).answer (.ask (.test j (only S w m 0 0) c) .ret) u).map (·.2.2.2)) =
    (Subgaussian.pi (first S π fe)).map fun P => c = (P (.inl w)).eval (π.x j) := by
  rw [real_run S π fe _ fun _ r => r.2]
  refine congrArg _ (funext fun P => ?_)
  have e : ∃ p i, only S w m (0 : F) 0 p = some i := ⟨S.owner (.inl w), _, if_pos rfl⟩
  simp only [lawWith, stepOf, PMF.pure_bind, PMF.pure_map, tests_only S hj hw hm, sum_only, termOf]
  simp [e]

variable [Fintype F]
omit hj hw hm in
/-- **With a weight other than zero the test hides the rest.** Two rests with the same values at the corrupt places give results within `2/|𝔽|`. -/
theorem probe_hidden (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hE' : E'.degree ≤ d ∧ E'.eval 0 = 0)
    (h : ∀ i ∈ S.corrupt, E'.eval (π.x i) = E.eval (π.x i)) (v : F) (χ : F → F) (e c : F) :
    statDist ((S.real π id).law (probe π S w ⟨E, m, v⟩ χ j e c)) ((S.real π id).law (probe π S w ⟨E', m, v⟩ χ j e c)) ≤
      2 / Fintype.card F := by
  have one (E) := hides n d W M F _ π S (probe π S w ⟨E, m, v⟩ χ j e c) 1 hC hn
    ⟨Nat.zero_le _, fun a => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
  have same : (S.simulated π).law (probe π S w ⟨E', m, v⟩ χ j e c) = (S.simulated π).law (probe π S w ⟨E, m, v⟩ χ j e c) := by
    simp only [Env.law, simulated, probe, shown, lawWith,
      readsCorrupt n d W M F π S w ⟨E, m, v⟩ E' χ _ h (iff_of_true hE' hE)]
  refine (statDist_triangle _ _ _).trans ((add_le_add (one E) (statDist_comm .. ▸ same ▸ one E')).trans (le_of_eq ?_))
  push_cast
  ring

omit hw hm hE [Fintype W] [Fintype M] [Fintype F] in
/-- With fewer than `d` corrupt places some rest is zero at all of them and 1 at a given honest place. -/
lemma exists_rest (hC : #S.corrupt < d) : ∃ E : F[X], (E.degree ≤ d ∧ E.eval 0 = 0) ∧ (∀ i ∈ S.corrupt, E.eval (π.x i) = 0) ∧ E.eval (π.x j) = 1 := by
  obtain ⟨a, ha⟩ := exists_zeroed π (d := d) (S := insert j S.corrupt) (by rw [card_insert_of_notMem hj]; omega) (Pi.single j 1)
  refine ⟨whole 0 a, ⟨degree_whole .., whole_zero ..⟩, fun i hi => ?_, by simp [whole_at, ha]⟩
  rw [whole_at, ha i (mem_insert_of_mem hi), Pi.single_eq_of_ne (by rintro rfl; exact hj hi), add_zero]

omit hE [Fintype F] in
/-- **Control: the weight zero shows the rest.** Let the rule ignore the weight, and let fewer than `d` places be corrupt. Some rest `E` is zero at all corrupt places,
and one test tells it from the rest 0 with certainty. So each simulator that answers both showings alike is at a distance of 1/2 or more from the protocol on one of them. -/
theorem weight_zero_fails (hC : #S.corrupt < d) (shut : Prop) (χ : F → F) :
    ∃ E : F[X], (E.degree ≤ d ∧ E.eval 0 = 0) ∧ (∀ i ∈ S.corrupt, E.eval (π.x i) = 0) ∧
      let real := lax π S fe (fun shown w s => S.Shows shown w { s with weight := 1 }) shut
      let A E := probe π S w ⟨E, m, 0⟩ χ j 1 1
      real.law (A E) = .pure True ∧ real.law (A 0) = .pure False ∧ ∀ sim : Env (Call W M F n) (Call.Ans d),
        (∀ b, sim.answer (.show w ⟨E, m, 0⟩ χ) b = sim.answer (.show w ⟨0, m, 0⟩ χ) b) →
        1 ≤ statDist (real.law (A E)) (sim.law (A E)) + statDist (real.law (A 0)) (sim.law (A 0)) := by
  obtain ⟨E, hE, z, o⟩ := exists_rest π hj hC
  refine ⟨E, hE, z, ?_⟩
  intro real A
  have a : real.law (A E) = .pure True := by
    rw [probe_law π fe hj hw hm hE ⟨hw, rfl, hm, nofun, one_ne_zero, hE⟩]
    simp only [o, zero_mul, add_zero, one_mul]
    exact PMF.map_const _ _
  have b : real.law (A 0) = .pure False := by
    rw [probe_law π fe hj hw hm (by simp) ⟨hw, rfl, hm, nofun, one_ne_zero, by simp⟩]
    simp only [Polynomial.eval_zero, zero_mul, add_zero, mul_zero, one_ne_zero]
    exact PMF.map_const _ _
  refine ⟨a, b, fun sim h => ?_⟩
  rw [a, b, show sim.law (A E) = sim.law (A 0) by simp only [A, Env.law, probe, shown, lawWith, h], statDist_comm (.pure False)]
  refine le_trans ?_ (statDist_triangle _ _ _)
  simpa using abs_apply_sub_le (PMF.pure True) (PMF.pure False) True

/-- Has the owner show under two summaries on one mask, with the rests 0 and `E`, and tests one guess `c` of both check values at place `j`. -/
def twice (S : Setting W M F n d) (w w' : W) (m : M) (E : F[X]) (j : Fin n) (c : F) : Prog (Call W M F n) (Call.Ans d) Prop :=
  shown w ⟨0, m, 1⟩ 0 fun g a => shown w' ⟨E, m, 1⟩ 0 fun g' a' =>
    .ask (.test j (only S w m g (0 + 1)) (zeroed π a j + c)) fun x => .ask (.test j (only S w' m g' (0 + 1)) (zeroed π a' j + c)) fun x' => .ret (x ∧ x')

omit [Fintype F] in
/-- **Control: one mask under two summaries ties their check values.** Let the rule read the entry of the summary itself alone. Both tests can pass for the rest 0, and they never do
for a rest that is not zero at `j`. With fewer than `d` corrupt places such a rest can be zero at all of them (`exists_rest`), so no simulator that reads the rest there alone is exact, unlike in
`lax_exact`. The program must still guess a point of the mask, so this control concerns exactness and not the bound of `Hides`. -/
theorem shared_mask_fails (ne : w' ≠ w) (hw' : S.owner (.inl w') = S.owner (.inl w)) (shut : Prop) :
    let real := lax π S fe (fun shown w s => S.Shows (fun u => if u = w then shown w else none) w s) shut
    (∃ c, real.law (twice π S w w' m 0 j c) True ≠ 0) ∧ (E.eval (π.x j) ≠ 0 → ∀ c, real.law (twice π S w w' m E j c) = .pure False) := by
  intro real
  have law {E : F[X]} (hE : E.degree ≤ d ∧ E.eval 0 = 0) (c) : real.law (twice π S w w' m E j c) = (Subgaussian.pi (first S π fe)).map fun P =>
      c = (P (.inr m)).eval (π.x j) - (P (.inr m)).eval 0 ∧ c = E.eval (π.x j) + ((P (.inr m)).eval (π.x j) - (P (.inr m)).eval 0) := by
    refine lax_map π S fe _ shut fun P hP =>
      ⟨(update (update (fun _ => none) w (some ⟨0, m, 1⟩)) w' (some ⟨E, m, 1⟩), False), ?_⟩
    rw [twice, shown, lawWith, PMF.pure_bind, laxStep, if_pos ⟨hw, by simp, hm, by simp, one_ne_zero, by simp⟩]
    simp only [Option.elim_some]
    rw [shown, lawWith, PMF.pure_bind, laxStep, if_pos ⟨hw' ▸ hw, by simp [ne], hw' ▸ hm, by simp [ne], one_ne_zero, hE⟩]
    simp only [Option.elim_some, lawWith, PMF.pure_bind, Pi.zero_apply]
    rw [test_shown π hj hw hm (by simp) hP (by simp [ne.symm]), test_shown π hj (hw' ▸ hw) (hw' ▸ hm) hE hP (by simp)]
    simp
  refine ⟨?_, fun h c => ?_⟩
  · obtain ⟨P, hP⟩ := (Subgaussian.pi (first S π fe)).support_nonempty
    refine ⟨(P (.inr m)).eval (π.x j) - (P (.inr m)).eval 0, ?_⟩
    rw [law (by simp), ← PMF.mem_support_iff, PMF.mem_support_map_iff]
    exact ⟨P, hP, by simp⟩
  · rw [law hE, ← PMF.map_const (Subgaussian.pi (first S π fe))]
    congr 1
    funext P
    exact eq_false fun z => h (by linear_combination z.1 - z.2)

omit hj hw hm hE
omit [Fintype F] in
/-- **Control: with `n = d + 1` places a test with no showing passes** with certainty at each honest place but the owner's. -/
theorem unshown_fails (π : Places (d + 1) F) (S : Setting W M F (d + 1) d) {j : Fin (d + 1)} (hj : j ∉ S.corrupt)
    (hw : S.owner (.inl w) ∉ S.corrupt) (hm : S.owner (.inr m) = S.owner (.inl w)) (ne : j ≠ S.owner (.inl w)) :
    ((S.real π fe).start.bind fun u => (lawWith (S.real π fe).answer (.ask (.test j (only S w m 0 0) 0) .ret) u).map (·.2.2.2)) =
      .pure True := by
  rw [unshown_reached π fe hj hw hm, ← PMF.bind_const (Subgaussian.pi (first S π fe)) (.pure True)]
  refine bind_congr_support _ fun P hP => congrArg _ (eq_true ?_)
  obtain ⟨t, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_pi hP (.inl w))
  rw [← e, Seeds.Proof.eval_poly_at, point_void π ne]

omit [Fintype W] [Fintype M] [Fintype F] in
/-- **Control: terms of weight zero pass** on any pieces, shown or not. -/
theorem weightless_passes (S : Setting W M F n d) (t r) (j : Fin n) (x : Fin n → Option (Item W M F)) (h : ∀ p, ∀ i ∈ x p, i.γ = 0) :
    S.Passed π t r j x 0 := by
  refine (sum_eq_zero fun p _ => ?_).symm
  cases hx : x p with
  | none => exact (rfl : (0 : F) = 0)
  | some i => simp only [Option.elim_some, h p i hx, zero_mul]

/-- **Honest runs at both sizes**, with eight corrupt places and the rest `X`. -/
theorem honest_runs :
    (∀ χ, let S : Setting Unit Unit (ZMod prime) 17 8 := ⟨Iio 8, fun _ => 8, 0⟩
      (S.real seventeen reduced).law (probe seventeen S () ⟨.X, (), 1⟩ χ 9 0 0) = .pure True) ∧
    ∀ χ, let S : Setting Unit Unit Ext 25 16 := ⟨Iio 8, fun _ => 8, 0⟩
      (S.real parties id).law (probe parties S () ⟨.X, (), 1⟩ χ 9 0 0) = .pure True := by
  refine ⟨fun χ => ?_, fun χ => ?_⟩ <;> intro S <;>
    simpa using honest_passes _ _ (S := S) (j := 9) (by simp [S]) (by simp [S]) rfl (E := .X) (by simp) one_ne_zero χ 0

end Pingo.Robust.Witness.Owner
