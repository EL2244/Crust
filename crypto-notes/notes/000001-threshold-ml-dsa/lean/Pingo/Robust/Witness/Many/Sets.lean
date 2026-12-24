import Pingo.Robust.Proof.Many.Owner
import Pingo.Robust.Proof.Many.Runs
import Pingo.Robust.Witness.Rings.Tosses

/-! # Many signer sets: the numbers of the design, runs in two sets, and what fails if sets share their hidden pieces -/
noncomputable section
namespace Pingo.Robust.Witness.Many
open Finset Function Classical Common Seeds Robust.Owner Proof.Owner Proof.Rings Proof.Many Witness.Owner Witness.Rings
open Seeds.Witness (seventeen)
open scoped Polynomial ENNReal

section Hosts
variable {ι Q σ α : Type} {R : Q → Type} [Fintype ι]
/-- **Under one name, the hosts side by side are the host of this name.** So a game on many sets contains the game on each set. -/
theorem alone (start : ι → PMF σ) (answer : ι → (x : Q) → σ → PMF (R x × σ)) (i : ι) (p : Prog Q R α) :
    (sideBySide start answer).law (atName i p) = (Env.mk σ (start i) (answer i)).law p := by
  unfold Env.law
  rw [← pi_at start i, PMF.bind_map, ← indep_eq_pi]
  exact congrArg _ (funext fun s => (congrArg _ (lawWith_atName ..)).trans (PMF.map_comp ..))
/-- The same hosts, when the states of all names start from one draw. -/
def sharing (start : PMF σ) (answer : ι → (x : Q) → σ → PMF (R x × σ)) : Env (ι × Q) fun x => R x.2 :=
  { sideBySide (fun _ => start) answer with start := start.map fun s _ => s }
end Hosts

/-- **The claim on many sets gives the claim on one set.** -/
theorem gives_one (h : HidesMany) : Hides := by
  intro n d W M F α _ _ _ _ π S A m hC hn hm
  have real : _ = (S.real π id).law A := alone (fun _ => (S.real π id).start) (fun _ => (S.real π id).answer) () A
  have sim : _ = (S.simulated π).law A := alone (fun _ => (S.simulated π).start) (fun _ => (S.simulated π).answer) () A
  rw [← real, ← sim]
  exact h n d Unit W M F α (fun _ => π) (fun _ => S) (atName () A) m (fun _ => hC) hn (atName_calls () hm)

variable {ι W M F B α : Type} {n d : ℕ} [Field F] [Fintype ι] [Fintype W] [Fintype M] [Fintype B] [Nonempty B]
  (π : ι → Places n F) (S : ι → Setting W M F n d) (fe : B → F)
/-- Programs for the protocols of all sets, without and with guesses. -/
abbrev Tester (ι W M F : Type) [Field F] (n d : ℕ) := Prog (ι × Robust.Owner.Call W M F n) fun x => Robust.Owner.Call.Ans d x.2
abbrev Guessers (ι W M F : Type) [Field F] (n d : ℕ) :=
  Prog (ι × (Robust.Owner.Call W M F n ⊕ Finset W × F)) fun x => Two (Robust.Owner.Call.Ans d) (fun _ => Prop) x.2
/-- The protocols and the simulators of all sets. -/
abbrev reals := sideBySide (fun i => ((S i).real (π i) fe).start) fun i => ((S i).real (π i) fe).answer
abbrev simulators [Fintype F] := sideBySide (fun i => ((S i).simulated (π i)).start) fun i => ((S i).simulated (π i)).answer
/-- The state of one set in the game with guesses. -/
abbrev State (W M F : Type) [Field F] (n d : ℕ) := ((W ⊕ M → Sets n d → F) × (W → Option (Robust.Owner.Scene M F)) × Prop) × Prop
abbrev guessings := sideBySide (σ := State W M F n d) (fun i => ((S i).guessing (π i) fe).start) fun i => ((S i).guessing (π i) fe).answer
/-- The chance that a test with no showing or an early guess is noted in some set, from first states with the distribution `μ`. -/
def notedFrom (μ : PMF (ι → State W M F n d)) (A : Guessers ι W M F n d α) : ℝ≥0∞ :=
  (μ.bind fun u => (lawWith (guessings π S fe).answer A u).map fun r => ∃ i, (r.2 i).1.2.2 ∨ (r.2 i).2) True

lemma noted_law (A : Guessers ι W M F n d α) : notedFrom π S fe (guessings π S fe).start A =
    mean (Subgaussian.pi fun i => Subgaussian.pi (first (S i) (π i) fe)) fun P => mean (lawWith (fun x r =>
      .pure (tapes (fun i x P r => guessOf (S i) (π i) P x r) x P r)) A fun _ => ((fun _ => none, False), False)) fun z => ind (∃ i, (z.2 i).1.2 ∨ (z.2 i).2) := by
  refine (congrArg (fun p : PMF Prop => p True) (guessings_law π S fe A fun _ r => ∃ i, (r i).1 ∨ (r i).2)).trans ?_
  simp only [← mean_ind_true, mean_bind, mean_map]

lemma noted_le {γ : ℝ≥0∞} {A : Guessers ι W M F n d α} {m k : ℕ} (hC : ∀ i, #(S i).corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ)
    (hm : Law.Calls (fun x => x.2.elim Robust.Owner.Call.tests fun _ => false) A m) (hk : Law.Calls (fun x => x.2.isRight) A k) :
    notedFrom π S fe (guessings π S fe).start A ≤ (m + k) * γ :=
  unguessedMany n d ι W M F B α π S fe γ A m k hC hn hγ hm hk

/-! ## All signer sets of 17 among 25 parties -/

/-- The signer sets. -/
abbrev Signers := Sets 25 17
/-- The members of a set, in the order of their numbers. -/
def ranked (s : Signers) : Fin 17 ↪ Fin 25 := (s.1.orderEmbOfFin s.2).toEmbedding
/-- The points 1 to 17 in the field with `q⁸` elements. -/
def ranks : Places 17 Ext := ⟨fun j => parties.x (j.castLE (by norm_num)), parties.inj.comp (Fin.castLE_injective (by norm_num)), fun _ => parties.ne _⟩
lemma card_within (s : Signers) (C : Finset (Fin 25)) : #(Seeds.within (ranked s) C) ≤ #C :=
  card_le_card_of_injOn (ranked s) (fun _ hj => (mem_filter.1 hj).2) (ranked s).injective.injOn

omit [Fintype W] [Fintype M] in
/-- **The premises are met in all 1,081,575 signer sets.** For each list of at most eight corrupt parties, every set has at most eight corrupt places and an honest owner for each label. -/
theorem sets_met (C : Finset (Fin 25)) (hC : #C ≤ 8) : Fintype.card Signers = 1081575 ∧ ∃ S : Signers → Setting W M F 17 8,
    ∀ s, (S s).corrupt = Seeds.within (ranked s) C ∧ #(S s).corrupt ≤ 8 ∧ ∀ u, (S s).owner u ∉ (S s).corrupt := by
  choose p hp using fun s => exists_mem_notMem_of_card_lt_card (s := Seeds.within (ranked s) C) (t := univ)
    (((card_within s C).trans hC).trans_lt (by simp))
  exact ⟨(Fintype.card_finset_len 17).trans (by decide +kernel), fun s => ⟨_, fun _ => p s, 0⟩, fun s => ⟨rfl, (card_within s C).trans hC, fun _ => (hp s).2⟩⟩

/-- **Hiding in all signer sets at once.** With uniform pieces in the field with `q⁸` elements and at most eight corrupt parties, `m` tests in all cost `m/q⁸`, with no factor for the number of sets. -/
theorem hides_sets (C : Finset (Fin 25)) (hC : #C ≤ 8) (S : Signers → Setting W M Ext 17 8) (hS : ∀ s, (S s).corrupt = Seeds.within (ranked s) C)
    (A : Tester Signers W M Ext 17 8 α) (m : ℕ) (h : Law.Calls (fun x => x.2.tests) A m) :
    statDist ((reals (fun _ => ranks) S id).law A) ((simulators (fun _ => ranks) S).law A) ≤ m / q ^ 8 := by
  simpa [card_ext] using hidesMany 17 8 _ W M _ α (fun _ => ranks) S A m (fun s => hS s ▸ (card_within s C).trans hC) (by norm_num) h

/-- **Tests with no showing and early guesses in all signer sets at once**, with pieces of 255 bits: `(m + k) 2⁻²⁵⁴` for `m` tests and `k` guesses in all. -/
theorem unguessed_sets (C : Finset (Fin 25)) (hC : #C ≤ 8) (S : Signers → Setting W M (ZMod prime) 17 8) (hS : ∀ s, (S s).corrupt = Seeds.within (ranked s) C)
    (A : Guessers Signers W M (ZMod prime) 17 8 α) (m k : ℕ) (hm : Law.Calls (fun x => x.2.elim Robust.Owner.Call.tests fun _ => false) A m)
    (hk : Law.Calls (fun x => x.2.isRight) A k) :
    notedFrom (fun _ => seventeen) S reduced (guessings (fun _ => seventeen) S reduced).start A ≤ (m + k) * (1 / 2 ^ 254) :=
  noted_le _ _ _ (fun s => hS s ▸ (card_within s C).trans hC) (by norm_num) Seeds.Proof.fieldPiece.2 hm hk

/-! ## Runs in two sets -/
variable {i i' : ι} {w : W} {m : M} {j : Fin n} {E : F[X]}

/-- The owners of `w` show in both sets. Then place `j` of each set tests the point that was sent there, plus `c` and `c'`. -/
def both (i i' : ι) (w : W) (m : M) (E : F[X]) (χ : F → F) (j : Fin n) (c c' : F) : Tester ι W M F n d (Prop × Prop) :=
  .ask (i, .show w ⟨E, m, 1⟩ χ) fun a => .ask (i', .show w ⟨E, m, 1⟩ χ) fun a' =>
    a.elim (.ret (False, False)) fun a => a'.elim (.ret (False, False)) fun a' =>
      .ask (i, .test j (only (S i) w m a.1 (χ a.1)) (zeroed (π i) a.2 j + c)) fun x =>
        .ask (i', .test j (only (S i') w m a'.1 (χ a'.1)) (zeroed (π i') a'.2 j + c')) fun x' => .ret (x, x')

omit [Fintype ι] [Fintype W] [Fintype M] in
lemma both_calls (χ : F → F) (c c' : F) : Law.Calls (fun x => x.2.tests) (both π S i i' w m E χ j c c') 2 :=
  ⟨Nat.zero_le _, fun a => ⟨Nat.zero_le _, fun a' => by
    cases a <;> cases a'
    exacts [trivial, trivial, trivial, ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩]⟩⟩

/-- The owner of `w` and `m` and the place `j` are honest. -/
def Honest (S : Setting W M F n d) (w : W) (m : M) (j : Fin n) : Prop :=
  j ∉ S.corrupt ∧ S.owner (.inl w) ∉ S.corrupt ∧ S.owner (.inr m) = S.owner (.inl w)

lemma both_law (ne : i' ≠ i) (h : Honest (S i) w m j) (h' : Honest (S i') w m j) (hE : E.degree ≤ d ∧ E.eval 0 = 0) (χ : F → F) (c c' : F) :
    (reals π S fe).law (both π S i i' w m E χ j c c') = .pure (c = 0, c' = 0) := by
  rw [reals_law, ← PMF.bind_const (Subgaussian.pi fun i => Subgaussian.pi (first (S i) (π i) fe)) (.pure _)]
  refine bind_congr_support _ fun P hP => ?_
  have low (i u) : (P i u).degree ≤ d := by
    obtain ⟨t, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 (mem_pi (mem_pi hP i) u)
    exact e ▸ Seeds.Proof.degree_poly (π i) _
  have shows {i} (h : Honest (S i) w m j) : (S i).Shows (fun _ => none) w ⟨E, m, 1⟩ := ⟨h.2.1, rfl, h.2.2, nofun, one_ne_zero, hE⟩
  have tests {i} (h : Honest (S i) w m j) (χ c) := congrArg Prod.fst (test_shown (π i) (ok := (S i).Shows) (shut := False) h.1 h.2.1 h.2.2 hE (low i)
    (r := (update (fun _ => none) w (some ⟨E, m, 1⟩), False)) (v := 1) (by simp) χ 0 c)
  simp only [laxStep, stepOf, false_and, not_false_iff, and_true, add_zero, zero_mul] at tests
  simp only [both, lawWith, tapes, PMF.pure_bind, update_of_ne ne]
  simp only [stepOf, Option.map_none, if_pos (shows h), if_pos (shows h'), Option.elim_some, lawWith, PMF.pure_bind, PMF.pure_map,
    update_self, update_of_ne ne, update_of_ne ne.symm]
  exact congrArg PMF.pure (Prod.ext (tests h ..) (tests h' ..))

/-- The first 17 parties and the last 17 parties. -/
def low : Signers := ⟨Iio 17, by decide⟩
def high : Signers := ⟨Ici 8, by decide⟩
lemma low_ne : high ≠ low := by decide
/-- Parties 4 to 11 are corrupt. The last member of a set owns all labels. -/
def middle (W M F : Type) [Zero F] (s : Signers) : Setting W M F 17 8 := ⟨Seeds.within (ranked s) (Ico 4 12), fun _ => 16, 0⟩
lemma middle_low (W M F : Type) [Zero F] : (middle W M F low).corrupt = Ico 4 12 := by
  have e := orderEmbOfFin_unique low.2 (f := Fin.castLE (by norm_num)) (by decide) (Fin.strictMono_castLE _)
  ext j
  simp only [middle, Seeds.within, ranked, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding, ← e]
  revert j
  decide
lemma middle_high (W M F : Type) [Zero F] : (middle W M F high).corrupt = Iio 4 := by
  have e := orderEmbOfFin_unique high.2 (f := Fin.natAdd 8) (by decide) (Fin.strictMono_natAdd _)
  ext j
  simp only [middle, Seeds.within, ranked, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding, ← e]
  revert j
  decide
omit [Fintype W] [Fintype M] in
lemma middle_honest (w : W) (m : M) : Honest (middle W M F low) w m 12 ∧ Honest (middle W M F high) w m 12 :=
  ⟨⟨by rw [middle_low]; decide, by rw [middle_low]; exact (by decide : (16 : Fin 17) ∉ Ico 4 12), rfl⟩,
    by rw [middle_high]; decide, by rw [middle_high]; exact (by decide : (16 : Fin 17) ∉ Iio 4), rfl⟩

/-- **A run with a test in each of two signer sets.** Eight of 25 parties are corrupt. They hold the places 4 to 11 among the first 17 parties and the places 0 to 3 among the last 17. An honest
owner shows in each set, and an honest place of each set passes on the point that was sent there and on no other, in both fields. The run has two tests, so over the field with `q⁸` elements the simulators are within `2/q⁸`. -/
theorem two_sets : (middle Unit Unit Ext low).corrupt = Ico 4 12 ∧ (middle Unit Unit Ext high).corrupt = Iio 4 ∧
    (∀ χ c c', let S := middle Unit Unit (ZMod prime)
      (reals (fun _ => seventeen) S reduced).law (both (fun _ => seventeen) S low high () () .X χ 12 c c') = .pure (c = 0, c' = 0)) ∧
    ∀ χ c c', let S := middle Unit Unit Ext; let A := both (fun _ => ranks) S low high () () .X χ 12 c c'
      (reals (fun _ => ranks) S id).law A = .pure (c = 0, c' = 0) ∧
        statDist (.pure (c = 0, c' = 0)) ((simulators (fun _ => ranks) S).law A) ≤ 2 / q ^ 8 := by
  refine ⟨middle_low .., middle_high .., fun χ c c' => both_law _ _ _ low_ne (middle_honest ..).1 (middle_honest ..).2 (by simp) .., fun χ c c' => ?_⟩
  intro S A
  have e : (reals (fun _ => ranks) S id).law A = .pure (c = 0, c' = 0) := both_law _ _ _ low_ne (middle_honest ..).1 (middle_honest ..).2 (by simp) ..
  exact ⟨e, e ▸ hides_sets (Ico 4 12) (by decide) S (fun _ => rfl) A 2 (both_calls ..)⟩

omit [Fintype ι] in
lemma exists_two {β : Type} (p : β → Prop) {c u u' : β} (hc : ¬ p c) (ne : i' ≠ i) : (∃ k, p (update (update (fun _ => c) i u) i' u' k)) ↔ p u ∨ p u' := by
  refine ⟨fun ⟨k, h⟩ => ?_, fun h => h.elim (fun h => ⟨i, by simpa [ne.symm] using h⟩) fun h => ⟨i', by simpa using h⟩⟩
  by_cases a : k = i' <;> by_cases b : k = i <;> simp_all

/-- **A test with no showing is noted among many sets.** The owner shows in one set, and its summary stays unshown in the other. A test there is noted exactly if it guesses the point of the blind of this set. -/
theorem unshown_among (ne : i' ≠ i) (h : Honest (S i') w m j) (s : Robust.Owner.Scene M F) (χ : F → F) (c : F) :
    notedFrom π S fe (guessings π S fe).start (.ask (i, .inl (.show w s χ)) fun _ => .ask (i', .inl (.test j (only (S i') w m 0 0) c)) .ret) =
      mean (first (S i') (π i') fe (.inl w)) fun Γ => ind (c = Γ.eval ((π i').x j)) := by
  rw [noted_law, ← pi_at (first (S i') (π i') fe) (.inl w), ← pi_at (fun i => Subgaussian.pi (first (S i) (π i) fe)) i', mean_map, mean_map]
  refine mean_congr _ fun P _ => ?_
  have e : ∃ p x, only (S i') w m (0 : F) 0 p = some x := ⟨(S i').owner (.inl w), _, if_pos rfl⟩
  simp only [lawWith, PMF.pure_bind, mean_pure, tapes, guessOf, update_of_ne ne]
  refine ind_congr ((exists_two (fun u : (_ × Prop) × Prop => u.1.2 ∨ u.2) (by simp) ne).trans ?_)
  simp only [stepOf, tests_only (S i') h.1 h.2.1 h.2.2, sum_only, termOf]
  split_ifs <;> simp [e]

section Uniform
variable [Fintype F] (hn : d + 2 ≤ n)
include hn
omit [Fintype ι] in
lemma value_at (hC : #(S i).corrupt ≤ d) (hw : (S i).owner (.inl w) ∉ (S i).corrupt) (y : F) :
    mean (Subgaussian.pi (first (S i) (π i) id)) (fun P => ind (y = (P (.inl w)).eval 0)) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [← unif_apply y, ← mean_ind_eq, ← value_unif (π i) hC hn hw, ← pi_at (first (S i) (π i) id) (.inl w), mean_map, mean_map]
  simp only [eq_comm]
lemma value_among (hC : #(S i).corrupt ≤ d) (hw : (S i).owner (.inl w) ∉ (S i).corrupt) (y : F) :
    mean (Subgaussian.pi fun i => Subgaussian.pi (first (S i) (π i) id)) (fun P => ind (y = (P i (.inl w)).eval 0)) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [← value_at π S hn hC hw y, ← pi_at (fun i => Subgaussian.pi (first (S i) (π i) id)) i, mean_map]

/-- **The bound is reached by one guess in one set**, while all other sets stay idle. With uniform pieces it is noted with chance `1/|𝔽|`. -/
theorem one_guess_among (hC : #(S i).corrupt ≤ d) (hw : (S i).owner (.inl w) ∉ (S i).corrupt) (y : F) :
    notedFrom π S id (guessings π S id).start (.ask (i, .inr ({w}, y)) .ret) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [noted_law, ← value_among π S hn hC hw y]
  refine mean_congr _ fun P _ => ?_
  simp only [lawWith, PMF.pure_bind, mean_pure, tapes, guessOf]
  exact ind_congr ((exists_update_iff _ fun _ (u : (_ × Prop) × Prop) => u.1.2 ∨ u.2).trans (by simp [hw]))

/-- **The calls of all sets count.** With uniform pieces, one guess in each of two sets is noted with chance `2/|𝔽| - 1/|𝔽|²`, which is above the bound for one guess. -/
theorem guess_each (ne : i' ≠ i) (hC : #(S i).corrupt ≤ d) (hw : (S i).owner (.inl w) ∉ (S i).corrupt) (hC' : #(S i').corrupt ≤ d)
    (hw' : (S i').owner (.inl w) ∉ (S i').corrupt) (y y' : F) :
    let c := notedFrom π S id (guessings π S id).start (.ask (i, .inr ({w}, y)) fun _ => .ask (i', .inr ({w}, y')) .ret)
    c + (Fintype.card F : ℝ≥0∞)⁻¹ * (Fintype.card F : ℝ≥0∞)⁻¹ = 2 * (Fintype.card F : ℝ≥0∞)⁻¹ ∧ (Fintype.card F : ℝ≥0∞)⁻¹ < c := by
  intro c
  refine (and_iff_left_of_imp fun e => (ENNReal.add_lt_add_iff_right (by simp [ENNReal.mul_eq_top])).1 (lt_of_lt_of_eq ?_ (e.trans (two_mul _)).symm)).2 ?_
  · exact ENNReal.add_lt_add_left (by simp) ((ENNReal.mul_lt_mul_right (by simp) (by simp)
      (ENNReal.inv_lt_one.2 (by exact_mod_cast Fintype.one_lt_card))).trans_eq (mul_one _))
  have two := Subgaussian.mean_pi_apart (fun i => Subgaussian.pi (first (S i) (π i) id)) i (fun P => ind (y = (P (.inl w)).eval 0))
    (fun P => ind (y' = (P i' (.inl w)).eval 0)) fun _ _ => by rw [update_of_ne ne]
  rw [value_at π S hn hC hw, value_among π S hn hC' hw'] at two
  rw [show c = _ from noted_law .., ← two, ← mean_add, two_mul]
  refine .trans (mean_congr _ fun P _ => ?_) ((mean_add ..).trans (congrArg₂ (· + ·) (value_among π S hn hC hw y) (value_among π S hn hC' hw' y')))
  simp only [lawWith, PMF.pure_bind, mean_pure, tapes, guessOf, update_of_ne ne]
  rw [ind_congr (exists_two (fun u : (_ × Prop) × Prop => u.1.2 ∨ u.2) (by simp) ne)]
  by_cases a : y = (P i (.inl w)).eval 0 <;> by_cases b : y' = (P i' (.inl w)).eval 0 <;> simp [a, b, hw, hw']
end Uniform

/-! ## Controls -/

/-- Asks for the value of a mask in two sets, and compares the answers. -/
def compared (i i' : ι) (m : M) : Tester ι W M F n d Prop := .ask (i, .value m) fun a => .ask (i', .value m) fun a' => .ret (a = a')
/-- Has the owner show in one set as in a toss, and guesses this value in another set. -/
def repeated (i i' : ι) (w : W) (m : M) : Guessers ι W M F n d Prop :=
  .ask (i, .inl (.show w ⟨0, m, 1⟩ 0)) fun a => a.elim (.ret False) fun a => .ask (i', .inr ({w}, a.1)) .ret

/-- **Control: two sets that read the same hidden pieces are told from the simulators with no test.** A mask has one value in both sets, where the simulators draw two. -/
theorem shared_masks [Fintype F] (ne : i' ≠ i) (same : S i' = S i) (hm : (S i).owner (.inr m) ∉ (S i).corrupt) :
    Law.Calls (fun x => x.2.tests) (compared i i' m : Tester ι W M F n d Prop) 0 ∧
    (sharing ((S i).real (π i) fe).start fun i => ((S i).real (π i) fe).answer).law (compared i i' m) = .pure True ∧
    (simulators π S).law (compared i i' m) True = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  refine ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩
  · refine .trans ?_ ((reals_run π S fe ((unif _).map fun t _ => t) (compared i i' m)).trans ?_)
    · exact congrArg (PMF.bind · _) ((PMF.map_comp ..).trans (.symm (by exact PMF.map_comp ..)))
    · rw [PMF.map_comp, PMF.bind_map]
      refine (congrArg _ (funext fun t => ?_)).trans (PMF.bind_const _ _)
      simp [compared, lawWith, tapes, stepOf, Setting.poly, PMF.pure_map, same, Seeds.Proof.eval_poly_zero]
  · refine (congrArg (fun p : PMF Prop => p True) (side_pure _ (fun _ => rfl) _)).trans ?_
    rw [← mean_ind_true, ← mean_const (unif F) (Fintype.card F : ℝ≥0∞)⁻¹]
    simp only [compared, lawWith, sideBySide, Setting.simulated, Setting.simulate, Setting.drawn, same, if_neg hm, mean_map, mean_bind, mean_pure,
      update_of_ne ne, Option.elim_none]
    exact mean_congr _ fun a _ => by simp only [eq_comm (a := a), mean_ind_eq, unif_apply]

/-- **Control: `HidesMany` fails if all sets read the same hidden pieces**, at 17 of 25 over the field with `q⁸` elements. -/
theorem shared_not_hidden : ¬ ∀ (S : Signers → Setting Unit Unit Ext 17 8) (A : Tester Signers Unit Unit Ext 17 8 Prop) (m : ℕ), (∀ s, (S s).corrupt = Seeds.within (ranked s) ∅) →
    Law.Calls (fun x => x.2.tests) A m → statDist ((sharing ((S low).real ranks id).start fun s => ((S s).real ranks id).answer).law A)
      ((simulators (fun _ => ranks) S).law A) ≤ m / Fintype.card Ext := fun all => by
  let S : Signers → Setting Unit Unit Ext 17 8 := fun _ => ⟨∅, fun _ => 8, 0⟩
  obtain ⟨calls, real, sim⟩ := shared_masks (fun _ => ranks) S id (m := ()) low_ne rfl (by simp [S])
  have h := all S _ 0 (fun _ => by simp [S, Seeds.within]) calls
  rw [Nat.cast_zero, zero_div] at h
  rw [← statDist_eq_zero.1 (le_antisymm h (statDist_nonneg ..)), real, PMF.pure_apply_self, eq_comm, ENNReal.inv_eq_one, Nat.cast_eq_one] at sim
  exact Fintype.one_lt_card.ne' sim

/-- **Control: a value that is shown in one set is guessed in another set that reads the same hidden pieces.** With no test and one guess the event has chance 1. With independent pieces the same program
is noted with chance at most `γ`. -/
theorem shared_blinds (ne : i' ≠ i) (same : S i' = S i) (hw : (S i).owner (.inl w) ∉ (S i).corrupt) (hm : (S i).owner (.inr m) = (S i).owner (.inl w)) :
    notedFrom π S fe (((S i).guessing (π i) fe).start.map fun u _ => u) (repeated i i' w m) = 1 ∧
    ∀ γ, (∀ i, #(S i).corrupt ≤ d) → d + 2 ≤ n → (∀ x, piece fe x ≤ γ) → notedFrom π S fe (guessings π S fe).start (repeated i i' w m) ≤ γ := by
  refine ⟨?_, fun γ hC hn hγ => (noted_le π S fe (m := 0) (k := 1) hC hn hγ ?_ ?_).trans_eq (by simp)⟩
  · have s : (S i).Shows (fun _ => none) w ⟨0, m, 1⟩ := ⟨hw, rfl, hm, nofun, one_ne_zero, by simp⟩
    refine (congrArg (fun p : PMF Prop => p True) (.trans ?_ (guessings_run π S fe ((unif _).map fun t _ => t) (repeated i i' w m)
      fun _ r => ∃ i, (r i).1 ∨ (r i).2))).trans ?_
    · exact congrArg (PMF.bind · _) ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (.symm (by exact PMF.map_comp ..))))
    · rw [← mean_ind_true, mean_bind, mean_map, mean_map]
      refine (mean_congr _ fun t _ => ?_).trans (mean_const ..)
      simp only [repeated, lawWith, tapes, guessOf, stepOf, Option.map_none, if_pos s, PMF.pure_map, PMF.pure_bind, Option.elim_some, mean_pure, update_of_ne ne]
      exact ind_pos ⟨i', .inr (by simp [same, hw, Setting.poly, Seeds.Proof.eval_poly_zero])⟩
  · exact ⟨le_rfl, fun a => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
  · exact ⟨Nat.zero_le _, fun a => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩

/-- **Control: `UnguessedMany` fails if all sets read the same hidden pieces**, at 17 of 25 with pieces of 255 bits. -/
theorem shared_guessed : ¬ ∀ (S : Signers → Setting Unit Unit (ZMod prime) 17 8) (A : Guessers Signers Unit Unit (ZMod prime) 17 8 Prop) (m k : ℕ),
    (∀ s, (S s).corrupt = Seeds.within (ranked s) ∅) → Law.Calls (fun x => x.2.elim Robust.Owner.Call.tests fun _ => false) A m → Law.Calls (fun x => x.2.isRight) A k →
    notedFrom (fun _ => seventeen) S reduced (((S low).guessing seventeen reduced).start.map fun u _ => u) A ≤ (m + k) * (1 / 2 ^ 254) := fun all => by
  let S : Signers → Setting Unit Unit (ZMod prime) 17 8 := fun _ => ⟨∅, fun _ => 8, 0⟩
  have h := all S (repeated low high () ()) 0 1 (fun _ => by simp [S, Seeds.within]) ⟨le_rfl, fun a => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
    ⟨Nat.zero_le _, fun a => by cases a; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]⟩
  rw [(shared_blinds (fun _ => seventeen) S reduced low_ne rfl (by simp [S]) rfl).1] at h
  norm_num at h

/-- A uniform draw maps to a uniform draw only if the second number of values divides the first. -/
lemma dvd_of_unif {T β : Type} [Fintype T] [Nonempty T] [Fintype β] [Nonempty β] (g : T → β) (h : (unif T).map g = unif β) : Fintype.card β ∣ Fintype.card T := by
  obtain ⟨x⟩ := ‹Nonempty β›
  have e : (Fintype.card β : ℝ≥0∞)⁻¹ = (#{t | x = g t} : ℕ) * (Fintype.card T : ℝ≥0∞)⁻¹ := by
    rw [← unif_apply x, ← h, PMF.map_apply, tsum_fintype]
    simp [← sum_filter]
  refine ⟨#{t | x = g t}, Nat.cast_injective (R := ℝ≥0∞) ?_⟩
  rw [Nat.cast_mul, ← ENNReal.mul_inv_cancel_right (a := (#{t | x = g t} : ℕ)) (b := (Fintype.card T : ℝ≥0∞)⁻¹) (by simp) (by simp), ← e, inv_inv,
    ENNReal.mul_inv_cancel_left (by simp) (by simp)]

lemma dvd_of_exact [Fintype F] (hm : (S i).owner (.inr m) ∉ (S i).corrupt) (h : statDist ((reals π S fe).law (atName i (.ask (.value m) .ret)))
    ((simulators π S).law (atName i (.ask (.value m) .ret))) ≤ 0) : ∃ e, Fintype.card F ∣ Fintype.card B ^ e := by
  have real : ((S i).real (π i) fe).law (.ask (.value m) .ret) =
      (unif (W ⊕ M → Sets n d → B)).map fun t => ((S i).poly (π i) (fun u => fe ∘ t u) (.inr m)).eval 0 :=
    (PMF.bind_map ..).trans (congrArg _ (funext fun t => (congrArg _ (PMF.pure_bind ..)).trans (PMF.pure_map ..)))
  have sim : ((S i).simulated (π i)).law (.ask (.value m) .ret) = unif F := by
    simp [Env.law, Setting.simulated, Setting.simulate, Setting.drawn, lawWith, hm, PMF.map_comp, comp_def]
    exact (PMF.pure_bind ..).trans (PMF.map_id _)
  have dv := dvd_of_unif _ (((alone ..).trans real).symm.trans ((statDist_eq_zero.1 (le_antisymm h (statDist_nonneg ..))).trans ((alone ..).trans sim)))
  rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul] at dv
  exact ⟨_, dv⟩

/-- **Control: the bound of `HidesMany` needs uniform pieces or a further term.** With 255 bits reduced modulo the prime, one call for the value of a mask differs from the simulator, where the bound for no test is 0. -/
theorem reduced_not_exact : ¬ ∀ (S : Signers → Setting Unit Unit (ZMod prime) 17 8) (A : Tester Signers Unit Unit (ZMod prime) 17 8 (ZMod prime)) (m : ℕ),
    (∀ s, #(S s).corrupt ≤ 8) → Law.Calls (fun x => x.2.tests) A m →
    statDist ((reals (fun _ => seventeen) S reduced).law A) ((simulators (fun _ => seventeen) S).law A) ≤ m / Fintype.card (ZMod prime) := fun all => by
  let S : Signers → Setting Unit Unit (ZMod prime) 17 8 := fun _ => ⟨Iio 8, fun _ => 8, 0⟩
  have h := all S (atName low (.ask (.value ()) .ret)) 0 (fun _ => by simp [S]) ⟨le_rfl, fun _ => trivial⟩
  obtain ⟨e, dv⟩ := dvd_of_exact _ S reduced (by simp [S]) (h.trans_eq (by rw [Nat.cast_zero, zero_div]))
  rw [ZMod.card, Fintype.card_fin, ← pow_mul] at dv
  exact absurd (Nat.le_of_dvd two_pos ((Fact.out : Nat.Prime prime).dvd_of_dvd_pow dv)) (by norm_num)

/-- The ideal form in the field that signer sets use: uniform pieces modulo the prime. -/
theorem hides_sets_prime {W M α : Type} [Fintype W] [Fintype M] (C : Finset (Fin 25)) (hC : #C ≤ 8) (S : Signers → Setting W M (ZMod prime) 17 8)
    (hS : ∀ s, (S s).corrupt = Seeds.within (ranked s) C) (A : Tester Signers W M (ZMod prime) 17 8 α) (m : ℕ) (h : Law.Calls (fun x => x.2.tests) A m) :
    statDist ((reals (fun _ => seventeen) S id).law A) ((simulators (fun _ => seventeen) S).law A) ≤ m / prime := by
  have := hidesMany 17 8 _ W M _ α (fun _ => seventeen) S A m (fun s => hS s ▸ (card_within s C).trans hC) (by norm_num) h
  rwa [ZMod.card] at this

/-- The claim on guesses in many sets gives the claim on guesses in one set. -/
theorem gives_unguessed (h : UnguessedMany) : Unguessed := by
  intro n d W M F B α _ _ _ _ _ π S fe γ A m k hC hn hγ hm hk
  have all := h n d Unit W M F B α (fun _ => π) (fun _ => S) fe γ (atName () A) m k (fun _ => hC) hn hγ (atName_calls () hm) (atName_calls () hk)
  refine le_trans ?_ all
  simp only [← mean_ind_true, mean_bind, mean_map]
  refine le_trans (le_of_eq ((congrArg (mean · _) (pi_at (fun _ : Unit => (S.guessing π fe).start) ()).symm).trans (mean_map ..))) ?_
  rw [← indep_eq_pi]
  refine mean_mono _ fun s _ => ?_
  refine le_trans ?_ (le_of_eq ((congrArg (mean · _) (lawWith_atName (fun _ : Unit => (S.guessing π fe).start) (fun _ => (S.guessing π fe).answer) () A s)).trans (mean_map ..)).symm)
  exact mean_mono _ fun r _ => ind_mono fun e => ⟨(), .inr (by simpa using e)⟩

end Pingo.Robust.Witness.Many
