import SeedEngine.Specified.Witness.PassesStrings
import SeedEngine.Specified.Witness.PassesDealt
import SeedEngine.Specified.Witness.PassesFresh
import SeedEngine.Specified.Witness.Size
/-! # An honest batch passes at the sizes of the specification -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness
open Setup.Setting (Serves Wire Hedging Derive reorder hedged unhedged freshOpens freshSimulator wiredBound)
open Streaming Dealing
open scoped ENNReal
variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [few : Fact (Z.N ≤ 31)] (j₀ : Fin Z.N)

/-- The plan. Its table of known streams serves nothing, since the coordinator reads these streams in the run. -/
abbrev honestPlan : (G Z).Plan := plan Z pick (Classical.arbitrary _) j₀
/-- Parties write their own lists into the strings. -/
abbrev intake : Intake (G Z) := coded (G := G Z) asNumber ofNumber
/-- The strings of the coordinator lack these lists. -/
abbrev strings (j : (G Z).H) (r : ℕ) (m : (G Z).Msg) : (G Z).Str := asNumber (toParty (program Z pick) j r m)

theorem calls_le : (honestPlan Z pick j₀).calls ≤ 2 ^ 20 := by
  have c : (program Z pick).last ≤ 12 := by
    have : (program Z pick).height ≤ 6 := Finset.sup_le fun c _ => by
      show (if c = .two then List.replicate 6 8 else []).length ≤ 6
      split_ifs <;> simp
    refine max_le ?_ (by decide : 5 + 0 ≤ 12)
    unfold Setting.Program.closing
    have : (program Z pick).depth = 5 := rfl
    split_ifs <;> omega
  have n : Fintype.card (Fin Z.N) ≤ 31 := (Fintype.card_fin _).trans_le few.out
  have a : Fintype.card ((s : (G Z).S) × (G Z).Las s) = 0 := Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
  change 2 + Fintype.card ((s : (G Z).S) × (G Z).Las s) + Fintype.card (Fin Z.N) * (4 + Fintype.card Bool) +
    ((program Z pick).last + 1) * ((Fintype.card (Fin Z.N) + 1) * (2 + Fintype.card (Fin Z.N) * parts 11)) ≤ _
  rw [show parts 11 = 66 from rfl, a, Fintype.card_bool]
  calc _ ≤ 2 + 0 + 31 * (4 + 2) + (12 + 1) * ((31 + 1) * (2 + 31 * 66)) := by gcongr
    _ ≤ _ := by norm_num

set_option exponentiation.threshold 300 in
theorem small : (honestPlan Z pick j₀).calls * ((program Z pick).nodeChance + .ofReal (1 / 2 ^ 260)) ≤ .ofReal (1 / 2 ^ 229) := by
  have node : (program Z pick).nodeChance = .ofReal (90 / 2 ^ 256) := by
    rw [Setting.Program.nodeChance, sum_eq_single .two (fun c _ h => by simp [core, h]) (by simp), (paired Z).1,
      show ((program Z pick).blocks .two).length = 6 from congrArg List.length (if_pos rfl), ENNReal.ofReal_div_of_pos (by positivity),
      ← mul_div_assoc]
    norm_num
  rw [node, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have : ((honestPlan Z pick j₀).calls : ℝ) ≤ 2 ^ 20 := by exact_mod_cast calls_le Z pick j₀
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num))

variable (S : Streaming (hashing Z))

/-- The honest batch on keys lies within the caps and fails with chance at most `2⁻²²⁹`, for any keyed function, any named keys
and any keys that are random functions. If the claims on random functions and on the price hold, it fails in the ideal world with chance at most `2⁻¹¹⁹`. -/
def OnKeys : Prop := ∀ (F : S.short.Fn) (k z),
  let A := keyedRun (profile Z pick) (honestPlan Z pick j₀) (strings Z pick) F k z
  Keeps A caps (2 ^ 126) (2 ^ 120) ∧
  (∀ T, mean (keyed (profile Z pick) (intake Z) {(G Z).plus} F T A) (fun r => ind (¬ Done (honestPlan Z pick j₀) r)) ≤ .ofReal (1 / 2 ^ 229)) ∧
  (RealizesUnkeyed → PriceAtSize → mean (ideal (profile Z pick) (intake Z) {(G Z).plus} F (matching Z pick) A)
    (fun r => ind (¬ Done (honestPlan Z pick j₀) r)) ≤ .ofReal (1 / 2 ^ 119))

variable {Z S} {P : Setup.Setting} (T : Serves (G Z) S.short P) (τ : P.Terms) (run : P.H → P.Id)

/-- The run from a dealer lies within the caps, makes one deal and no call of its hashes, and passes but for `2⁻²²⁹`. -/
def FromDealer : Prop := ∀ (F) (D : Dealing P) (z),
  let A := Done (honestPlan Z pick j₀) <$> dealtRun T (profile Z pick) F (honestPlan Z pick j₀) (strings Z pick) D τ run z
  Counted A caps (2 ^ 126) (2 ^ 120) ∧ A.Calls (Top.mark Act.brings) (2 ^ 20) ∧ A.Calls (fun | .inl (.inl c) => c.deals | _ => false) 1 ∧
    A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) 0 ∧ 1 - 1 / 2 ^ 229 ≤ dealtFresh D (above T (profile Z pick) (intake Z) F A)

/-- The run from a KEM lies within the caps and calls no hash of the set-up. If all holders are honest, it passes but for `2⁻²²⁹`,
failures of decapsulation and fresh bytes that repeat. -/
def FromKem : Prop := ∀ (F) (W : P.Wiring) (D : Hedging W) (c₀ z),
  let A := Done (honestPlan Z pick j₀) <$> freshRun T (profile Z pick) (honestPlan Z pick j₀) (strings Z pick) D τ run c₀ z
  Counted A caps (2 ^ 126) (2 ^ 120) ∧ A.Calls (Top.mark Act.brings) (2 ^ 20) ∧
    A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) 0 ∧ A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) 0 ∧
    (Z.corrupt = ∅ → 1 - Fintype.card P.Slot * W.κ.failure - 1 / 2 ^ 229 - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh ≤
      hedged D ((above T (profile Z pick) (intake Z) F A).via (reorder D)))

variable {pick j₀ T τ run} (pages : ∀ l, ∑ i, (S.reach l).count i ≤ 2 ^ 22)
include pages

omit pages in
theorem good : (program Z pick).Good (matching Z pick (program Z pick)) (profile Z pick) := ((profile_ok Z pick).good 0 _ rfl).1

omit pages in
theorem within : (honestPlan Z pick j₀).calls + Fintype.card (G Z).Sets * 2 ^ 22 ≤ 2 ^ 126 := by
  have a := calls_le Z pick j₀
  have b : Fintype.card (G Z).Sets ≤ 2 ^ 31 := (Fintype.card_subtype_le _).trans
    (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos ((Fintype.card_fin _).trans_le few.out)))
  exact (add_le_add a (Nat.mul_le_mul_right _ b)).trans (by norm_num)

theorem counted {B β α : Type} {RB : B → Type} (pre : Prog B RB β) (known run z) (f : Outcome (G Z) → α) :
    let A : Joint S P B RB α := f <$> jointRun (profile Z pick) (honestPlan Z pick j₀) (strings Z pick) pre known run z
    Counted A caps (2 ^ 126) (2 ^ 120) ∧ A.Calls (Top.mark Act.brings) (2 ^ 20) := by
  have c := calls_le Z pick j₀
  obtain ⟨⟨⟨a₁, a₂, a₃, a₄, a₅⟩, b, d⟩, e⟩ := jointRun_counted (p := honestPlan Z pick j₀) (wrap := strings Z pick) (pre := pre)
    (known := known)
    (run := run) (z := z) good.shape pages
  exact ⟨⟨under_mono (N := counts (honestPlan Z pick j₀)) ⟨a₁.map, a₂.map, a₃.map, a₄.map, Setup.Proof.Gated.few_map _ a₅⟩
    (by simp only [caps]; omega), (b.mono within).map, (d.mono (by omega)).map⟩, (e.mono c).map⟩

set_option exponentiation.threshold 300 in
theorem passes (met : Met S P (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120)) (fit : T.fits τ)
    (inj : Set.InjOn run (P.holders τ)) : OnKeys Z pick j₀ S ∧ FromDealer pick j₀ T τ run ∧ FromKem pick j₀ T τ run := by
  have fits := plan_fits Z pick (coins Z) (expand Z) (Classical.arbitrary _) j₀
  have no := never Z pick (coins Z) (expand Z) (Classical.arbitrary _) j₀
  have hw : Wraps (honestPlan Z pick j₀) (strings Z pick) (intake Z) := wraps_coded (G := G Z) ofNumber_asNumber fun _ => rfl
  have c := calls_le Z pick j₀
  refine ⟨fun F k z => ?_, fun F D z => ?_, fun F W D c₀ z => ?_⟩
  · obtain ⟨a, b, d⟩ := keyedRun_keeps (p := honestPlan Z pick j₀) (wrap := strings Z pick) good.shape F k z pages
    have keeps : Keeps (keyedRun (profile Z pick) (honestPlan Z pick j₀) (strings Z pick) F k z) caps (2 ^ 126) (2 ^ 120) :=
      ⟨under_mono a (by simp only [caps]; omega), b.mono within, d.mono (by omega)⟩
    refine ⟨keeps, fun T => (keyed_passes (ok Z) good fits no hw (suffices' Z pick) met.within F T k z).trans (small Z pick j₀), fun h h' =>
      (ideal_passes h met.premises fits no hw met.within F k z keeps).trans ((add_le_add (small Z pick j₀)
        (ENNReal.ofReal_le_ofReal (met.price h').le)).trans ?_)⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · obtain ⟨a, b⟩ := counted pages (dealOut D τ run) (shownAnswers T F D) (fun j => run (T.same j)) z (Done (honestPlan Z pick j₀))
    obtain ⟨d, e⟩ := dealtRun_calls (p := honestPlan Z pick j₀) (wrap := strings Z pick) T F D τ run good.shape z
    exact ⟨a, b, .map (d.of_le (by rintro ((_ | _) | _) h <;> exact h)), .map (e.of_le (by rintro ((_ | _) | _) h <;> exact h)),
      dealt_passes T F D (ok Z) good fits no hw (suffices' Z pick) fit (inj.mono (coe_subset.2 sdiff_subset)) z
      (by positivity) (small Z pick j₀)⟩
  · obtain ⟨a, b⟩ := counted pages _ _ (fun j => run (T.same j)) z (Done (honestPlan Z pick j₀))
    have d := freshRun_calls (p := honestPlan Z pick j₀) (wrap := strings Z pick) T D τ run c₀ good.shape z
    refine ⟨a, b, .map (d.of_le ?_), .map (d.of_le ?_), fun hon => fresh_passes T F D c₀ hon met.setup (ok Z) good fits no hw
      (suffices' Z pick) fit inj z (by positivity) (small Z pick j₀)⟩ <;>
    rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h

omit pages

omit few in
/-- **The claim on the whole engine applies to the run from a dealer,** where its premises at size and the counts of the run are given, as `keccak_met` with `keccak_passes` or `aes_met` with
`aes_passes` give them. Then the run passes in the ideal world of this claim too, but for `2⁻²²⁹`, the price and the terms of the dealer, the solvers and the cipher. `Witness.PassesGoalAtSize` gives a number with no such term. -/
theorem goal_passes (w : Whole) (c : PriceAtSize) (met : Met S P (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120))
    (h : FromDealer pick j₀ T τ run) (L : Form S P) (D : Dealing P) (z) :
    let A := Done (honestPlan Z pick j₀) <$> dealtRun T (profile Z pick) L.fn (honestPlan Z pick j₀) (strings Z pick) D τ run z
    1 - 1 / 2 ^ 229 < goal T (profile Z pick) (intake Z) L.fn Post.opens (dealtSimulator D) {(G Z).plus} (matching Z pick) A +
      dealtTerms D (above T (profile Z pick) (intake Z) L.fn A) 1 + dealtCost D 1 0 + (1 / 2 ^ 120 + 1 / 2 ^ 128) +
      |L.terms T (profile Z pick) (intake Z) Post.opens (dealtSimulator D) {(G Z).plus} A (2 ^ 20)| + L.squares {(G Z).plus} (2 ^ 20) :=
  let ⟨a, b, d, e, f⟩ := h L.fn D z
  f.trans_lt ((met.whole w c T (intake Z) L (2 ^ 20)).2 D _ 1 0 a b (d.of_le (by rintro ((_ | _) | _) h <;> exact h))
    (e.of_le (by rintro ((_ | _) | _) h <;> exact h)))

omit few in
/-- **It applies to the run from a KEM too,** among honest holders. -/
theorem goal_passes_kem (w : Whole) (c : PriceAtSize) (met : Met S P (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120))
    (h : FromKem pick j₀ T τ run) (hon : Z.corrupt = ∅) (L : Form S P) (W : P.Wiring) (D : Hedging W) (c₀ z) :
    let A := Done (honestPlan Z pick j₀) <$> freshRun T (profile Z pick) (honestPlan Z pick j₀) (strings Z pick) D τ run c₀ z
    1 - Fintype.card P.Slot * W.κ.failure - 1 / 2 ^ 229 - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh <
      goal T (profile Z pick) (intake Z) L.fn (freshOpens D) (freshSimulator D) {(G Z).plus} (matching Z pick) A +
      wiredBound (unhedged D ((above T (profile Z pick) (intake Z) L.fn A).via (reorder D))) 0 +
      ((0 : ℕ) + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + (1 / 2 ^ 120 + 1 / 2 ^ 128) +
      |L.terms T (profile Z pick) (intake Z) (freshOpens D) (freshSimulator D) {(G Z).plus} A (2 ^ 20)| + L.squares {(G Z).plus} (2 ^ 20) :=
  let ⟨a, b, d, e, f⟩ := h L.fn W D c₀ z
  (f hon).trans_lt ((met.whole w c T (intake Z) L (2 ^ 20)).1 W D _ 0 0 a b
    (d.of_le (by rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> exact h)) (e.of_le (by rintro (((_ | _) | _) | _) h <;> exact h)))

variable (Z pick j₀ S)

/-- At a pass each honest holder has a result. The batch passes on keys, and on the set-up of the designs with one run for each of 31 parties it
passes from a dealer and from a KEM. -/
def Passes : Prop := (∀ r, Done (honestPlan Z pick j₀) r → ∀ j ∉ Z.corrupt, (r.2.2 j).isSome) ∧ OnKeys Z pick j₀ S ∧ ∀ h₁ h₂ h₃, ∃ (T : Serves (G Z) S.short (setUp S 31 h₁ h₂ h₃)) (τ : _),
  T.fits τ ∧ FromDealer pick j₀ T τ id ∧ FromKem pick j₀ T τ id

/-- **In the form with Keccak an honest batch passes** among up to 31 holders, with up to `f` corrupt ones on keys and from a dealer. -/
theorem keccak_passes : Passes Z pick j₀ (keccak Z pick) := by
  have pages (l) : ∑ i, ((keccak Z pick).reach l).count i ≤ 2 ^ 22 := by
    rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> first | exact Nat.zero_le _ | (simp only [sum_const, card_univ, Fintype.card_fin]; decide)
  have one (h₁ h₂ h₃) : ∃ (T : Serves (G Z) (keccak Z pick).short (setUp _ 31 h₁ h₂ h₃)) (τ : _), T.fits τ ∧ _ :=
    let ⟨a, ⟨T, τ, fit⟩, _⟩ := ready (keccak Z pick) 31 h₁ h₂ h₃ (.refl _)
    ⟨T, τ, fit, passes (j₀ := j₀) (run := id) pages (met Z pick _ (keccak_reads Z pick _) (keccak_timed Z pick _) (fun _ => le_rfl) a) fit (Set.injOn_id _)⟩
  exact ⟨fun _ h j hj => h.results j ⟨mem_univ _, hj⟩, let ⟨_, _, _, h, _⟩ := one 0 0 0; h, fun h₁ h₂ h₃ => let ⟨T, τ, fit, _, h⟩ := one h₁ h₂ h₃; ⟨T, τ, fit, h⟩⟩

/-- **So in the form with AES.** -/
theorem aes_passes : Passes Z pick j₀ (aes Z pick) := by
  have pages (l) : ∑ i, ((aes Z pick).reach l).count i ≤ 2 ^ 22 := by
    rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> exact Nat.zero_le _
  have one (h₁ h₂ h₃) : ∃ (T : Serves (G Z) (aes Z pick).short (setUp _ 31 h₁ h₂ h₃)) (τ : _), T.fits τ ∧ _ :=
    let ⟨a, ⟨T, τ, fit⟩, _⟩ := ready (aes Z pick) 31 h₁ h₂ h₃ (.refl _)
    ⟨T, τ, fit, passes (j₀ := j₀) (run := id) pages (met Z pick _ (aes_reads Z pick _) (aes_timed Z pick _) (fun _ => Nat.zero_le _) a) fit (Set.injOn_id _)⟩
  exact ⟨fun _ h j hj => h.results j ⟨mem_univ _, hj⟩, let ⟨_, _, _, h, _⟩ := one 0 0 0; h, fun h₁ h₂ h₃ => let ⟨T, τ, fit, _, h⟩ := one h₁ h₂ h₃; ⟨T, τ, fit, h⟩⟩

end SeedEngine.Specified.Witness.Size
