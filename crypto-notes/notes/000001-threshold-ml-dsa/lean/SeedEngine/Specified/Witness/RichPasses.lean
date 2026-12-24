import SeedEngine.Specified.Witness.Rich
import SeedEngine.Specified.Witness.RichPlan
import SeedEngine.Specified.Witness.PassesStrings
import SeedEngine.Specified.Witness.PassesDealt
import SeedEngine.Specified.Witness.PassesFresh
/-! # A second instance at the sizes of the specification: an honest batch passes, with outputs and a private reply -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common SeedEngine.Witness
open Setup.Setting (Serves Wire Hedging Derive reorder hedged)
open Size (Met caps)
open Streaming Dealing
open scoped ENNReal
variable (Z : Terms) (x : Fin Z.N → Priv Z) (v : Res true) (y : Fin Z.N → Res true) (j₀ : Fin Z.N)

/-- The plan. Its table of known streams serves nothing, since the coordinator reads these streams in the run. -/
abbrev plan : (G Z).Plan := planOf Z (coins Z) (expand Z) x v y (Classical.arbitrary _) j₀
/-- Parties write their own lists into the strings and read their private replies from them. -/
abbrev intake : Intake (G Z) := coded (G := G Z) asNumber ofNumber
/-- The strings of the coordinator lack these lists and hold these replies. -/
abbrev strings (j : (G Z).H) (r : ℕ) (m : (G Z).Msg) : (G Z).Str := asNumber (toParty (program Z) j r m)

theorem last_le : (program Z).last ≤ 12 := by
  have : (program Z).height ≤ 6 := Finset.sup_le fun c _ => by
    show (if Z.fold = true ∧ c ≠ .odd false then List.replicate 6 8 else []).length ≤ 6
    split_ifs <;> simp
  refine max_le ?_ (by decide : 5 + 1 ≤ 12)
  unfold Setting.Program.closing
  have : (program Z).depth = 5 := rfl
  split_ifs <;> omega

theorem calls_le : (plan Z x v y j₀).calls ≤ 2 ^ 20 := by
  have c := last_le Z
  have n : Fintype.card (Fin Z.N) ≤ 31 := (Fintype.card_fin _).trans_le Z.few
  have a : Fintype.card ((s : (G Z).S) × (G Z).Las s) = 3 := by
    simp only [Fintype.card_sigma, Fintype.card_unit, sum_const, card_univ, smul_eq_mul, mul_one]
    exact (Fintype.card_congr (proxy_equiv% Row)).symm.trans (by simp)
  have b := (lacks Z).2.2.2.2
  change 2 + Fintype.card ((s : (G Z).S) × (G Z).Las s) + Fintype.card (Fin Z.N) * (4 + Fintype.card (G Z).Place) +
    ((program Z).last + 1) * ((Fintype.card (Fin Z.N) + 1) * (2 + Fintype.card (Fin Z.N) * parts 11)) ≤ _
  rw [show parts 11 = 66 from rfl, a]
  calc _ ≤ 2 + 3 + 31 * (4 + 59) + (12 + 1) * ((31 + 1) * (2 + 31 * 66)) := by gcongr
    _ ≤ _ := by norm_num

theorem nodeChance_le : (program Z).nodeChance ≤ .ofReal (180 / 2 ^ 252) := by
  have one (c : (G Z).Rg) : ((program Z).blocks c).length * (15 / residues ((G Z).ring c).Λ : ℝ≥0∞) ≤
      if c = .odd false then 0 else .ofReal (90 / 2 ^ 252) := by
    by_cases e : Z.fold = true ∧ c ≠ .odd false
    swap
    · rw [show (program Z).blocks c = [] from if_neg e]; simp
    · have k : 2 ^ 252 ≤ residues ((G Z).ring c).Λ :=
        le_trans (by norm_num [q]) (SeedEngine.Proof.least_paired (S := univ) (paired Z) ⟨.inl rfl, fun r => r.elim⟩ c (mem_univ _))
      rw [if_neg e.2, show (program Z).blocks c = List.replicate 6 8 from if_pos e, List.length_replicate, ENNReal.ofReal_div_of_pos (by positivity)]
      generalize residues ((G Z).ring c).Λ = n at k ⊢
      refine (mul_le_mul' le_rfl (ENNReal.div_le_div_left (a := 2 ^ 252) (by exact_mod_cast k) _)).trans_eq ?_
      rw [← mul_div_assoc]
      norm_num
  refine (sum_le_sum fun c _ => one c).trans ?_
  have : (univ : Finset (G Z).Rg) = {.two, .odd true, .odd false} := by
    ext c
    rcases c with _ | (_ | _) | r
    exacts [by simp, by simp, by simp, r.elim]
  have ne : (.odd true : (G Z).Rg) ≠ .odd false := fun h => Bool.noConfusion (Ring3.odd.inj h)
  rw [this, sum_insert (by simp)]
  refine (add_le_add (if_neg nofun).le ((sum_pair ne).trans ((congrArg₂ (· + ·) (if_neg ne) (if_pos rfl)).trans (add_zero _))).le).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

set_option exponentiation.threshold 300 in
theorem small : (plan Z x v y j₀).calls * ((program Z).nodeChance + .ofReal (1 / 2 ^ 260)) ≤ .ofReal (1 / 2 ^ 224) := by
  refine (mul_le_mul' le_rfl (add_le_add (nodeChance_le Z) le_rfl)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  have : ((plan Z x v y j₀).calls : ℝ) ≤ 2 ^ 20 := by exact_mod_cast calls_le Z x v y j₀
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num))

variable (S : Streaming (hashing Z))

/-- The honest batch on keys lies within the caps and fails with chance at most `2⁻²²⁴`, for any keyed function, any named keys
and any keys that are random functions. If the claims on random functions and on the price hold, it fails in the ideal world with chance at most `2⁻¹¹⁹`. -/
def OnKeys : Prop := ∀ (F : S.short.Fn) (k z),
  let A := keyedRun (profile Z) (plan Z x v y j₀) (strings Z) F k z
  Keeps A caps (2 ^ 126) (2 ^ 112) ∧
  (∀ T, mean (keyed (profile Z) (intake Z) {(G Z).plus} F T A) (fun r => ind (¬ Done (plan Z x v y j₀) r)) ≤ .ofReal (1 / 2 ^ 224)) ∧
  (RealizesUnkeyed → PriceAtSize → mean (ideal (profile Z) (intake Z) {(G Z).plus} F (matching Z) A)
    (fun r => ind (¬ Done (plan Z x v y j₀) r)) ≤ .ofReal (1 / 2 ^ 119))

variable {Z S} {P : Setup.Setting} (T : Serves (G Z) S.short P) (τ : P.Terms) (run : P.H → P.Id)

/-- The run from a dealer lies within the caps, makes one deal and no call of its hashes, and passes but for `2⁻²²⁴`. -/
def FromDealer : Prop := ∀ (F) (D : Dealing P) (z),
  let A := Done (plan Z x v y j₀) <$> dealtRun T (profile Z) F (plan Z x v y j₀) (strings Z) D τ run z
  Counted A caps (2 ^ 126) (2 ^ 112) ∧ A.Calls (Top.mark Act.brings) (2 ^ 20) ∧ A.Calls (fun | .inl (.inl c) => c.deals | _ => false) 1 ∧
    A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) 0 ∧ 1 - 1 / 2 ^ 224 ≤ dealtFresh D (above T (profile Z) (intake Z) F A)

/-- The run from a KEM lies within the caps and calls no hash of the set-up. If all holders are honest, it passes but for `2⁻²²⁴`,
failures of decapsulation and fresh bytes that repeat. -/
def FromKem : Prop := ∀ (F) (W : P.Wiring) (D : Hedging W) (c₀ z),
  let A := Done (plan Z x v y j₀) <$> freshRun T (profile Z) (plan Z x v y j₀) (strings Z) D τ run c₀ z
  Counted A caps (2 ^ 126) (2 ^ 112) ∧ A.Calls (Top.mark Act.brings) (2 ^ 20) ∧
    A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) 0 ∧ A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) 0 ∧
    (Z.corrupt = ∅ → 1 - Fintype.card P.Slot * W.κ.failure - 1 / 2 ^ 224 - Fintype.card P.Id * Fintype.card P.Id / Fintype.card D.Fresh ≤
      hedged D ((above T (profile Z) (intake Z) F A).via (reorder D)))

variable {x v y j₀ T τ run}

theorem good : (program Z).Good (matching Z (program Z)) (profile Z) := ((profile_ok Z).good 0 _ rfl).1

theorem wraps : Wraps (plan Z x v y j₀) (strings Z) (intake Z) := wraps_coded (G := G Z) ofNumber_asNumber fun _ => rfl

theorem within : (plan Z x v y j₀).calls + Fintype.card (G Z).Sets * 2 ^ 22 ≤ 2 ^ 126 := by
  have a := calls_le Z x v y j₀
  have b : Fintype.card (G Z).Sets ≤ 2 ^ 31 := (Fintype.card_subtype_le _).trans
    (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos ((Fintype.card_fin _).trans_le Z.few)))
  exact (add_le_add a (Nat.mul_le_mul_right _ b)).trans (by norm_num)

variable (pages : ∀ l, ∑ i, (S.reach l).count i ≤ 2 ^ 22)
include pages

theorem counted {B β α : Type} {RB : B → Type} (pre : Prog B RB β) (known run z) (f : Outcome (G Z) → α) :
    let A : Joint S P B RB α := f <$> jointRun (profile Z) (plan Z x v y j₀) (strings Z) pre known run z
    Counted A caps (2 ^ 126) (2 ^ 112) ∧ A.Calls (Top.mark Act.brings) (2 ^ 20) := by
  have c := calls_le Z x v y j₀
  obtain ⟨⟨⟨a₁, a₂, a₃, a₄, a₅⟩, b, d⟩, e⟩ := jointRun_counted (p := plan Z x v y j₀) (wrap := strings Z) (pre := pre) (known := known)
    (run := run) (z := z) good.shape pages
  exact ⟨⟨under_mono (N := counts (plan Z x v y j₀)) ⟨a₁.map, a₂.map, a₃.map, a₄.map, Setup.Proof.Gated.few_map _ a₅⟩
    (by simp only [caps]; omega), (b.mono within).map, (d.mono (by omega)).map⟩, (e.mono c).map⟩

set_option exponentiation.threshold 300 in
theorem passes (h : Sound Z x v y) (met : Met S P (profile Z) (matching Z) sizes caps (2 ^ 126) (2 ^ 112)) (fit : T.fits τ)
    (inj : Set.InjOn run (P.holders τ)) : OnKeys Z x v y j₀ S ∧ FromDealer x v y j₀ T τ run ∧ FromKem x v y j₀ T τ run := by
  have fits := plan_fits Z (coins Z) (expand Z) x v y (Classical.arbitrary _) j₀ h
  have c := calls_le Z x v y j₀
  have su := (read_well Z).2
  refine ⟨fun F k z => ?_, fun F D z => ?_, fun F W D c₀ z => ?_⟩
  · obtain ⟨a, b, d⟩ := keyedRun_keeps (p := plan Z x v y j₀) (wrap := strings Z) good.shape F k z pages
    have keeps : Keeps (keyedRun (profile Z) (plan Z x v y j₀) (strings Z) F k z) caps (2 ^ 126) (2 ^ 112) :=
      ⟨under_mono a (by simp only [caps]; omega), b.mono within, d.mono (by omega)⟩
    refine ⟨keeps, fun T => (keyed_passes (ok Z) good fits never wraps su met.within F T k z).trans (small Z x v y j₀), fun h h' =>
      (ideal_passes h met.premises fits never wraps met.within F k z keeps).trans ((add_le_add (small Z x v y j₀)
        (ENNReal.ofReal_le_ofReal (met.price h').le)).trans ?_)⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · obtain ⟨a, b⟩ := counted pages (dealOut D τ run) (shownAnswers T F D) (fun j => run (T.same j)) z (Done (plan Z x v y j₀))
    obtain ⟨d, e⟩ := dealtRun_calls (p := plan Z x v y j₀) (wrap := strings Z) T F D τ run good.shape z
    exact ⟨a, b, .map (d.of_le (by rintro ((_ | _) | _) h <;> exact h)), .map (e.of_le (by rintro ((_ | _) | _) h <;> exact h)),
      dealt_passes T F D (ok Z) good fits never wraps su fit (inj.mono (coe_subset.2 sdiff_subset)) z (by positivity) (small Z x v y j₀)⟩
  · obtain ⟨a, b⟩ := counted pages _ _ (fun j => run (T.same j)) z (Done (plan Z x v y j₀))
    have d := freshRun_calls (p := plan Z x v y j₀) (wrap := strings Z) T D τ run c₀ good.shape z
    refine ⟨a, b, .map (d.of_le ?_), .map (d.of_le ?_), fun hon => fresh_passes T F D c₀ hon met.setup (ok Z) good fits never wraps
      su fit inj z (by positivity) (small Z x v y j₀)⟩ <;>
    rintro ((((_ | _ | _ | _ | _ | _ | _) | _) | _) | _) h <;> first | rfl | cases h

omit pages
variable (Z x v y j₀ S)

/-- At a pass the results hold the values of the program. The batch passes on keys, and on the set-up of the designs with one run for each of 31 parties it
passes from a dealer and from a KEM. -/
def Passes : Prop := (∀ r, Done (plan Z x v y j₀) r → Yields Z x v r.2.2) ∧ OnKeys Z x v y j₀ S ∧
  ∀ h₁ h₂ h₃, ∃ (T : Serves (G Z) S.short (setUp S 31 h₁ h₂ h₃)) (τ : _), T.fits τ ∧ FromDealer x v y j₀ T τ id ∧ FromKem x v y j₀ T τ id

theorem keccak_pages (l) : ∑ i, ((keccak Z).reach l).count i ≤ 2 ^ 22 := by
  rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> first | exact Nat.zero_le _ | (simp only [sum_const, card_univ, Fintype.card_fin]; decide)
theorem aes_pages (l) : ∑ i, ((aes Z).reach l).count i ≤ 2 ^ 22 := by
  rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> exact Nat.zero_le _

variable {Z x v y}

/-- **In the form with Keccak an honest batch passes** among up to 31 holders, with up to `f` corrupt ones on keys and from a dealer, for all inputs that
honest code may hand in and each lasting wire. -/
theorem keccak_passes (h : Sound Z x v y) : Passes Z x v y j₀ (keccak Z) := by
  have one (h₁ h₂ h₃) : ∃ (T : Serves (G Z) (keccak Z).short (setUp _ 31 h₁ h₂ h₃)) (τ : _), T.fits τ ∧ _ :=
    let ⟨a, ⟨T, ⟨τ, fit⟩, _⟩, _⟩ := ready (keccak Z) 31 h₁ h₂ h₃ (.refl _)
    ⟨T, τ, fit, passes (j₀ := j₀) (run := id) (keccak_pages Z) h (met Z _ (keccak_reads Z _) (keccak_timed Z _) (fun _ => le_rfl) a) fit (Set.injOn_id _)⟩
  exact ⟨fun _ => done_yields, let ⟨_, _, _, h, _⟩ := one 0 0 0; h, fun h₁ h₂ h₃ => let ⟨T, τ, fit, _, h⟩ := one h₁ h₂ h₃; ⟨T, τ, fit, h⟩⟩

/-- **So in the form with AES.** -/
theorem aes_passes (h : Sound Z x v y) : Passes Z x v y j₀ (aes Z) := by
  have one (h₁ h₂ h₃) : ∃ (T : Serves (G Z) (aes Z).short (setUp _ 31 h₁ h₂ h₃)) (τ : _), T.fits τ ∧ _ :=
    let ⟨a, ⟨T, ⟨τ, fit⟩, _⟩, _⟩ := ready (aes Z) 31 h₁ h₂ h₃ (.refl _)
    ⟨T, τ, fit, passes (j₀ := j₀) (run := id) (aes_pages Z) h (met Z _ (aes_reads Z _) (aes_timed Z _) (fun _ => Nat.zero_le _) a) fit (Set.injOn_id _)⟩
  exact ⟨fun _ => done_yields, let ⟨_, _, _, h, _⟩ := one 0 0 0; h, fun h₁ h₂ h₃ => let ⟨T, τ, fit, _, h⟩ := one h₁ h₂ h₃; ⟨T, τ, fit, h⟩⟩

end SeedEngine.Specified.Witness.Rich
