import HelpersCores.Wire.Proof.Late
/-! # A small layer, and controls on it -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace HelpersCores.Wire.Witness
open Classical Finset Function Common Common.Channels Shape

/-- One signer. Row `false` is plain, row `true` is secret with the test `f`, and the label reads both. -/
def tiny {U : Type} [AddCommGroup U] (f : U →+ U) : Shape Unit U Bool Unit where
  holders _ := univ
  secret r := r = true
  test _ := f
  members _ := univ
  reads _ := [(false, .id U)]
  lead _ := some true
variable {U K : Type} [AddCommGroup U] [Fintype U]
def act (x : Op Unit U Bool Unit K) : Prog (Op Unit U Bool Unit K) Op.Reply x.Reply := call x
/-- The row for `y` and the message for `x` show. The caller takes `T` for the sum of the inputs and names the seed that follows. -/
def opensWith (y x : K → U) (claim : Option U) (T : U) : Prog (Op Unit U Bool Unit K) Op.Reply Prop := do
  let a ← act (.row false y); let b ← act (.send () () x claim); act (.peek true (a + b - T))
theorem real_opens (μ : PMF K) (y x : K → U) (claim T) : (tiny (.id U)).real μ (opensWith y x claim T) = (mean μ fun κ => ind (y κ + x κ = T)).toReal := by
  refine congrArg ENNReal.toReal (mean_congr _ fun κ _ => ?_)
  simp only [mean_lawWith_serve, opensWith, act, mean_lawWith_call_seq, lawWith_call, under, code, mean_map, Option.elim_none, mean_lawWith_map, stream, pad, ground,
    mean_lawWith_seq, rows, tiny, gather, List.cons_append, List.nil_append, Option.toList_some, List.map_cons, List.map_nil, mean_lawWith_pure, family, ro_none,
    Pads.real, mem_univ, and_self, if_true, mean_pure, update_self]
  refine (mean_congr _ fun ω _ => ?_).trans (mean_const ..)
  rw [ro_some _ (v := ω) (by simp), mean_pure, ro_none _ (by simp), mean_map]
  refine (mean_congr _ fun ω' _ => ?_).trans (mean_const ..)
  rw [ro_some _ (v := ω') (by simp)]
  simp only [univ_unique, show (default : Unit) = () from rfl, erase_singleton, sort_empty, Pads.share, mean_pure, own, total, mem_singleton, if_true, sum_singleton,
    AddMonoidHom.id_apply, Option.getD_some]
  refine ind_congr ?_
  rw [show y κ - ω () + (x κ + (ω () + (ω' () + 0)) + 0) - T = ω' () + (y κ + x κ - T) by abel, left_eq_add, sub_eq_zero]
/-- **The real layer opens.** With the true sum the caller names the seed for sure. -/
theorem opens (μ : PMF K) (y x T : U) (claim) (h : y + x = T) : (tiny (.id U)).real μ (opensWith (fun _ => y) (fun _ => x) claim T) = 1 := by
  simp only [real_opens, ind_pos h, mean_const]; rfl
theorem late_opens (f : U →+ U) (μ : PMF K) (ε : ℝ) (y x : K → U) (claim T) (φ : Prop → Prop → Prop) :
    mean (lawWith ((tiny f).late μ ε) (opensWith y x claim T) ({}, {})) (fun r => ind (φ r.1 r.2.2.unfit)) = mean (unif U) fun a => mean (unif U) fun b =>
      ind (φ (∃ v ∈ claim, f (b + a - v) = a + b - T) ¬ claim.elim (∀ γ, μ.map (fun κ => f (x κ + y κ)) γ ≤ .ofReal ε) fun v => ∀ κ, x κ + y κ = v) := by
  simp only [opensWith, act, mean_lawWith_call_seq, lawWith_call, late, sim, Option.elim_none, mean_map, tiny, mem_univ, not_true, ne_eq, false_or, if_false, Last,
    univ_unique, erase_singleton, notMem_empty, false_imp_iff, implies_true, if_true, Option.elim_some, mean_pure, update_self, Fits, note, known, others, sum_empty,
    Shape.sum, mem_singleton]
  refine mean_congr _ fun a _ => mean_congr _ fun b _ => ind_congr ?_
  cases claim <;> simp
/-- With the true claim the layer with no key opens too, and each call fits. -/
theorem late_true (μ : PMF K) (ε : ℝ) (y x T : U) (h : x + y = T) :
    mean (lawWith ((tiny (.id U)).late μ ε) (opensWith (fun _ => y) (fun _ => x) (some T) T) ({}, {})) (fun r => ind (r.1 ∧ ¬ r.2.2.unfit)) = 1 := by
  rw [late_opens _ _ _ _ _ _ _ fun a b => a ∧ ¬ b]; simp [h, add_comm, ind_pos, mean_const]
/-- Control: a false claim does not fit. -/
theorem false_claim (μ : PMF K) [Nonempty K] (ε : ℝ) (y x T : U) (h : x + y ≠ T) :
    mean (lawWith ((tiny (.id U)).late μ ε) (opensWith (fun _ => y) (fun _ => x) (some T) T) ({}, {})) (fun r => ind r.2.2.unfit) = 1 := by
  rw [late_opens _ _ _ _ _ _ _ fun _ b => b]; simp [h, ind_pos, mean_const]
/-- **The loss is met.** Under a uniform key as input and no claim, the real caller names the seed with chance `1/|U|`, and beside the layer with no key it never does, while each call fits. -/
theorem hard_sum (T : U) : (tiny (.id U)).real (unif U) (opensWith id 0 none T) = 1 / Fintype.card U ∧
    mean (lawWith ((tiny (.id U)).late (unif U) (1 / Fintype.card U)) (opensWith id 0 none T) ({}, {})) (fun r => ind (r.1 ∨ r.2.2.unfit)) = 0 := by
  have e (γ : U) : unif U γ = .ofReal (1 / Fintype.card U) := by
    rw [unif, PMF.uniformOfFintype_apply, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]
  refine ⟨?_, ?_⟩
  · simp only [real_opens, id, Pi.zero_apply, add_zero, mean_ind_eq, e]; exact ENNReal.toReal_ofReal (by positivity)
  · rw [late_opens _ _ _ _ _ _ _ Or]; simp [PMF.map_id, e, ind_neg, mean_const, show (fun κ : U => κ) = id from rfl]
/-- Control: if a call need name no part of the seed, one call wins for sure against the real layer and never against the layer with no key. -/
theorem untested (μ : PMF K) (ε : ℝ) : (tiny (0 : U →+ U)).real μ (act (.peek true 0)) = 1 ∧
    mean (lawWith ((tiny (0 : U →+ U)).late μ ε) (act (.peek true 0)) ({}, {})) (fun r => ind (r.1 ∨ r.2.2.unfit)) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [real, mean_lawWith_serve, act, lawWith_call, under, code, mean_map, lawWith_map, tiny, ind_pos, mean_const]
  · simp [act, lawWith_call, late, sim, mean_map, mean_pure, tiny, Fits, ind_neg]
theorem tiny_ok : (tiny (.id U)).Ok (1 / Fintype.card U) := ⟨fun _ => univ_nonempty, fun _ _ _ => Subset.refl _, fun _ _ h => ⟨Subset.refl _, by simpa [tiny, eq_comm] using h⟩,
  fun _ γ _ => by
    rw [show ⇑((tiny (.id U)).test _) = id from rfl, PMF.map_id, unif, PMF.uniformOfFintype_apply, one_div,
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]⟩

/-- The same rows and label for two signers, with a pad between them. -/
def duo (U : Type) [AddCommGroup U] : Shape Bool U Bool Unit := ⟨fun _ => univ, (· = true), fun _ => .id U, fun _ => univ, fun _ => [(false, .id U)], fun _ => some true⟩
/-- The caller adds the row and both messages, takes off the sum of the inputs, and returns true if this misses the seed. -/
def misses (y x x' : U) : Prog (Op Bool U Bool Unit K) Op.Reply Prop := do
  let a ← call (R := Op.Reply) (.row false fun _ => y); let b ← call (R := Op.Reply) (.send false () (fun _ => x) (some (y + x + x')))
  let b' ← call (R := Op.Reply) (.send true () (fun _ => x') (some (y + x + x'))); let o ← call (R := Op.Reply) (.peek true (a + b + b' - (y + x + x'))); pure ¬ o
/-- **Pads and streams cancel.** Beside the real layer this caller misses with chance at most `1/|U|`. -/
theorem cancels (μ : PMF K) (y x x' : U) : (duo U).real μ (misses y x x') ≤ 1 / Fintype.card U := by
  have := layerHolds Bool U Bool Unit K (duo U) μ (1 / Fintype.card U) (misses y x x') 1 (by positivity) ⟨fun _ => univ_nonempty, fun _ _ _ => Subset.refl _,
    fun _ _ h => ⟨Subset.refl _, by simpa [duo, eq_comm] using h⟩, fun r γ h => tiny_ok.large r γ h⟩
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
  have e (b : Bool) : (univ : Finset Bool).erase b = {!b} := by cases b <;> decide
  refine this.trans (le_of_eq ?_)
  simp only [misses, mean_lawWith_call_seq, late, sim, Option.elim_none, mean_map, duo, mem_univ, not_true, ne_eq, false_or, if_false, Last, e, mem_singleton, forall_eq,
    if_true, Option.elim_some, mean_pure, update_self, Fits, note, known, others, sum_singleton, Shape.sum, mean_lawWith_pure, Bool.not_true, Bool.not_false,
    update_of_ne Bool.false_ne_true.symm, reduceCtorEq, not_false_iff]
  rw [mean_congr (g' := fun _ => 0) _ fun a _ => (mean_congr (g' := fun _ => 0) _ fun b _ => (mean_congr (g' := fun _ => 0) _ fun b' _ => ind_neg (by
    simp; exact ⟨by abel, fun _ => by abel⟩)).trans (mean_const ..)).trans (mean_const ..), mean_const]
  simp
/-- Control: under a label that reads no row and has one member, the real layer shows the input in clear. -/
theorem clear {Id ρ Λ : Type} [LinearOrder Id] [Fintype Id] (S : Shape Id U ρ Λ) (κ : K) (l : Λ) (j : Id) (x : K → U) (T) (hm : S.members l = {j}) (hr : S.rows l = []) (R) :
    ∀ r ∈ (lawWith (S.ground Pads.real) (S.code κ (.send j l x T) R) (fun _ => none, fun _ => (fun _ => none, fun _ => none))).support, r.1.1 = x κ := by
  intro r hr'
  simp only [Shape.code, hr, Shape.gather, pure_bind, Shape.pad] at hr'
  obtain ⟨a, ha, hb⟩ := mem_lawWith_seq.1 hr'
  rw [lawWith_call] at ha
  rw [lawWith_map, lawWith_call] at hb
  simp [Shape.ground, family, Pads.real, hm, Pads.share, PMF.pure_map] at ha
  subst ha
  simp [Shape.ground, family, Pads.real, PMF.pure_map] at hb
  subst hb
  rfl
end HelpersCores.Wire.Witness
