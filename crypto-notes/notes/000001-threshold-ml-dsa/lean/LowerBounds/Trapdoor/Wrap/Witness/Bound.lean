import LowerBounds.Trapdoor.Wrap.Main
import LowerBounds.Trapdoor.Middle.Witness.Bound
/-! # The premises can be met, and the register is needed

In `Whole` the outer proof is the child itself and the register is empty. In `Noted` the outer proof is empty and the
register notes the call that spells the child. Both meet all premises with loss 2 and no error, and both are tight up to
four bits. `Noted` is also the control: with the factor for the register left out, the bound fails. Its oracle is a toy
that remembers whether an accepted child was asked, which is all that its verifier reads. The signature scheme is the toy
of the middle-layer witnesses: the premises ask only that the forger of the statement fails, and it never forges. -/
noncomputable section
namespace LowerBounds.Trapdoor.Wrap.Witness
open Classical Function LowerBounds.Trapdoor.Middle LowerBounds.Trapdoor.Middle.Witness
open Common hiding ind ind_le_one
open scoped ENNReal

theorem accepts_iff (n : ℕ) (p) (π : Salt n × Bool) : ((never n).changed (room n)).accepts p () π ↔ π.2 = true :=
  ⟨fun h => h.elim False.elim (toy_valid _ _).1, fun h => .inr ((toy_valid _ _).2 h)⟩

namespace Whole
variable (n : ℕ)
/-- The outer proof is the child, and the verifier checks it. -/
abbrev S : Levels (P := Unit) ((never n).changed (room n)) where
  Q := Empty
  A _ := Unit
  oracle := Env.closed
  setup _ := .ret ()
  invent _ := ()
  Out := Salt n × Bool
  outer _ _ _ π := .ret π
  verify _ _ o := .ret (∃ π, o = some π ∧ π.2 = true)
abbrev D : ShortRecord (S n) Unit Empty (fun _ => Unit) (Unit × (never n).Pf) :=
  ⟨Unit, fun _ => .ret ((), ()), fun _ => (), fun _ x => x.elim, fun _ _ o => .ret ((), o.getD (fun _ => 0, false))⟩
theorem rest_eq (a : Prog Empty (fun _ => Unit) (Option (Salt n × Bool))) :
    distr ((D n).rest () a) = (distr a).map fun o => ((), o.getD (fun _ => 0, false)) :=
  distr_serve ((D n).host ()) a () fun o => ((), o.getD (fun _ => 0, false))

theorem takes : (S n).Takes 0 := by
  intro p o _ r _ π h
  have : ((lawWith (S n).oracle.answer ((S n).send p r.1 (some π) >>= (S n).verify p r.1) r.2).map Prod.fst) =
      PMF.pure (∃ π', some π = some π' ∧ π'.2 = true) := PMF.pure_map _ _
  rw [this, true_eq_ex, ex_pure, ind_true ⟨_, rfl, (accepts_iff n p π).1 h⟩]; simp

theorem proves : Proves (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) 0 2 := by
  intro B _ hB
  refine .inl (hB.trans ?_)
  rw [forges_eq, innerWin, snd_eq]
  refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ind_le_one _) ?_
  refine le_of_eq_of_le (ex_pure () _) (ex_mono _ fun p => le_of_eq_of_le (ex_pure ((), ()) _) ?_)
  have e : acc (S n) p () (B p ()) () = ex (distr (B p ())) fun o => ind (∃ π, o = some π ∧ π.2 = true) := by
    refine (congrArg (· True) ((distr_fst _).symm.trans (distr_bind' (B p ()) _))).trans ?_
    rw [true_eq_ex, ex_bind]; exact congrArg (ex _) (funext fun o => by rw [distr_ret', ex_pure])
  refine le_of_eq_of_le e (le_of_le_of_eq (ex_mono _ fun o => ?_)
    ((ex_map _ _ _).symm.trans (congrArg (ex · _) (rest_eq n (B p ())).symm)))
  by_cases h : ∃ π, o = some π ∧ π.2 = true
  · obtain ⟨π, rfl, h⟩ := h
    exact (ind_le_one _).trans (ind_true ⟨(accepts_iff n p π).2 h, not_false⟩).ge
  · exact (ind_false h).le.trans zero_le

theorem hard : Hard (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) 2 := by
  have r : ∀ st p pp π, distr ((D n).rest st ((S n).send p pp (some π))) = PMF.pure ((), π) :=
    fun _ _ _ _ => distr_ret' _
  have a1 : (never n).snd (fun _ => False) (B₁ (D n)) = 0 := by rw [snd_eq]; simp [ind, ex_const]
  have a2 : toy.euf Env.closed (B₂ (D n)) = 0 := by
    rw [B₂, euf_oneRequest]
    simp only [ex_bind, ex_map, ex_pure, distr_ret', Option.map_some, r]
    simp [ind, Room.spell, room, ex_const]
  exact ⟨by rw [a1, a2]; norm_num, fun i => i.elim⟩

/-- All premises hold, and the outer proof has twice as many values as the salt. -/
theorem meets : Signs toy 0 ∧ (S n).Takes 0 ∧ (∀ p pp x π, ((S n).outer p pp x π).Calls (fun _ => true) 0) ∧
    Proves (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) 0 2 ∧
    Hard (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) 2 ∧
    Fintype.card (S n).Out = 2 * Fintype.card (Salt n) :=
  ⟨toy_signs, takes n, fun _ _ _ _ => trivial, proves n, hard n, by simp [mul_comm]⟩
end Whole

namespace Noted
variable (n : ℕ)
/-- A call spells a child, or asks whether an accepted child was spelled before. -/
abbrev seen : Env (Option (Salt n × Bool)) fun _ => Bool :=
  ⟨Bool, PMF.pure false, fun x s => PMF.pure (x.elim (s, s) fun π => (false, s || π.2))⟩
/-- The outer proof is empty: the prover spells the child in one call, and the verifier asks whether it was accepted. -/
abbrev S : Levels (P := Unit) ((never n).changed (room n)) where
  Q := Option (Salt n × Bool)
  A _ := Bool
  oracle := seen n
  setup _ := .ret ()
  invent _ := ()
  Out := Unit
  outer _ _ _ π := .ask (some π) fun _ => .ret ()
  verify _ _ _ := .ask none fun s => .ret (s = true)
/-- The register keeps the salt of the first accepted child that is asked. -/
def note (x : Option (Salt n × Bool)) (g : Option (Salt n)) : Option (Salt n) :=
  g.or (x.bind fun π => if π.2 then some π.1 else none)
/-- The reduction answers from a fixed function, and returns the child that its register names. -/
abbrev D : ShortRecord (S n) (Option (Salt n)) Empty (fun _ => Unit) (Unit × (never n).Pf) :=
  ⟨Unit, fun _ => .ret ((), ()), fun _ => none, fun _ x g => PMF.pure (false, note n x g),
    fun _ g _ => .ret ((), (g.getD fun _ => 0, g.isSome))⟩
/-- The chance that the reduction ends with an accepted child, from the register `g`. -/
def win (a : Prog (S n).Q (S n).A (Option Unit)) (g : Option (Salt n)) : ℝ≥0∞ :=
  ex (distr (a.serve ((D n).host ()) g)) fun v => ind (v.2.isSome = true)
theorem win_ask (x k g) : win n (.ask x k) g = win n (k false) (note n x g) := by
  refine (congrArg (ex · _) (distr_draw' (PMF.pure (false, note n x g)) fun r => (k r.1).serve ((D n).host ()) r.2)).trans ?_
  rw [PMF.pure_bind]; rfl
theorem win_draw {β : Type} (q : PMF β) (k g) : win n (.draw q k) g = ex q fun b => win n (k b) g :=
  (congrArg (ex · _) (distr_draw' q fun b => (k b).serve ((D n).host ()) g)).trans (ex_bind _ _ _)
theorem win_some (a : Prog (S n).Q (S n).A (Option Unit)) (r : Salt n) : win n a (some r) = 1 := by
  induction a with
  | ret o => exact (congrArg (ex · _) (distr_ret' _)).trans ((ex_pure _ _).trans (ind_true rfl))
  | draw q k ih => rw [win_draw]; simp only [ih, ex_const]
  | ask x k ih => rw [win_ask]; exact ih false
/-- Until an accepted child is asked, the fixed answers are the real ones. -/
theorem acc_le (p) (a : Prog (S n).Q (S n).A (Option Unit)) : acc (S n) p () a false ≤ win n a none := by
  induction a with
  | ret o =>
    have : acc (S n) p () (.ret o) false = ((PMF.pure (false, false)).bind fun r : Bool × Bool =>
        PMF.pure (r.1 = true, r.2)).map Prod.fst True := rfl
    rw [this, PMF.pure_bind, PMF.pure_map, true_eq_ex, ex_pure, ind_false (by simp)]; exact zero_le
  | draw q k ih => rw [acc_draw, win_draw]; exact ex_mono _ ih
  | ask x k ih =>
    rw [win_ask]
    have e : ∀ s, acc (S n) p () (.ask x k) false = acc (S n) p () (k false) s →
        note n x none = none → s = false → acc (S n) p () (.ask x k) false ≤ win n (k false) (note n x none) :=
      fun s h1 h2 h3 => by rw [h1, h2, h3]; exact ih false
    rcases x with _ | ⟨r, _ | _⟩
    · exact e false (congrArg (fun t => PMF.map Prod.fst t True) (PMF.pure_bind _ _)) rfl rfl
    · exact e false (congrArg (fun t => PMF.map Prod.fst t True) (PMF.pure_bind _ _)) rfl rfl
    · exact (PMF.coe_le_one _ _).trans (win_some n _ r).ge

theorem takes : (S n).Takes 0 := by
  intro p o _ r _ π h
  have : ((lawWith (S n).oracle.answer ((S n).send p r.1 (some π) >>= (S n).verify p r.1) r.2).map Prod.fst) =
      PMF.pure ((r.2 || π.2) = true) := by
    have e : lawWith (S n).oracle.answer ((S n).send p r.1 (some π) >>= (S n).verify p r.1) r.2 =
        (PMF.pure (false, r.2 || π.2)).bind fun a : Bool × Bool => (PMF.pure (a.2, a.2)).bind fun b : Bool × Bool =>
          PMF.pure (b.1 = true, b.2) := rfl
    rw [e, PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
  rw [this, true_eq_ex, ex_pure, ind_true (by simp [(accepts_iff n p π).1 h])]; simp

theorem proves (q : ℕ) : Proves (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) q 2 := by
  intro B _ hB
  refine .inl (hB.trans ?_)
  rw [forges_eq, innerWin, snd_eq]
  refine ENNReal.toReal_mono (ex_ne_top _ ENNReal.one_ne_top fun _ => ex_le_one _ fun _ => ind_le_one _) ?_
  refine le_of_eq_of_le (ex_pure false _) (ex_mono _ fun p => le_of_eq_of_le (ex_pure ((), false) _) ?_)
  refine (acc_le n p (B p ())).trans (le_of_le_of_eq (ex_mono _ fun v => ?_)
    ((ex_bind _ _ _).symm.trans (congrArg (ex · _) (distr_rest (D n) () (B p ())).symm)))
  rw [distr_ret', ex_pure]
  by_cases h : v.2.isSome = true
  · exact (ind_le_one _).trans (ind_true ⟨(accepts_iff n p _).2 h, not_false⟩).ge
  · exact (ind_false h).le.trans zero_le

theorem hard : Hard (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) 2 := by
  have r : ∀ st p pp r, distr ((D n).rest st ((S n).send p pp (some (r, true)))) = PMF.pure ((), (r, true)) :=
    fun _ _ _ _ => (distr_draw' _ _).trans ((PMF.pure_bind _ _).trans (distr_ret' _))
  have a1 : (never n).snd (fun _ => False) (B₁ (D n)) = 0 := by rw [snd_eq]; simp [ind, ex_const]
  have a2 : toy.euf Env.closed (B₂ (D n)) = 0 := by
    rw [B₂, euf_oneRequest]
    simp only [ex_bind, ex_map, ex_pure, distr_ret', Option.map_some]
    have : ∀ a : Salt n, (room n).join a true = (a, true) := fun _ => rfl
    simp only [this, r, ex_pure]
    simp [ind, Room.spell, room, ex_const]
  exact ⟨by rw [a1, a2]; norm_num, fun i => i.elim⟩

theorem calls (p pp x π) : ((S n).outer p pp x π).Calls (fun _ => true) 1 := ⟨le_rfl, fun _ => trivial⟩

/-- All premises hold, and the register has one value more than the salt. -/
theorem meets : Signs toy 0 ∧ (S n).Takes 0 ∧ (∀ p pp x π, ((S n).outer p pp x π).Calls (fun _ => true) 1) ∧
    Proves (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) 1 2 ∧
    Hard (ι := Empty) (fun _ => False) (D n) (fun i => i.elim) (fun i => i.elim) 2 ∧
    Fintype.card (Option (Salt n)) = Fintype.card (Salt n) + 1 :=
  ⟨toy_signs, takes n, calls n, proves n 1, hard n, Fintype.card_option⟩

/-- **Control.** All premises hold, and the bound without the factor for the register fails. -/
theorem record_needed : Signs toy 0 ∧ (S 1).Takes 0 ∧ (∀ p pp x π, ((S 1).outer p pp x π).Calls (fun _ => true) 1) ∧
    Proves (ι := Empty) (fun _ => False) (D 1) (fun i => i.elim) (fun i => i.elim) 1 2 ∧
    Hard (ι := Empty) (fun _ => False) (D 1) (fun i => i.elim) (fun i => i.elim) 2 ∧
    ¬ (Fintype.card (Salt 1) : ℝ) ≤ 2 * 2 * (Fintype.card (S 1).Out + 1) :=
  ⟨toy_signs, takes 1, calls 1, proves 1 1, hard 1, by simp; norm_num⟩
end Noted

end LowerBounds.Trapdoor.Wrap.Witness
