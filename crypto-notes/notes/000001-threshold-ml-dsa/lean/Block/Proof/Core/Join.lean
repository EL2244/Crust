import Block.Proof.Core.Local
import Common.Hops.Proof.LawVal
/-! # The steps give the bound along a whole run -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open scoped ENNReal
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable (O : Table) (Q : Caps)

/-! ## Noise under the names in a list -/
def noise : List ℕ → PMF (ℕ → Noise)
  | [] => .pure 0
  | i :: l => (noise l).bind fun ν => (unif Noise).map (update ν i)
theorem mean_noise_cons (i : ℕ) (l : List ℕ) (G : (ℕ → Noise) → ℝ≥0∞) :
    mean (noise (i :: l)) G = mean (noise l) fun ν => mean (unif Noise) fun a => G (update ν i a) := by
  simp only [noise, mean_bind, mean_map]
theorem noise_redraw {i : ℕ} {l : List ℕ} (h : i ∈ l) (G : (ℕ → Noise) → ℝ≥0∞) : mean (noise (i :: l)) G = mean (noise l) G := by
  induction l generalizing G with
  | nil => cases h
  | cons j l ih =>
    by_cases e : i = j
    · subst e; simp only [mean_noise_cons, update_idem, mean_const]
    · have := ih ((List.mem_cons.1 h).resolve_left e) fun ν => mean (unif Noise) fun a => G (update ν j a)
      rw [mean_noise_cons j l G, ← this, mean_noise_cons, mean_noise_cons, mean_noise_cons]
      refine congrArg _ (funext fun ν => ?_)
      rw [mean_comm]
      simp only [update_comm e]

/-! ## The two values -/
abbrev Rest := Prog Call Call.Reply (Bytes × Sig)
def realValue (k : Rest) (σ : Public × Secrets) : ℝ≥0∞ := Hop.val (real O Q) (fun a σ => fixed O (wins a σ.1) true) k σ
def idealValue (k : Rest) (J : Joint) : ℝ≥0∞ := Hop.val (both O Q)
  (fun a J => fixed O (MoulinTracked.Signer.wins (call <| Oracle.hash ·) .message ⟨some a, J.n.guesses⟩ J.box) true) k J
theorem realValue_le (k : Rest) (σ) : realValue O Q k σ ≤ 1 := mean_le_one _ fun _ => PMF.coe_le_one _ _
theorem realValue_ask (x : Call) (k : x.Reply → Rest) (σ) :
    realValue O Q (.ask x k) σ = mean (real O Q x σ) fun r => realValue O Q (k r.1) r.2 := Hop.val_ask ..
theorem realValue_draw {β : Type} (d : PMF β) (k : β → Rest) (σ) :
    realValue O Q (.draw d k) σ = mean d fun b => realValue O Q (k b) σ := Hop.val_draw ..
theorem idealValue_ask (x : Call) (k : x.Reply → Rest) (J) :
    idealValue O Q (.ask x k) J = mean (both O Q x J) fun r => idealValue O Q (k r.1) r.2 := Hop.val_ask ..
theorem idealValue_draw {β : Type} (d : PMF β) (k : β → Rest) (J) :
    idealValue O Q (.draw d k) J = mean d fun b => idealValue O Q (k b) J := Hop.val_draw ..
variable {O Q}
theorem realValue_agree (st : ∀ x, Steady O Q x) (k : Rest) : ∀ p u u', Agree p u u' → realValue O Q k (p, u) = realValue O Q k (p, u') := by
  induction k with
  | ret a => intro p u u' _; simp only [realValue, Hop.val_ret]
  | draw d k ih => intro p u u' h; simp only [realValue_draw, ih _ p u u' h]
  | ask x k ih =>
    intro p u u' h
    rw [realValue_ask, realValue_ask]
    exact st x p u u' h _ ⟨fun _ => realValue_le .., fun a => ih a⟩
theorem wins_eq (a : Bytes × Sig) (J : Joint) {pk t} (h : J.box.key = some (pk, t)) :
    fixed O (MoulinTracked.Signer.wins (call <| Oracle.hash ·) .message ⟨some a, J.n.guesses⟩ J.box) =
      (fixed O (accepts (call <| Oracle.hash ·) 55 pk a.1 a.2)).map fun ok =>
        decide ((ok ∧ a.1 ∉ J.box.log.map Prod.fst) ∨ ∃ g ∈ J.n.guesses, IdealSigner.ValidKey pk.A t g) := by
  simp only [MoulinTracked.Signer.wins, h, Option.elim, fix_bind, fix_digest, fix_pure, PMF.pure_bind, PMF.bind_bind, IdealSigner.Fresh.Holds]
  exact congrArg _ (funext fun _ => congrArg PMF.pure (decide_eq_decide.2 Iff.rfl))
theorem found_value (kp : ∀ x, Keeps O Q x) (k : Rest) : ∀ J : Joint, J.Facts O Q → J.Found → idealValue O Q k J = 1 := by
  induction k with
  | ret a =>
    rintro J - ⟨⟨pk, t⟩, hk, g, hg, v⟩
    have e : ∃ g ∈ J.n.guesses, IdealSigner.ValidKey pk.A t g := ⟨g, hg, v⟩
    simp only [idealValue, Hop.val_ret, wins_eq a J hk, e, or_true, decide_true]
    rw [show (fun _ : Prop => true) = const _ true from rfl, PMF.map_const, PMF.pure_apply_self]
  | draw d k ih => intro J F h; simp only [idealValue_draw, ih _ J F h, mean_const]
  | ask x k ih =>
    intro J F h
    rw [idealValue_ask, mean_congr _ fun r hr => ih r.1 r.2 (kp x J F r hr).1 (found_stays F h hr), mean_const]
theorem last_le (a : Bytes × Sig) {J : Joint} (F : J.Facts O Q) (u) : realValue O Q (.ret a) (J.p, u) ≤ idealValue O Q (.ret a) J := by
  simp only [realValue, idealValue, Hop.val_ret, wins]
  cases e : J.p.key with
  | none => simp [fix_pure]
  | some k =>
    rw [wins_eq a J (F.key k e), F.log.1]
    simp only [Option.elim, fix_bind, fix_pure]
    rw [fix_call, PMF.pure_bind, PMF.map, PMF.bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun ok => mul_le_mul_right ?_ _
    by_cases h : ok ∧ a.1 ∉ J.p.signed <;> simp [h]
/-- The keys under a name with no session are dead. -/
theorem agree_unused (J : Joint) (χ : F) (ν : ℕ → Noise) {i : ℕ} (h : J.p.keying i = none ∧ J.p.batch i = none) (a : Noise) :
    Agree J.p (J.plus O χ ν) (J.plus O χ (update ν i a)) := by
  refine ⟨rfl, fun j g hg => ?_, fun j g hg => ?_, fun _ _ _ => rfl⟩
  · have : j ≠ i := by rintro rfl; rw [h.1] at hg; cases hg
    simp only [Joint.plus, update_of_ne this]; exact .rfl' ..
  · have : j ≠ i := by rintro rfl; rw [h.2] at hg; cases hg
    simp only [Joint.plus, update_of_ne this]; exact ⟨trivial, fun _ => trivial, trivial, fun _ => .rfl' ..⟩
/-- The list holds each name that has a session. -/
def Covers (l : List ℕ) (p : Public) : Prop := ∀ i, i ∉ l → p.keying i = none ∧ p.batch i = none
theorem run_le (all : ∀ x, Step x) (k : Rest) : ∀ (J : Joint) (l : List ℕ), J.Facts O Q → Covers l J.p →
    mean (noise l) (fun ν => mean (unif F) fun χ => realValue O Q k (J.p, J.plus O χ ν)) ≤ idealValue O Q k J + budget Q J.p * unit := by
  induction k with
  | ret a => intro J l F _; exact (mean_le _ fun _ _ => mean_le _ fun _ _ => last_le a F _).trans le_self_add
  | draw d k ih =>
    intro J l F c
    simp only [realValue_draw, idealValue_draw]
    rw [← mean_add_const, mean_congr _ fun ν _ => mean_comm .., mean_comm]
    exact mean_mono _ fun b _ => ih b J l F c
  | ask x k ih =>
    intro J l F c
    have wide : mean (noise l) (fun ν => mean (unif Moulin.F) fun χ => realValue O Q (.ask x k) (J.p, J.plus O χ ν)) =
        mean (noise (x.sid :: l)) fun ν => mean (unif Moulin.F) fun χ => realValue O Q (.ask x k) (J.p, J.plus O χ ν) := by
      by_cases m : x.sid ∈ l
      · exact (noise_redraw m _).symm
      · rw [mean_noise_cons]
        refine congrArg _ (funext fun ν => ?_)
        simp only [← realValue_agree (fun y => (all y O Q).2.2) _ _ _ _ (agree_unused J _ ν (c _ m) _), mean_const]
    let G (r : x.Reply × Public × Secrets) := realValue O Q (k r.1) r.2
    have fair : Fair G := ⟨fun _ => realValue_le .., fun a => realValue_agree (fun y => (all y O Q).2.2) (k a)⟩
    rw [wide, mean_noise_cons, idealValue_ask]
    refine (mean_mono _ fun ν _ => (le_of_eq ?_).trans ((all x O Q).1 J F ν G fair)).trans ?_
    · rw [mean_unif_prod (α := Moulin.F), mean_comm]; simp only [realValue_ask, G]
    rw [mean_add_const, mean_comm, ← mean_add_const, ← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨F', pay⟩ := (all x O Q).2.1 J F r hr
    by_cases fd : r.2.Found
    · simp only [after, if_pos fd, mean_const, found_value (fun y => (all y O Q).2.1) _ _ F' fd]
      exact add_le_add le_rfl (mul_le_mul_left (le_add_self.trans pay) _)
    · have c' : Covers (x.sid :: l) r.2.p := fun i hi => by
        rw [List.mem_cons, not_or] at hi
        obtain ⟨a, b⟩ := (both_only hr).1.1 i hi.1
        exact ⟨a.trans (c i hi.2).1, b.trans (c i hi.2).2⟩
      have := ih r.1 r.2 _ F' c'
      rw [mean_noise_cons] at this
      simp only [after, if_neg fd]
      refine (add_le_add ((le_of_eq ?_).trans this) le_rfl).trans ?_
      · exact congrArg _ (funext fun ν => by rw [mean_unif_prod (α := Moulin.F), mean_comm])
      · rw [add_assoc, ← add_mul]; exact add_le_add le_rfl (mul_le_mul_left pay _)
end Block.Core
