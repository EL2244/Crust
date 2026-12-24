import Sylvanite.Spec.Math.Quantum.TableLaw
import Sylvanite.Spec.Lemmas.Math.Quantum.PhysAlgMore
import Sylvanite.Spec.Math.Quantum.Peek
import Sylvanite.Spec.QuantumMulti
import Sylvanite.Spec.Lemmas.Eqns.Spec.QuantumMulti
/-!
If a matrix `A` commutes with an operation or multi-query call, its simulation on the list register commutes with `A ⊗
1` (`onList`, via `onHeld` for multi calls).
-/
open Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

section Lists
variable {Q Q₂ Y β K α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}
  [LinearOrder K] {κ : M.D ↪ K} {T : ℕ} {A : Matrix M.W M.W ℂ}

variable (R κ T) in
open Classical in
/-- `A ⊗ 1` on the register with the list. -/
noncomputable def onList (A : Matrix M.W M.W ℂ) : Matrix (SBas R κ T) (SBas R κ T) ℂ :=
  Matrix.of fun v w => if v.2 = w.2 then A v.1 w.1 else 0

theorem onList_pos {v w : SBas R κ T} (h : v.2 = w.2) : onList R κ T A v w = A v.1 w.1 := if_pos h
theorem onList_neg {v w : SBas R κ T} (h : v.2 ≠ w.2) : onList R κ T A v w = 0 := if_neg h

theorem onList_mulVec (ψ : Vec (SBas R κ T)) : onList R κ T A *ᵥ ψ = sonW A ψ := by
  funext b
  show ∑ w, onList R κ T A b w * ψ w = ∑ w, A b.1 w * ψ (w, b.2)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single b.2 (fun d _ h => by rw [onList_neg h.symm, zero_mul]) (by simp),
    onList_pos (v := b) (w := (w, b.2)) rfl]

theorem perform_commutesS {γ : Type} [Fintype γ] {L : γ → Lin (SBas R κ T)} {h}
    (hK : ∀ j ψ, L j (sonW A ψ) = sonW A (L j ψ)) :
    (perform (M := Reg.withList R κ T D₂) (R₂ := R₂) (RY := RY) L h).Commutes (onList R κ T A) :=
  .op _ _ (fun _ => @toMatrix_comm _ _ (Classical.decEq _) _ _ fun ψ => by
    rw [onList_mulVec, onList_mulVec, hK]) fun _ => .pure _

theorem sswap_sonW {tg : M.W → Option M.D} (h : ∀ v w, A v w ≠ 0 → tg v = tg w)
    (ψ : Vec (SBas R κ T)) : sswap tg (sonW A ψ) = sonW A (sswap tg ψ) := by
  funext b
  have : ∀ w, A b.1 w * sswap tg ψ (w, b.2) = A b.1 w * sswap (fun _ => tg b.1) ψ (w, b.2) := fun w => by
    by_cases e : A b.1 w = 0
    · simp [e]
    · simp only [sswap, LinearMap.coe_mk, AddHom.coe_mk, h _ _ e]
  show _ = ∑ w, A b.1 w * sswap tg ψ (w, b.2)
  simp only [this]
  simp only [sswap, sonW, LinearMap.coe_mk, AddHom.coe_mk]
  cases tg b.1 with
  | none => rfl
  | some x =>
    simp only [Option.elim_some]
    split_ifs
    · simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    · rfl

theorem stake_sonW (x o) (ψ : Vec (SBas R κ T)) : stake x o (sonW A ψ) = sonW A (stake x o ψ) := by
  funext b; simp only [stake, sonW, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp

theorem sctrl_sonW {q : Query R M} (h : (Op.query q).Commutes A) (L) (ψ : Vec (SBas R κ T)) :
    sctrl L q (sonW A ψ) = sonW A (sctrl L q ψ) := by
  funext b
  set e := q.σ (view L b.2.db).total
  show ∑ w, A (e.symm b.1) w * ψ (w, b.2) = ∑ w, A b.1 w * ψ (e.symm w, b.2)
  rw [← Equiv.sum_comp e fun w => A b.1 w * ψ (e.symm w, b.2)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← h.1 (view L b.2.db).total, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem sonW_comm {B : Matrix M.W M.W ℂ} (h : A * B = B * A) (ψ : Vec (SBas R κ T)) :
    sonW B (sonW A ψ) = sonW A (sonW B ψ) := by
  have : ∀ A B : Matrix M.W M.W ℂ, sonW B (sonW A ψ) = sonW (B * A) ψ := fun A B => by
    funext b
    simp only [sonW, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [this, this, h]

/-- `A` commutes with the operation. -/
def COp.Commutes (A : Matrix M.W M.W ℂ) : COp β R R₂ M D₂ → Prop
  | .act I => (Op.act (R := R) I).Commutes A
  | .swap _ m => m.Commutes A
  | .ctrl _ m => m.Commutes A
  | .oracle _ m => m.Commutes A
  | _ => True

theorem COp.runS_commutes {o : COp β R R₂ M D₂} (h : o.Commutes A) :
    (o.runS (RY := RY) κ T).Commutes (onList R κ T A) := by
  rcases o with I | ⟨L, m⟩ | ⟨L, m⟩ | ⟨L, m⟩ | x | ⟨g, L⟩
  · exact perform_commutesS fun j => sonW_comm (h j)
  · exact perform_commutesS fun _ => sswap_sonW fun v w e =>
      target_congr ((h.q _).2 _ _ e) fun _ _ => rfl
  · exact perform_commutesS fun _ => sctrl_sonW (h.q _) L
  · refine Prog.Commutes.askOp ⟨fun H v w => ?_, fun v w e => h.rgt _ _ fun e' => e ?_⟩
    · by_cases e : v.2 = w.2
      · refine (onList_pos (v := (m.smid L).σ H v) (w := (m.smid L).σ H w) e).trans
          (Eq.trans ?_ (onList_pos e).symm)
        show A ((m.q H).σ (view L v.2.db).total v.1) ((m.q H).σ (view L w.2.db).total w.1) = _
        rw [e]; exact (h.q H).1 _ _ _
      · exact (onList_neg (v := (m.smid L).σ H v) (w := (m.smid L).σ H w) e).trans
          (onList_neg e).symm
    · by_cases e₂ : v.2 = w.2
      · exact (onList_pos e₂).trans e'
      · exact onList_neg e₂
  · exact perform_commutesS fun o ψ => by
      rw [LinearMap.comp_apply, sswap_sonW fun _ _ _ => rfl, stake_sonW, LinearMap.comp_apply]
  · refine (perform_commutesS fun i ψ => ?_).map _
    funext b; by_cases h : g (view L b.2.db) = i.1 <;> simp [proj, sonW, h]

theorem CProg.runS_bind {γ : Type} (c : CProg β R R₂ M D₂ Y RY α)
    (f : α → CProg β R R₂ M D₂ Y RY γ) :
    (c >>= f).runS κ T = c.runS κ T >>= fun a => (f a).runS κ T := Comp.subst_bind ..
theorem CProg.runS_map {γ : Type} (c : CProg β R R₂ M D₂ Y RY α) (f : α → γ) :
    (f <$> c).runS κ T = f <$> c.runS κ T := Comp.subst_map ..
theorem cop_commutesS {o : COp β R R₂ M D₂} (h : o.Commutes A) :
    ((cop (RY := RY) o).runS κ T).Commutes (onList R κ T A) := by
  rw [show (cop (RY := RY) o).runS κ T = o.runS κ T from Comp.subst_ask ..]
  exact COp.runS_commutes h

theorem AP.compile_commutesS (x : AP R) (L) :
    ((x.compile (β := β) (R₂ := R₂) (M := M) (D₂ := D₂) (RY := RY) L).runS κ T).Commutes
      (onList R κ T A) := by
  cases x with
  | prog q r => exact .pure _
  | ask q =>
    cases h : L.get q with
    | some r => simp only [AP.compile, h]; exact .pure _
    | none =>
      simp only [AP.compile, h, CProg.runS_map]
      refine Prog.Commutes.map ?_ _
      split_ifs
      · exact cop_commutesS trivial
      · exact .sample _ _ fun _ => .pure _
end Lists

variable {Q Q₁ Q₂ Y β α : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type}
  {k : ℕ} {D₁ : Finset Q₁} {D₂ : Finset Q₂} {M : Reg Q₁}

/-- `A` commutes with the query and with the measurement of its outer points. -/
structure Multi.Commutes (m : Multi R₁ R₂ M D₂ k) (A : Matrix M.W M.W ℂ) : Prop where
  q : ∀ H, (Op.query (m.F H)).Commutes A
  p : ∀ j v w, A v w ≠ 0 → m.p j v = m.p j w

theorem Overlay.multi_commutes [∀ q, Nonempty (R q)] {M : Reg Q} (V : Overlay R R₁ R₂ k)
    (hD : V.Dom M D₁ D₂) {q : Query R M} {A} (h : (Op.query q).Commutes A) :
    (V.multi hD q).Commutes A where
  q H := ⟨fun G v w => by
    show A (q.given _ _ v) (q.given _ _ w) = A v w
    by_cases e : q.at' v = q.at' w
    · simp only [Query.given, Equiv.coe_fn_mk, e]; split_ifs; exacts [h.1 _ _ _, rfl]
    · have h₁ : A v w = 0 := not_not.1 fun n => e (h.2 v w n)
      rw [h₁]
      exact not_not.1 fun n => e (by simpa only [q.at_given] using h.2 _ _ n),
    fun _ _ e => congrArg (Option.bind · _) (h.2 _ _ e)⟩
  p _ _ _ e := congrArg (Option.bind · _) (h.2 _ _ e)

/-- `A` commutes with the call. -/
def MOp.Commutes (A : Matrix M.W M.W ℂ) : MOp β R₁ R₂ M D₂ k ⊕ Y → Prop
  | .inl (.act I) => ∀ i, A * I.K i = I.K i * A
  | .inl (.query m) => m.Commutes A
  | _ => True

/-- `A` commutes with every call of the program. -/
inductive MProg.Commutes (A : Matrix M.W M.W ℂ) {α : Type} : MProg β R₁ R₂ M D₂ k Y RY α → Prop
  | pure (a) : Commutes A (.pure a)
  | query (x c) : MOp.Commutes A x → (∀ r, Commutes A (c r)) → Commutes A (.query x c)
  | sample {γ : Type} (p : PMF γ) (c) : (∀ b, Commutes A (c b)) → Commutes A (.sample p c)

namespace MProg.Commutes
variable {A : Matrix M.W M.W ℂ} {γ : Type}
theorem bind {c : MProg β R₁ R₂ M D₂ k Y RY α} {f : α → MProg β R₁ R₂ M D₂ k Y RY γ}
    (h : c.Commutes A) (hf : ∀ a, (f a).Commutes A) : MProg.Commutes A (c >>= f) := by
  induction h with
  | pure a => exact hf a
  | query x c h _ ih => exact .query x _ h ih
  | sample p c _ ih => exact .sample p _ ih
theorem map {c : MProg β R₁ R₂ M D₂ k Y RY α} (h : c.Commutes A) (f : α → γ) :
    MProg.Commutes A (f <$> c) := h.bind fun _ => .pure _
theorem ask {x : MOp β R₁ R₂ M D₂ k ⊕ Y} (h : MOp.Commutes A x) :
    MProg.Commutes (RY := RY) A (Comp.ask x) := .query _ _ h fun _ => .pure _
theorem subst {X : Type} {RX : X → Type} {h : ∀ x, MProg β R₁ R₂ M D₂ k Y RY (RX x)}
    (hh : ∀ x, (h x).Commutes A) (c : Comp X RX α) : MProg.Commutes A (c.subst h) := by
  induction c with
  | pure a => exact .pure _
  | query x c ih => exact (hh x).bind ih
  | sample p c ih => exact .sample p _ ih
theorem sim {X σ : Type} {RX : X → Type} {h : ∀ x, σ → MProg β R₁ R₂ M D₂ k Y RY (RX x × σ)}
    (hh : ∀ x s, (h x s).Commutes A) (c : Comp X RX α) (s) : MProg.Commutes A (c.sim h s) := by
  induction c generalizing s with
  | pure a => exact .pure _
  | query x c ih => exact (hh x s).bind fun _ => ih _ _
  | sample p c ih => exact .sample p _ fun _ => ih _ _
end MProg.Commutes

variable [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [DecidableEq Q₁]
  [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] {K : Type} [LinearOrder K] (κ : M.D ↪ K) (n : ℕ)
  {A : Matrix M.W M.W ℂ}

noncomputable abbrev onHeld (A : Matrix M.W M.W ℂ) :
    Matrix (M.held R₂ D₂ k).W (M.held R₂ D₂ k).W ℂ := onLeft (Equiv.refl _) A

theorem onHeld_ne {v w : (M.held R₂ D₂ k).W} (e : onHeld A v w ≠ 0) : v.2 = w.2 ∧ A v.1 w.1 ≠ 0 := by
  by_cases h : v.2 = w.2 <;> simp_all [onLeft]

theorem compileM_commutes {x : MOp β R₁ R₂ M D₂ k ⊕ Y} (h : MOp.Commutes A x) (L) :
    (CProg.runS (M := M.held R₂ D₂ k) κ n (compileM (RY := RY) x L)).Commutes
      (onList (M := M.held R₂ D₂ k) R₁ κ n (onHeld A)) := by
  rcases x with (I | m | x | q | e) | y <;> simp only [compileM, CProg.runS_map, CProg.runS_bind]
  · refine (cop_commutesS (M := M.held R₂ D₂ k) (R₂ := R₂) (D₂ := D₂) (κ := κ) (T := n) (β := β)
      (RY := RY) (A := onHeld A) (o := .act (I.onLeft (Equiv.refl _))) fun i => ?_).map _
    show onLeft _ A * onLeft _ (I.K i) = onLeft _ (I.K i) * onLeft _ A
    rw [onLeft_mul, onLeft_mul, h i]
  · have ld : ∀ l, (CProg.runS (M := M.held R₂ D₂ k) κ n (m.loads (β := β) (RY := RY) L l)).Commutes
        (onList (M := M.held R₂ D₂ k) R₁ κ n (onHeld A)) := fun l => by
      induction l with
      | nil => exact .pure _
      | cons j l ih =>
        rw [Multi.loads, CProg.runS_bind]
        refine Prog.Commutes.bind (cop_commutesS ?_) fun _ => ih
        refine ⟨fun H => ⟨fun _ v w => ?_, fun _ _ _ => rfl⟩, fun v w e => h.p j _ _ (onHeld_ne e).2⟩
        show (if flipAt j _ v.2 = flipAt j _ w.2 then A v.1 w.1 else 0) =
          if v.2 = w.2 then A v.1 w.1 else 0
        by_cases e : A v.1 w.1 = 0
        · simp [e]
        · simp only [h.p j _ _ e, EmbeddingLike.apply_eq_iff_eq]
    have fd : (Mixed.ofQuery (R₂ := R₂) (D₂ := D₂) m.fed).Commutes (onHeld A) :=
      ⟨fun _ => ⟨fun G v w => by
        show (if v.2 = w.2 then A ((m.F v.2.fn).σ G v.1) ((m.F w.2.fn).σ G w.1) else 0) =
          if v.2 = w.2 then A v.1 w.1 else 0
        split_ifs with e
        · rw [e]; exact (h.q _).1 _ _ _
        · rfl, fun v w e => by
        show (m.F v.2.fn).at' v.1 = (m.F w.2.fn).at' w.1
        rw [(onHeld_ne e).1]; exact (h.q _).2 _ _ (onHeld_ne e).2⟩, fun _ _ _ => rfl⟩
    refine (ld _).bind fun _ => Prog.Commutes.bind ?_ fun _ => (ld _).map _
    unfold Mixed.compile
    split_ifs <;> simp only [CProg.runS_bind] <;>
      refine Prog.Commutes.bind (cop_commutesS ?_) fun _ => Prog.Commutes.bind (cop_commutesS ?_)
        fun _ => cop_commutesS ?_ <;> exact fd
  · exact AP.compile_commutesS x L
  · exact (AP.compile_commutesS _ L).map _
  · exact Prog.Commutes.map (cop_commutesS (by trivial)) _
  · exact Prog.Commutes.map (.call _ _ fun _ => .pure _) _

end Sylvanite.Quantum
