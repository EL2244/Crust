import Sylvanite.Proof.Math.Uc.QFPartial
import Sylvanite.Proof.Math.Uc.QFEmbed
import Sylvanite.Proof.Math.Uc.QFLinkLaw
/-! Games on the linked oracle have the values of the given ones. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Links
open Sylvanite.Comp hiding pure
variable {K Y Lk : Type} {R : K → Type} {R₂ : Y → Type}
  [DecidableEq K] [DecidableEq Y] [∀ c, Fintype (R c)] [∀ c, Nonempty (R c)]
  [∀ y, Fintype (R₂ y)] [∀ y, Nonempty (R₂ y)] [Fintype Lk] [DecidableEq Lk] [Nonempty Lk]
  (V : Links Y) {M : Reg (K ⊕ Y)}

variable (Lk) in
@[reducible] noncomputable def reg (M : Reg (K ⊕ Y)) : Reg (K ⊕ VY Y Lk) where
  W := M.W × Option Lk
  D := M.D.toLeft.disjSum (M.D.toRight.biUnion fun y =>
    Finset.univ.image (y, ·) ∪ (V.needs y).toFinset.image (·, none))
  init := ⟨fun b => if b.2 = none then M.init.1 b.1 else 0, by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) M.init.2
    rw [Finset.sum_eq_single none] <;> simp +contextual⟩

variable (q : Query (SumR R R₂) M)

/-- The input whose link the basis state needs. -/
def cls (w : M.W) : Option Y := ((q.at' w).bind Sum.getRight?).bind V.needs

/-- Writes or erases the link. -/
def toggle : Query (SumR R (VR R₂ Lk)) (V.reg Lk M) where
  at' b := (V.cls q b.1).map fun c => .inr (c, none)
  σ H := Equiv.prodShear (Equiv.refl _) fun w =>
    (V.cls q w).elim (Equiv.refl _) fun c => Equiv.swap none (some (H (.inr (c, none))).2)
  dom b c h := by
    obtain ⟨c, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨y, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨x, h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₁
    rcases x with x | x <;> cases h₄
    have := q.dom _ _ h₃
    simp only [Finset.inr_mem_disjSum, Finset.mem_biUnion]
    exact ⟨y, by simpa using this, by simp [h₂]⟩
  reads H H' b h := by
    cases e : V.cls q b.1 with
    | none => simp [e]
    | some c => simp [e, h (.inr (c, none)) (by simp [e])]
  keeps H b := rfl

/-- The oracle under the link `l`. -/
def under (η : ∀ y, R₂ y) (H : ∀ x, SumR R (VR R₂ Lk) x) (l : Option Lk) : ∀ x, SumR R R₂ x
  | .inl k => H (.inl k)
  | .inr y => if V.fixed y then η y else (H (.inr (y, l))).1

def middle (η : ∀ y, R₂ y) : Query (SumR R (VR R₂ Lk)) (V.reg Lk M) where
  at' b := (q.at' b.1).map (Sum.map id (·, b.2))
  σ H := Equiv.prodCongrLeft fun l => q.σ (V.under η H l)
  dom b c h := by
    obtain ⟨c, h', rfl⟩ := Option.map_eq_some_iff.1 h
    have := q.dom _ _ h'
    rcases c with c | y
    · simpa using this
    · simp only [Sum.map_inr, Finset.inr_mem_disjSum, Finset.mem_biUnion]
      exact ⟨y, by simpa using this, by simp⟩
  reads H H' b h := Prod.ext (q.reads _ _ _ fun c e => by
    rcases c with c | y
    · exact h (.inl c) (by simp [e])
    · simp only [under, h (.inr (y, b.2)) (by simp [e])]) rfl
  keeps H b := congrArg (Option.map _) (q.keeps _ _)

variable (Lk M) in
noncomputable def virt : Virt R R₂ Lk M where
  reg := V.reg Lk M
  act I := ⟨I.first _, rfl⟩
  steps η q := ![V.toggle q, V.middle q η, V.toggle q]

theorem emu_call {β} (η : ∀ y, R₂ y) (H : ∀ y, VR R₂ Lk y) (x : LQ R R₂ M β) :
    Emu (M := M.left) (M' := (V.reg Lk M).left) (·, none) (fixL (V.shown η H) x)
      (((V.virt Lk M).call V η x).subst (fixL H)) := by
  rcases x with (((I | q) | x) | e) | y
  · refine Emu.act (M := M.left) (M' := (V.reg Lk M).left) I (I.first _) rfl fun i w' v => ?_
    obtain ⟨w, _ | l⟩ := w'
    · rw [Injective.extend_apply (f := fun w : M.W => (w, (none : Option Lk))) fun _ _ => by simp]
      simp [Instr.first]; rfl
    · rw [extend_apply' _ _ _ (by simp)]
      simp [Instr.first]
  · let k (w : M.W) : Option Lk := (V.cls q w).map fun c => (H (c, none)).2
    have inj : Injective fun w => (w, k w) := fun _ _ e => congrArg Prod.fst e
    refine Emu.query (M := M.left) (M' := (V.reg Lk M).left) _ _ _ _ _ _ inj inj
      ⟨fun w => ?_, fun G w => ?_⟩ ⟨fun w => ?_, fun G w => ?_⟩ ⟨fun w => ?_, fun G w => ?_⟩
    · show Option.bind (Option.map _ (V.cls q w)) _ = none
      cases V.cls q w <;> rfl
    · show (V.toggle q).σ _ _ = (w, k w)
      cases e : V.cls q w <;> simp [toggle, k, e, joinH]
    · show Option.bind (Option.map _ (q.at' w)) _ = Option.bind (q.at' w) _
      rcases q.at' w with _ | _ | _ <;> rfl
    · have : q.σ (V.under η (joinH G H) (k w)) w = q.σ (joinH G (V.shown η H)) w :=
        q.reads _ _ _ fun c e => by
          rcases c with c | y
          · rfl
          · have : k w = (V.needs y).map fun c => (H (c, none)).2 := by
              simp only [k, cls]; erw [e]; rfl
            rw [this]; rfl
      refine Prod.ext this ?_
      show k w = k (q.σ _ w)
      simp only [k, cls, q.keeps]
    · show Option.bind (Option.map _ (V.cls q w)) _ = none
      cases V.cls q w <;> rfl
    · show (V.toggle q).σ _ _ = (w, none)
      cases e : V.cls q w <;> simp [toggle, k, e, joinH]
  · exact Emu.ap x
  · exact Emu.meas e
  · have : ((V.virt Lk M).call (R := R) (β := β) V η (.inr y)).subst (fixL H) = .pure (V.shown η H y) := by
      simp only [Virt.call, link, shown]
      split_ifs
      · rfl
      · cases V.needs y <;> rfl
    erw [this]
    exact Emu.pure _

theorem valAt_virt {α β} (c : LG R R₂ M β α) (g : α → ℝ≥0∞) (η) (H : ∀ y, VR R₂ Lk y) :
    valAt (c.subst ((V.virt Lk M).call V η)) g H = valAt c g (V.shown η H) := by
  rw [valAt, subst_subst]
  refine (emu_val (M := M.left) (M' := (V.reg Lk M).left) Finset.toLeft_disjSum
    (fun _ _ e => congrArg Prod.fst e) ?_ (V.emu_call η H) c g).symm
  funext ⟨w, l⟩
  cases l with
  | none => exact (Injective.extend_apply (f := fun w : M.W => (w, (none : Option Lk)))
      (fun _ _ => by simp) _ _ w).symm
  | some l => exact (extend_apply' _ _ _ (by simp)).symm

theorem exists_virt (M : Reg (K ⊕ Y)) : ∃ U : Virt R R₂ Lk M, U.Faithful V := by
  refine ⟨V.virt Lk M, fun α β c g hg => ?_⟩
  obtain ⟨C, hC⟩ := valAt_prog c
  have hf : ∀ o : Option α, o.elim 0 g ≤ 1 := by rintro (_ | a) <;> simp [hg]
  have h₀ := (mean_valAt c hg).unique ((mean_out C hf []).congr fun H => (hC g H).symm)
  rw [h₀]
  refine (V.mean_link Lk C hf).congr fun η => ((mean_valAt _ hg).unique
    ((mean_out (C.subst (V.link η)) hf []).congr fun H => ?_)).symm
  rw [valAt_virt, hC, Log.overlay_nil, eval_subst_of _ _ _ (V.eval_link η H)]

end Sylvanite.Quantum.Links
