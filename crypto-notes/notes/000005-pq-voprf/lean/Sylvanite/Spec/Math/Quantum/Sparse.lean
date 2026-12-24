import Sylvanite.Spec.Lemmas.Math.Quantum.Sparse
/-! The operations of a reduction on sorted lists, and their agreement with the full database. -/
open ENNReal Function
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q Q₂ Y β K α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)] {M : Reg Q} {D₂ : Finset Q₂}
  [LinearOrder K] {κ : M.D ↪ K} {T : ℕ}
variable (R κ T) in
/-- The joint basis of the adversary's register and the list. -/
abbrev SBas := M.W × SDb R κ T

/-! ### The operators on lists -/

/-- The reflection at the input `tg w`, where the list has room for it. -/
noncomputable def sswap (tg : M.W → Option M.D) : Lin (SBas R κ T) where
  toFun φ b := (tg b.1).elim (φ b) fun x => if b.2.Room x then φ b - vec x.1 (b.2.db x) *
    ∑ o : Option (R x.1), vec x.1 o * φ (b.1, b.2.set x o) else φ b
  map_add' ψ φ := by
    funext b; cases h : tg b.1 <;> simp [h]
    split_ifs <;> simp [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c ψ := by
    funext b; cases h : tg b.1 with
    | none => simp [h]
    | some x =>
      simp only [h, Option.elim_some, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp only [Finset.mul_sum, mul_sub, mul_left_comm]

/-- Measures the entry at `x` and removes it. -/
noncomputable def stake (x : M.D) (o : Option (R x)) : Lin (SBas R κ T) where
  toFun φ b := if (b.2.db x).isNone ∧ (o.isSome → b.2.Room x) then φ (b.1, b.2.set x o) else 0
  map_add' ψ φ := by funext b; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by funext b; simp only [Pi.smul_apply]; split_ifs <;> simp

noncomputable def sctrl (L : Log Q R) (q : Query R M) : Lin (SBas R κ T) :=
  LinearMap.funLeft ℂ ℂ fun b => ((q.σ (view L b.2.db).total).symm b.1, b.2)

noncomputable def sonW (A : Matrix M.W M.W ℂ) : Lin (SBas R κ T) where
  toFun ψ b := ∑ w, A b.1 w * ψ (w, b.2)
  map_add' ψ φ := by funext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by funext b; simp [Finset.mul_sum, mul_left_comm]

/-! ### Lists inside databases -/

variable (κ T) in
/-- The amplitudes at the databases that lists stand for. -/
def res (ψ : Vec (Bas R M)) : Vec (SBas R κ T) := fun b => ψ (b.1, b.2.db)

theorem emb_injective : Injective fun b : SBas R κ T => ((b.1, b.2.db) : Bas R M) :=
  fun _ _ e => Prod.ext (Prod.mk.inj e).1 (SDb.db_injective (Prod.mk.inj e).2)

theorem nsq_res {ψ : Vec (Bas R M)} (h : Raw T ψ) : nsq (res κ T ψ) = nsq ψ := by
  refine Fintype.sum_of_injective _ emb_injective _ _ (fun b hb => ?_) fun _ => rfl
  have : ψ b = 0 := by_contra fun e =>
    let ⟨s, hs⟩ := SDb.exists_db (κ := κ) (h b e); hb ⟨(b.1, s), Prod.ext rfl hs⟩
  simp [this]

theorem exists_res (φ : Vec (SBas R κ T)) : ∃ ψ, Raw T ψ ∧ res κ T ψ = φ := by
  refine ⟨extend (fun b : SBas R κ T => ((b.1, b.2.db) : Bas R M)) φ 0, fun b hb => ?_,
    funext fun b => emb_injective.extend_apply _ _ b⟩
  by_cases e : ∃ s : SBas R κ T, ((s.1, s.2.db) : Bas R M) = b
  · obtain ⟨s, rfl⟩ := e; exact s.2.raw_db
  · exact absurd (extend_apply' _ _ _ e) hb

theorem iso_of_res {γ : Type} [Fintype γ] {A : γ → Lin (SBas R κ T)}
    {A' : γ → Vec (Bas R M) → Vec (Bas R M)}
    (h : ∀ ψ, Raw T ψ → (∀ i, A i (res κ T ψ) = res κ T (A' i ψ) ∧ Raw T (A' i ψ)) ∧
      ∑ i, nsq (A' i ψ) = nsq ψ) (φ) : ∑ i, nsq (A i φ) = nsq φ := by
  obtain ⟨ψ, hψ, rfl⟩ := exists_res φ
  rw [nsq_res hψ, ← (h ψ hψ).2]
  exact Finset.sum_congr rfl fun i _ => by rw [((h ψ hψ).1 i).1, nsq_res ((h ψ hψ).1 i).2]

theorem sswap_res (tg) (ψ : Vec (Bas R M)) :
    sswap tg (res κ T ψ) = res κ T (gswap T tg ψ) := by
  funext b
  simp only [sswap, gswap, res, LinearMap.coe_mk, AddHom.coe_mk]
  cases tg b.1 with
  | none => rfl
  | some x =>
    simp only [Option.elim_some, ← b.2.room_iff]
    split_ifs with h
    · simp only [SDb.db_set h]; rfl
    · rfl

theorem stake_res {ψ : Vec (Bas R M)} (h : Raw T ψ) (x o) :
    stake x o (res κ T ψ) = res κ T (takeO x o ψ) := by
  funext b
  simp only [stake, res, takeO_apply, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases e : (b.2.db x).isNone
  · by_cases r : b.2.Room x
    · simp [e, r, SDb.db_set r, put]
    · cases o with
      | some u =>
        rw [b.2.room_iff] at r
        rw [h.zero (b := put _ x (some u)) (by
          show T < raw (update b.2.db x (some u)); rw [raw_update_some]; omega)]
        simp [b.2.room_iff, r]
      | none =>
        have e' : update b.2.db x none = b.2.db := by
          rw [← Option.isNone_iff_eq_none.1 e, update_eq_self]
        have : setAt κ b.2.1 x none = b.2.1 :=
          (b.2.2.1.setAt x none).ext b.2.2.1 ((b.2.2.1.toDb_setAt x none).trans e')
        have : b.2.set x none = b.2 :=
          (dif_pos (by rw [this]; exact b.2.2.2)).trans (Subtype.ext this)
        simp [e, this, put, e']
  · simp [e]

/-! ### The program on lists -/

variable (R κ T) in
/-- The adversary's register with the list, querying a second oracle on `D₂`. -/
@[reducible] noncomputable def Reg.withList (D₂ : Finset Q₂) : Reg Q₂ where
  W := SBas R κ T
  dec := Classical.decEq _
  D := D₂
  init := ⟨res κ T (start R M), by
    rw [← ENNReal.ofReal_eq_one, ← nsq_eq_ofReal, nsq_res (raw_start.mono T.zero_le), nsq_start]⟩

noncomputable def Mixed.smid (m : Mixed R M R₂ D₂) (L : Log Q R) :
    Query R₂ (Reg.withList R κ T D₂) where
  at' b := m.rgt b.1
  σ H := Equiv.prodCongrLeft fun s => (m.q H).σ (view L s.db).total
  dom b := m.dom b.1
  reads _ _ _ h := Prod.ext (m.reads _ _ _ _ h) rfl
  keeps _ _ := m.keeps _ _ _

open Classical in
theorem nsq_smeas (g : Part R → β) (L : Log Q R) (ψ : Vec (SBas R κ T)) :
    ∑ i : (Finset.univ.image fun db : Db R M => g (view L db)),
      nsq (proj (fun b => g (view L b.2.db) = i.1) ψ) = nsq ψ := by
  simp only [nsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single ⟨g (view L b.2.db), by simp⟩]
  · simp [proj]
  · intro i _ hi
    have : g (view L b.2.db) ≠ i.1 := fun e => hi (Subtype.ext e.symm)
    simp [proj, this]
  · simp

variable (κ T) in
open Classical in
/-- Each operation as an instrument on `W × SDb T`, or one query. -/
noncomputable def COp.runS : ∀ o : COp β R R₂ M D₂, Prog R₂ (Reg.withList R κ T D₂) Y RY (COpR o)
  | .act I => perform (fun j => sonW (I.K j))
      (iso_of_res fun ψ h => ⟨fun _ => ⟨rfl, h.onW _⟩, nsq_onW I ψ⟩)
  | .swap L m => perform (fun _ => sswap (target L m.any))
      (iso_of_res fun ψ h => ⟨fun _ => ⟨sswap_res _ ψ, h.gswap _⟩, by simp [nsq_gswap]⟩)
  | .ctrl L m => perform (fun _ => sctrl L m.any)
      (iso_of_res (A' := fun _ => Quantum.ctrl L m.any) fun ψ h =>
        ⟨fun _ => ⟨rfl, h.ctrl _ _⟩, by simp [nsq_ctrl]⟩)
  | .oracle L m => Comp.ask (Q := Op R₂ _ ⊕ Y) (R := SumR OpR RY) (.inl (.query (m.smid L)))
  | .read x => perform (fun o => stake x o ∘ₗ sswap fun _ => some x)
      (iso_of_res (A' := fun o ψ => takeO x o (gswap T (fun _ => some x) ψ)) fun ψ h =>
        ⟨fun o => ⟨by rw [LinearMap.comp_apply, sswap_res, stake_res (h.gswap _)],
          (h.gswap _).takeO x o⟩, by rw [nsq_takeO, nsq_gswap]⟩)
  | .meas g L => Subtype.val <$> perform
      (fun i : (Finset.univ.image fun db : Db R M => g (view L db)) =>
        proj fun b => g (view L b.2.db) = i.1)
      (nsq_smeas g L)

variable (κ T) in
/-- The quantum program on lists. -/
noncomputable def CProg.runS (c : CProg β R R₂ M D₂ Y RY α) :
    Prog R₂ (Reg.withList R κ T D₂) Y RY α :=
  c.subst fun
    | .inl o => o.runS κ T
    | .inr y => Comp.ask (Q := Op R₂ _ ⊕ Y) (R := SumR OpR RY) (.inr y)

end Sylvanite.Quantum
