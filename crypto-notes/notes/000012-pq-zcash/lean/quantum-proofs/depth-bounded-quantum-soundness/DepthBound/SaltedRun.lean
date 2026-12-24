import DepthBound.Attacks
import DepthBound.SaltedGame
/-! The proof of two symbols over u + 1 salt positions, and a run of the salted game in which a salt is drawn and used. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Y Dg C : Type} [Fintype Y] [AddCommGroup Y] (u : ℕ)
abbrev SPos := Option Bool ⊕ Fin (u + 1)
/-- An input: a position, slots for two leaves and for the chain, a symbol, and the point of attachment. -/
structure SIn (u : ℕ) (Dg Y : Type) where
  pos : SPos u
  slot : Option Bool → Dg
  dat : Y
  att : Fin (u + 1)
instance [Fintype Dg] : Fintype (SIn u Dg Y) := Fintype.ofEquiv _ (proxy_equiv% (SIn u Dg Y))
def twoS (dig : Y → Dg) : Format (SPos u) (SIn u Dg Y) Y Dg Y (u + 2) 0 where
  root := .inl none
  par b := b.elim (fun _ => .inl none) fun i : Fin (u + 1) => if k : (i : ℕ) + 1 < u + 1 then .inr ⟨i + 1, k⟩ else .inl none
  cls b := b.elim (fun o => if o = none then Fin.last _ else 0) Fin.castSucc
  cls_lt := by
    rintro (o | i) k
    · have : o ≠ none := fun e => k (by rw [e])
      simp [this, Fin.lt_def]
    · by_cases c : (i : ℕ) + 1 < u + 1
      · simp only [Sum.elim_inr, dif_pos c]; simp [Fin.lt_def]
      · simp only [Sum.elim_inr, dif_neg c]; simp
  chain := univ.filter fun b => ∀ c, b ≠ .inl (some c)
  chain_up := by
    rintro (o | i) - -
    · simp
    · by_cases c : (i : ℕ) + 1 < u + 1
      · simp only [Sum.elim_inr, dif_pos c]; simp
      · simp only [Sum.elim_inr, dif_neg c]; simp
  e _ := .inl none
  e_chain _ := by simp
  e_lt r r' k := absurd k (by omega)
  e_last := rfl
  stmt := {.inl (some false)}
  pos x := x.pos
  slot x b := b.elim x.slot fun i => if x.pos = .inl none ∧ i ≠ Fin.last u then dig 0 else x.slot none
  dat x := x.dat
  blank := 0
  dig := dig
def saltPos (i : ℕ) : SPos u := if k : 1 ≤ i ∧ i ≤ u + 1 then .inr ⟨i - 1, by omega⟩ else .inl none
theorem saltPos_succ (i : Fin (u + 1)) : saltPos u (i + 1) = .inr i := dif_pos (by have := i.2; omega)
/-- The symbol at a salt position is its salt field. -/
def twoSalting (dig : Y → Dg) : Salting (twoS u dig) Y where
  u := u + 1
  c := saltPos u
  att x := x.att + 1
  fld x := x.dat
  c_chain i a b := by simp [saltPos, a, b, twoS]
  c_par i a b := by
    simp only [saltPos, a, b, and_self, dif_pos, twoS, Sum.elim_inr]
    refine ⟨by simp, ?_⟩
    by_cases c : i < u + 1
    · rw [dif_pos (by omega), dif_pos (by omega)]; congr 2; omega
    · rw [dif_neg (by omega), dif_neg (by omega)]
  c_top := by rw [saltPos, dif_neg (by omega)]; exact .refl
  att_mem x := by have := x.att.2; omega
def twoSIop (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) : Iop (twoS u dig) Unit Y :=
  guess (fun ξ => rel (ξ ⟨.inl (some false), mem_singleton_self _⟩)) (.inl (some true)) (fun _ => .inl (some true)) t t
theorem twoSIop_errors (dig : Y → Dg) (rel : Y → Y → Prop) {t : Y → C} {ε : ℝ}
    (fl : ∀ c, ((univ.filter fun y => t y = c).card : ℝ) ≤ ε * Fintype.card Y) : (twoSIop u dig rel t).RoundErrors ε :=
  guess_errors _ _ (fun _ => .single ⟨by simp [twoS], rfl⟩) _ fl

variable [Fintype Dg] (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C) (s v : Y)
def low (ρ : Y) : Fin 3 → SIn u Dg Y :=
  ![⟨.inl (some false), fun _ => dig 0, s, 0⟩, ⟨.inl (some true), fun _ => dig 0, v, 0⟩, ⟨.inr 0, fun _ => dig 0, ρ, 0⟩]
def high (a : Fin 3 → Y) : SIn u Dg Y :=
  ⟨.inl none, fun o => o.elim (dig (a 2)) fun c => if c then dig (a 1) else dig (a 0), 0, 0⟩
abbrev Mem (Y : Type) := Y × (Fin 3 → Y) × (Fin 3 → Y)
/-- The record that attaches at the first salt position, whose field is the salt m.1. -/
def proofS (m : Mem Y) : Record (SPos u) (SIn u Dg Y) Y Unit where
  I := {.inl none, .inl (some false), .inl (some true), .inr 0}
  x b := b.elim (fun o => o.elim (high u dig m.2.1) fun c => low u dig s v m.1 (if c then 1 else 0))
    fun _ => low u dig s v m.1 2
  y b := b.elim (fun o => o.elim (m.2.2 0) fun c => m.2.1 (if c then 1 else 0)) fun _ => m.2.1 2
  last := ()

theorem proofS_acc (m : Mem Y) (k : rel s v ∨ t (m.2.2 0) = t v) :
    (twoSalting u dig).Accepting (twoSIop u dig rel t) (proofS u dig s v m) := by
  have top : (twoSalting u dig).c ((twoSalting u dig).u + 1) = .inl none := dif_neg (by simp [twoSalting])
  have one : (twoSalting u dig).c 1 = .inr 0 := saltPos_succ u 0
  have lst : (twoSalting u dig).c (twoSalting u dig).u = .inr (Fin.last u) := dif_pos (by simp [twoSalting])
  refine ⟨?_, by simp [twoS, proofS], ?_, ?_, fun f e => ?_⟩
  · rintro (o | i) a b
    · cases o with
      | none => simp [proofS]
      | some c => simp [twoS] at a
    · by_cases z : i = 0
      · simp [proofS, z]
      · have := i.2
        have : (i : ℕ) ≠ 0 := fun e => z (Fin.ext e)
        refine absurd ?_ (b (i + 1) (by rw [top]; show 0 + 1 < _; omega) (by show _ ≤ u + 1; omega))
        exact (saltPos_succ u i).symm
  · simp only [proofS, mem_insert, mem_singleton]
    rintro _ (rfl | rfl | rfl | rfl) <;> rfl
  · intro b hb ne
    refine ⟨.inl none, by simp [proofS], ?_⟩
    simp only [proofS, mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact absurd rfl ne
    · exact Or.inl ⟨⟨ne, rfl, rfl⟩, by simp [lst]⟩
    · exact Or.inl ⟨⟨ne, rfl, rfl⟩, by simp [lst]⟩
    · exact Or.inr ⟨top.symm, one.symm, by rw [lst]; exact if_neg (by simp)⟩
  · have e0 : f (.inl (some false)) = s := e _ (by simp [proofS])
    have e1 : f (.inl (some true)) = v := e _ (by simp [proofS])
    simpa [twoSIop, guess, proofS, twoS, e0, e1] using k
theorem proofS_under (m : Mem Y) : (twoSalting u dig).Under (proofS u dig s v m) m.1 := by
  have one : (twoSalting u dig).c 1 = .inr 0 := saltPos_succ u 0
  exact ⟨1, le_rfl, by simp [twoSalting], by simp [one, proofS], by rw [one]; rfl⟩

/-! ### The run -/
section sup
variable {W : Type} [Fintype W] {key : W → Y} {a : Y → W}
/-- The uniform superposition of the basis states a ρ. -/
def sup (key : W → Y) (a : Y → W) (w : W) : ℂ := (1 / √(Fintype.card Y) : ℝ) * pt (a (key w)) w
theorem sup_sum (k : ∀ ρ, key (a ρ) = ρ) (E : W → Prop) {i : DecidablePred E} :
    ∑ w, (if E w then ‖sup key a w‖ ^ 2 else 0) = ((univ.filter fun ρ => E (a ρ)).card : ℝ) / Fintype.card Y := by
  have inj : Function.Injective a := Function.LeftInverse.injective k
  rw [← Finset.sum_subset (subset_univ (univ.image a)), sum_image inj.injOn, card_filter, Nat.cast_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun ρ _ => ?_
    by_cases c : E (a ρ) <;> simp [c, sup, pt, k]
  · intro w _ n
    have : w ≠ a (key w) := fun e => n (e ▸ mem_image_of_mem _ (mem_univ _))
    simp [sup, pt, this]
end sup

abbrev StS := St (Mem Y) (SIn u Dg Y) Y 3
def start (ρ : Y) : StS (Y := Y) (Dg := Dg) u := ((ρ, 0, 0), low u dig s v ρ, 0)
def lift {X : Type} (σ : Y → Equiv.Perm (St ((Fin 3 → Y) × (Fin 3 → Y)) X Y 3)) : Equiv.Perm (St (Mem Y) X Y 3) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongrRight σ).trans (Equiv.prodAssoc _ _ _).symm)
def stageS (t : ℕ) : Matrix (StS (Y := Y) (Dg := Dg) u) (StS (Y := Y) (Dg := Dg) u) ℂ :=
  if t = 0 then Matrix.of fun w' w => sup (fun w => w.1.1) (start u dig s v) w' * pt (start u dig s v 0) w
  else perm (lift fun ρ => if t = 1 then store1 (low u dig s v ρ) (fun a _ => high u dig a) else
    if t = 2 then store2 else Equiv.refl _)
theorem stageS_zero (x) (w) : (stageS u dig s v 0 *ᵥ x) w =
    sup (fun w => w.1.1) (start u dig s v) w * x (start u dig s v 0) := by
  simp [stageS, mulVec, dotProduct, pt]
theorem stageS_salt {t : ℕ} (k : t ≠ 0) {w' w} (n : stageS u dig s v t w' w ≠ 0) : w'.1.1 = w.1.1 := by
  rw [stageS, if_neg k] at n
  obtain rfl : w' = _ := by_contra fun c => n (if_neg c)
  rfl
/-- Stage 0 draws a uniform salt. The prover hashes the symbols s and v and the salt, and then the three digests. -/
def proverS : Attacker (Mem Y) (SIn u Dg Y) Y 3 where
  S := 2
  init := pt (start u dig s v 0)
  stage := stageS u dig s v
  wid _ _ := 3
  init_le := by rw [Finset.sum_eq_single (start u dig s v 0) (fun w _ k => by simp [pt, k]) (by simp)]; simp [pt]
  con t x := by
    by_cases k : t = 0
    · subst k
      have := sup_sum (key := fun w => w.1.1) (a := start u dig s v) (fun _ => rfl) (fun _ => True) (i := inferInstance)
      simp only [if_true, filter_true, card_univ] at this
      simp only [stageS_zero, norm_mul, mul_pow, ← Finset.sum_mul, this]
      rw [div_self (by exact_mod_cast Fintype.card_ne_zero), one_mul]
      exact Finset.single_le_sum (f := fun w => ‖x w‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    · rw [stageS, if_neg k]; exact perm_con _ _
  keep _ _ _ _ _ _ := rfl
def ledgerS : Ledger Prod.fst (proverS u dig s v).stage Y (Record (SPos u) (SIn u Dg Y) Y Unit) 1
    (1 / Fintype.card Y) where
  salt _ m := some (0, m.1)
  recs t m := if t = 2 then {proofS u dig s v m} else ∅
  keep_salt t w' w n _ s' k ρ := by rw [stageS_salt u dig s v (by omega) n]
  keep_recs t w' w n s' k := by
    split_ifs with c
    · replace n : stageS u dig s v t w' w ≠ 0 := n
      rw [stageS, if_neg (by omega)] at n
      obtain rfl : w' = _ := by_contra fun c => n (if_neg c)
      simp only [show t ≠ 1 by omega, show t ≠ 2 by omega, if_false]
      rfl
    · rfl
  fresh t _ ρ x := by
    by_cases k : t = 0
    · subst k
      have e := @sup_sum Y _ _ _ _ (fun w => w.1.1) (start u dig s v) fun _ => rfl
      simp only [proverS, stageS_zero, norm_mul, mul_pow, ← Finset.sum_mul]
      have one := e (fun _ => True) (i := inferInstance)
      simp only [if_true] at one
      simp only [Option.some.injEq, Prod.mk.injEq, true_and, exists_eq', filter_true]
      rw [one, sum_filter, e, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (sq_nonneg _)
      have c1 : ∀ i : DecidablePred (· = ρ), (@filter _ (· = ρ) i univ).card = 1 :=
        fun _ => card_eq_one.2 ⟨ρ, by ext; simp⟩
      have c2 : ((univ.filter fun ρ' => (start u dig s v ρ').1.1 = ρ).card : ℝ) = 1 := by exact_mod_cast c1 _
      rw [c2]; simp
    · simp [show ¬ 0 = t from Ne.symm k]

theorem proverS_final (H : SIn u Dg Y → Y) : (proverS u dig s v).final H = sup (fun w => w.1.1) fun ρ =>
    ((ρ, fun i => H (low u dig s v ρ i), fun _ => H (high u dig fun i => H (low u dig s v ρ i))),
      fun _ => high u dig fun i => H (low u dig s v ρ i), 0) := by
  have step : ∀ t (m : Y → (Fin 3 → Y) × (Fin 3 → Y)) (x : Y → Fin 3 → SIn u Dg Y) σ,
      perm (lift σ) *ᵥ (proverS u dig s v).batch H t (sup (fun w => w.1.1) fun ρ => ((ρ, m ρ), x ρ, 0)) =
      sup (fun w => w.1.1) fun ρ => lift σ ((ρ, m ρ), x ρ, fun i => H (x ρ i)) := fun t m x σ => by
    ext w
    rw [sup, ← perm_pt, ← batch_pt (proverS u dig s v) H t _ _ rfl, perm_ap, perm_ap]
    rfl
  have s0 : (proverS u dig s v).state H 0 = sup (fun w => w.1.1) (start u dig s v) := by
    ext w; exact (stageS_zero u dig s v _ w).trans (by simp [proverS, pt])
  have s1 : (proverS u dig s v).state H 1 = sup (fun w => w.1.1) fun ρ =>
      ((ρ, fun i => H (low u dig s v ρ i), 0), fun _ => high u dig fun i => H (low u dig s v ρ i), 0) := by
    rw [Attacker.state, s0]
    exact (step _ _ _ _).trans (congrArg _ (funext fun ρ => by simp [lift, store1]))
  show (proverS u dig s v).state H 2 = _
  rw [Attacker.state, s1]
  exact (step _ _ _ _).trans (congrArg _ (funext fun ρ => by simp [lift, store2]))

def logS (m : Mem Y) : Finset (SIn u Dg Y × Y) := (proofS u dig s v m).pairs
theorem proverS_logged : (proverS u dig s v).Logged (logS u dig s v) := fun H w k q hq => by
  rw [proverS_final] at k
  have e : w = _ := by_contra fun c => k (by rw [sup, pt, if_neg c, mul_zero])
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
  rw [e]
  rcases a with (_ | _ | _) | _ <;> rfl
theorem proverS_pr (k : ¬ rel s v) {ε : ℝ} (fl : ((univ.filter fun y => t y = t v).card : ℝ) = ε * Fintype.card Y) :
    real (proverS u dig s v).final (fun _ w => t (w.1.2.2 0) = t v) = ε := by
  have c : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have e : ∀ ρ, ((univ.filter fun H : SIn u Dg Y → Y => t (H (high u dig fun i => H (low u dig s v ρ i))) = t v).card : ℝ)
      = ε * Fintype.card (SIn u Dg Y → Y) := fun ρ => by
    have := fresh_card (fun H : SIn u Dg Y → Y => high u dig fun i => H (low u dig s v ρ i))
      (fun H y => congrArg _ (funext fun i => Function.update_of_ne (by fin_cases i <;> simp [low, high]) _ _))
      fun y => t y = t v
    refine mul_right_cancel₀ c.ne' ?_
    rw [mul_right_comm, ← fl]
    exact_mod_cast this
  unfold real
  simp only [proverS_final]
  rw [Finset.sum_congr rfl fun H _ => sup_sum (fun _ => rfl) _, ← Finset.sum_div]
  simp only [card_filter, Nat.cast_sum] at e ⊢
  rw [Finset.sum_comm, Finset.sum_congr rfl fun ρ _ => e ρ, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ c.ne', mul_div_cancel_right₀ _ card_fun_pos.ne']

end DepthBound
