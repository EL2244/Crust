import SelfTarget.Plant
import SelfTarget.Ideal
import SelfTarget.Real
/-! For an injection, the reduction wins if the solver wins on a key that came from a slot. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT)
open MM (univ card)
open Fields (Fq)
variable {J : Type} [MM.FinT J] [Nonempty J]
theorem flag_mass {P : Plan J} : (flagLaw P).mass = 1 := by
  unfold flagLaw Dist.mass
  rw [Dist.E_map]
  exact Dist.mass_unif (List.ne_nil_of_mem (MM.mem_univ (slot₀ J)))
theorem size_nonneg {F : Rat} (h : (card (Slot J) : Rat) ≤ F * card Key) : 0 ≤ F := by
  have a : (0 : Rat) < card Key := Rat.natCast_pos.2 MM.card_pos
  have b : (0 : Rat) ≤ card (Slot J) := Rat.natCast_nonneg
  generalize (card Key : Rat) = x at *
  generalize (card (Slot J) : Rat) = y at *
  refine Rat.not_lt.1 fun z => ?_
  have := Rat.mul_pos (a := -F) (by grind) a
  grind
section
variable {X K α : Type} [i : DecidableEq K] (hot : K → Option Pt) (P : Plan J)
theorem step_pv' (T : Prog K Y α) : Large fun zs => ∀ (γ : Pt → Ball) (g : α → Rat),
    pv γ (fun r => g r.1) (T.via (step hot P) []) = (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => pv (tableOf hot P γ a) g T := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  exact step_pv hot P T
theorem compile_ev' (key : X → K) (R : Reg X Y) (T : QP R X Y α) : Large fun zs => ∀ (γ : Pt → Ball) (g : α → Rat),
    ((fill (univ (Aux J)) (R.pts.map key) []).E fun τ => ev γ g (compile hot key R P T τ) (reg hot key R).v0) =
      (tabs (univ (Aux J)) (aux₀ J) zs).E fun a => ev (fun p => tableOf hot P γ a (key p)) g T R.v0 := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  exact compile_ev hot P key R T
end
variable {X : Type} {ζ : Nat} (hζ : 1 ≤ ζ) (A : Wide) {P : Plan J} (hι : Inverse P.ι P.inv)
  {F : Rat} (hF : (card (Slot J) : Rat) ≤ F * card Key)
include hζ hι hF

theorem core {K : Type} [DecidableEq K] {hot : K → Option Pt} (hh : ∀ κ κ' g, hot κ = some g → hot κ' = some g → κ = κ') (sel : Sol → K)
    (hs : ∀ x : Sol, (∀ i j, 0 ≤ x.w1 i j ∧ x.w1 i j < 16) → hot (sel x) = some (point x.μ x.w1)) (U : Prog K Y Sol) :
    Large fun zs => ∀ gs : List Pt, gs.Nodup → (∀ g ∈ zs.filterMap hot, g ∈ gs) →
      ((tabs (univ Y) (fun _ => 0) zs).E fun h => pv h (fun x => ind (decide (Fills (P.table (cut (h (sel x)))) ∧
        Good ζ (left A) (right A) (chal (P.table (cut (h (sel x))))) x))) U) ≤
      F * (tabs (univ Ball) first gs).E fun γ => (tabs (univ (Aux J)) (aux₀ J) zs).E fun a =>
        pv (tableOf hot P γ a) (fun x => ind (decide (Good ζ (left A) (right A) (γ (point x.μ x.w1)).poly x))) U := by
  have _ := hζ
  obtain rfl : ‹DecidableEq K› = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  generalize hw : (fun (x : Sol) (y : Y) => decide (Fills (P.table (cut y)) ∧
    Good ζ (left A) (right A) (chal (P.table (cut y))) x)) = w
  have hw' : ∀ x y, decide (Fills (P.table (cut y)) ∧ Good ζ (left A) (right A) (chal (P.table (cut y))) x) = w x y :=
    fun x y => congrFun (congrFun hw x) y
  simp only [hw']
  refine (pcov_large fullY (U.bind fun x => .ask (sel x) fun _ => .ret ())).imp fun zs n c gs ng hg => ?_
  have f0 := size_nonneg hF
  have key := plant_law hι hh n ng (fun κ m g e => hg g (List.mem_filterMap.2 ⟨κ, m, e⟩))
    (fun h f => pv h (fun x => ind (w x (h (sel x))) * ind (f (sel x))) U) fun h h' f f' e =>
      pv_loc sel c (fun κ m => (e κ m).1) fun x m => by
        rw [← (e _ m).1]
        cases z : w x (h (sel x)) with
        | false => simp only [ind_false, Rat.zero_mul]
        | true => rw [(e _ m).2 (by rw [hs x (of_decide_eq_true ((hw' ..).trans z)).2.1]; rfl)]
  refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_left (a := (tabs (univ Ball) first gs).E fun γ => (tabs (univ (Aux J)) (aux₀ J) zs).E fun a =>
    pv (tableOf hot P γ a) (fun x => ind (w x (tableOf hot P γ a (sel x))) * ind (flagOf hot P γ a (sel x))) U) ?_ f0)
  · rw [key, ← Dist.E_mul_left]
    refine Dist.E_mono _ fun h => ?_
    rw [pv_E, ← pv_mul]
    refine Rat.le_trans (pv_mono h (g' := fun x => F * (ind (w x (h (sel x))) * (flagLaw P).Pr id)) (fun x => ?_) U)
      (le_of_eq' (pv_loc sel c (fun _ _ => rfl) fun x m => by rw [Dist.E_mul_left, marginal flag_mass false n m ind]; rfl))
    have := flag_mean hι hF
    cases w x (h (sel x))
    · simp only [ind_false, Rat.zero_mul, Rat.mul_zero]; exact Rat.le_refl
    · simp only [ind_true, Rat.one_mul]; exact this
  · refine Dist.E_mono _ fun γ => Dist.E_mono _ fun a => pv_mono _ (fun x => ?_) U
    cases z : w x (tableOf hot P γ a (sel x)) with
    | false => simp only [ind_false, Rat.zero_mul]; exact ind_nonneg _
    | true =>
      cases z' : flagOf hot P γ a (sel x) with
      | false => simp only [ind_false, Rat.mul_zero]; exact ind_nonneg _
      | true =>
        obtain ⟨h1, h2⟩ := of_decide_eq_true ((hw' ..).trans z)
        have e := hs x h2.1
        have t : tableOf hot P γ a (sel x) = P.answer (γ (point x.μ x.w1)).1 (a (sel x)) := by
          unfold tableOf value; rw [e]; rfl
        unfold flagOf at z'
        rw [e] at z'
        have b := back_spec hι (c := γ (point x.μ x.w1)) z'
        rw [t] at h1 h2
        unfold Plan.table at h1 h2
        rw [b] at h1 h2
        rw [replant_chal ((replant_fills ..).1 h1)] at h2
        rw [decide_eq_true h2]
        simp only [ind_true, Rat.one_mul]; exact Rat.le_refl

theorem simC (T : Prog Bytes Y Sol) :
    pay T (fun x y => ind (decide (Fills (P.table (cut y)) ∧ Good ζ (left A) (right A) (chal (P.table (cut y))) x))) ≤
      F * wins ζ A ((T.via (step parse P) []).bind fun r => finish r.1) := by
  obtain ⟨zs, -, ⟨a, b⟩, c⟩ := (((pay_pv T _).and (step_pv' parse P T)).and
    (core hζ A hι hF (hot := parse) (fun _ _ _ => parse_inj) input (fun _ => parse_input) T)).some
  obtain ⟨gs, n, d, e⟩ := ((wins_pv hζ A ((T.via (step parse P) []).map (·.1))).and (Large.holds (zs.filterMap parse))).some
  rw [a]
  refine Rat.le_trans (c gs n e) (Rat.mul_le_mul_of_nonneg_left ?_ (size_nonneg hF))
  unfold Prog.map at d
  rw [prog_bind_assoc] at d
  refine Rat.le_trans (le_of_eq' (Dist.E_congr _ fun γ => ?_)) d
  rw [← b, Br.pv_bind']; rfl
theorem simQ {R : Reg X Y} (inH : X → Option Bytes) (T : QP R X Y Sol) :
    pay (((T.den id).via (spare inH) []).map (·.1))
        (fun x y => ind (decide (Fills (P.table (cut y)) ∧ Good ζ (left A) (right A) (chal (P.table (cut y))) x))) ≤
      F * (fill (univ (Aux J)) (R.pts.map (keyOf inH)) []).E fun τ =>
        wins ζ A (((compile hotOf (keyOf inH) R P T τ).bind fun x => .ofProg (finish x)).den id) := by
  have hl (x : Bytes) : hotOf (.inl x : Bytes ⊕ X) = parse x := Sum.elim_inl parse (fun _ => none) x
  have hh : ∀ (κ κ' : Bytes ⊕ X) g, hotOf κ = some g → hotOf κ' = some g → κ = κ' := fun κ κ' g h h' => by
    rcases κ with x | x <;> rcases κ' with x' | x'
    · exact congrArg _ (parse_inj (hl x ▸ h) (hl x' ▸ h'))
    · cases h'
    · cases h
    · cases h
  obtain ⟨zs, -, ⟨a, b⟩, c⟩ := (((pay_ev inH T _).and (compile_ev' hotOf P (keyOf inH) R T)).and
    (core hζ A hι hF hh (fun x => .inl (input x)) (fun _ h => (hl _).trans (parse_input h)) ((T.den id).mapQ (keyOf inH)))).some
  generalize fill (univ (Aux J)) (R.pts.map (keyOf inH)) [] = D at b ⊢
  obtain ⟨gs, n, d, e⟩ := ((Large.all (D.atoms.map (·.1)) fun τ => wins_ev hζ A (compile hotOf (keyOf inH) R P T τ)).and
    (Large.holds (zs.filterMap hotOf))).some
  rw [a]
  have c' := c gs n e
  simp only [pv_mapQ, pv_den] at c'
  refine Rat.le_trans c' (Rat.mul_le_mul_of_nonneg_left ?_ (size_nonneg hF))
  refine Rat.le_trans (le_of_eq' ?_) (Dist.E_mono_supp fun τ ⟨w, hw, _⟩ => d τ (List.mem_map.2 ⟨(τ, w), hw, rfl⟩))
  rw [Dist.E_comm D]
  exact Dist.E_congr _ fun γ => (b γ _).symm
end Threshold.Target
