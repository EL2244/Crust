import Model.QM.Fam
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false
variable {X Y : Type} [DecidableEq X] {R : Reg X Y}

def pickH (pass : Y → Bool) (g : X → Y) : List X → Option Y
  | [] => none
  | x :: l => if pass (g x) then some (g x) else pickH pass g l
theorem pv_pick (pass : Y → Bool) (g : X → Y) (F : Option Y → Rat) (l : List X) : pv g F (pickProg pass l) = F (pickH pass g l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [pickProg, pv, pickH]
    split
    · rfl
    · exact ih
theorem pickH_congr (pass : Y → Bool) {g g' : X → Y} {l : List X} (h : ∀ x ∈ l, g x = g' x) : pickH pass g l = pickH pass g' l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [pickH]; rw [h x (by simp), ih fun z hz => h z (by simp [hz])]

structure Quad (η : Rat) (V : (X → Y) → Option Y → R.V → Rat) : Prop where
  near : ∀ g o v w, V g o v ≤ (1 + η) * V g o w + (1 + η⁻¹) * R.nrm (fun b => v b - w b)
  le : ∀ g o v, V g o v ≤ R.nrm v
  nn : ∀ g o v, 0 ≤ V g o v
  zero : ∀ g o, V g o (fun _ => 0) = 0

def Pd (uY : List Y) (pass : Y → Bool) (V : (X → Y) → Option Y → R.V → Rat) : List X → List X → (X → Y) → R.V → Rat
  | [], _, g, v => V g none v
  | x :: l, done, g, v => if x ∈ done then Pd uY pass V l done g v else
      (unif uY).E fun y => if pass y then V (setAt g x y) (some y) v else Pd uY pass V l (x :: done) (setAt g x y) v

theorem Pl_eq (uY : List Y) (pass : Y → Bool) (V : (X → Y) → Option Y → R.V → Rat) (g : X → Y) (v : R.V) (l : List X)
    (loc : Table X Y) (done : List X) (hd : ∀ x, x ∈ done ↔ look loc x ≠ none)
    (hloc : ∀ x y, look loc x = some y → pass y = false) :
    ((pickProg pass l).run (lazy uY) loc).E (fun r => V (over r.2 g) r.1 v) = Pd uY pass V l done (over loc g) v := by
  induction l generalizing loc done with
  | nil => simp only [pickProg, run, E_pure, Pd]
  | cons x l ih =>
    simp only [pickProg, run, E_bind, Pd]
    cases hx : look loc x with
    | some y =>
      rw [E_lazy_some hx, if_pos ((hd x).2 (by rw [hx]; exact Option.some_ne_none y))]
      simp only [hloc x y hx]
      exact ih loc done hd hloc
    | none =>
      rw [E_lazy_none hx, if_neg (fun h => (hd x).1 h hx)]
      refine E_congr _ fun y => ?_
      show ((if pass y then Prog.ret (some y) else pickProg pass l).run (lazy uY) ((x, y) :: loc)).E _ = _
      by_cases hy : pass y = true
      · rw [if_pos hy, if_pos hy]
        simp only [run, E_pure, over_cons]
      · rw [if_neg hy, if_neg hy, ← over_cons]
        refine ih _ _ (fun z => ?_) (fun z y' hz => ?_)
        · by_cases e : x = z
          · subst e; simp [look]
          · simp only [look, e, if_false, List.mem_cons]
            exact ⟨fun h => h.elim (fun h => absurd h.symm e) (hd z).1, fun h => Or.inr ((hd z).2 h)⟩
        · by_cases e : x = z
          · simp only [look, e, if_true, Option.some.injEq] at hz
            rw [← hz]; exact Bool.eq_false_iff.2 hy
          · simp only [look, e, if_false] at hz; exact hloc z y' hz

theorem Pd_zero (uY : List Y) (pass : Y → Bool) {V : (X → Y) → Option Y → R.V → Rat} (h0 : ∀ g o, V g o (fun _ => 0) = 0)
    (l done : List X) (g : X → Y) : Pd uY pass V l done g (fun _ => 0) = 0 := by
  induction l generalizing done g with
  | nil => exact h0 g none
  | cons x l ih =>
    simp only [Pd]
    split
    · exact ih done g
    · refine (E_congr _ fun y => ?_).trans (E_zero _)
      split
      · exact h0 _ _
      · exact ih _ _

theorem pk_ar1 {η q q' n d c : Rat} (hη : 0 < η) (h : q ≤ (1 + η) * q' + c * d) (hq : q' ≤ n) : q ≤ q' + η * n + c * d := by
  have := Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt hη)
  grind
theorem pk_ar2 {a p k η N N' c D S S' T : Rat} (h1 : a ≤ p + (k * η * N' + c * S') + η * N + c * D) (hN : N' ≤ N) (hS : S' ≤ S)
    (hT : D + S ≤ T) (hk : 0 ≤ k * η) (hc : 0 ≤ c) : a ≤ p + ((k + 1) * η * N + c * T) := by
  have a1 := Rat.mul_le_mul_of_nonneg_left hN hk
  have a2 := Rat.mul_le_mul_of_nonneg_left hS hc
  have a3 := Rat.mul_le_mul_of_nonneg_left hT hc
  grind
theorem pk_ar3 {a p k η N c S T : Rat} (h1 : a ≤ p + (k * η * N + c * S)) (hS : S ≤ T) (hN : 0 ≤ η * N) (hc : 0 ≤ c) :
    a ≤ p + ((k + 1) * η * N + c * T) := by
  have a2 := Rat.mul_le_mul_of_nonneg_left hS hc
  grind
theorem pk_ar4 {a a' b p x u w : Rat} (h1 : a ≤ a' + b + u + w) (h2 : b ≤ p + x) : a ≤ a' + p + x + u + w := by grind

section step
variable {uY : List Y} (hY : Full uY) {zs : List X} (hn : zs.Nodup) (pass : Y → Bool) (τ : Table X Y) {x : X} (hx : x ∈ zs)
def rest (pass : Y → Bool) (τ : Table X Y) (x : X) (Ψ : Fam R) (y : Y) : Fam R :=
  fun h => if pass (over τ h x) then fun _ => 0 else Ψ (setAt h x y)
include hY hn hx
theorem rest_N (Ψ : Fam R) : (unif uY).E (fun y => Nf uY zs (rest pass τ x Ψ y)) ≤ Nf uY zs Ψ := by
  unfold Nf
  rw [E_comm, tabs_resample hY R.y0 hn hx fun h => R.nrm (Ψ h)]
  refine E_mono _ fun h => E_mono _ fun y => ?_
  unfold rest
  split
  · rw [Reg.nrm_zero]; exact R.nrm_nonneg _
  · exact Rat.le_refl
theorem rest_D (Ψ : Fam R) {z : X} (hz : z ≠ x) : (unif uY).E (fun y => Dx uY zs z (rest pass τ x Ψ y)) ≤ Dx uY zs z Ψ := by
  unfold Dx
  rw [E_comm, tabs_resample hY R.y0 hn hx fun h => (unif uY).E fun y => R.nrm fun b => Ψ h b - Ψ (setAt h z y) b]
  refine E_mono _ fun h => E_mono _ fun y => E_mono _ fun y' => ?_
  unfold rest
  rw [over_set_ne τ h y' (Ne.symm hz)]
  split
  · have e : (fun _ : R.B => (0 : Rat) - 0) = fun _ => 0 := funext fun _ => by grind
    rw [e, Reg.nrm_zero]; exact R.nrm_nonneg _
  · rw [setAt_comm h hz y' y]; exact Rat.le_refl
end step

theorem pick_step {uY : List Y} (hY : Full uY) {zs : List X} (hn : zs.Nodup) {η : Rat} (hη : 0 < η) (pass : Y → Bool)
    {V : (X → Y) → Option Y → R.V → Rat} (hV : Quad η V) (τ : Table X Y) (l : List X) (hl : ∀ x ∈ l, x ∈ zs)
    (hτ : ∀ x ∈ l, look τ x = none) (done : List X) (Ψ : Fam R)
    (hz : ∀ h, ∀ x ∈ done, pass (over τ h x) = true → Ψ h = fun _ => 0) :
    (tabs uY R.y0 zs).E (fun h => V (over τ h) (pickH pass (over τ h) l) (Ψ h)) ≤
      (tabs uY R.y0 zs).E (fun h => Pd uY pass V l done (over τ h) (Ψ h)) +
      (l.length * η * Nf uY zs Ψ + (1 + η⁻¹) * lsum zs fun z => ind (decide (z ∈ l ∧ z ∉ done)) * Dx uY zs z Ψ) := by
  have η0 : 0 ≤ η := Rat.le_of_lt hη
  have c0 : 0 ≤ 1 + η⁻¹ := Rat.add_nonneg zero_le_one' (inv_nonneg' η0)
  have m1 : (unif uY).mass = 1 := mass_unif fun e => by have := hY.all R.y0; rw [e] at this; cases this
  induction l generalizing done Ψ with
  | nil =>
    have a := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := ([] : List X).length)) η0) (Nf_nonneg (uY := uY) (zs := zs) Ψ)
    have b := Rat.mul_nonneg c0 (lsum_nonneg (u := zs) fun z _ =>
      Rat.mul_nonneg (ind_nonneg (decide (z ∈ ([] : List X) ∧ z ∉ done))) (Dx_nonneg (uY := uY) (zs := zs) z Ψ))
    have s := Rat.add_nonneg a b
    show (tabs uY R.y0 zs).E (fun h => V (over τ h) none (Ψ h)) ≤ (tabs uY R.y0 zs).E (fun h => V (over τ h) none (Ψ h)) + _
    generalize (tabs uY R.y0 zs).E (fun h => V (over τ h) none (Ψ h)) = w
    generalize _ + _ * lsum zs _ = u at s ⊢
    grind
  | cons x l ih =>
    have hl' : ∀ z ∈ l, z ∈ zs := fun z h => hl z (List.mem_cons_of_mem _ h)
    have hτ' : ∀ z ∈ l, look τ z = none := fun z h => hτ z (List.mem_cons_of_mem _ h)
    have hx : x ∈ zs := hl x List.mem_cons_self
    have hτx : look τ x = none := hτ x List.mem_cons_self
    rw [List.length_cons, Rat.natCast_add]
    by_cases hd : x ∈ done
    · have e1 : (tabs uY R.y0 zs).E (fun h => V (over τ h) (pickH pass (over τ h) (x :: l)) (Ψ h)) =
          (tabs uY R.y0 zs).E (fun h => V (over τ h) (pickH pass (over τ h) l) (Ψ h)) := E_congr _ fun h => by
        by_cases hp : pass (over τ h x) = true
        · rw [hz h x hd hp, hV.zero, hV.zero]
        · simp only [pickH]; rw [if_neg hp]
      have e2 : (tabs uY R.y0 zs).E (fun h => Pd uY pass V (x :: l) done (over τ h) (Ψ h)) =
          (tabs uY R.y0 zs).E (fun h => Pd uY pass V l done (over τ h) (Ψ h)) := E_congr _ fun h => by
        simp only [Pd]; rw [if_pos hd]
      rw [e1, e2]
      refine pk_ar3 (ih hl' hτ' done Ψ hz) (lsum_le fun z _ => Rat.mul_le_mul_of_nonneg_right ?_ (Dx_nonneg z Ψ))
        (Rat.mul_nonneg η0 (Nf_nonneg Ψ)) c0
      by_cases c : z ∈ l ∧ z ∉ done
      · rw [decide_eq_true c, decide_eq_true (⟨List.mem_cons_of_mem _ c.1, c.2⟩ : z ∈ x :: l ∧ z ∉ done)]; exact Rat.le_refl
      · rw [decide_eq_false c]; exact ind_nonneg _
    · let A : Y → (X → Y) → Rat := fun y h =>
        if pass (over τ h x) then V (over τ h) (some (over τ h x)) (Ψ (setAt h x y)) else 0
      have s2 : ∀ h y, V (over τ h) (pickH pass (over τ h) (x :: l)) (Ψ (setAt h x y)) =
          A y h + V (over τ h) (pickH pass (over τ h) l) (rest pass τ x Ψ y h) := fun h y => by
        simp only [pickH, A, rest]
        by_cases hp : pass (over τ h x) = true
        · simp only [if_pos hp]; rw [hV.zero, Rat.add_zero]
        · simp only [if_neg hp]; rw [Rat.zero_add]
      have s1 : (tabs uY R.y0 zs).E (fun h => V (over τ h) (pickH pass (over τ h) (x :: l)) (Ψ h)) ≤
          (tabs uY R.y0 zs).E (fun h => (unif uY).E fun y =>
            A y h + V (over τ h) (pickH pass (over τ h) l) (rest pass τ x Ψ y h) + η * R.nrm (Ψ (setAt h x y)) +
              (1 + η⁻¹) * R.nrm fun b => Ψ h b - Ψ (setAt h x y) b) := E_mono _ fun h => by
        have e := E_const (unif uY) (V (over τ h) (pickH pass (over τ h) (x :: l)) (Ψ h))
        rw [m1, Rat.one_mul] at e
        rw [← e]
        refine E_mono _ fun y => ?_
        rw [← s2]
        exact pk_ar1 hη (hV.near _ _ _ _) (hV.le _ _ _)
      simp only [E_add, E_mul_left] at s1
      rw [← tabs_resample hY R.y0 hn hx fun h => R.nrm (Ψ h)] at s1
      have s3 : (tabs uY R.y0 zs).E (fun h => (unif uY).E fun y =>
            V (over τ h) (pickH pass (over τ h) l) (rest pass τ x Ψ y h)) ≤
          (unif uY).E fun y => (tabs uY R.y0 zs).E (fun h => Pd uY pass V l (x :: done) (over τ h) (rest pass τ x Ψ y h)) +
            (l.length * η * Nf uY zs (rest pass τ x Ψ y) +
              (1 + η⁻¹) * lsum zs fun z => ind (decide (z ∈ l ∧ z ∉ x :: done)) * Dx uY zs z (rest pass τ x Ψ y)) := by
        rw [E_comm]
        refine E_mono _ fun y => ih hl' hτ' (x :: done) _ fun h z hzd hp => ?_
        unfold rest
        rcases List.mem_cons.1 hzd with e | e
        · rw [if_pos (e ▸ hp)]
        · split
          · rfl
          · have ne : z ≠ x := fun e' => hd (e' ▸ e)
            exact hz _ z e (by rw [over_set_ne τ h y ne]; exact hp)
      simp only [E_add, E_mul_left] at s3
      have s5 : (unif uY).E (fun y => lsum zs fun z => ind (decide (z ∈ l ∧ z ∉ x :: done)) * Dx uY zs z (rest pass τ x Ψ y)) ≤
          lsum zs fun z => ind (decide (z ∈ l ∧ z ∉ x :: done)) * Dx uY zs z Ψ := by
        rw [E_lsum]
        refine lsum_le fun z _ => ?_
        rw [E_mul_left]
        by_cases c : z ∈ l ∧ z ∉ x :: done
        · exact Rat.mul_le_mul_of_nonneg_left (rest_D hY hn pass τ hx Ψ fun e => c.2 (e ▸ List.mem_cons_self)) (ind_nonneg _)
        · rw [decide_eq_false c, ind_false, Rat.zero_mul, Rat.zero_mul]; exact Rat.le_refl
      have s6 : (tabs uY R.y0 zs).E (fun h => (unif uY).E fun y => A y h) +
          (unif uY).E (fun y => (tabs uY R.y0 zs).E fun h => Pd uY pass V l (x :: done) (over τ h) (rest pass τ x Ψ y h)) =
          (tabs uY R.y0 zs).E (fun h => Pd uY pass V (x :: l) done (over τ h) (Ψ h)) := by
        let G : (X → Y) → (X → Y) → Rat := fun h1 h2 =>
          if pass (over τ h2 x) then V (over τ h2) (some (over τ h2 x)) (Ψ h1) else Pd uY pass V l (x :: done) (over τ h2) (Ψ h1)
        have r : (tabs uY R.y0 zs).E (fun h => Pd uY pass V (x :: l) done (over τ h) (Ψ h)) =
            (tabs uY R.y0 zs).E fun h => (unif uY).E fun y => G h (setAt h x y) := E_congr _ fun h => by
          simp only [Pd]; rw [if_neg hd]
          refine E_congr _ fun y => ?_
          simp only [G]; rw [over_set τ h y hτx, setAt_self]
        rw [r, tabs_swap hY R.y0 hn hx G, E_comm (unif uY), ← E_add]
        refine E_congr _ fun h => ?_
        rw [← E_add]
        refine E_congr _ fun y => ?_
        simp only [A, G, rest]
        by_cases hp : pass (over τ h x) = true
        · simp only [if_pos hp]; rw [Pd_zero uY pass hV.zero, Rat.add_zero]
        · simp only [if_neg hp]; rw [Rat.zero_add]
      have s7 : Dx uY zs x Ψ + lsum zs (fun z => ind (decide (z ∈ l ∧ z ∉ x :: done)) * Dx uY zs z Ψ) ≤
          lsum zs fun z => ind (decide (z ∈ x :: l ∧ z ∉ done)) * Dx uY zs z Ψ := by
        rw [← lsum_ite_eq hn hx fun z => Dx uY zs z Ψ, ← lsum_add]
        refine lsum_le fun z _ => ?_
        by_cases e : x = z
        · subst e
          rw [if_pos rfl, decide_eq_false (fun c : x ∈ l ∧ x ∉ x :: done => c.2 List.mem_cons_self),
            decide_eq_true (⟨List.mem_cons_self, hd⟩ : x ∈ x :: l ∧ x ∉ done), ind_false, ind_true, Rat.zero_mul, Rat.add_zero,
            Rat.one_mul]
          exact Rat.le_refl
        · rw [if_neg e, Rat.zero_add]
          refine Rat.mul_le_mul_of_nonneg_right ?_ (Dx_nonneg z Ψ)
          by_cases c : z ∈ l ∧ z ∉ x :: done
          · rw [decide_eq_true c, decide_eq_true (⟨List.mem_cons_of_mem _ c.1, fun h => c.2 (List.mem_cons_of_mem _ h)⟩ :
              z ∈ x :: l ∧ z ∉ done)]
            exact Rat.le_refl
          · rw [decide_eq_false c]; exact ind_nonneg _
      rw [← s6]
      exact pk_ar2 (pk_ar4 s1 s3) (rest_N hY hn pass τ hx Ψ) s5 s7 (Rat.mul_nonneg Rat.natCast_nonneg η0) c0

theorem pick_fam {uY : List Y} (hY : Full uY) {zs : List X} (hn : zs.Nodup) {η : Rat} (hη : 0 < η) (pass : Y → Bool)
    {V : (X → Y) → Option Y → R.V → Rat} (hV : Quad η V) (τ : Table X Y) (l : List X) (hl : ∀ x ∈ l, x ∈ zs)
    (hτ : ∀ x ∈ l, look τ x = none) (Ψ : Fam R) :
    (tabs uY R.y0 zs).E (fun h => V (over τ h) (pickH pass (over τ h) l) (Ψ h)) ≤
      (tabs uY R.y0 zs).E (fun h => ((pickProg pass l).run (lazy uY) []).E fun r => V (over r.2 (over τ h)) r.1 (Ψ h)) +
      (l.length * η * Nf uY zs Ψ + (1 + η⁻¹) * lsum zs fun z => ind (decide (z ∈ l)) * Dx uY zs z Ψ) := by
  have h := pick_step hY hn hη pass hV τ l hl hτ [] Ψ (fun _ _ hx => nomatch hx)
  have e1 : (tabs uY R.y0 zs).E (fun h => ((pickProg pass l).run (lazy uY) []).E fun r => V (over r.2 (over τ h)) r.1 (Ψ h)) =
      (tabs uY R.y0 zs).E (fun h => Pd uY pass V l [] (over τ h) (Ψ h)) := E_congr _ fun h => by
    rw [Pl_eq uY pass V (over τ h) (Ψ h) l [] [] (fun x => by simp [look]) (fun x y hx => by simp [look] at hx), over_nil]
  have e2 : lsum zs (fun z => ind (decide (z ∈ l)) * Dx uY zs z Ψ) =
      lsum zs fun z => ind (decide (z ∈ l ∧ z ∉ ([] : List X))) * Dx uY zs z Ψ := lsum_congr fun z _ => by simp
  rw [e1, e2]; exact h

end Skel.Q
