import Model.LF.LinkC
/-! The rounding of a batch against that of the functionality with phases. -/
namespace E2E.PF2.Bk
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.LF

theorem prod_same {J α β γ : Type} [DecidableEq J] {k : J → Dist α} {k' : J → Dist β} (e : J → α) (e' : J → β) (φ : J → α → γ) (ψ : J → β → γ)
    (z : J → γ) (u : List J) (h : ∀ j ∈ u, ∀ G : γ → Rat, (k j).E (fun a => G (φ j a)) = (k' j).E fun b => G (ψ j b)) (G : (J → γ) → Rat) :
    (prodF k e u).E (fun c => G fun j => if j ∈ u then φ j (c j) else z j) = (prodF k' e' u).E fun c => G fun j => if j ∈ u then ψ j (c j) else z j := by
  induction u generalizing G with
  | nil => simp only [prodF, E_pure, List.not_mem_nil, if_false]
  | cons j u ih =>
    have s : ∀ {δ : Type} (χ : J → δ → γ) (c : J → δ) (x : δ), (fun i => if i ∈ j :: u then χ i (setAt c j x i) else z i) =
        setAt (fun i => if i ∈ u then χ i (c i) else z i) j (χ j x) := fun χ c x => funext fun i => by
      by_cases a : i = j
      · subst a; simp [setAt]
      · simp [setAt, a]
    simp only [prodF, E_bind, E_map, s]
    refine (E_congr _ fun x => ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) fun c => G (setAt c j (φ j x))).trans ?_
    rw [E_comm, E_comm (k' j)]
    exact E_congr _ fun c => h j List.mem_cons_self fun y => G (setAt _ j y)
def dt0 : Dt := fun _ => (fun _ => 0, fun _ => 0)
attribute [local irreducible] List.range prodF dtLaw Lighter.Row.rounded in
theorem round_le (f : Nat) (x xa : Nat → Nat → Int) {F : (Nat → Dt) → Rat} {G : (Nat → Nat → Int) → Rat} (g0 : ∀ y, 0 ≤ G y)
    (h : ∀ dt y, (∀ a, a < 32 → ∀ m, m < 3840 → y a m % 8380417 = lifted f (fun m => x a m - xa a m) (dt a) m % 8380417) → F dt ≤ G y) :
    (draws (dtLaw f) dt0 32).E F ≤ (prodF (fun a => rowL.rounded f (x a) (xa a)) (fun _ _ => 0) (List.range 32)).E G := by
  unfold draws
  refine couple _ _ (prod_same _ _ (fun a d n => if n < 3840 then lifted f (fun m => x a m - xa a m) d n else 0) (fun _ y n => y n % 8380417)
    (fun _ _ => 0) (List.range 32) fun a _ => lifted_law f (x a) (xa a)) g0 fun dt y e => h dt y fun a ha m hm => ?_
  have := congrFun (congrFun e a) m
  simp only [List.mem_range.2 ha, if_true, hm] at this
  rw [this, Int.emod_emod]

end E2E.PF2.Bk
