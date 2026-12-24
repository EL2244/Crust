import Frm.AbbMain
import Frm.InvInst
namespace Frm.Inv
open Skel Skel.Dist Comp Lean.Grind Classical
variable {Pt K G G₂ In HX HY : Type} [Field K] [Mod K G] [Mod K G₂] {u : List K}

theorem unif_sub (hu : All u) (c : K) (F : K → Rat) : (unif u).E (fun μ => F (c - μ)) = (unif u).E F :=
  unif_bij hu.nodup (c - ·) (c - ·) (fun x _ => ⟨hu.mem _, by grind⟩) (fun x _ => ⟨hu.mem _, by grind⟩) F
theorem unif_mul (hu : All u) {c : K} (hc : c ≠ 0) (F : K → Rat) : (unif u).E (fun γ => F (c * γ)) = (unif u).E F :=
  unif_bij hu.nodup (c * ·) (c⁻¹ * ·) (fun x _ => ⟨hu.mem _, by grind⟩) (fun x _ => ⟨hu.mem _, by grind⟩) F
theorem E_one {α : Type} {l : List α} (h : l ≠ []) (c : Rat) : (unif l).E (fun _ => c) = c := by
  rw [E_const, mass_unif h, Rat.one_mul]
theorem nz_ne (hu : All u) : nz u ≠ [] :=
  List.ne_nil_of_mem (a := 1) (List.mem_filter.2 ⟨hu.mem _, by simpa using (Field.zero_ne_one (α := K)).symm⟩)
theorem redraw (A : Rat) (F : K → Rat) : (unif u).E (fun k => if k = 0 then A else F k) =
    (unif u).E fun k => if k = 0 then A else (unif (nz u)).E F := by
  have s : ∀ (l : List K) (F : K → Rat), lsum l (fun k => if k = 0 then A else F k) =
      lsum l (fun k => if k = 0 then A else 0) + lsum (nz l) F := fun l F => by
    induction l with
    | nil => simp [nz]
    | cons y l ih => by_cases c : y = 0 <;> simp only [nz, lsum_cons, List.filter_cons, c, ih] <;> simp [c] <;> grind
  rw [E_unif u, E_unif u, s u F, s u fun _ => (unif (nz u)).E F, lsum_const (nz u), ← lsum_eq_length_mul_unif]

noncomputable def bbRound (u : List K) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) : Round (bbCls u g₂ pt g sc) (K × K) K where
  draw := (unif u).bind fun ρ => (unif u).map fun μ => (ρ, μ)
  w0 := (0, 0)
  z0 := 0
  sh x w := w.1 * x - w.2
  test _ := True
  out w d := (w.1, w.2 + d, 0, 0)
  sim := unif u
theorem bb_couples (hu : All u) (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) : (bbRound u g₂ pt g sc).Couples :=
  fun x f f' _ hf => by
  simp only [bbRound, bbCls, E_bind, E_map]
  rw [E_comm (unif u) (unif u) fun z ρ => f' z ((), (ρ, ρ * x, 0, 0))]
  refine E_mono _ fun ρ => ?_
  rw [← unif_sub hu (ρ * x) fun z => f' z ((), (ρ, ρ * x, 0, 0))]
  exact E_mono _ fun μ => hf _ _ _ ⟨rfl, fun _ => v_ext ⟨rfl, by show ρ * x = μ + (ρ * x - μ); grind, rfl, rfl⟩⟩

/-- Uniform k, γ, μ. Two products open: t = k γ, and d = γ x − μ. The test is t ≠ 0, the outputs are k, γ / t, (μ + d) / t. -/
noncomputable def ecdsaRound (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) :
    Round (ecdsaLate u g conv pt hs) (K × K × K) (K × K) where
  draw := (unif u).bind fun k => (unif u).bind fun γ => (unif u).map fun μ => (k, γ, μ)
  w0 := (0, 0, 0)
  z0 := (0, 0)
  sh x w := (w.1 * w.2.1, w.2.1 * x - w.2.2)
  test z := z.1 ≠ 0
  out w z := (w.1, w.2.1 * z.1⁻¹, (w.2.2 + z.2) * z.1⁻¹, 0)
  sim := (unif u).bind fun k => (unif u).bind fun t => (unif u).map fun d => (if k = 0 then 0 else t, d)
theorem ecdsa_couples (hu : All u) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) :
    (ecdsaRound u g conv pt hs).Couples := fun x f f' _ hf => by
  simp only [ecdsaRound, ecdsaLate, E_bind, E_map]
  let sl : K → Unit × V K := fun k => ((), (k, k⁻¹, k⁻¹ * x, 0))
  let S : K → K → Rat := fun t d => (unif (nz u)).E fun k => f' (t, d) (sl k)
  let Bf : K → K → K → Rat := fun k t d => if t = 0 then S t d else f' (t, d) (sl k)
  have ne : u ≠ [] := List.ne_nil_of_mem (hu.mem 0)
  have bad : ∀ k γ μ, k * γ = 0 → f (k, γ, μ) ≤ S (k * γ) (γ * x - μ) := fun k γ μ c => by
    rw [← E_one (nz_ne hu) (f (k, γ, μ))]
    exact E_mono _ fun k' => hf _ _ _ ⟨rfl, fun t => absurd c t⟩
  have one : ∀ k γ, (unif u).E (fun μ => f (k, γ, μ)) ≤ (unif u).E (Bf k (k * γ)) := fun k γ => by
    rw [← unif_sub hu (γ * x) (Bf k (k * γ))]
    refine E_mono _ fun μ => ?_
    show _ ≤ if k * γ = 0 then _ else _
    split
    · next c => exact bad k γ μ c
    · next c =>
      have k0 : k ≠ 0 := fun z => c (by rw [z]; grind)
      have g0 : γ ≠ 0 := fun z => c (by rw [z]; grind)
      exact hf _ _ _ ⟨rfl, fun _ => v_ext ⟨rfl, by show k⁻¹ = γ * (k * γ)⁻¹; grind,
        by show k⁻¹ * x = (μ + (γ * x - μ)) * (k * γ)⁻¹; grind, rfl⟩⟩
  refine Rat.le_trans (E_mono _ (g := fun k => if k = 0 then (unif u).E (S 0) else (unif u).E fun t => (unif u).E (Bf k t)) fun k => ?_) ?_
  · refine Rat.le_trans (E_mono _ (one k)) (le_of_eq' ?_)
    split
    · next c =>
      subst c
      refine (E_congr _ fun γ => ?_).trans (E_one ne _)
      rw [show (0 : K) * γ = 0 by grind]; exact E_congr _ fun d => if_pos rfl
    · next c => exact unif_mul hu c fun t => (unif u).E (Bf k t)
  · rw [redraw]
    refine E_mono _ fun k => le_of_eq' ?_
    split
    · exact (E_one ne _).symm
    · rw [E_comm]; refine E_congr _ fun t => ?_
      rw [E_comm]; refine E_congr _ fun d => ?_
      show (unif (nz u)).E (fun k => if t = 0 then S t d else f' (t, d) (sl k)) = S t d
      split
      · exact E_one (nz_ne hu) _
      · rfl

variable (n : Nat) (hu : All u)
include hu
/-- **The slots (k, k⁻¹, k⁻¹ x) of ECDSA from the arithmetic black box**, by masked inversion. -/
theorem ecdsa_source (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K) : Realizes 0 ((ecdsaRound u g conv pt hs).box (Pt := Pt) n)
    ((ecdsaRound u g conv pt hs).simu n) ((ecdsaLate u g conv pt hs).src n) := box_realizes _ n (ecdsa_couples hu g conv pt hs)
/-- **The slots (ρ, ρ x) of Boneh-Boyen and Dodis-Yampolskiy from the arithmetic black box.** -/
theorem bb_source (g₂ : G₂) (pt : In → HX) (g : G) (sc : In → HY → K) : Realizes 0 ((bbRound u g₂ pt g sc).box (Pt := Pt) n)
    ((bbRound u g₂ pt g sc).simu n) ((bbCls u g₂ pt g sc).src n) := box_realizes _ n (bb_couples hu g₂ pt g sc)

end Frm.Inv
