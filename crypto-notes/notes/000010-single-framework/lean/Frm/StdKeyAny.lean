import Frm.StdKeyOwn
namespace Frm.Std
open Skel Skel.Dist Comp Classical
variable {Pt Pb In Sl X O Out HX HY α β : Type}

noncomputable def weight (d : Dist α) (f : α → β) (p : β) : Rat := d.E fun x => if f x = p then 1 else 0
theorem weight_nonneg (d : Dist α) (f : α → β) (p : β) : 0 ≤ weight d f p := E_nonneg _ fun x => by split <;> decide
/-- The distribution d, given that f takes the value p. -/
noncomputable def given (d : Dist α) (f : α → β) (p : β) : Dist α where
  atoms := d.atoms.map fun a => (a.1, a.2 * (if f a.1 = p then 1 else 0) * (weight d f p)⁻¹)
  nn := fun _ h => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact Rat.mul_nonneg (Rat.mul_nonneg (d.nn a ha) (by split <;> decide)) (inv_nonneg' (weight_nonneg d f p))
  le1 := by
    rw [lsum_map, lsum_mul_right]
    show weight d f p * (weight d f p)⁻¹ ≤ 1
    by_cases h : weight d f p = 0
    · rw [h]; simp
    · rw [Rat.mul_inv_cancel _ h]; exact Rat.le_refl
theorem given_E (d : Dist α) (f : α → β) (p : β) (G : α → Rat) :
    (given d f p).E G = d.E fun x => (if f x = p then 1 else 0) * ((weight d f p)⁻¹ * G x) := by
  unfold E given; rw [lsum_map]; exact lsum_congr fun _ _ => by grind
theorem given_supp {d : Dist α} {f : α → β} {p x} (h : (given d f p).Supp x) : f x = p := by
  obtain ⟨w, hw, h0⟩ := h
  obtain ⟨a, _, e⟩ := List.mem_map.1 hw
  cases e
  refine Classical.byContradiction fun n => ?_
  rw [if_neg n] at h0; simp at h0
theorem given_law (d : Dist α) (f : α → β) (G : α → Rat) : d.E G = d.E fun k => (given d f (f k)).E G := by
  simp only [given_E]; rw [E_comm]
  refine E_congr_supp fun x hx => ?_
  have w : weight d f (f x) ≠ 0 := fun e => by
    have := eq_zero_of_E_le_zero d (f := fun y => if f y = f x then 1 else 0) (fun y => by split <;> decide) (le_of_eq' e) x hx
    simp at this
  rw [E_congr (g := fun k => (if f k = f x then 1 else 0) * ((weight d f (f x))⁻¹ * G x)) _ fun k => by
    by_cases e : f x = f k
    · rw [e]
    · rw [if_neg e, if_neg (Ne.symm e)]; simp, E_mul_right]
  show G x = weight d f (f x) * _
  rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ w, Rat.one_mul]

/-- The scheme with the keys of F whose output is the key. -/
def keyAlg (F : Alg X Pb In Out HX HY) : Alg X Pb In X HX HY := ⟨F.gen, F.pub, fun k _ => .ret k⟩
/-- The opened values, computed from the key. -/
def fromKey (Γ : Prg Pt Pb In Sl X O HX HY) (D : X → Dist X) (idx : Sl → Option Nat) (d : Nat) (a : Sl) (p : List Pb) (m : In)
    (k : X) : Prog HX HY (List O) := match idx a with
  | none => (trace Γ a p m (two k k) d []).prog
  | some _ => .coin (D k) fun x => (trace Γ a p m (two k x) d []).prog
theorem key_outSim (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (D mk idx d uY) :
    OutSim Γ (keyAlg F) D mk idx d uY (fromKey Γ D idx d) 0 where
  key k a m τ _ e := by simp only [keyAlg, Prog.bind, fromKey, e]; exact Close.refl _
  slot k a g W m τ _ e := by simp only [keyAlg, Prog.bind, fromKey, e]; exact Close.refl _

variable {Γ : Prg Pt Pb In Sl X O HX HY} {idx : Sl → Option Nat} {d : Nat} {uY : List HY}
theorem any_of (F : Alg X Pb In Out HX HY) {R : Pb → Dist X} (h : Resamples F (keyAlg F) R) (D : X → Dist X) (mk : List Pt → Pb)
    (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hs : Shape Γ idx d) :
    Realizes 0 (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n))
      ((simStd Γ P mk idx n (fromKey Γ D idx d)).comp (own (keyAlg F) R)) (F.res P Γ.once uY) :=
  ((sim_realizes (F := keyAlg F) P x0 n hY Rat.le_refl hs (key_outSim Γ F D mk idx d uY)).trans
    (own_realizes F (keyAlg F) R P Γ.once uY h)).mono (by simp)
/-- **For a random key, every standard program realizes the oracle of every scheme with its keys**, by the unbounded simulator
that draws a key given the public key. -/
theorem any_realizes (F : Alg X Pb In Out HX HY) (D : X → Dist X) (mk : List Pt → Pb) (P : Pol Pt) (x0 : X) (n : Nat)
    (hY : uY ≠ []) (hs : Shape Γ idx d) :
    Realizes 0 (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n))
      ((simStd Γ P mk idx n (fromKey Γ D idx d)).comp (own (keyAlg F) (given F.gen F.pub))) (F.res P Γ.once uY) :=
  any_of F ⟨fun _ _ _ => given_supp, given_law F.gen F.pub⟩ D mk P x0 n hY hs
/-- **With a constant public key the simulator is efficient**: it runs key generation and the program. -/
theorem any_realizes_const (F : Alg X Pb In Out HX HY) {p : Pb} (hp : ∀ k, F.pub k = p) (hm : F.gen.mass = 1) (D : X → Dist X)
    (mk : List Pt → Pb) (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hs : Shape Γ idx d) :
    Realizes 0 (ideal Γ P x0 uY (stdSrc F.gen F.pub D mk n))
      ((simStd Γ P mk idx n (fromKey Γ D idx d)).comp (own (keyAlg F) fun _ => F.gen)) (F.res P Γ.once uY) :=
  any_of F (resamples_const F (keyAlg F) hp hp hm) D mk P x0 n hY hs

end Frm.Std
