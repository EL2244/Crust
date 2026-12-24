import Frm.InvPlain
namespace Frm.Inv
open Skel Skel.Dist Lean.Grind Classical

theorem unif_bij {α : Type} {u : List α} (hn : u.Nodup) (f f' : α → α) (h : ∀ x ∈ u, f x ∈ u ∧ f' (f x) = x)
    (h' : ∀ x ∈ u, f' x ∈ u ∧ f (f' x) = x) (G : α → Rat) : (unif u).E (fun x => G (f x)) = (unif u).E G := by
  rw [E_unif, E_unif, ← lsum_map u f G]
  congr 1
  refine Unif.lsum_perm' ((List.perm_ext_iff_of_nodup ?_ hn).2 fun y => ⟨fun hy => ?_, fun hy => ?_⟩) G
  · exact List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {x y} hx hy ne e => ne (by rw [← (h x hx).2, e, (h y hy).2])) hn)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (h x hx).1
  · exact List.mem_map.2 ⟨f' y, (h' y hy).1, (h' y hy).2⟩
theorem close_bad {α β : Type} (d : Dist α) (f f' : α → β) (bad : α → Bool) (h : ∀ x, d.Supp x → bad x = false → f x = f' x) :
    Close (d.Pr bad) (d.map f) (d.map f') := fun g hg => by
  rw [E_map, E_map]; unfold Pr; rw [← E_add]
  refine E_mono_supp fun x hx => ?_
  have := hg (f x); have := hg (f' x)
  cases c : bad x
  · rw [h x hx c]; simp only [ind_false]; grind
  · simp only [ind_true]; grind

variable {K G : Type} [Field K] [Mod K G]
scoped infixr:73 " •• " => Mod.smul
theorem smul_zero' (r : K) : r •• (0 : G) = 0 := by
  rw [← Mod.zero_smul (K := K) (0 : G), ← Mod.mul_smul, show r * 0 = 0 by grind]
theorem free {g : G} (hg : g ≠ 0) {a : K} (h : a •• g = 0) : a = 0 :=
  Classical.byContradiction fun c => hg (by
    rw [← Mod.one_smul (K := K) g, ← show a⁻¹ * a = 1 by grind, Mod.mul_smul, h, smul_zero'])

/-- Values of a record: four field elements. Opened values: two field elements and a group element. -/
abbrev V (K : Type) := K × K × K × K
abbrev W (K G : Type) := K × K × G
def vadd (a b : V K) : V K := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def vsmul (r : K) (a : V K) : V K := (r * a.1, r * a.2.1, r * a.2.2.1, r * a.2.2.2)
theorem v_ext {a b : V K} (h : a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 = b.2.2.2) : a = b :=
  Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
instance modV : Mod K (V K) where
  add := vadd
  zero := (0, 0, 0, 0)
  smul := vsmul
  add_comm a b := show vadd a b = vadd b a from v_ext (by simp only [vadd]; grind)
  add_assoc a b c := show vadd (vadd a b) c = vadd a (vadd b c) from v_ext (by simp only [vadd]; grind)
  zero_add a := show vadd (0, 0, 0, 0) a = a from v_ext (by simp only [vadd]; grind)
  smul_add r a b := show vsmul r (vadd a b) = vadd (vsmul r a) (vsmul r b) from v_ext (by simp only [vadd, vsmul]; grind)
  add_smul r s a := show vsmul (r + s) a = vadd (vsmul r a) (vsmul s a) from v_ext (by simp only [vadd, vsmul]; grind)
  mul_smul r s a := v_ext (by simp only [vsmul]; grind)
  one_smul a := v_ext (by simp only [vsmul]; grind)
  zero_smul a := show vsmul 0 a = (0, 0, 0, 0) from v_ext (by simp only [vsmul]; grind)
instance modW : Mod K (W K G) where
  add a b := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
  zero := (0, 0, 0)
  smul r a := (r * a.1, r * a.2.1, r •• a.2.2)
  add_comm a b := Prod.ext (by show a.1 + b.1 = b.1 + a.1; grind) (Prod.ext (by show a.2.1 + b.2.1 = b.2.1 + a.2.1; grind) (Mod.add_comm (K := K) _ _))
  add_assoc a b c := Prod.ext (by show a.1 + b.1 + c.1 = a.1 + (b.1 + c.1); grind)
    (Prod.ext (by show a.2.1 + b.2.1 + c.2.1 = a.2.1 + (b.2.1 + c.2.1); grind) (Mod.add_assoc (K := K) _ _ _))
  zero_add a := Prod.ext (by show 0 + a.1 = a.1; grind) (Prod.ext (by show 0 + a.2.1 = a.2.1; grind) (Mod.zero_add (K := K) _))
  smul_add r a b := Prod.ext (by show r * (a.1 + b.1) = r * a.1 + r * b.1; grind)
    (Prod.ext (by show r * (a.2.1 + b.2.1) = r * a.2.1 + r * b.2.1; grind) (Mod.smul_add _ _ _))
  add_smul r s a := Prod.ext (by show (r + s) * a.1 = r * a.1 + s * a.1; grind)
    (Prod.ext (by show (r + s) * a.2.1 = r * a.2.1 + s * a.2.1; grind) (Mod.add_smul _ _ _))
  mul_smul r s a := Prod.ext (by show (r * s) * a.1 = r * (s * a.1); grind)
    (Prod.ext (by show (r * s) * a.2.1 = r * (s * a.2.1); grind) (Mod.mul_smul _ _ _))
  one_smul a := Prod.ext (by show 1 * a.1 = a.1; grind) (Prod.ext (by show 1 * a.2.1 = a.2.1; grind) (Mod.one_smul _))
  zero_smul a := Prod.ext (by show 0 * a.1 = 0; grind) (Prod.ext (by show 0 * a.2.1 = 0; grind) (Mod.zero_smul _))

/-- The maps of this class: two linear forms in the values of the slot, and a third form times a group element. -/
def dot (c e : V K) : K := c.1 * e.1 + c.2.1 * e.2.1 + c.2.2.1 * e.2.2.1 + c.2.2.2 * e.2.2.2
def form (c₁ c₂ c₃ : V K) (B : G) : V K → V K → W K G := fun _ e => (dot c₁ e, dot c₂ e, dot c₃ e •• B)
/-- Each such map is linear and reads only positions 0 and a + 1, so each MPC layer for linear maps admits it. -/
theorem form_lin (c₁ c₂ c₃ : V K) (B : G) (a : Nat) : Lin K [0, a + 1] fun v : Nat → V K => form c₁ c₂ c₃ B (v 0) (v (a + 1)) where
  lin x y r := by
    have d : ∀ c : V K, dot c (x (a + 1) + Mod.smul r (y (a + 1))) = dot c (x (a + 1)) + r * dot c (y (a + 1)) := fun c => by
      show c.1 * (_ + r * _) + c.2.1 * (_ + r * _) + c.2.2.1 * (_ + r * _) + c.2.2.2 * (_ + r * _) = _
      unfold dot; grind
    refine Prod.ext (d _) (Prod.ext (d _) ?_)
    show dot c₃ _ •• B = dot c₃ _ •• B + r •• (dot c₃ _ •• B)
    rw [d, Mod.add_smul, Mod.mul_smul]
  reads x y h := by show form _ _ _ _ (x 0) (x (a + 1)) = form _ _ _ _ (y 0) (y (a + 1)); rw [h 0 (by simp), h (a + 1) (by simp)]
def Forms {Ky Pk Sp In HX HY : Type} (C : Cls Ky Pk Sp In (V K) (W K G) HX HY) : Prop :=
  ∀ y s m h vs ψ, C.nx y s m h vs = some ψ → ∃ c₁ c₂ c₃ B, ψ = form c₁ c₂ c₃ B

/-- A list of all elements of the field, each once. -/
structure All (u : List K) : Prop where
  nodup : u.Nodup
  mem : ∀ x, x ∈ u
/-- What the opening of ρ (x + e) and ρ B looks like, given A = (x + e)⁻¹ B and the public test z of x + e = 0. -/
noncomputable def fakeInv (u : List K) (z : Prop) (B A : G) : Dist (W K G) :=
  (unif u).map fun t => if z then (0, 0, t •• B) else (t, 0, t •• A)
theorem inv_law {u : List K} (hu : All u) (w : K) (B : G) (z : Prop) (hz : z ↔ w = 0) (F : W K G → Rat) :
    (unif u).E (fun ρ => F (ρ * w, 0, ρ •• B)) = (fakeInv u z B (w⁻¹ •• B)).E F := by
  unfold fakeInv; rw [E_map]
  by_cases c : w = 0
  · exact E_congr _ fun ρ => by rw [if_pos (hz.2 c), c, show ρ * 0 = 0 by grind]
  · simp only [if_neg fun y => c (hz.1 y)]
    rw [← unif_bij hu.nodup (· * w) (· * w⁻¹) (fun x _ => ⟨hu.mem _, by grind⟩) (fun x _ => ⟨hu.mem _, by grind⟩)
      fun t => F (t, 0, t •• w⁻¹ •• B)]
    exact E_congr _ fun ρ => by rw [← Mod.mul_smul, show ρ * w * w⁻¹ = ρ by grind]

end Frm.Inv
