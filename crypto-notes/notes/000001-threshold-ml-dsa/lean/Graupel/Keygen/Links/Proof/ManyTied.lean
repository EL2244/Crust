import Graupel.Keygen.Links.Proof.ManyNames
/-! # The game with many sessions beside the game with one: tables and single calls -/
noncomputable section
namespace Graupel.Keygen.Links.Many
open Classical Finset Function Common Common.Threshold Whole
variable {Λ : Tools} {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

variable (Λ) in
abbrev Whole := Tab (Two Public.Ans (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist)))
variable (Λ) in
abbrev Own := Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))
def laws : (z : Public ⊕ Λ.Secret Λ.Name Λ.Hist) → PMF (Two Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl z => z.dist | .inr z => Tools.Secret.dist Λ z

/-! ## Tables -/
theorem set_self {Z : Type} {V : Z → Type} {t : Tab V} {z : Z} {v} : update t z v z = v := update_self ..
theorem set_ne {Z : Type} {V : Z → Type} {t : Tab V} {y z : Z} {v} (h : y ≠ z) : update t z v y = t y := update_of_ne h ..
/-- The table t is t' at public inputs and at the name o, and else s. Both are empty at names outside D. -/
structure Tabs (o : Option Λ.Name) (D : List Λ.Name) (t : Whole Λ) (s : Own Λ) (t' : Whole Λ) : Prop where
  pub : ∀ z, t (.inl z) = t' (.inl z)
  game : ∀ z, o = some (nameOf z) → t (.inr z) = t' (.inr z)
  own : ∀ z, o ≠ some (nameOf z) → t (.inr z) = s z
  new : ∀ z, nameOf z ∉ D → s z = none ∧ t' (.inr z) = none
variable {o : Option Λ.Name} {D : List Λ.Name} {t t' : Whole Λ} {s : Own Λ} {n : Λ.Name}
theorem update_both {z y} (e : t y = t' y) (v) : update t z v y = update t' z v y := by
  rcases eq_or_ne y z with rfl | u
  · rw [update_self, update_self]
  · rwa [update_of_ne u, update_of_ne u]
theorem Tabs.left (h : Tabs o D t s t') (z) :
    Match (fun _ => True) (Tabs o D · s ·) (ro laws (.inl z) t) (ro laws (.inl z) t') := by
  rw [ro_eq, ro_eq, h.pub]
  refine coupled_map (Coupled.refl _) fun v _ e => e ▸ ⟨rfl, trivial, fun y => update_both (h.pub y) _,
    fun y u => update_both (h.game y u) _, fun y u => ?_, fun y u => ?_⟩
  · exact (update_of_ne Sum.inr_ne_inl ..).trans (h.own y u)
  · exact ⟨(h.new y u).1, (update_of_ne Sum.inr_ne_inl ..).trans (h.new y u).2⟩
theorem Tabs.both (e : o = some n) (m : n ∈ D) (z t t') (u : Under n z) (h : Tabs o D t s t') :
    Match (fun _ => True) (Tabs o D · s ·) (ro laws z t) (ro laws z t') := by
  rcases z with z | z; · exact h.left z
  obtain rfl : nameOf z = n := u
  rw [ro_eq, ro_eq, h.game z e]
  refine coupled_map (Coupled.refl _) fun v _ a => a ▸ ⟨rfl, trivial, fun y => update_both (h.pub y) _,
    fun y u => update_both (h.game y u) _, fun y u => ?_, fun y u => ?_⟩
  · exact (update_of_ne (fun a => u (by cases a; exact e)) ..).trans (h.own y u)
  · exact ⟨(h.new y u).1, (update_of_ne (fun a => u (by cases a; exact m)) ..).trans (h.new y u).2⟩
theorem Tabs.right (h : Tabs o D t s t') (z) (e : o ≠ some (nameOf z)) (m : nameOf z ∈ D) :
    Match (fun _ => True) (Tabs o D · · t') (ro laws (.inr z) t) (ro (Tools.Secret.dist Λ) z s) := by
  rw [ro_eq, ro_eq, h.own z e]
  refine coupled_map (Coupled.refl _) fun v _ a => a ▸ ⟨rfl, trivial, fun y => (update_of_ne Sum.inl_ne_inr ..).trans (h.pub y),
    fun y u => (update_of_ne (fun a => e (by cases a; exact u)) ..).trans (h.game y u), fun y u => ?_,
    fun y u => ⟨(set_ne fun a : y = z => u (a ▸ m)).trans (h.new y u).1, (h.new y u).2⟩⟩
  rcases eq_or_ne y z with rfl | a
  · exact set_self.trans (set_self (t := s)).symm
  · exact (set_ne fun b => a (Sum.inr.inj b)).trans ((h.own y u).trans (set_ne a).symm)

/-! ## The game with one session, under the reduction's own streams -/
variable (Λ T N C loads F) in
abbrev St := (wire Λ T N C loads F).S
variable (T N C loads F) in
def single : (x : (Call Λ T N F ⊕ Names) ⊕ Λ.Secret Λ.Name Λ.Hist) → Own Λ × (Bool × St Λ T N C loads F) × Whole Λ →
    PMF (Two (Tamper.Named (Call.Ans Λ T N F) Names) (Tools.Secret.Ans Λ) x × Own Λ × (Bool × St Λ T N C loads F) × Whole Λ) :=
  under (under (ro laws) ((wire Λ T N C loads F).ideal N C)) (keeps (Tools.Secret.dist Λ))
variable (b : Bool) (y : St Λ T N C loads F)
theorem single_pass (x : Call Λ T N F) : single T N C loads F (.inl (.inl x)) (s, (b, y), t) =
    (lawWith (ro laws) ((wire Λ T N C loads F).answer x y) t).map fun r => (r.1.1, s, (b, r.1.2), r.2) := by
  refine (keeps_left ..).trans ((PMF.map_comp ..).trans ((congrArg _ (lawWith_map ..)).trans (PMF.map_comp ..)))
theorem single_left (z) : lawWith (single T N C loads F) (outside Λ T N F (.inl z)) (s, (b, y), t) =
    (ro laws (.inl z) t).map fun r => (r.1, s, (b, y), r.2) := by
  have one (x : Call Λ T N F) (f : Public.Ans z → x.Ans) (e : (wire Λ T N C loads F).answer x y = .ask (.inl z) fun r => .ret (f r, y)) :
      single T N C loads F (.inl (.inl x)) (s, (b, y), t) = (ro laws (.inl z) t).map fun r => (f r.1, s, (b, y), r.2) := by
    rw [single_pass, e]; exact (PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.pure_map ..))
  obtain ⟨⟨a, g, l⟩, w⟩ := y
  rcases z with (z | z) | z <;> refine (lawWith_call ..).trans ?_
  · exact one (.inl (.oracle z)) id (by simp only [wire, front, if_true]; rfl)
  · exact one (.inr (.inl z)) id rfl
  · exact one (.inr (.inr (.inl z))) id rfl
theorem single_right (z u) : lawWith (single T N C loads F) (outside Λ T N F (.inr z)) (s, u) =
    (ro (Tools.Secret.dist Λ) z s).map fun r => (r.1, r.2, u) := (lawWith_call ..).trans (keeps_right ..)
theorem Tabs.apart (e : o ≠ some n) (m : n ∈ D) (a : Bool × St Λ T N C loads F) (z t u) (l : Under n z)
    (h : u.2.1 = a ∧ Tabs o D t u.1 u.2.2) : Match (fun _ => True) (fun t u => u.2.1 = a ∧ Tabs o D t u.1 u.2.2)
      (ro laws z t) (lawWith (single T N C loads F) (outside Λ T N F z) u) := by
  obtain ⟨s, ⟨b, y⟩, t'⟩ := u; obtain ⟨rfl, h⟩ := h
  rw [← PMF.map_id (ro laws z t)]
  rcases z with z | z
  · rw [single_left]; exact coupled_map (h.left z) fun _ _ r => ⟨r.1, trivial, rfl, r.2.2⟩
  · obtain rfl : nameOf z = n := l
    rw [single_right]; exact coupled_map (h.right z e m) fun _ _ r => ⟨r.1, trivial, rfl, r.2.2⟩
end Graupel.Keygen.Links.Many
