import Seed.OwnKeys.Proof.Parts
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Common Finset Seed.Tree
open scoped ENNReal
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W)
  [Fintype V] [Fintype W] [Fintype L] [Fintype Lb] [Fintype Sd] [Fintype C] [Nonempty L] [Nonempty Sd]

/-! The map from ideal draws to real ones that a last state s fixes. c holds the coefficients of the shift. -/
variable (β : Bool) (s : State N W Lb EK) (c : Fin N → F) (ω : Draw N V W L Lb Sd C)
def msg (h : Lb × W × W) : W := if β then h.2.2 else h.2.1
def pA (r : Fin N → W) (j : Fin N) : Option (Fin N × W) := some (j, r j)
def pS (r : Fin N → W) (j : Fin N) : Option (W × Fin N × W) := s.salt.bind fun a => if j ∉ a.2 then some (a.1, j, r j) else none
def pE (σ : V) (_ : Unit) : Option V := s.held.map fun _ => σ
def pM (σ : V) (_ : Unit) : Option (Lb × V) := s.held.map fun h => (h.1, σ)
def slotOf (y : Fresh N V W L Lb Sd C) := simSlot k y (ekOf k y) (ctOf k y) s
def pW (y : Fresh N V W L Lb Sd C) (j : Fin N) : Option ((Lb × W × L) × Fin N × C × W) :=
  (simHead y s).bind fun h => (slotOf k s y j).map fun z => (h, j, z)
def fE (σ : V) (_ : Unit) (a : (Fin N → V) × (Fin N → W)) : (Fin N → V) × (Fin N → W) := (fun i => a.1 i + c i • σ, a.2)
def fM (_ : Unit) (p : W × L) : W × L := (p.1 - (s.held.map (msg β)).getD 0, p.2)
def fW (σ : V) (a : Fin N → V) (j : Fin N) (p : V × W) : V × W :=
  (p.1 - poly ((s.table.map (·.2)).getD 0) σ (fun i => a i + c i • σ) (x j), p.2)
/-- The real oracles. -/
def realH : Hashes N V W L Lb Sd C where
  announce := plant (pA ω.2.r) (·.1) (fun _ => id) ω.2.H.announce ω.2.digest
  seed := plant (pS s ω.2.r) (·.2.1) (fun _ => id) ω.2.H.seed ω.2.seed
  expand := plant (pE s ω.1) (fun _ => ()) (fE c ω.1) ω.2.H.expand fun _ => ω.2.a
  mask := plant (pM s ω.1) (fun _ => ()) (fM β s) ω.2.H.mask fun _ => ω.2.wv
  wrap := plant (pW k s ω.2) (·.2.1) (fW x s c ω.1 ω.2.a.1) ω.2.H.wrap ω.2.eh
def toReal : Draw N V W L Lb Sd C := (ω.1,
  { r := ω.2.r, H := realH x k β s c ω
    digest := keep (pA ω.2.r) ω.2.H.announce ω.2.digest
    seed := keep (pS s ω.2.r) ω.2.H.seed ω.2.seed
    a := keep (pE s ω.1) ω.2.H.expand (fun _ => ω.2.a) ()
    wv := keep (pM s ω.1) ω.2.H.mask (fun _ => ω.2.wv) ()
    eh := keep (pW k s ω.2) ω.2.H.wrap ω.2.eh })

theorem toReal_inj : Function.Injective (toReal (V := V) (L := L) (Sd := Sd) x k β s c) := by
  rintro ⟨σ, r, ⟨h1, h2, h3, h4, h5⟩, d, sd, a, wv, eh⟩ ⟨σ', r', ⟨h1', h2', h3', h4', h5'⟩, d', sd', a', wv', eh'⟩ h
  simp only [toReal, realH, Prod.mk.injEq, Fresh.mk.injEq, Hashes.mk.injEq] at h
  obtain ⟨rfl, rfl, ⟨e1, e2, e3, e4, e5⟩, k1, k2, k3, k4, k5⟩ := h
  obtain ⟨rfl, rfl⟩ := plant_inj _ _ _ (by rintro i p ⟨⟩; rfl) (fun _ => Function.injective_id) e1 k1
  obtain ⟨rfl, rfl⟩ := plant_inj _ _ _ (fun i p h => by
    obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
    split_ifs at h; cases h; rfl) (fun _ => Function.injective_id) e2 k2
  obtain ⟨rfl, ha⟩ := plant_inj _ _ _ (fun _ _ _ => rfl) (fun _ a a' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (funext fun i => add_right_cancel (congrFun h1 i)) h2) e3 (funext fun _ => k3)
  obtain rfl : a = a' := congrFun ha ()
  obtain ⟨rfl, hw⟩ := plant_inj _ _ _ (fun _ _ _ => rfl) (fun _ a a' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_injective h1) h2) e4 (funext fun _ => k4)
  obtain rfl : wv = wv' := congrFun hw ()
  obtain ⟨rfl, rfl⟩ := plant_inj (pW k s ⟨r, ⟨h1, h2, h3, h4, h5⟩, d, sd, a, wv, eh⟩) _ _ (fun i p h => by
    obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.1 h; rfl) (fun _ a a' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (sub_left_injective h1) h2) e5 k5
  rfl

theorem pW_iff (y : Fresh N V W L Lb Sd C) (p : (Lb × W × L) × Fin N × C × W) :
    pW k s y p.2.1 = some p ↔ simHead y s = some p.1 ∧ slotOf k s y p.2.1 = some p.2.2 := by
  unfold pW
  cases simHead y s <;> cases slotOf k s y p.2.1 <;> simp [Prod.ext_iff]
theorem pS_iff (r : Fin N → W) (p : W × Fin N × W) :
    pS s r p.2.1 = some p ↔ p.2.2 = r p.2.1 ∧ ∃ a ∈ s.salt, a.1 = p.1 ∧ p.2.1 ∉ a.2 := by
  unfold pS
  cases s.salt <;> simp [Prod.ext_iff, and_comm, eq_comm, and_assoc, and_left_comm]
theorem realH_announce (j : Fin N) : (realH x k β s c ω).announce (j, ω.2.r j) = ω.2.digest j := by simp [realH, plant, pA]
theorem realH_seed {a} (ha : a ∈ s.salt) {j : Fin N} (hj : j ∉ a.2) :
    (realH x k β s c ω).seed (a.1, j, ω.2.r j) = ω.2.seed j :=
  if_pos ((pS_iff s _ (a.1, j, ω.2.r j)).2 ⟨rfl, a, ha, rfl, hj⟩)
theorem realH_expand {p : V} (h : p ≠ ω.1) : (realH x k β s c ω).expand p = ω.2.H.expand p :=
  if_neg fun e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact h rfl
theorem realH_mask {p : Lb × V} (h : p.2 ≠ ω.1) : (realH x k β s c ω).mask p = ω.2.H.mask p :=
  if_neg fun e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; exact h rfl
theorem realH_expand' {h} (hh : s.held = some h) :
    (realH x k β s c ω).expand ω.1 = (fun i => ω.2.a.1 i + c i • ω.1, ω.2.a.2) := by
  simp [realH, plant, pE, hh, fE]
theorem realH_mask' {h} (hh : s.held = some h) :
    (realH x k β s c ω).mask (h.1, ω.1) = (ω.2.wv.1 - msg β h, ω.2.wv.2) := by simp [realH, plant, pM, hh, fM]
theorem realH_wrap (p : (Lb × W × L) × Fin N × C × W) : (realH x k β s c ω).wrap p =
    if simHead ω.2 s = some p.1 ∧ slotOf k s ω.2 p.2.1 = some p.2.2 then fW x s c ω.1 ω.2.a.1 p.2.1 (ω.2.eh p.2.1)
    else ω.2.H.wrap p := by
  simp only [realH, plant, pW_iff]
end Seed.OwnKeys
