import Frm.SumMain
namespace Frm.Sum
open Skel Skel.Dist Comp
variable {Pt Pb In Sl X X₀ M O HX HY : Type} {N n : Nat}

/-- Independent values from μ at the places below N. -/
noncomputable def each (μ : Dist M) (m0 : M) (N : Nat) : Dist (Nat → M) := prodF (fun _ => μ) (fun _ => m0) (List.range N)
/-- Record g holds its masks beside its values. -/
def beside (u : Nat → M) (g : Nat) (x : X) : X × M := (x, u g)
theorem each_mass {μ : Dist M} (hμ : μ.mass = 1) (m0 : M) (N : Nat) : (each μ m0 N).mass = 1 := prodF_mass _ (fun _ => hμ) _
theorem each_resample {μ : Dist M} (hμ : μ.mass = 1) (m0 : M) {g : Nat} (h : g < N) (G : (Nat → M) → Rat) :
    (each μ m0 N).E G = μ.E fun m => (each μ m0 N).E fun u => G (setAt u g m) := by
  have e := fun G => prodF_extract (fun _ => μ) (fun _ => m0) List.nodup_range (List.mem_range.2 h) m0 G
  unfold each
  rw [e G]
  refine E_congr _ fun m => ?_
  rw [e]; simp only [setAt_setAt]; rw [E_const, hμ, Rat.one_mul]
theorem each_pres {μ : Dist M} (hμ : μ.mass = 1) (m0 : M) {g : Nat} (h : g < N) {f : M → M} (hf : Ad.Pres μ f) :
    Ad.Pres (each μ m0 N) fun u => setAt u g (f (u g)) := fun G => by
  rw [each_resample hμ m0 h, each_resample hμ m0 h G]
  simp only [setAt_self, setAt_setAt]
  exact hf fun m => (each μ m0 N).E fun u => G (setAt u g m)
/-- One mask from μ for each step below n, all independent. -/
noncomputable def row (μ : Dist M) (z : M) (n : Nat) : Dist (Fin n → M) := (each μ z n).map fun u i => u i
/-- Each record below N holds such a row of masks, all independent. -/
noncomputable def masks (μ : Dist M) (z : M) (N n : Nat) : Dist (Nat → Fin n → M) := each (row μ z n) (fun _ => z) N
def bumpAt (bump : M → O → M) (k : Nat) (δ : O) (w : Fin n → M) : Fin n → M := fun i => if i.val = k then bump (w i) δ else w i
def shiftV (bump : M → O → M) (g k : Nat) (δ : O) (v : Nat → X₀ × (Fin n → M)) : Nat → X₀ × (Fin n → M) :=
  setAt v g ((v g).1, bumpAt bump k δ (v g).2)
theorem row_mass {μ : Dist M} (hμ : μ.mass = 1) (z : M) (n : Nat) : (row μ z n).mass = 1 := (E_map _ _ _).trans (each_mass hμ z n)
theorem row_pres {μ : Dist M} (hμ : μ.mass = 1) (z : M) {bump : M → O → M} {δ : O} (flat : Ad.Pres μ (bump · δ)) (k : Nat) :
    Ad.Pres (row μ z n) (bumpAt bump k δ) := fun G => by
  by_cases c : k < n
  · unfold row
    rw [E_map, E_map, ← each_pres hμ z c flat fun u => G fun i => u i]
    refine E_congr _ fun u => congrArg G (funext fun i => ?_)
    show (if i.val = k then bump (u i) δ else u i) = setAt u k (bump (u k) δ) i
    split
    · next e => rw [e, setAt_self]
    · next e => rw [setAt_ne _ _ e]
  · exact E_congr _ fun w => congrArg G (funext fun i => if_neg (by have := i.isLt; omega))
/-- Slot a owns the record γ a. A later step that opens as a sum adds its mask, and no earlier step or other slot reads it. -/
structure Own (Γ : Prg Pt Pb In Sl (X₀ × (Fin n → M)) O HX HY) (kind : Nat → Kind) (bump : M → O → M) (add : O → O → O) (γ : Sl → Nat)
    (N : Nat) : Prop where
  rng : ∀ a p, (Γ.W a p).isSome → γ a < N ∧ γ a ∈ Γ.G a
  adds : ∀ a p m vs φ, vs ≠ [] → kind (vs.length + 1) = .sum → Yields (Γ.next a p m vs) (some φ) →
    ∀ v δ, φ (shiftV bump (γ a) (vs.length + 1) δ v) = add (φ v) δ
  ign : ∀ a k a' p m vs φ, (a' ≠ a ∨ vs.length + 1 < k) → Yields (Γ.next a' p m vs) (some φ) → ∀ v δ, φ (shiftV bump (γ a) k δ v) = φ v
theorem val_bump (bump : M → O → M) (x0) (g k δ) (u : Nat → Fin n → M) (c : Cache Pb X₀) :
    (lift beside (setAt u g (bumpAt bump k δ (u g))) c).val x0 =
      if (c g).isSome then shiftV bump g k δ ((lift beside u c).val x0) else (lift beside u c).val x0 := by
  funext g'
  by_cases w : g' = g
  · subst w; cases e : c g' <;> simp [shiftV, Cache.val, lift, beside, e]
  · split <;> simp [shiftV, Cache.val, lift, beside, setAt_ne _ _ w]
/-- **The syntactic condition gives Masked**, for masks from a distribution μ that bump does not change. -/
noncomputable def Own.masked {Γ : Prg Pt Pb In Sl (X₀ × (Fin n → M)) O HX HY} {kind bump add γ} (h : Own Γ kind bump add γ N)
    {μ : Dist M} (hμ : μ.mass = 1) (flat : ∀ δ, Ad.Pres μ (bump · δ)) {d : Dist O} (mass : d.mass = 1)
    (hide : ∀ y (G : O → Rat), d.E (fun δ => G (add y δ)) = d.E G) (z : M) (x0) : Masked Γ kind (masks μ z N n) beside x0 d where
  add := add
  sh a k δ u := if γ a < N then setAt u (γ a) (bumpAt bump k δ (u (γ a))) else u
  mass := mass
  hide := hide
  pres a k δ G := by
    by_cases c : γ a < N
    · simp only [if_pos c]; exact each_pres (row_mass hμ z n) _ c (row_pres hμ z (flat δ) k) G
    · simp only [if_neg c]
  own a p m vs φ h1 h2 h3 c w δ h4 h5 := by
    rw [if_pos (h.rng a p h5).1, val_bump, if_pos (pubs_some ((pubs_lift ..).symm.trans h4) _ (h.rng a p h5).2)]
    exact h.adds a p m vs φ h1 h2 h3 _ _
  keep a k δ a' p m vs φ h1 h2 c w := by
    split
    · rw [val_bump]; split
      · exact h.ign a k a' p m vs φ h1 h2 _ _
      · rfl
    · rfl
/-- **A program whose slots own their masks is masked.** -/
theorem Own.suffices {Γ : Prg Pt Pb In Sl (X₀ × (Fin n → M)) O HX HY} {kind bump add γ} (h : Own Γ kind bump add γ N)
    {μ : Dist M} (hμ : μ.mass = 1) (flat : ∀ δ, Ad.Pres μ (bump · δ)) {d : Dist O} (mass : d.mass = 1)
    (hide : ∀ y (G : O → Rat), d.E (fun δ => G (add y δ)) = d.E G) (z : M) (x0) :
    Nonempty (Masked Γ kind (masks μ z N n) beside x0 d) := ⟨h.masked hμ flat mass hide z x0⟩

end Frm.Sum
