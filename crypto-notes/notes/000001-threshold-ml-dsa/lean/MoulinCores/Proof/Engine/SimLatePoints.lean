import MoulinCores.Proof.Engine.Basic

/-! # Messages on own points are the messages on named points and values -/
noncomputable section
namespace MoulinCores.Run.AfterMessage
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over

theorem map_inverse {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {u : R} (h : IsUnit u) :
    φ (Ring.inverse u) = Ring.inverse (φ u) := by
  obtain ⟨u, rfl⟩ := h
  rw [Ring.inverse_unit, show φ u = (Units.map (φ : R →* R') u : R') from rfl, Ring.inverse_unit]; rfl
/-- A map of rings that keeps the points keeps the filled points. -/
theorem map_fill {H R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (π : SeedEngine.Points H R) (π' : SeedEngine.Points H R')
    (hx : ∀ j, φ (π.x j) = π'.x j) {a : R} (h0 : π.Slot a) {a' : R'} (ha : φ a = a') (B : Finset H) (v : R) (y : H → R) (j : H) :
    φ (π.fill a B v y j) = π'.fill a' B (φ v) (fun l => φ (y l)) j := by
  subst ha
  simp only [Points.fill, Points.phi, map_add, map_mul, map_sum, map_prod, map_sub, hx]
  congr 1
  · refine congrArg _ (prod_congr rfl fun u _ => ?_)
    rw [map_inverse φ (h0 u), map_sub, hx]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_inverse φ (by simpa using (h0 l).neg), map_sub, hx]
    refine congrArg _ (congrArg _ (prod_congr rfl fun u hu => ?_))
    rw [map_inverse φ (π.apart l u (ne_of_mem_erase hu).symm), map_sub, hx, hx]

variable {p : Profile} {F : Frame p} (C C' : Finset p.Party)
/-- The label reads a kit. -/
def Reads : Label → Prop | .top .. => False | .stage _ s _ => s = p.last | .release .. => True
/-- A message on own points reads the slots alone of what is held. -/
theorem ownSend_slots (h h' : F.rings.Holds) (lead : High) (x : F.rings.Values) (y : Vec 5 Fq) (j : p.Party) (l : Label) (crew marks)
    (e₁ : ∀ e, (h.top e).1 = (h'.top e).1) (e₂ : ∀ e, (h.point e).1 = (h'.point e).1) (e₃ : ∀ e, (h.s₁ e).1 = (h'.s₁ e).1)
    (e₄ : ∀ e, (h.s₂ e).1 = (h'.s₂ e).1) (e₅ : ∀ e, (h.product e).1 = (h'.product e).1) (e₆ : ∀ e, (h.gamma e).1 = (h'.gamma e).1)
    (e₇ : h.mask.1 = h'.mask.1) (e₈ : ∀ e, (h.cells e).1 = (h'.cells e).1) :
    ownSend C C' ⟨crew, h, marks, lead⟩ x y j l = ownSend C C' ⟨crew, h', marks, lead⟩ x y j l := by
  have T (s) : ownTerm C' ⟨crew, h, marks, lead⟩ x y s j l = ownTerm C' ⟨crew, h', marks, lead⟩ x y s j l := funext fun O => by
    simp only [ownTerm, Rings.Outputs.zip, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈]
  simp only [ownSend, T]
  cases l <;> rfl
theorem ownSend_eq (σ : Wire.Setting F.rings) (h : F.rings.Holds) (lead : High) (x o : F.rings.Values) (y : Vec 5 Fq) (j : p.Party) (l : Label)
    (crew marks) (hc : crew = σ.crew) (hm : marks = σ.marks) (hl : lead = σ.lead)
    (h₁ : ∀ e, x.top e = F.rings.pointOf C' j .top (σ.holds.top e) (o.top e))
    (h₂ : ∀ e, x.point e = F.rings.pointOf C' j .low (σ.holds.point e) (o.point e))
    (h₃ : ∀ e, x.s₁ e = F.rings.pointOf C' j .low (σ.holds.s₁ e) (o.s₁ e)) (h₄ : ∀ e, x.s₂ e = F.rings.pointOf C' j .low (σ.holds.s₂ e) (o.s₂ e))
    (h₅ : ∀ e, x.product e = F.rings.pointOf C' j .mask (σ.holds.product e) (o.product e))
    (h₆ : ∀ e, x.gamma e = F.rings.pointOf C' j .mask (σ.holds.gamma e) (o.gamma e))
    (h₇ : Reads (p := p) l → x.mask = F.rings.pointOf C' j .mask σ.holds.mask o.mask ∧
      ∀ e, x.cells e = F.rings.pointOf C' j .pass (σ.holds.cells e) (o.cells e))
    (e₁ : ∀ e, (h.top e).1 = (σ.holds.top e).1) (e₂ : ∀ e, (h.point e).1 = (σ.holds.point e).1) (e₃ : ∀ e, (h.s₁ e).1 = (σ.holds.s₁ e).1)
    (e₄ : ∀ e, (h.s₂ e).1 = (σ.holds.s₂ e).1) (e₅ : ∀ e, (h.product e).1 = (σ.holds.product e).1) (e₆ : ∀ e, (h.gamma e).1 = (σ.holds.gamma e).1)
    (e₇ : Reads (p := p) l → h.mask.1 = σ.holds.mask.1 ∧ ∀ e, (h.cells e).1 = (σ.holds.cells e).1) :
    ownSend C C' ⟨crew, h, marks, lead⟩ x y j l = send C C' σ o y j l := by
  subst hc hm hl
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := x
  obtain rfl := funext h₁; obtain rfl := funext h₂; obtain rfl := funext h₃; obtain rfl := funext h₄
  obtain rfl := funext h₅; obtain rfl := funext h₆
  by_cases hr : Reads (p := p) l
  · obtain ⟨rfl, h₈⟩ := h₇ hr
    obtain rfl := funext h₈
    rw [ownSend_slots C C' h σ.holds _ _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆ (e₇ hr).1 (e₇ hr).2]
    cases l <;> rfl
  · rw [ownSend_slots C C' h { σ.holds with mask := h.mask, cells := h.cells } _ _ _ _ _ _ _ e₁ e₂ e₃ e₄ e₅ e₆ rfl fun _ => rfl]
    cases l with
    | top a m => rfl
    | stage a s v =>
      have hs : s ≠ p.last := hr
      simp only [ownSend, send, Label.gather, if_neg hs]
      rfl
    | release a v => exact (hr trivial).elim

end MoulinCores.Run.AfterMessage
