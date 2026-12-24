import LargeTables.Statement.Engine.Supply
import LargeTables.Proof.Rings.Fill

/-! # The words of a program, apart from chosen values, as a group -/
noncomputable section
namespace LargeTables.Witness
open Finset Function Classical LargeTables.Setting LargeTables.Setting.Program Ring
variable {G : Setting} {ρ : G.Rg}

abbrev All (G : Setting) := G.H → G.Drafts
/-- The points on a wire, on a cover and on a cover over bits. -/
def onWire (x : G.Held ρ) : All G →+ G.H → G.P ρ := .mk' (fun d j => (d j).1 ρ x) fun _ _ => rfl
def onVeil (t : G.Veil ρ) : All G →+ G.H → G.P ρ := .mk' (fun d j => (d j).2.1 ρ t) fun _ _ => rfl
def onBits (l : G.Lift ρ) : All G →+ G.H → G.P G.bit := .mk' (fun d j => (d j).2.2 ρ l) fun _ _ => rfl
def slotsH (ρ : G.Rg) : (G.H → G.P ρ) →+ G.σ → G.P ρ := .mk' (slotsOf ρ) fun a b => funext fun _ => extend_add _ a b _
def valuesH (h : (G.kind ρ).Shape) : (G.H → G.P ρ) →+ G.σ → G.P ρ := .mk' (h.values univ) fun a b => h.values_add _ a b
def fillH (U : Finset G.σ) (B : Finset G.H) : (G.σ → G.P ρ) × (G.H → G.P ρ) →+ G.H → G.P ρ :=
  .mk' (fun z => (G.kind ρ).fill U B z.1 z.2) fun _ _ => funext fun _ => fill_add ..
/-- What a value by elements reads of its covers. -/
def readH (l : List (G.V ρ × G.Pos ρ × G.Cover ρ)) : All G →+ G.V ρ :=
  .mk' (fun d => (l.map fun t => t.1 * (G.kind ρ).out (slotsH ρ (onVeil (.prog t.2.2) d) t.2.1.1) t.2.1.2).sum) fun a b => by
    simp only [map_add, Pi.add_apply, mul_add, List.sum_map_add]
/-- The points that fit a degree. -/
def fitting (ρ : G.Rg) (d : ℕ) : AddSubgroup (G.H → G.P ρ) where
  carrier := {y | (G.kind ρ).Fits univ d y}
  zero_mem' := (Has.zero _ _ _).fits
  add_mem' a b := let ⟨_, a⟩ := fits_iff.1 a; let ⟨_, b⟩ := fits_iff.1 b; (a.add b).fits
  neg_mem' a := let ⟨_, a⟩ := fits_iff.1 a; a.neg.fits
/-- The code of one wire. -/
def wireCode (h : (G.kind ρ).Shape) : AddSubgroup (G.H → G.P ρ) := fitting ρ (h.deg G.f) ⊓ h.domain.comap (valuesH h)

variable (P : G.Program)
/-- All clauses of Words but that on chosen values. -/
structure Free (d : All G) : Prop where
  wire : ∀ ρ (x : G.Held ρ), P.Drafted x → onWire x d ∈ wireCode (P.held x)
  value : ∀ ρ v u l, P.value ρ v = some u → u.how = .elements l → (G.kind ρ).out (slotsH ρ (onWire (.prog u.wire) d) u.pos.1) u.pos.2 = readH l d
  bits : ∀ ρ (l : G.Lift ρ), P.Formed l → ∀ s, (G.kind G.bit).out (slotsH _ (onBits l d) s) = (G.kind G.bit).out ((G.down ρ l).red (slotsH ρ (onWire (.seed l) d) s))
  square : ∀ ρ (l : G.Lift ρ), P.liftRound l ≠ 0 → ∀ s, (G.kind ρ).out (slotsH ρ (onVeil (.square l) d) s) = 0
  opened : ∀ ρ ∈ P.rings, ∀ t s, slotsH ρ (onVeil (.opened t) d) s = 0
theorem words_iff (d : All G) (δ) : P.Words d δ ↔ Free P d ∧ ∀ ρ x feed, P.role ρ x = .chosen feed →
    valuesH (P.shape ρ x) (onWire (.prog x) d) = ∑ p, feed p (δ p) :=
  ⟨fun h => ⟨⟨fun ρ => (h ρ).1, fun ρ => (h ρ).2.2.1, fun ρ => (h ρ).2.2.2.1, fun ρ => (h ρ).2.2.2.2.1, fun ρ => (h ρ).2.2.2.2.2⟩, fun ρ => (h ρ).2.1⟩,
    fun h ρ => ⟨h.1.wire ρ, h.2 ρ, h.1.value ρ, h.1.bits ρ, h.1.square ρ, h.1.opened ρ⟩⟩
def free : AddSubgroup (All G) where
  carrier := {d | Free P d}
  zero_mem' := ⟨fun _ _ _ => by rw [map_zero]; exact zero_mem _, by simp, by simp, by simp, by simp⟩
  add_mem' a b := ⟨fun ρ x h => by rw [map_add]; exact add_mem (a.wire ρ x h) (b.wire ρ x h),
    fun ρ v u l h h' => by simp only [map_add, Pi.add_apply, a.value ρ v u l h h', b.value ρ v u l h h'],
    fun ρ l h s => by simp only [map_add, Pi.add_apply, a.bits ρ l h, b.bits ρ l h],
    fun ρ l h s => by simp only [map_add, Pi.add_apply, a.square ρ l h, b.square ρ l h, add_zero],
    fun ρ h t s => by simp only [map_add, Pi.add_apply, a.opened ρ h, b.opened ρ h, add_zero]⟩
  neg_mem' a := ⟨fun ρ x h => by rw [map_neg]; exact neg_mem (a.wire ρ x h),
    fun ρ v u l h h' => by simp only [map_neg, Pi.neg_apply, a.value ρ v u l h h'],
    fun ρ l h s => by simp only [map_neg, Pi.neg_apply, a.bits ρ l h],
    fun ρ l h s => by simp only [map_neg, Pi.neg_apply, a.square ρ l h, neg_zero],
    fun ρ h t s => by simp only [map_neg, Pi.neg_apply, a.opened ρ h, neg_zero]⟩

variable {P}
theorem deg_lt (ok : G.Ok) (h : (G.kind ρ).Shape) : h.deg G.f < Fintype.card G.H := by
  have := h.deg_le G.f; have := ok.holders; unfold f' at this; omega
theorem held_nonempty (ok : G.Ok) (g : P.Good) (x : G.Held ρ) : (P.held x).used.Nonempty := by
  haveI : Nonempty G.σ := ⟨G.base⟩
  cases x with
  | prog x => exact (g.wires ρ x).1
  | seed | root | iota => simp only [held, (ok.shapes ρ).1.1, univ_nonempty]
  | blind => simp only [held, (ok.shapes ρ).2.1, univ_nonempty]
  | last => simp [held]
  | _ => simp only [held, univ_nonempty]
/-- A filled wire lies in its code, with the given values. -/
theorem fill_code (ok : G.Ok) {B : Finset G.H} (hB : #B = G.f) (h : (G.kind ρ).Shape) {m} (hm : m ∈ h.domain) (y) :
    fillH h.used B (m, y) ∈ wireCode h ∧ valuesH h (fillH h.used B (m, y)) = m :=
  have := fill_shape h hB (deg_lt ok h) y hm.1
  ⟨⟨this.1, show h.values univ ((G.kind ρ).fill h.used B m y) ∈ h.domain by rw [this.2]; exact hm⟩, this.2⟩
/-- A word of the code is filled from its values and its points on B. -/
theorem fill_self (ok : G.Ok) {B : Finset G.H} (hB : #B = G.f) {h : (G.kind ρ).Shape} (hU : h.used.Nonempty) {y} (hy : y ∈ wireCode h) :
    fillH h.used B (valuesH h y, y) = y := by
  have has := Fits.has hy.1 (deg_lt ok h)
  funext j
  rw [has.eq_fill (subset_univ B) hU (by rw [hB]; rfl) (mem_univ j)]
  exact congrFun (fill_congr (fun s hs => h.values_on _ _ hs) fun _ _ => rfl) j
/-- The slots of a polynomial that is filled at all slots. -/
theorem slots_fill (ok : G.Ok) {B : Finset G.H} (hB : #B = G.f) (m : G.σ → G.P ρ) (y) : slotsH ρ (fillH univ B (m, y)) = m := by
  have := (fill_shape (⟨univ, 0⟩ : (G.kind ρ).Shape) hB (deg_lt ok _) y (m := m) (by simp)).2
  funext s
  rw [← congrFun this s]
  exact (Shape.values_on (⟨univ, 0⟩ : (G.kind ρ).Shape) _ _ (mem_univ s)).symm
theorem slots_on {h : (G.kind ρ).Shape} (y) {s} (hs : s ∈ h.used) : slotsH ρ y s = valuesH h y s := (h.values_on _ _ hs).symm

end LargeTables.Witness
