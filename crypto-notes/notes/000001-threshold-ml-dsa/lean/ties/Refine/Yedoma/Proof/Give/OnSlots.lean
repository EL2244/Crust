import Refine.Yedoma.Statement.OnSlots
import Refine.Yedoma.Proof.Give.Dots
/-! # The points that a party gives are the parts of the model on slots -/
noncomputable section
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Rust yedoma Refine.Yedoma.Sign Classical
open _root_.ExactSeeds SlotRuns SlotRuns.Engine
open _root_.ExactSeeds.Shares.Engine (tableRow mixed pick)
open Common (Vec Fq q scale ringMul Mat)

variable {p : Profile} {G : SlotRuns.Engine p.model} {num : G.Sl ≃ Fin p.slots} {x : G.Seen} {u : G.Hands} {z : ℕ → G.E} {σ : G.Sl}
  {k : Share} {t : Try} {h : Held} (A : Mat)
theorem same (num : G.Sl ≃ Fin p.slots) (a b : G.Sl) : (num a).val = (num b).val ↔ a = b := Fin.val_inj.trans num.injective.eq_iff

/-! ## Bits and residues modulo p -/
theorem part_top (κ b) : x.part A u .two (.top κ b) σ = if x.lay.1.top κ b = σ then (u σ).wire .two (.top x.name κ b) else 0 := by
  have c : x.crossAt u p.model.fast .two (.top κ b) σ = 0 := by rw [Seen.crossAt]; split <;> rfl
  rw [Seen.part, c, zero_add]
  simp only [Seen.less, Seen.line, Seen.only, Seen.slot, Seen.apart, Seen.home, Seen.known, Hand.masked, Option.getD_none, ite_self,
    sub_zero, add_zero]
theorem less_mark (lies : Lies num x t) (e) : x.less A u .two (.mark e) 0 σ = if x.lay.1.table e.1 e.2 = σ then
    x.line A (u σ) .two (.mark e) else 0 := by
  simp only [Seen.less, Seen.line, Seen.only, Seen.slot, Seen.apart, Seen.home, Seen.known, Hand.masked, (lies.bits _ _).2,
    Option.getD_none, Option.getD_some, ite_self, sub_zero, add_zero]
  split <;> simp
theorem less_shift (lies : Lies num x t) (e) : x.less A u .short (.shift e) 0 σ = if x.lay.1.short e.1 e.2 = σ then
    (u σ).wire .short (.zeta (x.owner e.1) e.1 e.2) else 0 := by
  simp only [Seen.less, Seen.line, Seen.only, Seen.slot, Seen.apart, Seen.home, Seen.known, Hand.masked, (lies.short _ _).2,
    Option.getD_some, ite_self, sub_zero, add_zero]
theorem held_iff (lies : Lies num x t) (e : Seat p.model.σ) :
    e.2.val ∈ t.facts.heldIn p (Script.number e.1) (num σ).val ↔ x.lay.1.short e.1 e.2 = σ := by
  obtain ⟨P, j⟩ := e
  have : j.val < (shape (partKind (Script.number P))).slots := by cases P <;> exact j.2
  simp only [Facts.heldIn, List.mem_filter, List.mem_range, this, true_and, decide_eq_true_eq, ← (lies.short P j).1, same]
theorem marks_at {R : Type} [CommRing R] (two : (1 : R) + 1 = 0) {z : ℕ → R} {m n : ℕ} {y : Near} {v : List ℕ} {j : ℕ} (hn : v.length = n)
    (hj : j < n) {rows columns : ℕ → R} {mark : R} (held : HoldsTables z m y n j rows columns mark) :
    (∀ i : Fin 3, ((mixed (v[j]! : ℕ))[i.val]?.map fun h => (rows h, ∑ l ∈ tableRow (v[j]! : ℕ) h, columns l)).getD 0 =
      (point z m (markSide m y v 0) (n * i + j), point z m (markSide m y v 1) (n * i + j))) ∧
      mark + ∑ h ∈ Finset.range 34 with tableRow (v[j]! : ℕ) h = Finset.range 32, rows h = point z m (markSide m y v 2) j := by
  subst hn; exact marks_sums two hj held
theorem shift_slot (hc : x.c = chal t.c) (v : G.Hand) (r : ℕ) (key₁ : ∀ i, v.wire .short (.key₁ i) = vector 1021 5 k.short[r]! i)
    (key₂ : ∀ i, v.wire .short (.key₂ i) = vector 1021 6 (k.short[r]!.drop 1280) i) (P : ExactSeeds.Part) (a b : ℕ)
    (lt : P.width * a + b < (partShape (Script.number P)).places) :
    ((shiftPart k t r (Script.number P))[P.width * a + b]! : ℕ) = x.shifts v P a b := by
  cases P
  · have lt : 64 * a + b < 6 * 256 := lt
    refine (values_get _ lt).trans ?_
    rw [Seen.shifts, funext key₂, hc, pick, dif_pos lt]
  · have lt : 32 * a + b < 3 * 256 := lt
    refine (values_get _ lt).trans ?_
    rw [Seen.shifts, funext key₁, hc, pick, dif_pos lt]
    exact scale_drop _ _ 0 _ _ (Nat.zero_add _).symm
  · have lt : 32 * a + b < 2 * 256 := lt
    refine (values_get _ lt).trans ?_
    rw [Seen.shifts, funext key₁, hc, pick, dif_pos lt]
    exact scale_drop _ _ 3 _ _ rfl

/-! ## Residues modulo q -/
theorem base_iff (lies : Lies num x t) : G.base = σ ↔ (num σ).val = 0 := by rw [← lies.plain.1, same, eq_comm]
theorem only_wire (lies : Lies num x t) (y) (w : LongWire) (a : G.Sl) (e : x.apart .long w = some a) :
    (x.only u .long y σ).wire .long w = if a = σ then (u σ).wire .long w else 0 := by
  simp only [Seen.only, Seen.slot, if_neg (lies.plain.2.2 y), e, Option.getD_some]
theorem apart_nonce (i) : x.apart .long (x.nonceWire i) = some (x.lay.1.nonce i) := by
  unfold Seen.nonceWire
  split
  · rfl
  · exact congrArg (fun j => some (x.lay.1.nonce j)) (Fin.ext (by show 768 + (i.val - 768) = i.val; omega))
theorem nonce_at (len : h.kept.y.length = 768) (r : ℕ) (i : Fin (5 * 256)) : Sign.nonce t h r i =
    if (if i.val < 768 then t.facts.long.1 else t.facts.long.2) = r then vector q 5 (h.kept.y ++ h.fresh.y) i else 0 := by
  have e : (if t.facts.long.1 = r then h.kept.y else List.replicate 768 0).length = 768 := by
    split
    · exact len
    · exact List.length_replicate
  simp only [Sign.nonce, vector]
  by_cases hi : i.val < 768
  · rw [if_pos hi, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    split
    · rfl
    · rw [List.getD_replicate _ hi, Nat.cast_zero]
  · rw [if_neg hi, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), e, len]
    split
    · rfl
    · rw [List.getD_replicate _ (by have := i.2; omega), Nat.cast_zero]
theorem only_nonce (lies : Lies num x t) (holds : Holds num x u z k h) (len : h.kept.y.length = 768) (y) :
    x.nonce (x.only u .long y σ) = Sign.nonce t h (num σ).val := by
  funext i
  rw [nonce_at len, ← lies.nonce, Seen.nonce, only_wire lies y _ _ (apart_nonce i)]
  simp only [same]
  split
  · next e => rw [← e, holds.nonce]
  · rfl
theorem scale_zero {n : ℕ} (c) (i) : scale c (0 : Vec n Fq) i = 0 := by simp [scale, ringMul]
theorem only_key (lies : Lies num x t) (y) {n : ℕ} (w : Fin (n * 256) → LongWire) (e : ∀ i, x.apart .long (w i) = some G.base) (v : Vec n Fq)
    (hv : ∀ i, (u G.base).wire .long (w i) = v i) (i) :
    scale (S := Fq) x.c (fun i => (x.only u .long y σ).wire .long (w i)) i = if (num σ).val = 0 then scale (chal t.c) v i else 0 := by
  simp only [only_wire lies y _ _ (e _), ← base_iff lies]
  split
  · next b => rw [← b, funext hv, lies.chal]
  · exact scale_zero _ _
theorem part_long (y) : @Eq Fq (x.part A u .long y σ) (x.line A (x.only u .long y σ) .long y + if x.home .long y = σ then x.known .long y else 0) := by
  cases y <;> simp only [Seen.part, Seen.crossAt, Seen.cross, Seen.less, Hand.masked, ite_self, sub_zero, zero_add]
theorem part_release (lies : Lies num x t) (holds : Holds num x u z k h) (len : h.kept.y.length = 768) (i) :
    releasePart k t h (num σ).val i = x.part A u .long (.release i) σ := by
  rw [part_long, Seen.line, only_nonce lies holds len, only_key lies _ .key₁ (fun _ => rfl) _ holds.long.1, releasePart, Pi.add_apply,
    ite_apply, Pi.zero_apply]
  simp only [Seen.known, ite_self, add_zero]
theorem regroup_slot {R : Type} [CommRing R] (b : Prop) [Decidable b] (s c y a g K w : R) (h : c * s = 1) :
    (-c * y * s + (if b then a else 0) + if b then g else 0) + (if b then (K - w) * s else 0) = -y + if b then a + g + (K - w) * s else 0 := by
  split <;> linear_combination -y * h
theorem part_low (lies : Lies num x t) (holds : Holds num x u z k h) (len : h.kept.y.length = 768) (i) :
    @Eq Fq (x.part A u .long (.low i) σ) (-A.app (Sign.nonce t h (num σ).val) i + if (num σ).val = 0 then
      scale (chal t.c) (vector q 6 (k.long.drop 1280)) i + (u σ).wire .long (.gate x.gate i) + (4190208 - (x.tops i).val) * 16⁻¹ else 0) := by
  rw [part_long, Seen.line, only_nonce lies holds len, only_key lies _ .key₂ (fun _ => rfl) _ holds.long.2,
    only_wire lies _ (.gate x.gate i) G.base (congrArg some (lies.low i).2), Seen.known, Seen.home, (lies.low i).1, lies.plain.2.1]
  simp only [base_iff lies, Bool.false_eq_true, if_false]
  exact regroup_slot _ _ _ _ _ _ _ _ sixteen
theorem part_band (lies : Lies num x t) (κ) : @Eq Fq (x.part A u .long (.band κ) σ)
    (if κ ∈ x.doubt ∧ (num σ).val = 0 then (u σ).wire .long (.gate x.gate κ) else 0) := by
  rw [part_long, Seen.line, only_wire lies _ (.gate x.gate κ) G.base (congrArg some (lies.low κ).2)]
  simp only [Seen.known, ite_self, add_zero, base_iff lies, ite_and]
theorem off_slots {r : ℕ} (len : h.kept.y.length = 768) (off : r ∉ t.facts.slots) : r ≠ 0 ∧ Sign.nonce t h r = 0 := by
  simp only [Facts.slots, List.mem_filter, List.mem_range, decide_eq_true_eq] at off
  refine ⟨by omega, funext fun i => ?_⟩
  rw [nonce_at len, if_neg (by split <;> omega)]; rfl

theorem elsewhere (lies : Lies num x t) (holds : Holds num x u z k h) (len : h.kept.y.length = 768) :
    ∀ c y, ¬ givenIn p t c y (num σ).val → x.part A u c y σ = 0
  | .two, .top κ b, off => by rw [part_top, if_neg fun e => off (by rw [← e]; exact lies.top κ b)]
  | .two, .mark e, off => by
    have ne : x.lay.1.table e.1 e.2 ≠ σ := fun e' => off (by rw [← e']; exact (lies.bits _ _).1)
    rw [Seen.part, less_mark A lies, if_neg ne, Seen.crossAt, Seen.home, if_neg ne, add_zero]
  | .short, .fetch e g, off => by
    have ne := (held_iff lies e).not.1 off
    rw [Seen.part, Seen.crossAt, Seen.less, Seen.line, Seen.home, if_neg ne, if_neg ne, add_zero, add_zero]
  | .short, .shift e, off => by
    have ne := (held_iff lies e).not.1 off
    rw [Seen.part, less_shift A lies, if_neg ne, Seen.crossAt, Seen.home, if_neg ne, add_zero]
  | .long, .band κ, off => (part_band A lies κ).trans (if_neg fun e => off e.2)
  | .long, .release i, off => by
    obtain ⟨a, b⟩ := off_slots len off
    rw [← part_release A lies holds len, releasePart, b, if_neg a, add_zero]; rfl
  | .long, .low i, off => by
    obtain ⟨a, b⟩ := off_slots len off
    refine (part_low A lies holds len i).trans ?_
    rw [b, if_neg a]; simp [Mat.app, ringMul]

theorem piece_get {n : ℕ} (v : Vec n Fq) {first c i : ℕ} (hi : i < c) (κ : Fin (n * 256)) (e : κ.val = first + i) :
    (((((values v).drop first).take c)[i]! : ℕ) : Fq) = v κ := by
  have := values_get v κ.2
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hi, List.getElem?_drop, ← e] at this ⊢
  exact this

theorem givesOnSlots : GivesOnSlots := by
  intro X k s held gate a G num x u z σ
  dsimp only
  intro fits lies holds
  have len : held[a]!.kept.y.length = 768 := by have := fits.2.2.1.2.2.2.2.1.1; rwa [fits.2.1] at this
  refine ⟨elsewhere _ lies holds len, fun first n T e i hi κ b at' lane => ?_, fun P E e => ?_, fun ⟨P, j⟩ I O Z i => ?_, fun ⟨P, j⟩ L R M => ?_,
    fun first n V e i hi κ eκ => ?_, fun hg => ⟨fun top first n V e i hi κ eκ => ?_, fun first n M e le r0 i hi κ hκ eκ => ?_⟩⟩
  · have here : x.lay.1.top κ b = σ := (same num _ _).1 ((lies.top κ b).trans at'.symm)
    have := holds.top κ b
    rw [part_top, if_pos here, top_lane e _ z i hi, lane]
    subst here; exact this.symm
  · cases e; exact shift_slot lies.chal _ _ (holds.short σ).1 (holds.short σ).2 P
  · intro hi e1 e2 e3
    have near : (held[a]!.near (Script.number P)).Fits s.p (partKind (Script.number P)) := by
      cases P
      · exact fits.1.2.2.2
      · have := fits.2.2.1.2.2.2.2.2.2.2.2; rwa [fits.2.1] at this
      · have := fits.2.2.2.2.2.2.2.2.2.2.2.2; rwa [fits.2.2.2.1] at this
    have here : x.lay.1.short P j = σ := (held_iff lies ⟨P, j⟩).1 (List.mem_of_getElem? hi)
    obtain ⟨ub, ua, uz, -⟩ := holds.seats P j j.2
    rw [here] at ub ua uz
    obtain ⟨ez, dot⟩ := dot_lanes P j near hi e1 e2 e3
    refine ⟨by rw [less_shift _ lies, if_pos here, ez]; exact uz.symm, fun v E b l w hb hl => ?_⟩
    obtain ⟨left, inner, outer⟩ := dot v b l _ _ hb hl ub ua
    refine ⟨fun he => ⟨fun g => (inner E _ he g).trans (if_pos here).symm, Eq.trans ?_ (if_pos here).symm⟩,
      fun hw => (outer w _ hw).trans (if_pos here).symm⟩
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun g _ => by rw [left g, inner E _ he g]; rfl
  · intro at' n got e0 e1 e2
    cases e0; cases e1; cases e2
    have here : x.lay.1.table P j = σ := (same num _ _).1 ((lies.bits P j).1.trans at'.symm)
    obtain ⟨-, -, -, tables⟩ := holds.seats P j j.2
    rw [here] at tables
    have sums := marks_at (two_bits G.bit) n j.2 tables
    have pair (i : Fin 3) : x.markPair (u σ) ⟨P, j⟩ i = _ := (by rw [Seen.markPair, got] : _ = _).trans (sums.1 i)
    refine ⟨pair, ?_⟩
    rw [Seen.part, less_mark _ lies, if_pos here, Seen.crossAt, Seen.home, if_pos here, Seen.cross, Seen.line, got, sums.2]
    simp only [pair]
  · cases e; exact (piece_get _ hi κ eκ).trans (part_release _ lies holds len κ)
  · cases e
    rw [piece_get _ hi κ eκ, part_low _ lies holds len, lowPart_apply, top]
    split
    · next r0 => rw [← (base_iff lies).2 r0, hg]
    · rfl
  · rw [part_band _ lies, if_pos ⟨hκ, r0⟩, ← (base_iff lies).2 r0, hg, band_lane e le i hi, ← eκ]
    simp only [vector, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl

end Refine.Yedoma.Proof.Give
