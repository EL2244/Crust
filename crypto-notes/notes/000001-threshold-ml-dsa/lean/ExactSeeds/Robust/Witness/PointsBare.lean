import ExactSeeds.Robust.Witness.PointsBase
/-! # Control: one slot for bare places

Low goes as bare points, with no word. The rule reads the nonce, the key and the gate in one slot, so the points lie on one sharing of
degree `f`, which the value and the points of `C⁺` fix. Let the gate be read in another slot. A panel then weighs each part for its own slot, so
that its messages add up to the value. Two honest messages are then two equations in the gate and in the rest of the form, and they give
`A z - c t` with no gate. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open Shares (Rg Seat Place Product Wire)
variable {Γ : Profile} {G : Engine Γ}

/-! ## Two slots give two equations -/

section Ring
variable {H R : Type} [CommRing R] (π : Points H R) (P B : Finset H)
/-- The factor of a value at the slot `a` in the weighted point of `j`, where the points of `B` are known. -/
def slotFactor (a : R) (j : H) : R := π.weight a P j * π.phi a B (π.x j)
/-- The determinant of the equations of `j` and `l` in values at the slots `a` and `b`. -/
def slotDet (a b : R) (j l : H) : R := slotFactor π P B a j * slotFactor π P B b l - slotFactor π P B a l * slotFactor π P B b j
variable {π P B} {a b : R} {j l : H}
theorem fill_split (v : R) (y : H → R) : π.fill a B v y j = v * π.phi a B (π.x j) + π.fill a B 0 y j := by
  simp only [Points.fill, zero_mul, zero_add]
theorem isUnit_slotDet (ha : π.Slot a) (hb : π.Slot b) (ne : IsUnit (a - b)) (hj : j ∈ P) (hj' : j ∉ B) (hl : l ∈ P) (hl' : l ∉ B)
    (jl : j ≠ l) : IsUnit (slotDet π P B a b j l) := by
  have w (c : R) {i k : H} (hk : k ∈ P) (n : k ≠ i) : π.weight c P i =
      (c - π.x k) * (∏ u ∈ (P.erase i).erase k, (c - π.x u)) * ∏ u ∈ P.erase i, Ring.inverse (π.x i - π.x u) := by
    rw [Points.weight, prod_mul_distrib, mul_prod_erase _ (fun u => c - π.x u) (mem_erase.2 ⟨n, hk⟩)]
  have inv {x : R} (h : IsUnit x) : IsUnit (Ring.inverse x) := h.ringInverse
  have e : slotDet π P B a b j l = (a - b) * (π.x l - π.x j) *
      ((∏ u ∈ (P.erase j).erase l, (a - π.x u)) * ∏ u ∈ (P.erase j).erase l, (b - π.x u)) *
      ((∏ u ∈ P.erase j, Ring.inverse (π.x j - π.x u)) * ∏ u ∈ P.erase l, Ring.inverse (π.x l - π.x u)) *
      (π.phi a B (π.x j) * π.phi b B (π.x l)) := by
    have p : π.phi a B (π.x l) * π.phi b B (π.x j) = π.phi a B (π.x j) * π.phi b B (π.x l) := by
      simp only [Points.phi, prod_mul_distrib]; ring
    rw [slotDet, slotFactor, slotFactor, slotFactor, slotFactor, mul_mul_mul_comm (π.weight a P l), p,
      w a hl jl.symm, w b hl jl.symm, w a hj jl, w b hj jl,
      erase_right_comm (s := P) (a := l)]
    ring
  rw [e]
  exact ((((ne.mul (π.apart _ _ jl.symm)).mul ((IsUnit.prod_iff.2 fun u _ => ha u).mul (IsUnit.prod_iff.2 fun u _ => hb u))).mul
    ((IsUnit.prod_iff.2 fun u h => inv (π.apart _ _ (ne_of_mem_erase h).symm)).mul
      (IsUnit.prod_iff.2 fun u h => inv (π.apart _ _ (ne_of_mem_erase h).symm)))).mul
    ((Points.isUnit_phi ha hj').mul (Points.isUnit_phi hb hl')))
end Ring

/-! ## Low with its gate in another slot -/

section Low
variable (A : Mat) (s : G.Seen) (k : Fin (6 * 256)) (n : G.Sl) (P : Finset G.H)
/-- The form of Low less its gate, on the points of a store in the slot of the residues. -/
def ungated (h : G.Store) : Fq := s.part A h false .long (.low k) s.slot - h.wire .long (.gate s.gate k) s.slot
/-- The message of `j` in the panel `P` if the gate is read in the slot `n`: each part with the weight of its slot, and no word. -/
def twoSlots (j : G.H) (h : G.Store) : Fq :=
  G.ptsQ.weight (G.slotsQ.a s.slot) P j * ungated A s k h + G.ptsQ.weight (G.slotsQ.a n) P j * h.wire .long (.gate s.gate k) n
/-- The share of the named points of `C⁺` in this message. -/
def namedPart (named : G.H → G.Wires) (j : G.H) : Fq :=
  G.ptsQ.weight (G.slotsQ.a s.slot) P j * G.ptsQ.fill (G.slotsQ.a s.slot) G.plus.1 0 (fun l => ungated A s k ⟨named l, 0, 0, 0, 0⟩) j +
    G.ptsQ.weight (G.slotsQ.a n) P j * G.ptsQ.fill (G.slotsQ.a n) G.plus.1 0 (fun l => named l .long (.gate s.gate k) n) j
/-- What the coordinator computes from the messages `m` of `j` and `m'` of `l`, the view and the named points. -/
def solve (named : G.H → G.Wires) (j l : G.H) (m m' : Fq) : Fq :=
  Ring.inverse (slotDet G.ptsQ P G.plus.1 (G.slotsQ.a s.slot) (G.slotsQ.a n) j l) *
    (slotFactor G.ptsQ P G.plus.1 (G.slotsQ.a n) l * (m - namedPart A s k n P named j) -
      slotFactor G.ptsQ P G.plus.1 (G.slotsQ.a n) j * (m' - namedPart A s k n P named l))
/-- The public key for the values of the key. -/
def Dealt.pk (d : Dealt G) : Vec 6 Fq := A.app (fun i => d.val .long (.key₁ i)) + fun k => d.val .long (.key₂ k)
/-- The response `z = y + c s₁`, the value of Release. -/
def Dealt.response (d : Dealt G) (t : G.Streams) : Vec 5 Fq := fun i => formAt A d t s false .long (.release i)
variable (d : Dealt G) (t : G.Streams)

theorem ungated_congr {h h' : G.Store} (e : h.wire = h'.wire) : ungated A s k h = ungated A s k h' := by
  cases h; cases h'; cases e; rfl
theorem shares_gate : Sh G.ptsQ (G.slotsQ.a n) Γ.f (fun j => (d.own t j).wire .long (.gate s.gate k) n) (d.val .long (.gate s.gate k)) :=
  (d.spread t).wire .long _ n
theorem shares_ungated : Sh G.ptsQ (G.slotsQ.a s.slot) Γ.f (fun j => ungated A s k (d.own t j)) (ungated A s k (d.flat t)) :=
  ((d.spread t).part_long A s false _ _).sub ((d.spread t).wire .long _ _)
theorem low_value : formAt A d t s false .long (.low k) = ungated A s k (d.flat t) + d.val .long (.gate s.gate k) :=
  (part_flat s false (.inr rfl)).symm.trans (sub_add_cancel ..).symm
/-- On values the form less its gate is a public term less `A z - c t`. -/
theorem ungated_value : ungated A s k (d.flat t) =
    (4190208 - (s.tops k).val) * (16 : Fq)⁻¹ - (A.app (d.response A s t) - scale s.c (d.pk A)) k := by
  have z : d.response A s t = s.nonce (d.hand t s) + scale s.c fun i => d.val .long (.key₁ i) := funext fun i => by
    show (0 : Fq) + (s.nonce (d.hand t s) i + scale s.c (fun i => d.val .long (.key₁ i)) i) + 0 - 0 = _
    rw [zero_add, add_zero, sub_zero, Pi.add_apply]
  have v : formAt A d t s false .long (.low k) = (0 : Fq) + (-16 * A.app (s.nonce (d.hand t s)) k * (16 : Fq)⁻¹ +
    scale s.c (fun k => d.val .long (.key₂ k)) k + d.val .long (.gate s.gate k)) + (4190208 - (s.tops k).val) * (16 : Fq)⁻¹ - 0 := rfl
  have i : (16 : Fq) * (16 : Fq)⁻¹ = 1 := ZMod.mul_inv_of_unit _ (IsUnit.of_mul_eq_one (7856641 : Fq) (by decide))
  rw [eq_sub_of_add_eq (low_value A s k d t).symm, v, z, Dealt.pk, app_add, app_scale, scale_add]
  simp only [Pi.sub_apply, Pi.add_apply]
  linear_combination -A.app (s.nonce (d.hand t s)) k * i
/-- The message is linear in the two values. -/
theorem twoSlots_eq (j : G.H) : twoSlots A s k n P j (d.own t j) =
    slotFactor G.ptsQ P G.plus.1 (G.slotsQ.a s.slot) j * ungated A s k (d.flat t) +
      slotFactor G.ptsQ P G.plus.1 (G.slotsQ.a n) j * d.val .long (.gate s.gate k) + namedPart A s k n P d.named j := by
  have a := ((shares_ungated A s k d t).mono G.plus.2.ge).eq_fill (G.slotsQ.slot _) (Set.subset_univ _) (Set.mem_univ j)
  have b := ((shares_gate s k n d t).mono G.plus.2.ge).eq_fill (G.slotsQ.slot _) (Set.subset_univ _) (Set.mem_univ j)
  rw [Points.fill_congr _ _ _ (y' := fun l => ungated A s k ⟨d.named l, 0, 0, 0, 0⟩) fun l hl =>
    ungated_congr A s k (wires_mem d.val d.named hl), fill_split] at a
  rw [Points.fill_congr _ _ _ (y := fun l => (d.own t l).wire .long (.gate s.gate k) n)
    (y' := fun l => d.named l .long (.gate s.gate k) n) fun l hl => congrFun₃ (wires_mem d.val d.named hl) _ _ _, fill_split] at b
  rw [twoSlots, a, b, namedPart, slotFactor, slotFactor]
  ring
variable {n P}
/-- With the gate in any slot, the messages of a panel of more than `f` add up to the value of Low. -/
theorem twoSlots_sum (l : Γ.f < #P) : ∑ j ∈ P, twoSlots A s k n P j (d.own t j) = formAt A d t s false .long (.low k) := by
  simp only [twoSlots, sum_add_distrib]
  rw [(shares_ungated A s k d t).interpolate (Set.subset_univ _) l, (shares_gate s k n d t).interpolate (Set.subset_univ _) l, low_value]
/-- **Control: the gate of Low in another slot.** Let two members of the panel lie outside `C⁺`. Their messages, the view and the named points
give the public term of Low less `A z - c t`, whatever the gate and the streams are. -/
theorem other_slot_shows (ne : n ≠ s.slot) {j l : G.H} (hj : j ∈ P \ G.plus.1) (hl : l ∈ P \ G.plus.1) (jl : j ≠ l) :
    solve A s k n P d.named j l (twoSlots A s k n P j (d.own t j)) (twoSlots A s k n P l (d.own t l)) =
      (4190208 - (s.tops k).val) * (16 : Fq)⁻¹ - (A.app (d.response A s t) - scale s.c (d.pk A)) k := by
  have u := isUnit_slotDet (G.slotsQ.slot _) (G.slotsQ.slot _) (G.slotsQ.apart _ _ ne.symm) (mem_sdiff.1 hj).1 (mem_sdiff.1 hj).2
    (mem_sdiff.1 hl).1 (mem_sdiff.1 hl).2 jl
  rw [← ungated_value, solve, twoSlots_eq, twoSlots_eq]
  refine (congrArg _ ?_).trans (Ring.inverse_mul_cancel_left _ (ungated A s k (d.flat t)) u)
  rw [slotDet]
  ring
/-- So two lists of values with the same named points give these two members other messages if `A z - c t` differs, also where the value of Low
is the same. -/
theorem other_slot_tells (ne : n ≠ s.slot) {j l : G.H} (hj : j ∈ P \ G.plus.1) (hl : l ∈ P \ G.plus.1) (jl : j ≠ l) {d' : Dealt G} (t' : G.Streams)
    (same : d.named = d'.named) (far : (A.app (d.response A s t) - scale s.c (d.pk A)) k ≠ (A.app (d'.response A s t') - scale s.c (d'.pk A)) k) :
    (twoSlots A s k n P j (d.own t j), twoSlots A s k n P l (d.own t l)) ≠
      (twoSlots A s k n P j (d'.own t' j), twoSlots A s k n P l (d'.own t' l)) := fun e => by
  have a := other_slot_shows A s k d t ne hj hl jl
  rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2, same, other_slot_shows A s k d' t' ne hj hl jl] at a
  exact far (sub_right_injective a).symm
/-- Each value of Low occurs beside each `A z - c t`: a list of values can be changed in its gate alone so that Low takes the value `V`. -/
theorem gate_masks (V : Fq) : ∃ d' : Dealt G, d'.named = d.named ∧ d'.pk A = d.pk A ∧ d'.response A s t = d.response A s t ∧
    formAt A d' t s false .long (.low k) = V := by
  let val : (c : Rg) → Wire c → c.V := fun
    | .long, .gate .. => V - ungated A s k (d.flat t)
    | c, w => d.val c w
  have r : Dealt.response A s ⟨val, d.named⟩ t = d.response A s t := rfl
  refine ⟨⟨val, d.named⟩, rfl, rfl, r, ?_⟩
  rw [low_value, ungated_value, r, show Dealt.pk A ⟨val, d.named⟩ = d.pk A from rfl, ← ungated_value]
  exact add_sub_cancel ..
end Low

/-! ## The rule: one slot -/

section One
variable {A : Mat} {t₀ : Vec 6 Fq} {u : G.Sight} {a : Fin G.most}
theorem holds_long {b b' : ℕ} : ∀ {w}, u.Holds t₀ b (.plain .long w) → u.Holds t₀ b' (.plain .long w) → b = b'
  | .low _, ⟨_, e⟩, ⟨_, e'⟩ => by cases e.symm.trans e'; rfl
  | .band _, ⟨_, _, e, _⟩, ⟨_, _, e', _⟩ => by cases e.symm.trans e'; rfl
  | .release _, e, e' => by cases (show u.step t₀ = _ from e).symm.trans e'; rfl
/-- A bare element carries one place. -/
theorem places_long {w} (h : u.Holds t₀ a (.plain .long w)) : u.places t₀ (.bare w : G.Elem .long) = {(a, w)} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, h, rfl⟩, fun ⟨a', w'⟩ h' => ?_⟩
  obtain ⟨-, k, rfl : w' = w⟩ := mem_filter.1 h'
  exact Prod.ext (Fin.ext (holds_long k h)) rfl
/-- With the gate in the slot of the residues, the message of the control is the bare point of the parties times its weight. -/
theorem twoSlots_own {k} (h : u.Holds t₀ a (.plain .long (.low k))) (P : Finset G.H) (j : G.H) (x : G.Store) :
    twoSlots A (u.seen a) k (u.seen a).slot P j x = G.ptsQ.weight (G.slotsQ.a (u.seen a).slot) P j * u.message A t₀ j x .long (.bare (.low k)) := by
  rw [message_bare (places_long h), twoSlots, ← mul_add, ungated, sub_add_cancel]
  rfl
/-- **Contrast.** At Low, Band and Release the bare point of each holder is the point of the polynomial through the value of the place and the
points that the named points give `C⁺`, whatever the streams are. -/
theorem one_slot_follows {w} (h : u.Holds t₀ a (.plain .long w)) (d : Dealt G) (t : G.Streams) (j : G.H) :
    speech A t₀ d t u j .long (.bare w) = G.ptsQ.fill (G.slotsQ.a (u.seen a).slot) G.plus.1 (formAt A d t (u.seen a) false .long w)
      (fun l => u.message A t₀ l ⟨d.named l, 0, 0, 0, 0⟩ .long (.bare w)) j := by
  simp only [speech, message_bare (places_long h)]
  have s := (((d.spread t).part_long A (u.seen a) u.full w (u.seen a).slot).mono G.plus.2.ge).congr (fun _ _ => rfl)
    (part_flat (u.seen a) u.full (.inr rfl))
  refine (s.eq_fill (G.slotsQ.slot _) (Set.subset_univ _) trivial).trans (congrFun (Points.fill_congr _ _ _ fun l hl => ?_) j)
  rw [Dealt.own, wires_mem _ _ hl]
  rfl
/-- **Contrast.** Two lists of values with the same named points and the same value at a bare place give the same bare points there. -/
theorem one_slot_same {w} (h : u.Holds t₀ a (.plain .long w)) {d d' : Dealt G} (t t' : G.Streams) (same : d.named = d'.named)
    (value : formAt A d t (u.seen a) false .long w = formAt A d' t' (u.seen a) false .long w) (j : G.H) :
    speech A t₀ d t u j .long (.bare w) = speech A t₀ d' t' u j .long (.bare w) := by
  rw [one_slot_follows h, one_slot_follows h, same, value]
end One
end ExactSeeds.Robust.Witness.Controls
