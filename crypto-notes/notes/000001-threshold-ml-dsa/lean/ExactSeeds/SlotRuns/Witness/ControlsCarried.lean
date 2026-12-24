import ExactSeeds.SlotRuns.Witness.ControlsWeights
/-! # Control: the slot of a carried wire

A party keeps the slot with each point of a carried wire, and reads the point under the weights of this slot only. Points of one slot
that are read under the weights of another sum to another value, and one named point of `C⁺` moves this value to any element. For the mask
`ζ` of a test slot, parties that drop the rule act in each round as honest parties on another mask. Shift then opens a false value, the check
passes on it, and Mark tests another number than the one that the attempt needs. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
open SeedEngine (Points Triple)
open SeedEngine.Points (Shares)
variable {Γ : Profile} {G : Engine Γ} (d : Dealt G)

/-! ## A point under the weights of another slot -/

section Fill
variable {H R : Type} [CommRing R] (π : Points H R) (a b : R) (B : Finset H)
/-- The factor of the point of `l` in the value at `b` of the polynomial that a value at `a` and the points of `B` fix. -/
def factor (l : H) : R := (b - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) b
theorem shares_fill_at (v : R) (y : H → R) : π.Shares b Set.univ #B (π.fill a B v y) (v * π.phi a B b + ∑ l ∈ B, y l * factor π a b B l) :=
  ((Shares.phi ..).const_mul _).add (Shares.sum _ fun l hl =>
    (((((Shares.points ..).sub_const _).mul_const _).mul (Shares.phi _ _ _ _ _)).mono (d' := #B) (by
      rw [card_erase_of_mem hl]; have := card_pos.2 ⟨l, hl⟩; omega)).const_mul _)
variable {π a b}
theorem factor_unit (ha : π.Slot a) (hb : π.Slot b) (h : IsUnit (b - a)) (l : H) : IsUnit (factor π a b B l) :=
  (h.mul (ha.symm l).ringInverse).mul (IsUnit.prod_iff.2 fun m hm => (hb m).mul (π.apart _ _ (ne_of_mem_erase hm).symm).ringInverse)
end Fill
section Value
variable (c : Rg) (w : Wire c) (s n : G.Sl)
/-- The value at the slot `n` of the polynomial on which the points of the wire `w` in the slot `s` lie. -/
def readAt : G.P c := G.up c (d.val c w) * (G.pts c).phi ((G.slots c).a s) G.plus.1 ((G.slots c).a n) +
  ∑ l ∈ G.plus.1, d.named l c w s * factor (G.pts c) ((G.slots c).a s) ((G.slots c).a n) G.plus.1 l
theorem shares_readAt : (G.pts c).Shares ((G.slots c).a n) Set.univ #G.plus.1 (fun j => d.at (some j) c w s) (readAt d c w s n) :=
  shares_fill_at ..
/-- **Control, on points.** Under the weights of the slot `n`, the points of the slot `s` of more than `f` holders sum to this value. -/
theorem misread_sum {P : Finset G.H} (l : Γ.f < #P) :
    ∑ j ∈ P, (G.pts c).weight ((G.slots c).a n) P j * d.at (some j) c w s = readAt d c w s n :=
  (shares_readAt d c w s n).interpolate (Set.subset_univ _) (G.plus.2.trans_lt l)
/-- **Contrast.** Under the weights of their own slot they sum to the value of the wire, whatever points are named. -/
theorem own_slot_sum {P : Finset G.H} (l : Γ.f < #P) :
    ∑ j ∈ P, (G.pts c).weight ((G.slots c).a s) P j * d.at (some j) c w s = G.up c (d.val c w) :=
  ((laid d (Classical.arbitrary _) (Classical.arbitrary _) s).wire c w).interpolate (Set.subset_univ _) l
/-- The same values, with `y` as the named point of `l` on the wire `w` in the slot `s`. -/
def Dealt.rename (l : G.H) (y : G.P c) : Dealt G :=
  ⟨d.val, update d.named l (update (d.named l) c (update (d.named l c) w (update (d.named l c w) s y)))⟩
variable {s n}
/-- **One named point sets the value.** In another slot the value takes each element for exactly one named point of a member of `C⁺`. -/
theorem readAt_any (ne : n ≠ s) {l : G.H} (hl : l ∈ G.plus.1) : Bijective fun y => readAt (d.rename c w s l y) c w s n := by
  let k := factor (G.pts c) ((G.slots c).a s) ((G.slots c).a n) G.plus.1
  have unit : IsUnit (k l) := factor_unit _ ((G.slots c).slot s) ((G.slots c).slot n) ((G.slots c).apart _ _ ne) l
  have e (y) : readAt (d.rename c w s l y) c w s n = y * k l + readAt (d.rename c w s l 0) c w s n := by
    have r (y) : ∑ m ∈ G.plus.1.erase l, (d.rename c w s l y).named m c w s * k m = ∑ m ∈ G.plus.1.erase l, d.named m c w s * k m :=
      sum_congr rfl fun m hm => by simp only [Dealt.rename, update_of_ne (ne_of_mem_erase hm)]
    simp only [readAt, ← add_sum_erase _ _ hl]
    rw [r, r]
    simp only [Dealt.rename, update_self]
    ring
  rw [funext e]
  exact (Equiv.addRight _).bijective.comp unit.unit.mulRight_bijective
end Value

/-! ## What reads the mask `ζ` -/

/-- The hand with zeros for all masks `ζ`. -/
def blank (v : G.Hand) : G.Hand := ⟨fun | .short => (fun | .zeta .. => 0 | w => v.wire .short w) | c => v.wire c, v.mask⟩
section Reads
variable (A : Mat) (s : G.Seen)
theorem cross_blank (v : G.Hand) (e c x) : s.cross (blank v) e c x = s.cross v e c x := by cases c <;> cases x <;> rfl
theorem masked_blank (v : G.Hand) (c x) : (blank v).masked c x = v.masked c x := by cases c <;> cases x <;> rfl
theorem factors_blank (u : G.Hands) (n : G.Sl) : ∀ c p, s.factors (fun m => blank (u m)) n c p = s.factors u n c p
  | .two, _ | .short, .inl _ | .short, .inr _ => rfl
variable {s} {u u' : G.Hands} (b : ∀ m, blank (u m) = blank (u' m))
  (z : ∀ x m, s.slot .short (.shift x) .short (.zeta (s.owner x.1) x.1 x.2) = m →
    (u m).wire .short (.zeta (s.owner x.1) x.1 x.2) = (u' m).wire .short (.zeta (s.owner x.1) x.1 x.2))
include b z
theorem less_same (c x e m) : s.less A u c x e m = s.less A u' c x e m := by
  have l : s.line A (s.only u c x m) c x = s.line A (s.only u' c x m) c x := by
    have two (w) : (u m).wire .two w = (u' m).wire .two w := congrArg (·.wire .two w) (b m)
    have long (w) : (u m).wire .long w = (u' m).wire .long w := congrArg (·.wire .long w) (b m)
    have nonce (c x) : s.nonce (s.only u c x m) = s.nonce (s.only u' c x m) := funext fun i => by simp only [Seen.nonce, Seen.only, long]
    cases c <;> cases x <;> simp only [Seen.line, nonce] <;> simp only [Seen.only, two, long]
    split_ifs with k
    exacts [z _ _ k, rfl]
  rw [Seen.less, Seen.less, l, ← masked_blank, b, masked_blank]
omit z in
theorem crossAt_same (e c x m) : s.crossAt u e c x m = s.crossAt u' e c x m := by
  rw [Seen.crossAt, Seen.crossAt, ← cross_blank, b, cross_blank]
theorem folded_same (one c m) : s.folded A u one c m = s.folded A u' one c m := by
  have mask (m) : (u m).mask = (u' m).mask := congrArg (·.mask) (b m)
  have fac (n c p) : s.factors u n c p = s.factors u' n c p := by rw [← factors_blank, funext b, factors_blank]
  induction m with
  | zero => simp only [Seen.folded, Seen.batch, Seen.rest, less_same A b z, fac, mask]
  | succ m ih => rw [Seen.folded, Seen.folded, ih, funext fun i => show s.levelWire u c m i = s.levelWire u' c m i by
      simp only [Seen.levelWire, mask]]
theorem part_same (c x m) : s.part A u c x m = s.part A u' c x m := by rw [Seen.part, Seen.part, less_same A b z, crossAt_same b]
theorem term_same (one x m) : s.term A u one x m = s.term A u' one x m := by
  have mask (m) : (u m).mask = (u' m).mask := congrArg (·.mask) (b m)
  cases x <;> simp only [Seen.term, part_same A b z, folded_same A b z, mask]
theorem tested_same (one k w c i m) : s.tested A u one k w c i m = s.tested A u' one k w c i m := by
  simp only [Seen.tested, folded_same A b z, Seen.row, Seen.rest, less_same A b z, crossAt_same b]
end Reads

/-! ## Parties that read `ζ` in another slot -/

/-- The points of a party that holds the wire `w` in the slot `s` and takes this point wherever the wire is read. -/
def misread (w : ShortWire) (s : G.Sl) (y : G.Wires) : G.Wires := update y .short (update (y .short) w fun _ => y .short w s)
/-- The values with the wire `w` moved to the value that its points of the slot `s` have at the slot `n`. -/
def Dealt.moved (w : ShortWire) (s n : G.Sl) : Dealt G :=
  ⟨update d.val .short (update (d.val .short) w (readAt d .short w s n)), fun l => misread w s (d.named l)⟩
theorem moved_here (w : ShortWire) (s n : G.Sl) (j : G.H) : (d.moved w s n).at (some j) .short w n = d.at (some j) .short w s := by
  refine .symm (((shares_readAt d .short w s n).eq_fill ((G.slots .short).slot n) (Set.subset_univ _) trivial).trans ?_)
  simp only [Dealt.at, wires, Dealt.moved, misread, update_self]
  exact congrFun (Points.fill_congr _ _ _ fun l hl => Points.fill_mem ((G.slots .short).slot s) _ _ hl) j
theorem moved_blank (x P i) (s n : G.Sl) (t g o m) : blank ((d.moved (.zeta x P i) s n).hand t g o m) = blank (d.hand t g o m) := by
  refine congrArg (Hand.mk · _) (funext fun c => funext fun w => ?_)
  cases c
  · cases o <;> rfl
  · cases w <;> cases o <;> simp [Dealt.hand, hand, Dealt.at, wires, Dealt.moved, misread]
  · cases o <;> rfl
theorem misread_blank (x P i) (s : G.Sl) (y : G.Wires) (t g o m) : blank (hand (misread (.zeta x P i) s y) t g o m) = blank (hand y t g o m) := by
  refine congrArg (Hand.mk · _) (funext fun c => funext fun w => ?_)
  cases c
  · rfl
  · cases w <;> simp [hand, misread]
  · rfl

variable {d} {A : Mat} {t₀ : Vec 6 Fq} {t : G.Streams} {u : G.Sight} {x : Name} {P : Part} {i : ℕ} {s n : G.Sl}
/-- **Control, on all messages.** Let the run read the mask `ζ` of a test slot in the slot `n`, and let the parties take their points of the slot
`s` for it. In each round they send and test what honest parties send and test on the moved value. -/
theorem misread_message (V : G.Valid) (h : ∀ a, (u.seen a).owner P = x → (u.seen a).lay.1.zeta P i = n) (j : G.H) :
    message A t₀ (misread (.zeta x P i) s (d.at (some j))) t u j = speech A t₀ (d.moved (.zeta x P i) s n) t u j ∧
    ∀ v, toward A t₀ (misread (.zeta x P i) s (d.at (some j))) t u v j = toward A t₀ ((d.moved (.zeta x P i) s n).at (some j)) t u v j := by
  have b (g m) := (misread_blank x P i s (d.at (some j)) t g (some j) m).trans (moved_blank d x P i s n t g (some j) m).symm
  have z (a : ℕ) (y : Seat Γ.σ) (m) (e : (u.seen a).slot .short (.shift y) .short (.zeta ((u.seen a).owner y.1) y.1 y.2) = m) :
      misread (.zeta x P i) s (d.at (some j)) .short (.zeta ((u.seen a).owner y.1) y.1 y.2) m =
        (d.moved (.zeta x P i) s n).at (some j) .short (.zeta ((u.seen a).owner y.1) y.1 y.2) m := by
    by_cases k : (.zeta ((u.seen a).owner y.1) y.1 y.2 : ShortWire) = .zeta x P i
    · obtain ⟨k₁, rfl, rfl⟩ : (u.seen a).owner y.1 = x ∧ y.1 = P ∧ y.2 = i := by injection k with p q r; exact ⟨p, q, r⟩
      rw [Seen.slot, if_neg fun p => by exact (V.packs _ _ p).2] at e
      obtain rfl : n = m := (h a k₁).symm.trans e
      rw [k, moved_here, misread, update_self, update_self]
    · simp only [misread, update_self, update_of_ne k, Dealt.at, wires, Dealt.moved]
  have test (v) : toward A t₀ (misread (.zeta x P i) s (d.at (some j))) t u v j =
      toward A t₀ ((d.moved (.zeta x P i) s n).at (some j)) t u v j := by
    funext c
    simp only [toward, blinded, fun a => tested_same A (b (u.seen a).tag) (z a)]; rfl
  refine ⟨?_, test⟩
  simp only [speech, message, test, weighted, packet, fun a => term_same A (b (u.seen a).tag) (z a), fun a => part_same A (b (u.seen a).tag) (z a)]
  rfl
end ExactSeeds.SlotRuns.Witness
