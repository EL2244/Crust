import Refine.MoulinUnaided.Proof.Program.Bits
/-! # What the noise of an attempt and a block of nonces hold -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable (V : View) (R : Run) (p : program.Program)
/-- The sets of top bits whose products stand after no join, the first joins and the second join. -/
def Filled : ℕ → ℕ → Prop
  | 0, _ => False
  | 1, x => x ≠ 0 ∧ (x &&& 120 = x ∨ x &&& 7 = x)
  | _, x => x ≠ 0
/-- The masks that are taken after the pairs, r rounds and level joins. -/
def taken (r level : ℕ) : ℕ := 320 + ([0, 328, 491, 566, 596, 611].getD r 0) + ([0, 24, 234].getD level 0)
/-- The gadget of attempt a: with its pairs if paired, the comparisons cs before round r, and level joins. If rw, pairs
and sets do not wait, and if rc, the comparisons do not. -/
structure NoiseIs (N : gadgets.Noise) (a : ℕ) (paired : Bool) (cs : List Cmp) (r level : ℕ) (rw rc : Prop) (ls : List Lab) : Prop where
  numbers : N.numbers.val.length = 14 ∧ ∀ u < 14, let w := N.numbers.val[u]!
    Means V R p w (2 * (numOf a u).g) (bitOf V (numOf a u)) ∧ Rdys p w ∧ InRow w
  low : Means V R p N.low_bits 124 (fun j => V.bit (.nb (tn a) (.ofNat _ j))) ∧ Rdys p N.low_bits
  pairs : N.pairs.val.length = (if paired then 14 else 0) ∧ ∀ u < N.pairs.val.length, let w := N.pairs.val[u]!
    Means V R p w (numOf a u).g (pairOf V (numOf a u)) ∧ (rw → Rdys p w)
  masks : MasksAt V p N.masks 1165 (V.k.tryAt (tn a) + 764) (if paired then taken r level else 0)
  cmps : CmpsAre V R p N.comparisons cs r rc
  sets : N.sets.val.length = 256 ∧ ∀ c : Fin 2, ∀ x < 128, Filled level x → let w := N.sets.val[128 * c.val + x]!
    IsL V R p w (V.sets (tn a) c 2 (setOf x)) ∧ (rw → Rdy p w.val)
  range : Lab.good (.try (tn a) 0) ∈ ls → Lab.good (.try (tn a) 1) ∈ ls ∧ N.in_range.first.val = spotOf V ls (.good (.try (tn a) 0)) ∧
    N.in_range.first.val + 1 = spotOf V ls (.good (.try (tn a) 1))
/-- Block b after this many of its two rounds. If rdy, its products do not wait. -/
structure BlockIs (B : gadgets.NonceBlock) (b stage : ℕ) (rdy : Prop) : Prop where
  sign : SignsAre V p B.sign 11264 fun g => .sg (.ofNat _ b) (.ofNat _ g)
  sign_masks : Names V p B.sign_masks 11264 fun g => .mask (.sg (.ofNat _ b) (.ofNat _ g))
  left : Names V p B.product_masks.val[0]! 11264 fun g => .mask (.left (.lc (.ofNat _ b) (.ofNat _ g)))
  right : Names V p B.product_masks.val[1]! 11264 fun g => .mask (.right (.lc (.ofNat _ b) (.ofNat _ g)))
  sums : ∀ j < 3, Rdys p B.sums.val[j]! ∧ Means V R p B.sums.val[j]! 11264 fun g =>
    if j = 0 then V.half Moulin.Proof.Nonce.M (.ofNat _ b) (.ofNat _ g) else if j = 1 then V.half Moulin.Proof.Nonce.V (.ofNat _ b) (.ofNat _ g)
    else ∑ e, V.bit (.lc (.ofNat _ b) (.ofNat _ g) e)
  product : 1 ≤ stage → let τ (g : ℕ) := Factors.lc (.ofNat _ b) (.ofNat _ g)
    Means V R p B.product 11264 (fun g => V.twins (.left (τ g)) (.right (τ g)) (.twin (τ g))) ∧ (rdy → Rdys p B.product)
  nonces : 2 ≤ stage → Means V R p B.nonces 11264 (fun g => V.nx (.ofNat _ b) (.ofNat _ g)) ∧ (rdy → Rdys p B.nonces)

variable {V R p} {p' : program.Program} {ls ms : List Lab} {h c a b r level stage : ℕ} {paired : Bool} {cs : List Cmp}
  {rw rc rdy : Prop} {N : gadgets.Noise} {B : gadgets.NonceBlock}
theorem NoiseIs.mono (n : NoiseIs V R p N a paired cs r level rw rc ls) (l : Later R p p') :
    NoiseIs V R p' N a paired cs r level rw rc ls where
  numbers := ⟨n.numbers.1, fun u hu => let x := n.numbers.2 u hu; ⟨x.1.mono l, x.2.1.mono x.1.valid l, x.2.2⟩⟩
  low := ⟨n.low.1.mono l, n.low.2.mono n.low.1.valid l⟩
  pairs := ⟨n.pairs.1, fun u hu => let x := n.pairs.2 u hu; ⟨x.1.mono l, fun w => (x.2 w).mono x.1.valid l⟩⟩
  masks := n.masks.mono l
  cmps := n.cmps.mono l
  sets := ⟨n.sets.1, fun c x hx f => let y := n.sets.2 c x hx f; ⟨y.1.mono l, fun w => l.rdy _ y.1.1 (y.2 w)⟩⟩
  range := n.range
theorem NoiseIs.more (n : NoiseIs V R p N a paired cs r level rw rc ls) (hm : Lab.good (.try (tn a) 0) ∉ ms) :
    NoiseIs V R p N a paired cs r level rw rc (ls ++ ms) := by
  refine { n with range := fun hl => ?_ }
  have h0 : Lab.good (.try (tn a) 0) ∈ ls := (List.mem_append.1 hl).resolve_right hm
  obtain ⟨h1, e0, e1⟩ := n.range h0
  exact ⟨List.mem_append_left _ h1, by rw [e0, spotOf, spotOf, List.idxOf_append_of_mem h0],
    by rw [e1, spotOf, spotOf, List.idxOf_append_of_mem h1]⟩
theorem NoiseIs.ready (n : NoiseIs V R p N a paired cs r level rw rc ls) (w : p.waiting.val = []) :
    NoiseIs V R p N a paired cs r level True True ls :=
  { n with
    pairs := ⟨n.pairs.1, fun u hu => ⟨(n.pairs.2 u hu).1, fun _ _ _ => rdy_of_none w _⟩⟩
    cmps := n.cmps.ready w
    sets := ⟨n.sets.1, fun c x hx f => ⟨(n.sets.2 c x hx f).1, fun _ => rdy_of_none w _⟩⟩ }
theorem BlockIs.mono (n : BlockIs V R p B b stage rdy) (l : Later R p p') : BlockIs V R p' B b stage rdy where
  sign := n.sign.mono l
  sign_masks := n.sign_masks.mono l
  left := n.left.mono l
  right := n.right.mono l
  sums j hj := let x := n.sums j hj; ⟨x.1.mono x.2.valid l, x.2.mono l⟩
  product hs := let x := n.product hs; ⟨x.1.mono l, fun w => (x.2 w).mono x.1.valid l⟩
  nonces hs := let x := n.nonces hs; ⟨x.1.mono l, fun w => (x.2 w).mono x.1.valid l⟩
theorem BlockIs.ready (n : BlockIs V R p B b stage rdy) (w : p.waiting.val = []) : BlockIs V R p B b stage True :=
  { n with
    product := fun hs => ⟨(n.product hs).1, fun _ _ _ => rdy_of_none w _⟩
    nonces := fun hs => ⟨(n.nonces hs).1, fun _ _ _ => rdy_of_none w _⟩ }

/-! ## Steps that open nothing, and vectors that a loop fills -/
section Tools
variable {p'' : program.Program} {d d' : ℕ}
theorem Go.stays (g : Go V R p p' ls [] h c d) : St V R p' ls h (c + d) := by simpa using g.st
theorem Go.then0 (g : Go V R p p' ls [] h c d) (g' : Go V R p' p'' ls ms h (c + d) d') : Go V R p p'' ls ms h c (d + d') :=
  ⟨g.later.trans g'.later, by simpa only [Nat.add_assoc] using g'.st⟩
theorem Go.and0 (g : Go V R p p' ls ms h c d) (g' : Go V R p' p'' (ls ++ ms) [] h (c + d) d') :
    Go V R p p'' ls ms h c (d + d') := by simpa using g.trans g'
theorem St.listed (s : St V R p ls h c) (l : Listed R p p' d) : Go V R p p' ls [] h c d := s.quiet l.quiet

variable {α : Type} [Inhabited α] {P Q : ℕ → α → Prop} {k : ℕ} {l : List α}
/-- The list has k places, and place j meets P j. -/
def Fill (P : ℕ → α → Prop) (k : ℕ) (l : List α) : Prop := l.length = k ∧ ∀ j < k, P j l[j]!
theorem Fill.nil : Fill P 0 ([] : List α) := ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
theorem Fill.push (f : Fill P k l) {x : α} (hx : P k x) : Fill P (k + 1) (l ++ [x]) := by
  refine ⟨by simp [f.1], fun j hj => ?_⟩
  by_cases e : j = k
  · subst e
    rwa [getElem!_pos _ _ (by simp [f.1]), List.getElem_append_right (by rw [f.1]), List.getElem_singleton]
  · have hl : j < l.length := by rw [f.1]; omega
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left hl, ← getElem!_pos l j hl]
    exact f.2 j (by omega)
theorem Fill.imp (f : Fill P k l) (e : ∀ j < k, ∀ x, P j x → Q j x) : Fill Q k l := ⟨f.1, fun j hj => e j hj _ (f.2 j hj)⟩
theorem Fill.mem (f : Fill P k l) {x} (hx : x ∈ l) : ∃ j < k, P j x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  exact ⟨j, f.1 ▸ hj, by simpa only [getElem!_pos l j hj] using f.2 j (f.1 ▸ hj)⟩
theorem vec_gives (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val hi]
theorem slice_gives (v : Slice α) {i : Usize} (hi : i.val < v.val.length) : Slice.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val hi]
theorem array_gives {N : Usize} (v : Array α N) {i : Usize} (hi : i.val < N.val) :
    Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  have := v.property
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val i.val (by omega)]
theorem vec_push (v : alloc.vec.Vec α) (x : α) (h : v.val.length < 2 ^ 31) :
    alloc.vec.Vec.push v x ⦃ w => w.val = v.val ++ [x] ⦄ := by
  step as ⟨w, hw⟩
  exact hw
omit [Inhabited α] in
theorem deref_val (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp
end Tools
end Refine.MoulinUnaided.Prog
