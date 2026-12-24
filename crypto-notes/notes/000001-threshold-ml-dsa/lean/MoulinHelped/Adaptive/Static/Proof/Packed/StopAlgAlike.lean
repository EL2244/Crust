-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.StopAlgAlike`.
import MoulinHelped.Adaptive.Static.Proof.Check.Alike
import MoulinHelped.Adaptive.Static.Proof.Packed.StopAlgShift
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G} {v v' : Dealt}

def Coinless (t : Task G) (v v' : Dealt) : Prop :=
  v' false = v false ∧ ∀ n, n < top t true ∨ top t true + 32 ≤ n → v' true n = v true n
theorem Coinless.plain (h : Coinless t v v') {n : ℕ} {x : Affine} (hx : Plain t n x) : x v' = x v :=
  hx v v' fun e _ _ => congrFun h.1 e
theorem Coinless.kept (h : Coinless t v v') {n : ℕ} {x : Affine} (hx : KeptOnly t n x) : x v' = x v :=
  hx v v' fun e _ he => h.2 e (he.imp_right fun e' => by have := top_add_le (t := t); have := top_add_mid (t := t); omega)
theorem Coinless.mixed (h : Coinless t v v') (p : ℕ) : Packed.mixed t p v' = Packed.mixed t p v := by
  show v' false _ + v' false _ = v false _ + v false _
  rw [h.1]
theorem Coinless.slot (h : Coinless t v v') (s : ℕ) : Coinless t (atSlot t v s) (atSlot t v' s) :=
  ⟨funext fun _ => congrFun h.1 _, fun n hn => h.2 n hn⟩
theorem Coinless.ch_false (h : Coinless t v v') (n : ℕ) : ch t v' false n = ch t v false n := by
  simp only [ch, h.1]
theorem Coinless.ch_true (h : Coinless t v v') {n : ℕ} (hn : 32 ≤ n) : ch t v' true n = ch t v true n := by
  simp only [ch]
  congr 1
  funext c
  exact h.2 _ (.inr (by omega))
theorem weighed_congr {a a' : Affine → Fp} {l : List OpenedRelation} (r : MoulinMajority.Check.Kp)
    (h : ∀ y ∈ l, a' y.1.2 = a y.1.2 ∧ ∀ p ∈ y.1.1, a' p.1 = a p.1 ∧ a' p.2 = a p.2) : combined a' r l = combined a r l := by
  have hp {n : ℕ} {z : ℕ × (Affine × Affine)} (e : (prods l)[n]? = some z) : a' z.2.1 = a z.2.1 ∧ a' z.2.2 = a z.2.2 := by
    obtain ⟨y, hy, hq⟩ := mem_prods (List.mem_of_getElem? e)
    exact (h y hy).2 _ hq
  simp only [combined, MoulinMajority.Check.InnerProduct.mk.injEq]
  refine ⟨funext fun n => ?_, funext fun n => ?_, ?_⟩
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).1]
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).2]
  · refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    simp only [(h y.1 (List.fst_mem_of_mem_zipIdx hy)).1]
theorem onPoints_congr {a a' : Affine → Fp} {y : List (Affine × Affine) × Affine}
    (h : a' y.2 = a y.2 ∧ ∀ p ∈ y.1, a' p.1 = a p.1 ∧ a' p.2 = a p.2) : onPoints a' y = onPoints a y := by
  unfold onPoints
  rw [h.1]
  exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun p hp => by rw [(h.2 p hp).1, (h.2 p hp).2]))

variable {y : Course} (hy : Lists t y) (h : Coinless t v v')
include hy h
theorem Coinless.c₁ (x : ℕ) : Packed.c₁ t y v' x = Packed.c₁ t y v x := by
  have w : combined (read v') y.r₀.1 (y.l.map fun z => ((z.pairs, z.l), 0)) = combined (read v) y.r₀.1 (y.l.map fun z => ((z.pairs, z.l), 0)) :=
    weighed_congr _ fun z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have r := hy.reads.1 x hx
      exact ⟨h.plain r.1, fun p hp => ⟨h.plain (r.2.2 p hp).1, h.plain (r.2.2 p hp).2⟩⟩
  have m (p : ℕ) : read v' (Packed.mixed t p) = read v (Packed.mixed t p) := h.mixed p
  simp only [Packed.c₁, packedPart, w, m]
theorem Coinless.c₁' : Packed.c₁' t y v' = Packed.c₁' t y v := by
  have w : combined (read v') y.r₀.1 y.l' = combined (read v) y.r₀.1 y.l' := weighed_congr _ fun z hz =>
    have r := hy.reads.2 z hz
    ⟨h.kept r.1, fun p hp => ⟨h.kept (r.2 p hp).1, h.kept (r.2 p hp).2⟩⟩
  have z : (y.l.zipIdx.map fun z => ∑ s ∈ range t.slots, read v' (z.1.z s) • (y.r₀.1 ^ (z.2 + 1) * y.σ ^ (s + 1))) =
      y.l.zipIdx.map fun z => ∑ s ∈ range t.slots, read v (z.1.z s) • (y.r₀.1 ^ (z.2 + 1) * y.σ ^ (s + 1)) :=
    List.map_congr_left fun z hz => sum_congr rfl fun s hs => by
      rw [show read v' (z.1.z s) = read v (z.1.z s) from
        h.kept ((hy.reads.1 z.1 (List.fst_mem_of_mem_zipIdx hz)).2.1 s (mem_range.1 hs))]
  simp only [Packed.c₁', plainPart, w, z]
omit hy in
theorem Coinless.masks : mask2 t v' = mask2 t v ∧ mask4 t v' = mask4 t v :=
  ⟨funext fun _ => h.ch_true (by omega), funext fun _ => h.ch_true (by omega)⟩
theorem Coinless.c₃ (x : ℕ) : Packed.c₃ t y v' x = Packed.c₃ t y v x := by simp only [Packed.c₃, h.c₁ hy, h.ch_false]
theorem Coinless.c₃' : Packed.c₃' t y v' = Packed.c₃' t y v := by
  have k : 0 < (plan t).k1 := Nat.two_pow_pos _
  simp only [Packed.c₃', h.c₁' hy, h.masks.1, h.ch_true (show 32 ≤ 16 * (plan t).k1 + 16 by omega),
    h.ch_true (show 32 ≤ 16 * (plan t).k1 + 24 by omega)]
theorem Coinless.c₅ (x : ℕ) : Packed.c₅ t y v' x = Packed.c₅ t y v x := by simp only [Packed.c₅, h.c₃ hy]
theorem Coinless.c₅' : Packed.c₅' t y v' = Packed.c₅' t y v := by simp only [Packed.c₅', h.c₃' hy, h.masks.2]
theorem Coinless.fields (i : Party G) : field2 t y v' i = field2 t y v i ∧ field4 t y v' i = field4 t y v i := by
  constructor <;> funext e
  · simp only [field2, h.c₁ hy, h.c₁' hy, h.masks.1]
  · simp only [field4, h.c₃ hy, h.c₃' hy, h.masks.2]
theorem Coinless.gaps : gap1 t y v' = gap1 t y v ∧ gap3 t y v' = gap3 t y v ∧ gap5 t y v' = gap5 t y v := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gap1, fun s => (h.slot s).c₁ hy, h.c₁' hy]
  · simp only [gap3, fun s => (h.slot s).c₃ hy, h.c₃' hy]
  · simp only [gap5, fun s => (h.slot s).c₅ hy, h.c₅' hy]
theorem Coinless.met : Met t v' y.l y.l' ↔ Met t v y.l y.l' := by
  refine and_congr (forall₂_congr fun x hx => forall₂_congr fun s hs => ?_) (forall₂_congr fun x hx => ?_)
  · have r := hy.reads.1 x.1 (List.fst_mem_of_mem_zipIdx hx)
    have e : onPoints (read (atSlot t v' s)) (x.1.pairs, x.1.l) = onPoints (read (atSlot t v s)) (x.1.pairs, x.1.l) :=
      onPoints_congr ⟨(h.slot s).plain r.1, fun p hp => ⟨(h.slot s).plain (r.2.2 p hp).1, (h.slot s).plain (r.2.2 p hp).2⟩⟩
    rw [e, (h.slot s).kept (r.2.1 s hs)]
    simp only [rightOf, fun s => (h.slot s).mixed]
  · have r := hy.reads.2 x hx
    rw [show onPoints (read v') x.1 = onPoints (read v) x.1 from
      onPoints_congr ⟨h.kept r.1, fun p hp => ⟨h.kept (r.2 p hp).1, h.kept (r.2 p hp).2⟩⟩]
theorem Coinless.bad : Bad0 t y v' = Bad0 t y v ∧ Bad1 t y v' = Bad1 t y v ∧ Bad2 t y v' = Bad2 t y v := by
  have L (z : Course) (e : z.l = y.l) (e' : z.l' = y.l') : Lists t z := ⟨e ▸ e' ▸ hy.sizes, e ▸ e' ▸ hy.reads⟩
  refine ⟨?_, ?_, ?_⟩ <;> ext r
  · simp only [Bad0, mem_filter, h.met hy, (h.gaps (L { y with r₀ := (r.1, y.r₀.2), σ := r.2 } rfl rfl)).1]
  · simp only [Bad1, mem_filter, (h.gaps hy).1, (h.gaps (L { y with r₁ := r } rfl rfl)).2.1]
  · simp only [Bad2, mem_filter, (h.gaps hy).2.1, (h.gaps (L { y with r₂ := r } rfl rfl)).2.2]
end MoulinHelped.Adaptive.Packed.Halt
