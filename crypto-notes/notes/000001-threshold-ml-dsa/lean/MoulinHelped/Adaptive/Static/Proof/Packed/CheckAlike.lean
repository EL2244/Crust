-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckAlike`.
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckSumReads
import MoulinHelped.Adaptive.Static.Proof.Packed.SizePlaces
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

def Off (t : Task G) (U V' : Dealt) : Prop :=
  (∀ n, n < top t true ∨ mid t ≤ n ∧ n < (count t true).1 - 8 ∨ (count t true).1 ≤ n → V' true n = U true n) ∧
  ∀ n, ¬ (top t false ≤ n / t.slots ∧ n / t.slots < (count t false).1) → V' false n = U false n

theorem unmix_congr {α : Type} [AddCommGroup α] [Module Fp α] {x x' : ℕ → α} {N : ℕ} (hN : 256 ≤ N)
    (h : ∀ e < N, x' e = x e) {p : ℕ} (hp : p < N) : unmix x' p = unmix x p := by
  unfold unmix mix
  split_ifs with h1
  · exact congrArg _ (sum_congr rfl fun v hv => by rw [h v (by have := mem_range.1 hv; omega)])
  · exact h p hp
theorem first_congr_B {a a' : Affine → Fp} (x : ℕ) (r σ : MoulinMajority.Check.Kp) {l : List SlotRelation}
    (hl : ∀ z ∈ l, a' z.l = a z.l ∧ ∀ p ∈ z.pairs, a' p.1 = a p.1 ∧ a' p.2 = a p.2)
    (hm : ∀ q < polysPerVector t, a' (mixed t q) = a (mixed t q)) : packedPart t a' x r σ l = packedPart t a x r σ l := by
  have hw : combined a' r (l.map fun z => ((z.pairs, z.l), 0)) = combined a r (l.map fun z => ((z.pairs, z.l), 0)) :=
    weighed_congr' r fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact hl w hw
  unfold packedPart
  simp only [hw, MoulinMajority.Check.InnerProduct.mk.injEq, and_true]
  funext e
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · refine congrArg Neg.neg (sum_congr rfl fun u hu => ?_)
    have hu := mem_range.1 hu
    have hq : polysPerUnit t * u + e - (l.map (·.pairs.length)).sum - 1 < polysPerVector t := by
      have : polysPerUnit t * u + polysPerUnit t ≤ polysPerVector t := by
        unfold polysPerVector; rw [show 11 * polysPerUnit t * t.attempts = polysPerUnit t * (11 * t.attempts) by ring, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hu
      omega
    rw [hm _ hq]
  · rfl

variable {U V' : Dealt} (h : Off t U V')
include h
theorem Off.slot {s : ℕ} (hs : s < t.slots) {n : ℕ} (hn : n < top t false ∨ (count t false).1 ≤ n) :
    atSlot t V' s false n = atSlot t U s false n := by
  have e : (t.slots * n + s) / t.slots = n := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
  exact h.2 _ (by rw [e]; omega)
theorem Off.kept {n : ℕ} (hn : n < top t true ∨ mid t ≤ n ∧ n < (count t true).1 - 8 ∨ (count t true).1 ≤ n) :
    V' true n = U true n := h.1 n hn
theorem Off.plain_read {m : ℕ} {x : Affine} (hx : Plain t m x) {s : ℕ} (hs : s < t.slots) :
    read (atSlot t V' s) x = read (atSlot t U s) x :=
  hx _ _ fun _ _ he => h.slot hs he
theorem Off.kept_read {m : ℕ} {x : Affine} (hx : KeptOnly t m x) {v v' : Dealt} (hv : v true = U true) (hv' : v' true = V' true) :
    read v' x = read v x :=
  hx _ _ fun e _ he => by rw [hv, hv']; exact h.kept he
theorem Off.mixed (F : Facts t) {s : ℕ} (hs : s < t.slots) {q : ℕ} (hq : q < polysPerVector t) :
    read (atSlot t V' s) (Packed.mixed t q) = read (atSlot t U s) (Packed.mixed t q) := by
  have h1 : mixAt t q < top t false := lt_of_lt_of_le (F.mixAt_lt hq) (by rw [top_false]; omega)
  have h2 : (count t false).1 ≤ place t false 5 + q := by rw [place_false_5]; omega
  rw [read_mixed, read_mixed, h.slot hs (.inl h1), h.slot hs (.inr h2)]
variable {y : Course}
theorem Off.c₁ (F : Facts t) (hy : Lists t y) {s : ℕ} (hs : s < t.slots) (x : ℕ) :
    Packed.c₁ t y (atSlot t V' s) x = Packed.c₁ t y (atSlot t U s) x :=
  first_congr_B x _ _ (fun z hz => ⟨h.plain_read (hy.reads.1 z hz).1 hs, fun p hp =>
    ⟨h.plain_read ((hy.reads.1 z hz).2.2 p hp).1 hs, h.plain_read ((hy.reads.1 z hz).2.2 p hp).2 hs⟩⟩)
    fun _ hq => h.mixed F hs hq
theorem Off.c₁' (hy : Lists t y) : Packed.c₁' t y V' = Packed.c₁' t y U :=
  second_congr t _ _ (fun z hz => ⟨h.kept_read (hy.reads.2 z hz).1 rfl rfl, fun p hp =>
    ⟨h.kept_read ((hy.reads.2 z hz).2 p hp).1 rfl rfl, h.kept_read ((hy.reads.2 z hz).2 p hp).2 rfl rfl⟩⟩)
    fun z hz s hs => h.kept_read ((hy.reads.1 z hz).2.1 s hs) rfl rfl
theorem Off.right (F : Facts t) (j : ℕ) {s : ℕ} (hs : s < t.slots) : rightOf t V' j s = rightOf t U j s := by
  have hCk : 256 ≤ polysPerUnit t * t.slots := F.units.1
  have hC : 0 < polysPerUnit t := by have := F.c_pos; omega
  unfold rightOf
  dsimp only
  split_ifs with hj
  · refine unmix_congr hCk (fun e he => ?_) ?_
    · have he' : e / polysPerUnit t < t.slots := (Nat.div_lt_iff_lt_mul hC).2 (by rw [Nat.mul_comm]; exact he)
      refine h.mixed F he' ?_
      have h1 := Nat.mod_lt e hC
      have h2 : (j - (2 * roots t + zeroed t 4)) / polysPerUnit t < 11 * t.attempts :=
        (Nat.div_lt_iff_lt_mul hC).2 (by have := hj.2; unfold polysPerVector at this; nlinarith)
      have h3 := Nat.div_add_mod (j - (2 * roots t + zeroed t 4)) (polysPerUnit t)
      have h4 : polysPerUnit t * ((j - (2 * roots t + zeroed t 4)) / polysPerUnit t) + polysPerUnit t ≤ polysPerVector t := by
        unfold polysPerVector; rw [show 11 * polysPerUnit t * t.attempts = polysPerUnit t * (11 * t.attempts) by ring, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ h2
      omega
    · have := Nat.mod_lt (j - (2 * roots t + zeroed t 4)) hC
      nlinarith
  · rfl
theorem Off.met (F : Facts t) (hy : Lists t y) : Met t V' y.l y.l' ↔ Met t U y.l y.l' := by
  have e1 (x : SlotRelation × ℕ) (hx : x ∈ y.l.zipIdx) (s : ℕ) (hs : s < t.slots) :
      onPoints (read (atSlot t V' s)) (x.1.pairs, x.1.l) = onPoints (read (atSlot t U s)) (x.1.pairs, x.1.l) := by
    have hr := hy.reads.1 x.1 (List.fst_mem_of_mem_zipIdx hx)
    simp only [onPoints, h.plain_read hr.1 hs]
    exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun p hp => by
      rw [h.plain_read (hr.2.2 p hp).1 hs, h.plain_read (hr.2.2 p hp).2 hs]))
  have e2 (x : SlotRelation × ℕ) (hx : x ∈ y.l.zipIdx) (s : ℕ) (hs : s < t.slots) :
      x.1.z s (atSlot t V' s) = x.1.z s (atSlot t U s) :=
    h.kept_read ((hy.reads.1 x.1 (List.fst_mem_of_mem_zipIdx hx)).2.1 s hs) rfl rfl
  have e3 (x : OpenedRelation) (hx : x ∈ y.l') : onPoints (read V') x.1 = onPoints (read U) x.1 := by
    have hr := hy.reads.2 x hx
    simp only [onPoints, h.kept_read hr.1 rfl rfl]
    exact congrArg (· + _) (congrArg List.sum (List.map_congr_left fun p hp => by
      rw [h.kept_read (hr.2 p hp).1 rfl rfl, h.kept_read (hr.2 p hp).2 rfl rfl]))
  unfold Met MoulinHelped.Adaptive.Met
  refine and_congr (forall₂_congr fun x hx => forall₂_congr fun s hs => ?_) (forall₂_congr fun x hx => ?_)
  · rw [e1 x hx s hs, e2 x hx s hs, h.right F x.2 hs]
  · rw [e3 x hx]
end MoulinHelped.Adaptive.Packed.Check
