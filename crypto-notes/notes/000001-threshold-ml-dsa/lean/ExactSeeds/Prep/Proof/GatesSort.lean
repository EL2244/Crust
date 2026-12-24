import ExactSeeds.Prep.Proof.GatesTree
import ExactSeeds.Prep.Proof.GatesPick
import ExactSeeds.Prep.Proof.GatesSlot
/-! # Gates for the slots of a part -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Sorter Sizes
open scoped BigOperators

variable {W : World} {S : Finset (Gate W)} {τ : ℕ}

theorem Flat.above {a : W.Ω → Row} (h : Flat S τ a) (cap r : ℕ) : Known S τ fun ω => above cap (a ω) r := .sum _ fun k _ => h k
theorem filled {ν : W.Ω → Bit} {x : W.Ω → Row} {n : ℕ} (hν : Known S τ ν) (h : ∀ r < n - 1, Known S τ (x · (r + 1))) :
    Flat S τ fun ω => fill (ν ω) n (x ω) := by
  have all (r) (a : r ≠ 0) (b : r < n) : Known S τ (x · r) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero a
    exact h r (by omega)
  exact fun r => .cond (fun _ => hν.add (.sum _ fun s hs => all s (Nat.ne_of_gt (mem_Ico.1 hs).1) (mem_Ico.1 hs).2))
    fun a => .cond (all r a) fun _ => .zero

variable (L : Layout) {φ : W.Ω → Row} {pay : W.Ω → ℕ → Row}
/-- Step 4 for one slot, from the counts, the offsets and the total. -/
theorem oneSlot (j : ℕ) (hφ : Flat S τ φ) (hp : ∀ p, ∀ i < 11, Known S (τ + 2) (pay · p i))
    (leaf : ∀ b < L.size, Flat S τ fun ω => L.leaf (φ ω) b) (before : ∀ b ≤ L.size, Flat S τ fun ω => L.before (φ ω) b)
    (total : Flat S τ fun ω => L.total (φ ω)) :
    Builds S ((min L.block (j + 1) - 1 + 96) • (1, L.size) + (25, 57) + (11, 88)) fun T =>
      (Flat T (τ + 9) fun ω => L.place (φ ω) j) ∧ ∀ i < 11, Known T (τ + 10) fun ω => L.got (φ ω) (pay ω) j i := by
  have sel (b) (hb : b ∈ range L.size) : Known S τ fun ω => L.sel (φ ω) j b :=
    ((before b (mem_range.1 hb).le).upto j).add ((before (b + 1) (mem_range.1 hb)).upto j)
  have nu : Known S (τ + 1) fun ω => L.nu (φ ω) j := (total.above L.slots j).mono (Nat.le_succ _)
  have rank := Builds.each (min L.block (j + 1) - 1) fun r _ => dot (range L.size)
    (f := fun ω b => L.before (φ ω) b (j - (r + 1))) (g := fun ω b => above L.block (L.leaf (φ ω) b) (r + 1))
    (fun b hb => before b (mem_range.1 hb).le _) fun b hb => (leaf b (mem_range.1 hb)).above ..
  have flags := Builds.each 8 fun t _ => dot (range L.size) (g := fun ω b => φ ω (8 * b + t)) sel fun _ _ => hφ _
  have pays := Builds.each 8 fun t _ => Builds.each 11 fun i hi => dot (range L.size) (g := fun ω b => pay ω (8 * b + t) i)
    (fun b hb => (sel b hb).mono (Nat.le_add_right τ 2)) fun _ _ => hp _ i hi
  refine (((rank.and flags).and pays).bind fun T s ⟨⟨rank, flags⟩, pays⟩ =>
    (picked (min L.block (j + 1)) (f := fun ω => L.fetch (φ ω) j (φ ω)) (ρ := fun ω => L.rank (φ ω) j) flags
      (filled (nu.up s) rank) (nu.up s)).bind fun U u one =>
    (Builds.each 11 fun i hi => dot (range 8) (f := fun ω => L.one (φ ω) j) (g := fun ω => L.fetch (φ ω) j (pay ω · i))
      (fun t ht => one t (mem_range.1 ht)) fun t ht => ((pays t (mem_range.1 ht) i hi).up u).mono (by omega)).imp
        fun V v got => ⟨fun i => .cond (fun _ => .sum _ fun t ht => (one t (mem_range.1 (mem_filter.1 ht).1)).up v) fun _ =>
          .sum _ fun b hb => ((sel b (mem_filter.1 hb).1).up (s.trans (u.trans v))).mono (by omega), got⟩).mono ?_
  simp only [card_range, add_smul, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
  omega
/-- The sorting of a part. -/
theorem sorted (L : Layout) {φ : W.Ω → Row} {pay : W.Ω → ℕ → Row} (hφ : Flat S τ φ)
    (hp : ∀ p, ∀ i < 11, Known S (τ + 5) (pay · p i)) : Builds S (sorting L) fun T =>
      Known T (τ + sortRounds L) (fun ω => L.ok (φ ω)) ∧ ∀ j < L.slots, Known T (τ + sortRounds L) (fun ω => L.nu (φ ω) j) ∧
        (Flat T (τ + (sortRounds L - 1)) fun ω => L.place (φ ω) j) ∧
        ∀ i < 11, Known T (τ + sortRounds L) fun ω => L.got (φ ω) (pay ω) j i := by
  have le : 13 ≤ sortRounds L := Nat.le_add_left ..
  refine ((offsets L hφ).seq fun T s ⟨leaf, before, total⟩ => Builds.below L.slots fun j _ =>
    oneSlot L j ((hφ.up s).mono (Nat.le_add_right ..)) (fun p i hi => ((hp p i hi).up s).mono (by omega)) leaf before total).imp
      fun T _ ⟨⟨_, _, total⟩, h⟩ => ?_
  exact ⟨(total.upto _).mono (by omega), fun j hj => ⟨(total.above ..).mono (by omega), (h j hj).1.mono (by omega),
    fun i hi => ((h j hj).2 i hi).mono (by omega)⟩⟩
/-- The sorting and the wires of all slots, with the mask lines `x`. The bit `1 + b₄` is added if `low` holds. -/
theorem slotted (L : Layout) (low : Prop) {φ : W.Ω → Row} {pay : W.Ω → ℕ → Row} {x : W.Ω → ℕ → ℕ} (hφ : Flat S τ φ)
    (hp : ∀ p, ∀ i < 11, Known S (τ + 5) (pay · p i)) (hx : ∀ j < L.slots, Skew S τ fun ω => Lines.bit (x ω j))
    (le : ∀ ω j, (x ω j + 1024) / 2 ^ 10 ≤ 19) : Builds S (sorting L + L.slots • (106, 106)) fun T => ∀ j < L.slots,
      let η (ω : W.Ω) := Lines.bit (Lines.fold 10 3 (x ω j + Lines.payNumber (L.got (φ ω) (pay ω) j) +
        if low then (1 + L.got (φ ω) (pay ω) j 9).val else 0))
      let e := τ + sortRounds L + 22
      (Flat T (τ + (sortRounds L - 1)) fun ω => L.place (φ ω) j) ∧
      (Flat T e fun ω => Lines.tableA (L.live (φ ω) (pay ω) j) (η ω)) ∧ (Flat T e fun ω => Lines.tableB (η ω)) ∧
        Known T e fun ω => L.mark (φ ω) (pay ω) j := by
  refine ((sorted L hφ hp).seq fun T s ⟨ok, h⟩ => Builds.each L.slots fun j hj =>
    slotWires (x := (x · j)) (y := fun ω => L.got (φ ω) (pay ω) j) (c := fun ω => if low then 1 + L.got (φ ω) (pay ω) j 9 else 0)
      (((hx j hj).up s).mono (Nat.le_add_right ..)) (le · j) (h j hj).2.2
      (.cond (fun _ => ((h j hj).2.2 9 (by decide)).one_add) fun _ => .zero) ok (h j hj).1).imp fun T _ ⟨⟨ok, h⟩, w⟩ j hj => ?_
  have := w j hj
  simp only [apply_ite ZMod.val, ZMod.val_zero] at this
  exact ⟨(h j hj).2.1, this.1, this.2.1,
    this.2.2.add (.cond (fun _ => (ok.mono (Nat.le_add_right ..)).one_add) fun _ => .zero)⟩
end ExactSeeds.Prep.Gates
