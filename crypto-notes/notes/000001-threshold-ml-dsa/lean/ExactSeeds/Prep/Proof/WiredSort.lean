import ExactSeeds.Prep.Proof.WiredTree
import ExactSeeds.Prep.Proof.WiredPick
import ExactSeeds.Prep.Proof.WiredSlot
/-! # The written sorting and slots of a part -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open Sorter (Layout)
open Sizes (sortRounds sorting)
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ m : ℕ}
theorem thick_le (T : Layout) : thick T ≤ 19 := by
  unfold thick
  split_ifs <;> decide
theorem le_spread (T : Layout) {j : ℕ} (hj : j ≤ T.slots + 1) : j * thick T ≤ spread T := Nat.mul_le_mul_right _ hj
/-- Step 4 for one slot, from the counts, the offsets and the total. -/
theorem fetch_ok (T : Layout) {φ : Row V A} {pay : ℕ → Row V A} {c : Counts V A} {f : W.Ω → ℕ → Bit} {g : W.Ω → ℕ → ℕ → Bit}
    {m' j : ℕ} (hj : j < T.slots) (hφ : Flat W τ 1 φ f) (hp : ∀ p, ∀ i < 11, Holds W (τ + 2) m' (pay p i) (g · p i))
    (leaf : ∀ b < T.size, Flat W τ 19 (c.leaf b) fun ω => T.leaf (f ω) b)
    (before : ∀ b ≤ T.size, Flat W τ (thick T) (c.before b) fun ω => T.before (f ω) b)
    (total : Flat W τ (thick T) c.total fun ω => T.total (f ω))
    (le : m' ≤ W.cap ∧ 72 ≤ W.cap ∧ 19 * T.block ≤ W.cap ∧ 3 * spread T + 13 ≤ W.cap) :
    Builds W (fetch T φ pay c j) fun y =>
      (Flat W (τ + 9) ((2 * T.size + 24) * spread T + 104) y.1 fun ω => T.place (f ω) j) ∧
        ∀ i < 11, Holds W (τ + 10) 1 (y.2 i) fun ω => T.got (f ω) (g ω) j i := by
  have thin := thick_le T
  have a := le_spread T (j := j + 1) (by omega)
  have sel (b) (hb : b < T.size) : Holds W τ (2 * spread T) (upto (c.before b) j + upto (c.before (b + 1)) j)
      fun ω => T.sel (f ω) j b := (((before b hb.le).upto j).add ((before (b + 1) hb).upto j)).le
  have nu : Holds W τ (spread T) (above T.slots c.total j) fun ω => T.nu (f ω) j :=
    (total.above T.slots j).le ⟨le_rfl, le_spread T (by omega)⟩
  refine (Builds.upTo _ fun r _ => dot_ok (m' := 19 * T.block) T.size (fun b hb => before b hb.le (j - (r + 1)))
    (fun b hb => ((leaf b hb).above T.block (r + 1)).le ⟨le_rfl, by omega⟩) (τ + 1)).bind fun rank hrank =>
    (Builds.upTo 8 fun t _ => dot_ok T.size sel (fun b _ => hφ (8 * b + t)) (τ + 1)).bind fun flags hflags =>
    (Builds.upTo 8 fun t _ => Builds.upTo 11 fun i hi => dot_ok T.size sel (fun b _ => hp (8 * b + t) i hi) (τ + 3)).bind
    fun pays hpays => ?_
  have hρ : Flat W (τ + 1) (spread T + (min T.block (j + 1) - 1) * 1) (fill (above T.slots c.total j) (min T.block (j + 1))
      fun r => rank (r - 1)) fun ω => T.rank (f ω) j :=
    Flat.fill nu.le fun r b d => (hrank (r - 1) (by omega)).congr fun ω => by rw [Nat.sub_add_cancel b]
  refine (pick_ok (x := fun ω => T.fetch (f ω) j (f ω)) _ hflags hρ (nu.le (τ' := τ + 1) (m' := spread T)) (by omega)).bind
    fun one hone => (Builds.upTo 11 fun i hi => dot_ok 8 hone (fun t ht => hpays t ht i hi) (τ + 10)).bind fun got hgot =>
    .pure ⟨fun i => .cond (fun _ => (Holds.sum _ fun t ht => hone t (mem_range.1 (mem_filter.1 ht).1)).le ⟨by omega, ?_⟩)
      fun _ => (Holds.sum _ fun b hb => sel b (mem_range.1 (mem_filter.1 hb).1)).le ⟨by omega, ?_⟩, hgot⟩
  · refine (Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range 8))).trans ?_
    rw [add_mul (2 * T.size)]
    omega
  · refine (Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))).trans ?_
    rw [add_mul, mul_left_comm, ← mul_assoc]
    omega
theorem fetch_cost (T : Layout) (φ : Row V A) (pay : ℕ → Row V A) (c : Counts V A) (j : ℕ) :
    Costs (fetch T φ pay c j) ((min T.block (j + 1) - 1 + 96) • (1, T.size) + (25, 57) + (11, 88)) := by
  refine ((Costs.upTo _ fun _ => .dot).bind fun _ => (Costs.upTo 8 fun _ => .dot).bind fun _ =>
    (Costs.upTo 8 fun _ => .upTo 11 fun _ => .dot).bind fun _ => (pick_cost _ _ _).bind fun _ => (Costs.upTo 11 fun _ => .dot).last).mono ?_
  simp only [add_smul, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
  omega

theorem slots_ok (T : Layout) (low : Prop) [Decidable low] {φ : Row V A} {pay x : ℕ → Row V A} {f : W.Ω → ℕ → Bit} {g : W.Ω → ℕ → ℕ → Bit}
    {s : W.Ω → ℕ → ℕ} {m' : ℕ} (hφ : Flat W τ 1 φ f) (hp : ∀ p, ∀ i < 11, Holds W (τ + 5) m' (pay p i) (g · p i))
    (hx : ∀ j < T.slots, Skew W τ m (x j) fun ω => bit (s ω j)) (hs : ∀ ω j, (s ω j + 1024) / 2 ^ 10 ≤ 19)
    (le : m' ≤ W.cap ∧ 3 * m + 11 ≤ W.cap ∧ 72 ≤ W.cap ∧ 19 * T.block ≤ W.cap ∧ 3 * spread T + 13 ≤ W.cap) :
    Builds W (slots T low φ pay x) fun r => ∀ j < T.slots,
      let η (ω : W.Ω) := bit (fold 10 3 (s ω j + payNumber (T.got (f ω) (g ω) j) +
        if low then (1 + T.got (f ω) (g ω) j 9).val else 0))
      let e := τ + sortRounds T + 22
      (Flat W (τ + (sortRounds T - 1)) ((2 * T.size + 24) * spread T + 104) (r j).place fun ω => T.place (f ω) j) ∧
      (Flat W e (spread T + 9) (r j).high fun ω => tableA (T.live (f ω) (g ω) j) (η ω)) ∧
      (Flat W e 5 (r j).low fun ω => tableB (η ω)) ∧ Holds W e (spread T + 1) (r j).lam fun ω => T.mark (f ω) (g ω) j := by
  have pos : 13 ≤ sortRounds T := Nat.le_add_left ..
  refine (offsets_ok T hφ).bind fun c ⟨leaf, before, total⟩ => Builds.upTo T.slots (Q := fun j (y : Slot V A) =>
    let η (ω : W.Ω) := bit (fold 10 3 (s ω j + payNumber (T.got (f ω) (g ω) j) +
      if low then (1 + T.got (f ω) (g ω) j 9).val else 0))
    let e := τ + sortRounds T + 22
    (Flat W (τ + (sortRounds T - 1)) ((2 * T.size + 24) * spread T + 104) y.place fun ω => T.place (f ω) j) ∧
    (Flat W e (spread T + 9) y.high fun ω => tableA (T.live (f ω) (g ω) j) (η ω)) ∧
    (Flat W e 5 y.low fun ω => tableB (η ω)) ∧ Holds W e (spread T + 1) y.lam fun ω => T.mark (f ω) (g ω) j) fun j hj => ?_
  have ok : Holds W (τ + sortRounds T) (spread T) (upto c.total T.slots) fun ω => T.ok (f ω) :=
    (total.upto T.slots).le ⟨by omega, le_rfl⟩
  have nu : Holds W (τ + sortRounds T) (spread T) (above T.slots c.total j) fun ω => T.nu (f ω) j :=
    (total.above T.slots j).le ⟨by omega, le_spread T (by omega)⟩
  refine (fetch_ok T hj hφ.le (fun p i hi => (hp p i hi).le (m' := m')) leaf before total (by omega)).bind fun y ⟨place, got⟩ => ?_
  replace got (i) (hi : i < 11) := (got i hi).le (τ' := τ + sortRounds T) (m' := 1)
  refine (masked_ok (hx j hj).le (hs · j) got (.cond (fun _ => (got 9 (by decide)).one_add) fun _ => .zero) le.2.1).bind fun η hη =>
    (trim_ok got ok nu (by omega)).bind fun z hz => (tables_ok hη hz.1 (by omega)).bind fun t ht => .pure ?_
  simp only [apply_ite ZMod.val, ZMod.val_zero] at ht
  exact ⟨place.le, ht.1.le, ht.2.le, (hz.2.add (Holds.cond (p := j = 0) (fun _ => ok.one_add) fun _ => .zero)).le⟩
theorem slots_cost (T : Layout) (low : Prop) [Decidable low] (φ : Row V A) (pay x : ℕ → Row V A) :
    Costs (slots T low φ pay x) (sorting T + T.slots • (106, 106)) := by
  refine ((offsets_cost T φ).bind fun c => Costs.below T.slots fun j => (fetch_cost T φ pay c j).bind fun _ =>
    (masked_cost _ _ _).bind fun _ => (trim_cost _ _ _).bind fun _ => (tables_cost _ _).last).mono (le_of_eq ?_)
  rw [sum_add_distrib (s := range T.slots), sum_const, card_range, ← add_assoc]
  rfl
end ExactSeeds.Prep.Wiring
