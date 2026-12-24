import LowerBounds.Aggregate.Lasting.Statement
import LowerBounds.Aggregate.Seeded.Proof.Transfer
/-! # From lasting seeded keys to uniform keys and private nonces

Two exchanges. The first starts from uniform key parts and a table of its own for the signers' answers, draws a key seed and a
stored seed for each signer, and writes key parts, stored seeds and all answers into the table of the seed hashes. The second
starts from private nonces, and writes a fresh nonce seed at each signed digest and the nonces at that seed. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

namespace Lasting
variable {K P Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn]
  [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] [Nonempty M] (A : Lasting K Y W C S M D Kp Z Rn B N L)

/-- The coins with other tables and other nonces. -/
def withT (z : A.Game F) (T : Served Y D Kp Z Rn B N L) (ys : Fin N → Fin L → Y) : A.Game F :=
  { z with ω := (z.ω.1, T), ys := ys }

/-- The coins, the key seeds, and the stored seeds with a spare value. -/
abbrev Wide (F : Type) := (A.Game F × (Fin N → Z)) × (Fin N → Z × B)

/-- The values that are written into the table of the seed hashes. -/
def vals (w : A.Wide F) : Fin N ⊕ Fin N × D → (Kp × Z) × B :=
  Sum.elim (fun j => ((w.1.1.ω.1.1 j, (w.2 j).1), (w.2 j).2)) fun x => w.1.1.ω.2.1 (.inr x)

/-- Exchange the values at the places `π` with those that the coins hold elsewhere. -/
def exch (π : Fin N ⊕ Fin N × D → Z ⊕ Z × Rn × D) (w : A.Wide F) : A.Wide F :=
  (({ w.1.1 with
      ω := ((fun j => (w.1.1.ω.2.1 (.inl (π (.inl j)))).1.1, w.1.1.ω.1.2),
        Sum.elim (extend π (A.vals w) fun u => w.1.1.ω.2.1 (.inl u)) fun x => w.1.1.ω.2.1 (.inl (π (.inr x))),
        w.1.1.ω.2.2) }, w.1.2),
    fun j => ((w.1.1.ω.2.1 (.inl (π (.inl j)))).1.2, (w.1.1.ω.2.1 (.inl (π (.inl j)))).2))

theorem exch_exch {π : Fin N ⊕ Fin N × D → Z ⊕ Z × Rn × D} (hπ : Injective π) (w : A.Wide F) :
    A.exch π (A.exch π w) = w := by
  have e1 : A.vals (A.exch π w) = fun x => w.1.1.ω.2.1 (.inl (π x)) := by
    funext x; cases x <;> rfl
  have e2 : ∀ x, (A.exch π w).1.1.ω.2.1 (.inl (π x)) = A.vals w x := fun x =>
    hπ.extend_apply (A.vals w) (fun u => w.1.1.ω.2.1 (.inl u)) x
  have e3 : (extend π (fun x => w.1.1.ω.2.1 (.inl (π x))) fun u => (A.exch π w).1.1.ω.2.1 (.inl u)) =
      fun u => w.1.1.ω.2.1 (.inl u) := extend_back hπ (A.vals w) fun u => w.1.1.ω.2.1 (.inl u)
  have e4 : Sum.elim (fun u => w.1.1.ω.2.1 (.inl u)) (fun x => A.vals w (.inr x)) = w.1.1.ω.2.1 := by
    funext x; cases x <;> rfl
  rw [exch, e1, e3]
  simp only [e2, e4]
  rfl

/-- The places of the seed hashes' table that the signers read. -/
def spot (ω : (Fin N → Kp) × A.Ω) (ξ κ : Fin N → Z) : Fin N ⊕ Fin N × D → Z ⊕ Z × Rn × D :=
  Sum.elim (fun j => .inl (ξ j)) fun x => .inr (κ x.1, A.rnd ω x.1, x.2)

omit [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn]
  [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] [Nonempty M] in
theorem spot_injective (ω) {ξ κ : Fin N → Z} (h1 : Injective ξ) (h2 : Injective κ) : Injective (A.spot ω ξ κ) := by
  rintro (i | i) (j | j) e <;> simp only [spot, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inl.injEq,
    Sum.inr.injEq, Prod.mk.injEq] at e ⊢
  · exact h1 e
  · exact Prod.ext (h2 e.1) e.2.2

/-- Write key parts, stored seeds and the signers' answers into the table. -/
def fwd (w : A.Wide F) : A.Wide F := A.exch (A.spot w.1.1.ω.1 w.1.2 fun j => (w.2 j).1) w
/-- The way back. -/
def back (w : A.Wide F) : A.Wide F :=
  A.exch (A.spot (A.keyed w.1.1 w.1.2).ω.1 w.1.2 fun j => (w.1.1.ω.2.1 (.inl (.inl (w.1.2 j)))).1.2) w

theorem fwd_spec (w : A.Wide F) (h1 : Injective w.1.2) (h2 : Injective fun j => (w.2 j).1) : A.back (A.fwd w) = w ∧
    A.keyed (A.fwd w).1.1 w.1.2 = A.withT w.1.1
      (Sum.elim (A.fwd w).1.1.ω.2.hashes.1 fun x => w.1.1.ω.2.1 (.inr x), w.1.1.ω.2.2) w.1.1.ys := by
  have i1 := A.spot_injective w.1.1.ω.1 h1 h2
  have e1 : ∀ j, (A.fwd w).1.1.ω.2.1 (.inl (.inl (w.1.2 j))) = ((w.1.1.ω.1.1 j, (w.2 j).1), (w.2 j).2) := fun j =>
    i1.extend_apply (A.vals w) (fun u => w.1.1.ω.2.1 (.inl u)) (.inl j)
  have e2 : ∀ x : Fin N × D, (A.fwd w).1.1.ω.2.1 (.inl (.inr ((w.2 x.1).1, A.rnd w.1.1.ω.1 x.1, x.2))) =
      w.1.1.ω.2.1 (.inr x) := fun x => i1.extend_apply (A.vals w) (fun u => w.1.1.ω.2.1 (.inl u)) (.inr x)
  have e3 : A.keyed (A.fwd w).1.1 w.1.2 = A.withT w.1.1
      (Sum.elim (A.fwd w).1.1.ω.2.hashes.1 fun x => w.1.1.ω.2.1 (.inr x), w.1.1.ω.2.2) w.1.1.ys := by
    have e0 : ((fun j => w.1.1.ω.1.1 j, (A.fwd w).1.1.ω.1.2) : (Fin N → Kp) × A.Ω) = w.1.1.ω.1 := rfl
    simp only [keyed, e1, e0, e2]
    rfl
  refine ⟨?_, e3⟩
  have e4 : (A.fwd w).1.2 = w.1.2 := rfl
  rw [back, e4, e3]
  simp only [e1]
  exact A.exch_exch i1 w

variable [Fintype W] [Fintype C] [Fintype F] [Nonempty C] [Nonempty F]

/-- An event that reads the seed hashes at `Q` places at most is hardly likelier with uniform key parts and free answers. -/
theorem untie (E : A.Game F → Prop) (rd : A.Game F → List (((Z ⊕ Z × Rn × D) ⊕ Fin N × D) ⊕ B × Fin L)) {Q : ℕ}
    (hQ : ∀ z, (rd z).length ≤ Q)
    (hE : ∀ z T, Alg3.Agree (rd z) z.ω.2 T → (∀ x, T.1 (.inr x) = z.ω.2.1 (.inr x)) → T.2 = z.ω.2.2 → E z →
      E (A.withT z T z.ys)) :
    Pr E ≤ (Pr fun p : A.Game F × (Fin N → Z) => E (A.keyed p.1 p.2)) + 2 * (N * ((N + Q) / Fintype.card Z)) := by
  let l1 : Lens (A.Wide F) (A.Game F) := ⟨fun w => w.1.1, fun w z => ((z, w.1.2), w.2), by simp, by simp, by simp⟩
  let l2 : Lens (A.Wide F) (A.Game F × (Fin N → Z)) := ⟨fun w => w.1, fun w p => (p, w.2), by simp, by simp, by simp⟩
  let κ : A.Wide F → Fin N → Z := fun w j => (w.2 j).1
  let lX : Fin N → Lens (A.Wide F) Z := fun j =>
    ⟨fun w => w.1.2 j, fun w t => ((w.1.1, update w.1.2 j t), w.2), by simp, by simp, by simp⟩
  let lK : Fin N → Lens (A.Wide F) Z := fun j =>
    ⟨fun w => κ w j, fun w t => (w.1, update w.2 j (t, (w.2 j).2)), by simp [κ], by simp [κ], by simp⟩
  let gX : ((Z ⊕ Z × Rn × D) ⊕ Fin N × D) ⊕ B × Fin L → Option Z := fun x =>
    (x.getLeft?.bind Sum.getLeft?).bind Sum.getLeft?
  let gK : ((Z ⊕ Z × Rn × D) ⊕ Fin N × D) ⊕ B × Fin L → Option Z := fun x =>
    ((x.getLeft?.bind Sum.getLeft?).bind Sum.getRight?).map Prod.fst
  let SX : Fin N → A.Wide F → Finset Z := fun j w => (Iio j).image w.1.2 ∪ ((rd w.1.1).filterMap gX).toFinset
  let SK : Fin N → A.Wide F → Finset Z := fun j w => (Iio j).image (κ w) ∪ ((rd w.1.1).filterMap gK).toFinset
  have size : ∀ (j : Fin N) (v : Fin N → Z) (z) (g : _ → Option Z),
      ((((Iio j).image v ∪ ((rd z).filterMap g).toFinset).card : ℕ) : ℝ) ≤ N + Q := fun j v z g => by
    have h1 : ((Iio j).image v).card ≤ N := card_image_le.trans (by simp)
    have h2 := (List.toFinset_card_le ((rd z).filterMap g)).trans ((List.length_filterMap_le g _).trans (hQ z))
    exact_mod_cast (card_union_le _ _).trans (add_le_add h1 h2)
  have img : ∀ (j : Fin N) (v v' : Fin N → Z), (∀ i, i ≠ j → v' i = v i) →
      (Iio j).image v' = (Iio j).image v := fun j v v' h => image_congr fun i hi => h i (mem_Iio.1 (mem_coe.1 hi)).ne
  have hX : (Pr fun w : A.Wide F => ∃ j, (lX j).get w ∈ SX j w) ≤ N * ((N + Q) / Fintype.card Z) :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (lX j).Pr_hit (SX j) (n := N + Q)
      (fun w t => by simp only [SX, lX]; rw [img j w.1.2 _ fun i hi => update_of_ne hi _ _])
      fun w => size j _ _ _).trans (by simp))
  have hK : (Pr fun w : A.Wide F => ∃ j, (lK j).get w ∈ SK j w) ≤ N * ((N + Q) / Fintype.card Z) :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (lK j).Pr_hit (SK j) (n := N + Q)
      (fun w t => by simp only [SK, lK]; rw [img j (κ w) _ fun i hi => by simp [κ, update_of_ne hi]])
      fun w => size j _ _ _).trans (by simp))
  have main : (Pr fun w : A.Wide F => E (l1.get w) ∧ (¬ ∃ j, (lX j).get w ∈ SX j w) ∧ ¬ ∃ j, (lK j).get w ∈ SK j w) ≤
      Pr fun w : A.Wide F => E (A.keyed (l2.get w).1 (l2.get w).2) := by
    have facts := fun (w : A.Wide F) (h1 : ¬ ∃ j, (lX j).get w ∈ SX j w) (h2 : ¬ ∃ j, (lK j).get w ∈ SK j w) =>
      A.fwd_spec w (injective_of_earlier _ fun j e => h1 ⟨j, mem_union_left _ e⟩)
        (injective_of_earlier _ fun j e => h2 ⟨j, mem_union_left _ e⟩)
    refine Pr_le_of_leftInv A.fwd A.back (fun w h => (facts w h.2.1 h.2.2).1) ?_
    rintro w ⟨h0, h1, h2⟩
    have key := hE w.1.1 (Sum.elim (A.fwd w).1.1.ω.2.hashes.1 fun x => w.1.1.ω.2.1 (.inr x), w.1.1.ω.2.2)
      ⟨fun u hu => ?_, fun _ _ => rfl⟩ (fun _ => rfl) rfl h0
    · exact (facts w h1 h2).2 ▸ key
    · rcases u with u | x
      · refine extend_apply' (f := A.spot w.1.1.ω.1 w.1.2 (κ w)) (A.vals w) (fun u => w.1.1.ω.2.1 (.inl u)) u ?_
        rintro ⟨j | x, e⟩
        · exact h1 ⟨j, mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hu, by rw [← e]; rfl⟩))⟩
        · exact h2 ⟨x.1, mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hu, by rw [← e]; rfl⟩))⟩
      · rfl
  rw [← l1.Pr_get E, ← l2.Pr_get fun p => E (A.keyed p.1 p.2), two_mul]
  refine (Pr_mono fun w hw => ?_).trans ((Pr_or _ _).trans (add_le_add main ((Pr_or _ _).trans (add_le_add hX hK))))
  tauto

/-- Nonces from the answer at an unread place `(j, d j)` are as good as private ones. -/
theorem renew (d : A.Game F → Fin N → D) (E : A.Game F → Prop)
    (rd : A.Game F → List (((Z ⊕ Z × Rn × D) ⊕ Fin N × D) ⊕ B × Fin L)) {Q : ℕ}
    (hd : ∀ z T ys, Alg3.Agree (rd z) z.ω.2 T → d (A.withT z T ys) = d z) (hQ : ∀ z, (rd z).length ≤ Q)
    (hE : ∀ z T, Alg3.Agree (rd z) z.ω.2 T → E z → E (A.withT z T z.ys)) :
    Pr E ≤ (Pr fun z => E (A.derive z (d z))) + ((Pr fun z => ∃ j, .inl (.inr (j, d z j)) ∈ rd z) +
      N * ((N + Q) / Fintype.card B)) := by
  let V := A.Game F × (Fin N → (Kp × Z) × B)
  let l1 : Lens V (A.Game F) := ⟨fun w => w.1, fun w z => (z, w.2), by simp, by simp, by simp⟩
  let b : V → Fin N → B := fun w j => (w.2 j).2
  let lB : Fin N → Lens V B := fun j =>
    ⟨fun w => b w j, fun w t => (w.1, update w.2 j ((w.2 j).1, t)), by simp [b], by simp [b], by simp⟩
  let SB : Fin N → V → Finset B := fun j w =>
    (Iio j).image (b w) ∪ ((rd w.1).filterMap fun x => x.getRight?.map Prod.fst).toFinset
  have hB : (Pr fun w : V => ∃ j, (lB j).get w ∈ SB j w) ≤ N * ((N + Q) / Fintype.card B) :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (lB j).Pr_hit (SB j) (n := N + Q)
      (fun w t => by
        simp only [SB, lB]
        rw [image_congr fun i hi => show b (w.1, update w.2 j ((w.2 j).1, t)) i = b w i by
          simp [b, update_of_ne (mem_Iio.1 (mem_coe.1 hi)).ne]]) fun w => by
        have h1 : ((Iio j).image (b w)).card ≤ N := card_image_le.trans (by simp)
        have h2 := (List.toFinset_card_le ((rd w.1).filterMap fun x => x.getRight?.map Prod.fst)).trans
          ((List.length_filterMap_le _ _).trans (hQ w.1))
        exact_mod_cast (card_union_le _ _).trans (add_le_add h1 h2)).trans (by simp))
  let π : A.Game F → Fin N → (Z ⊕ Z × Rn × D) ⊕ Fin N × D := fun z j => .inr (j, d z j)
  have i1 : ∀ z, Injective (π z) := fun z i j e => congrArg Prod.fst (Sum.inr.inj e)
  let X : (Fin N → (Z ⊕ Z × Rn × D) ⊕ Fin N × D) → (Fin N → B) → V → V := fun p s w =>
    (A.withT w.1 (extend p w.2 w.1.ω.2.1, extend (Seeded.slot s) (fun x => w.1.ys x.1 x.2) w.1.ω.2.2)
      fun j i => w.1.ω.2.2 (Seeded.slot s (j, i)), fun j => w.1.ω.2.1 (p j))
  let Φ : V → V := fun w => X (π w.1) (b w) w
  let Ψ : V → V := fun w => X (π w.1) (fun j => (w.1.ω.2.1 (π w.1 j)).2) w
  have agree : ∀ w : V, (¬ ∃ j, .inl (.inr (j, d w.1 j)) ∈ rd w.1) → (¬ ∃ j, (lB j).get w ∈ SB j w) →
      Alg3.Agree (rd w.1) w.1.ω.2 (Φ w).1.ω.2 := fun w h1 h2 =>
    ⟨fun u hu => extend_apply' (f := π w.1) w.2 w.1.ω.2.1 u fun ⟨j, e⟩ => h1 ⟨j, by rw [← e] at hu; exact hu⟩,
      fun v hv => extend_apply' (f := Seeded.slot (b w)) (fun x => w.1.ys x.1 x.2) w.1.ω.2.2 v fun ⟨x, e⟩ =>
        h2 ⟨x.1, mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hv, by rw [← e]; rfl⟩))⟩⟩
  have main : (Pr fun w : V => E (l1.get w) ∧ (¬ ∃ j, .inl (.inr (j, d w.1 j)) ∈ rd w.1) ∧
      ¬ ∃ j, (lB j).get w ∈ SB j w) ≤ Pr fun w : V => E (A.derive (l1.get w) (d (l1.get w))) := by
    have facts : ∀ w : V, (¬ ∃ j, .inl (.inr (j, d w.1 j)) ∈ rd w.1) → (¬ ∃ j, (lB j).get w ∈ SB j w) →
        d (Φ w).1 = d w.1 ∧ Injective (Seeded.slot (L := L) (b w)) := fun w h1 h2 =>
      ⟨hd w.1 _ _ (agree w h1 h2),
        Seeded.slot_injective (injective_of_earlier _ fun j e => h2 ⟨j, mem_union_left _ e⟩)⟩
    have e2 : ∀ (w : V) j, (Φ w).1.ω.2.1 (π w.1 j) = w.2 j := fun w j => (i1 w.1).extend_apply w.2 w.1.ω.2.1 j
    refine Pr_le_of_leftInv Φ Ψ ?_ ?_
    · rintro w ⟨-, h1, h2⟩
      obtain ⟨f1, i2⟩ := facts w h1 h2
      have e1 : π (Φ w).1 = π w.1 := funext fun j => congrArg (fun t => Sum.inr (j, t)) (congrFun f1 j)
      have e3 : Ψ (Φ w) = X (π w.1) (b w) (X (π w.1) (b w) w) := by
        simp only [Ψ, e1, e2]; rfl
      rw [e3]
      simp only [X, withT, extend_back (i1 w.1), (i1 w.1).extend_apply, i2.extend_apply]
      rw [show (fun x : Fin N × Fin L => w.1.ω.2.2 (Seeded.slot (b w) (x.1, x.2))) =
        fun x => w.1.ω.2.2 (Seeded.slot (b w) x) from rfl, extend_back i2]
      rfl
    · rintro w ⟨h0, h1, h2⟩
      obtain ⟨f1, i2⟩ := facts w h1 h2
      have key := hE w.1 _ (agree w h1 h2) h0
      have e4 : A.derive (Φ w).1 (d w.1) = A.withT w.1 (Φ w).1.ω.2 w.1.ys := by
        have : (fun j i => (Φ w).1.ω.2.2 (((Φ w).1.ω.2.1 (π w.1 j)).2, i)) = w.1.ys := by
          funext j i
          rw [e2]
          exact i2.extend_apply (fun x => w.1.ys x.1 x.2) w.1.ω.2.2 (j, i)
        exact congrArg (A.withT w.1 (Φ w).1.ω.2) this
      show E (A.derive (Φ w).1 (d (Φ w).1))
      rw [f1, e4]
      exact key
  rw [← l1.Pr_get E, ← l1.Pr_get fun z => E (A.derive z (d z)),
    ← l1.Pr_get fun z => ∃ j, .inl (.inr (j, d z j)) ∈ rd z]
  refine (Pr_mono fun w hw => ?_).trans ((Pr_or _ _).trans (add_le_add main ((Pr_or _ _).trans (add_le_add le_rfl hB))))
  by_cases h1 : ∃ j, .inl (.inr (j, d w.1 j)) ∈ rd w.1
  · exact .inr (.inl h1)
  · by_cases h2 : ∃ j, (lB j).get w ∈ SB j w
    · exact .inr (.inr h2)
    · exact .inl ⟨hw, h1, h2⟩

/-- Both exchanges. -/
theorem transfer (d : A.Game F → Fin N → D) (E : A.Game F → Prop)
    (rd : A.Game F → List (((Z ⊕ Z × Rn × D) ⊕ Fin N × D) ⊕ B × Fin L)) {Q : ℕ}
    (hd : ∀ z T ys, Alg3.Agree (rd z) z.ω.2 T → d (A.withT z T ys) = d z) (hQ : ∀ z, (rd z).length ≤ Q)
    (hE : ∀ z T, Alg3.Agree (rd z) z.ω.2 T → E z → E (A.withT z T z.ys)) :
    Pr E ≤ (Pr fun p : A.Game F × (Fin N → Z) => E (A.derive (A.keyed p.1 p.2) (d (A.keyed p.1 p.2)))) +
      2 * (N * ((N + Q) / Fintype.card Z)) + ((Pr fun z => ∃ j, .inl (.inr (j, d z j)) ∈ rd z) +
      N * ((N + Q) / Fintype.card B)) := by
  refine (A.renew d E rd hd hQ hE).trans (add_le_add (A.untie (fun z => E (A.derive z (d z)))
    (fun z => rd (A.derive z (d z))) (fun _ => hQ _) fun z T h1 h2 h3 hz => ?_) le_rfl)
  have e1 : d (A.derive z (d z)) = d z := hd z z.ω.2 _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have e2 : d (A.withT z T z.ys) = d z := (hd (A.derive z (d z)) T z.ys h1).trans e1
  have e3 : A.derive (A.withT z T z.ys) (d z) = A.withT (A.derive z (d z)) T (A.derive z (d z)).ys := by
    have : (fun j i => T.2 ((T.1 (.inr (j, d z j))).2, i)) = (A.derive z (d z)).ys := by
      funext j i
      rw [h2, h3]
      rfl
    exact congrArg (A.withT z T) this
  rw [e2, e3]
  exact hE _ T h1 hz
end Lasting
end LowerBounds.Aggregate
