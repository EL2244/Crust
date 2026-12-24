import LowerBounds.Aggregate.Seeded.Statement
import LowerBounds.Aggregate.Proof.Hedged
import LowerBounds.Aggregate.Proof.Tools
/-! # From seeds to uniform keys and private nonces

Start from the game with uniform key parts and private nonces. Draw a key seed, a stored seed and a nonce seed for each
signer, and write key part and stored seed, nonce seed, and nonces into the tables. If no call reads a written place, the
game is unchanged, and it is now a game with keys and nonces from seeds. The map that exchanges written and overwritten
values is injective, so it loses no probability. A call can find a key seed or a stored seed but not both, and each
signer's seeds must differ only from those of the signers before it, so the error is that of hedged nonces. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

theorem Lens.Pr_hit_Ex {X T : Type} [Fintype X] [Fintype T] [Nonempty T] (l : Lens X T) (S : X → Finset T)
    (hS : ∀ z t, S (l.set z t) = S z) : (Pr fun z => l.get z ∈ S z) = Ex fun z => ((S z).card : ℝ) / Fintype.card T := by
  rw [l.Pr_set]
  congr 1; funext z
  simp only [l.get_set, hS]
  unfold Pr
  exact congrArg (fun s : Finset T => (s.card : ℝ) / Fintype.card T) (by ext t; simp)

theorem two_filterMap {α β : Type} (g g' : α → Option β) (h : ∀ a, g a = none ∨ g' a = none) :
    ∀ l : List α, (l.filterMap g).length + (l.filterMap g').length ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := two_filterMap g g' h l
    rcases h a with e | e
    · cases e' : g' a <;> simp [e, e'] <;> omega
    · cases e' : g a <;> simp [e, e'] <;> omega

theorem injective_of_earlier {N : ℕ} {T : Type} (v : Fin N → T) (h : ∀ j, v j ∉ (Iio j).image v) : Injective v := by
  intro i j e
  rcases lt_trichotomy i j with l | l | l
  · exact absurd (mem_image.2 ⟨i, mem_Iio.2 l, e⟩) (h j)
  · exact l
  · exact absurd (mem_image.2 ⟨j, mem_Iio.2 l, e.symm⟩) (h i)

theorem sum_two_mul_le (N : ℕ) : ∑ j : Fin N, (2 * (j : ℝ)) ≤ N * N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; push_cast; nlinarith

namespace Seeded
variable {K P Y W C S M D F Kp Z Rn B : Type} {N L : ℕ} [Fintype Y] [Fintype D] [Fintype Kp] [Fintype Z] [Fintype Rn]
  [Fintype B] [Nonempty Y] [Nonempty Kp] [Nonempty Z] [Nonempty B] (A : Seeded K Y W C S M D Kp Z Rn B N L)

/-- The coins with other tables and other nonces. -/
def withT (z : A.Game F) (T : (Z ⊕ Z × Rn × D → (Kp × Z) × B) × (B × Fin L → Y)) (ys : Fin N → Fin L → Y) : A.Game F :=
  { z with ω := (z.ω.1, T), ys := ys }

/-- The coins, the key seeds, the stored seeds with a spare value, and the answers at the nonce seeds' places. -/
abbrev Wide (F : Type) := (A.Game F × (Fin N → Z)) × (Fin N → Z × B) × (Fin N → (Kp × Z) × B)

/-- The values that are written into the table of the seed hashes. -/
def vals (k : Fin N → Kp) (a : Fin N → Z × B) (o : Fin N → (Kp × Z) × B) : Fin N ⊕ Fin N → (Kp × Z) × B :=
  Sum.elim (fun j => ((k j, (a j).1), (a j).2)) o

/-- Exchange the values at the places `π` and `τ` of the tables with those that the coins hold outside the tables. -/
def exch (π : Fin N ⊕ Fin N → Z ⊕ Z × Rn × D) (τ : Fin N × Fin L → B × Fin L) (w : A.Wide F) : A.Wide F :=
  (({ w.1.1 with
      ω := ((fun j => (w.1.1.ω.2.1 (π (.inl j))).1.1, w.1.1.ω.1.2),
        extend π (vals w.1.1.ω.1.1 w.2.1 w.2.2) w.1.1.ω.2.1, extend τ (fun x => w.1.1.ys x.1 x.2) w.1.1.ω.2.2),
      ys := fun j i => w.1.1.ω.2.2 (τ (j, i)) }, w.1.2),
    fun j => ((w.1.1.ω.2.1 (π (.inl j))).1.2, (w.1.1.ω.2.1 (π (.inl j))).2), fun j => w.1.1.ω.2.1 (π (.inr j)))

theorem exch_exch {π : Fin N ⊕ Fin N → Z ⊕ Z × Rn × D} {τ : Fin N × Fin L → B × Fin L} (hπ : Injective π)
    (hτ : Injective τ) (w : A.Wide F) : A.exch π τ (A.exch π τ w) = w := by
  obtain ⟨⟨⟨⟨⟨k, ω⟩, T1, T2⟩, H, r, ys, f⟩, ξ⟩, a, o⟩ := w
  have e1 : vals (fun j => (T1 (π (.inl j))).1.1) (fun j => ((T1 (π (.inl j))).1.2, (T1 (π (.inl j))).2))
      (fun j => T1 (π (.inr j))) = fun x => T1 (π x) := by
    funext x; cases x <;> rfl
  simp only [exch, hπ.extend_apply, hτ.extend_apply, e1, extend_back hπ]
  rw [show (fun x : Fin N × Fin L => T2 (τ (x.1, x.2))) = fun x => T2 (τ x) from rfl, extend_back hτ]
  rfl

/-- The places of the seed hashes' table that the signers read. -/
def spot (z : A.Game F) (ξ κ : Fin N → Z) (d : Fin N → D) : Fin N ⊕ Fin N → Z ⊕ Z × Rn × D :=
  Sum.elim (fun j => .inl (ξ j)) fun j => .inr (κ j, A.rnd z.ω.1 j, d j)
/-- The places of the expansion that the signers read. -/
def slot (b : Fin N → B) (x : Fin N × Fin L) : B × Fin L := (b x.1, x.2)

theorem spot_injective (z : A.Game F) {ξ κ : Fin N → Z} (d : Fin N → D) (h1 : Injective ξ) (h2 : Injective κ) :
    Injective (A.spot z ξ κ d) := by
  rintro (i | i) (j | j) e <;> simp only [spot, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inl.injEq,
    Sum.inr.injEq, Prod.mk.injEq] at e ⊢
  · exact h1 e
  · exact h2 e.1

omit [Fintype B] [Nonempty B] in
theorem slot_injective {b : Fin N → B} (h : Injective b) : Injective (slot (L := L) b) := fun _ _ e =>
  Prod.ext (h (congrArg Prod.fst e)) (congrArg (fun p : B × Fin L => p.2) e)

/-- Write key parts, stored seeds, nonce seeds and nonces into the tables, for the digests `d`. -/
def fwd (d : A.Game F → Fin N → D) (w : A.Wide F) : A.Wide F :=
  A.exch (A.spot w.1.1 w.1.2 (fun j => (w.2.1 j).1) (d w.1.1)) (slot fun j => (w.2.2 j).2) w
/-- The places of the seed hashes' table that the signers read, found from the tables. -/
def spot' (d : A.Game F → Fin N → D) (w : A.Wide F) : Fin N ⊕ Fin N → Z ⊕ Z × Rn × D :=
  A.spot (A.keyed w.1.1 w.1.2) w.1.2 (fun j => (w.1.1.ω.2.1 (.inl (w.1.2 j))).1.2) (d (A.keyed w.1.1 w.1.2))
/-- The way back. -/
def back (d : A.Game F → Fin N → D) (w : A.Wide F) : A.Wide F :=
  A.exch (A.spot' d w) (slot fun j => (w.1.1.ω.2.1 (A.spot' d w (.inr j))).2) w

/-- If the seeds of each kind differ, writing can be undone, and it gives a game with keys and nonces from seeds. -/
theorem fwd_spec {d : A.Game F → Fin N → D} (hd : ∀ z T ys, d (A.withT z T ys) = d z) (w : A.Wide F) (h1 : Injective w.1.2)
    (h2 : Injective fun j => (w.2.1 j).1) (h3 : Injective fun j => (w.2.2 j).2) : A.back d (A.fwd d w) = w ∧
    A.derive (A.keyed (A.fwd d w).1.1 w.1.2) w.1.2 (d (A.keyed (A.fwd d w).1.1 w.1.2)) =
      A.withT w.1.1 (A.fwd d w).1.1.ω.2 w.1.1.ys := by
  have i1 := A.spot_injective w.1.1 (d w.1.1) h1 h2
  have i2 : Injective (slot (L := L) fun j => (w.2.2 j).2) := slot_injective h3
  have e1 : ∀ j, (A.fwd d w).1.1.ω.2.1 (.inl (w.1.2 j)) = ((w.1.1.ω.1.1 j, (w.2.1 j).1), (w.2.1 j).2) := fun j =>
    i1.extend_apply (vals w.1.1.ω.1.1 w.2.1 w.2.2) w.1.1.ω.2.1 (.inl j)
  have e2 : ∀ j, (A.fwd d w).1.1.ω.2.1 (A.spot w.1.1 w.1.2 (fun j => (w.2.1 j).1) (d w.1.1) (.inr j)) = w.2.2 j := fun j =>
    i1.extend_apply (vals w.1.1.ω.1.1 w.2.1 w.2.2) w.1.1.ω.2.1 (.inr j)
  have e3 : A.keyed (A.fwd d w).1.1 w.1.2 = A.withT w.1.1 (A.fwd d w).1.1.ω.2 (A.fwd d w).1.1.ys := by
    simp only [keyed, e1]
    rfl
  constructor
  · have e4 : A.spot' d (A.fwd d w) = A.spot w.1.1 w.1.2 (fun j => (w.2.1 j).1) (d w.1.1) := by
      show A.spot (A.keyed (A.fwd d w).1.1 w.1.2) w.1.2 (fun j => ((A.fwd d w).1.1.ω.2.1 (.inl (w.1.2 j))).1.2)
        (d (A.keyed (A.fwd d w).1.1 w.1.2)) = _
      rw [e3, hd]; simp only [e1]; rfl
    rw [back, e4]; simp only [e2]
    exact A.exch_exch i1 i2 w
  · rw [e3, hd]
    simp only [derive, withT]
    congr 1
    funext j i
    rw [e1, show (Sum.inr ((w.2.1 j).1, A.rnd w.1.1.ω.1 j, d w.1.1 j) : Z ⊕ Z × Rn × D) =
      A.spot w.1.1 w.1.2 (fun j => (w.2.1 j).1) (d w.1.1) (.inr j) from rfl, e2]
    exact i2.extend_apply (fun x => w.1.1.ys x.1 x.2) w.1.1.ω.2.2 (j, i)

variable [Fintype W] [Fintype C] [Fintype F] [Nonempty C] [Nonempty F]

/-- An event that depends on the tables only through at most `Q` places is at most `ζ` likelier with uniform key parts and
private nonces. -/
theorem transfer (d : A.Game F → Fin N → D) (hd : ∀ z T ys, d (A.withT z T ys) = d z) (E : A.Game F → Prop)
    (rd : A.Game F → List ((Z ⊕ Z × Rn × D) ⊕ B × Fin L)) {Q : ℕ} (hQ : ∀ z, (rd z).length ≤ Q)
    (hE : ∀ z T, Alg3.Agree (rd z) z.ω.2 T → E z → E (A.withT z T z.ys)) :
    Pr E ≤ (Pr fun p : A.Game F × (Fin N → Z) => E (A.derive (A.keyed p.1 p.2) p.2 (d (A.keyed p.1 p.2)))) +
      N * (N + Q) * (1 / Fintype.card Z + 1 / Fintype.card B) := by
  let l1 : Lens (A.Wide F) (A.Game F) := ⟨fun w => w.1.1, fun w z => ((z, w.1.2), w.2), by simp, by simp, by simp⟩
  let l2 : Lens (A.Wide F) (A.Game F × (Fin N → Z)) := ⟨fun w => w.1, fun w p => (p, w.2), by simp, by simp, by simp⟩
  let κ : A.Wide F → Fin N → Z := fun w j => (w.2.1 j).1
  let b : A.Wide F → Fin N → B := fun w j => (w.2.2 j).2
  let lX : Fin N → Lens (A.Wide F) Z := fun j =>
    ⟨fun w => w.1.2 j, fun w t => ((w.1.1, update w.1.2 j t), w.2), by simp, by simp, by simp⟩
  let lK : Fin N → Lens (A.Wide F) Z := fun j =>
    ⟨fun w => κ w j, fun w t => (w.1, update w.2.1 j (t, (w.2.1 j).2), w.2.2), by simp [κ], by simp [κ], by simp⟩
  let lB : Fin N → Lens (A.Wide F) B := fun j =>
    ⟨fun w => b w j, fun w t => (w.1, w.2.1, update w.2.2 j ((w.2.2 j).1, t)), by simp [b], by simp [b], by simp⟩
  let gX : (Z ⊕ Z × Rn × D) ⊕ B × Fin L → Option Z := fun x => x.getLeft?.bind Sum.getLeft?
  let gK : (Z ⊕ Z × Rn × D) ⊕ B × Fin L → Option Z := fun x => (x.getLeft?.bind Sum.getRight?).map Prod.fst
  let gB : (Z ⊕ Z × Rn × D) ⊕ B × Fin L → Option B := fun x => x.getRight?.map Prod.fst
  let SX : Fin N → A.Wide F → Finset Z := fun j w => (Iio j).image w.1.2 ∪ ((rd w.1.1).filterMap gX).toFinset
  let SK : Fin N → A.Wide F → Finset Z := fun j w => (Iio j).image (κ w) ∪ ((rd w.1.1).filterMap gK).toFinset
  let SB : Fin N → A.Wide F → Finset B := fun j w => (Iio j).image (b w) ∪ ((rd w.1.1).filterMap gB).toFinset
  have size : ∀ {T : Type} (j : Fin N) (v : Fin N → T) (l : List T), ((Iio j).image v ∪ l.toFinset).card ≤ j + l.length :=
    fun j v l => (card_union_le _ _).trans (add_le_add (card_image_le.trans (by simp)) (List.toFinset_card_le l))
  have img : ∀ {T : Type} (j : Fin N) (v v' : Fin N → T), (∀ i, i ≠ j → v' i = v i) →
      (Iio j).image v' = (Iio j).image v := fun j v v' h => image_congr fun i hi => h i (mem_Iio.1 (mem_coe.1 hi)).ne
  have z0 : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hZ : (Pr fun w : A.Wide F => ∃ j, (lX j).get w ∈ SX j w ∨ (lK j).get w ∈ SK j w) ≤ N * (N + Q) / Fintype.card Z := by
    have one : ∀ j : Fin N, (Pr fun w : A.Wide F => (lX j).get w ∈ SX j w ∨ (lK j).get w ∈ SK j w) ≤
        (2 * (j : ℝ) + Q) / Fintype.card Z := fun j => by
      refine (Pr_or _ _).trans ?_
      rw [(lX j).Pr_hit_Ex (SX j) fun w t => by
          simp only [SX, lX]; rw [img j w.1.2 _ fun i hi => update_of_ne hi _ _],
        (lK j).Pr_hit_Ex (SK j) fun w t => by
          simp only [SK, lK]; rw [img j (κ w) _ fun i hi => by simp [κ, update_of_ne hi]], ← Ex_add]
      refine Ex_le_of_le fun w => ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ z0.le
      have h1 := size j w.1.2 ((rd w.1.1).filterMap gX)
      have h2 := size j (κ w) ((rd w.1.1).filterMap gK)
      have h3 := (two_filterMap gX gK (by rintro ((x | x) | x) <;> simp [gX, gK]) (rd w.1.1)).trans (hQ w.1.1)
      have : (SX j w).card + (SK j w).card ≤ 2 * j + Q := by simp only [SX, SK]; omega
      exact_mod_cast this
    refine (Pr_exists_fin _).trans ((sum_le_sum fun j _ => one j).trans ?_)
    rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact div_le_div_of_nonneg_right (by nlinarith [sum_two_mul_le N]) z0.le
  have hB : (Pr fun w : A.Wide F => ∃ j, (lB j).get w ∈ SB j w) ≤ N * ((N + Q) / Fintype.card B) :=
    (Pr_exists_fin _).trans ((sum_le_sum fun j _ => (lB j).Pr_hit (SB j) (n := N + Q)
      (fun w t => by simp only [SB, lB]; rw [img j (b w) _ fun i hi => by simp [b, update_of_ne hi]]) fun w => by
        have h1 := size j (b w) ((rd w.1.1).filterMap gB)
        have h2 := (List.length_filterMap_le gB (rd w.1.1)).trans (hQ w.1.1)
        have : (SB j w).card ≤ N + Q := by simp only [SB]; omega
        exact_mod_cast this).trans (by simp))
  have main : (Pr fun w : A.Wide F => E (l1.get w) ∧ (¬ ∃ j, (lX j).get w ∈ SX j w ∨ (lK j).get w ∈ SK j w) ∧
      ¬ ∃ j, (lB j).get w ∈ SB j w) ≤ Pr fun w : A.Wide F =>
        E (A.derive (A.keyed (l2.get w).1 (l2.get w).2) (l2.get w).2 (d (A.keyed (l2.get w).1 (l2.get w).2))) := by
    have facts := fun (w : A.Wide F) (h1 : ¬ ∃ j, (lX j).get w ∈ SX j w ∨ (lK j).get w ∈ SK j w)
      (h2 : ¬ ∃ j, (lB j).get w ∈ SB j w) => A.fwd_spec hd w
        (injective_of_earlier _ fun j e => h1 ⟨j, .inl (mem_union_left _ e)⟩)
        (injective_of_earlier _ fun j e => h1 ⟨j, .inr (mem_union_left _ e)⟩)
        (injective_of_earlier _ fun j e => h2 ⟨j, mem_union_left _ e⟩)
    refine Pr_le_of_leftInv (A.fwd d) (A.back d) (fun w h => (facts w h.2.1 h.2.2).1) ?_
    · rintro w ⟨h0, h1, h2⟩
      have key := hE w.1.1 (A.fwd d w).1.1.ω.2 ⟨fun u hu => ?_, fun v hv => ?_⟩ h0
      · exact (facts w h1 h2).2 ▸ key
      · refine extend_apply' (f := A.spot w.1.1 w.1.2 (κ w) (d w.1.1)) (vals w.1.1.ω.1.1 w.2.1 w.2.2) w.1.1.ω.2.1 u ?_
        rintro ⟨j | j, e⟩
        · exact h1 ⟨j, .inl (mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hu, by rw [← e]; rfl⟩)))⟩
        · exact h1 ⟨j, .inr (mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hu, by rw [← e]; rfl⟩)))⟩
      · refine extend_apply' (f := slot (b w)) (fun x => w.1.1.ys x.1 x.2) w.1.1.ω.2.2 v fun ⟨x, e⟩ =>
          h2 ⟨x.1, mem_union_right _ (List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, hv, by rw [← e]; rfl⟩))⟩
  rw [← l1.Pr_get E, ← l2.Pr_get fun p => E (A.derive (A.keyed p.1 p.2) p.2 (d (A.keyed p.1 p.2)))]
  refine (Pr_mono fun w hw => ?_).trans ((Pr_or _ _).trans ((add_le_add main ((Pr_or _ _).trans
    (add_le_add hZ hB))).trans (le_of_eq (by ring))))
  tauto
end Seeded
end LowerBounds.Aggregate
