import Refine.GlazeEngine.Statement.Honest
import Glaze.Game.Proof.Engine.Values
import Glaze.Game.Proof.Engine.Drawn
import Glaze.Game.Proof.Engine.Place
/-! # The law of true coins -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Common _root_.Moulin Function
open _root_.Glaze.Game.OnEngine hiding Spot Fits
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh
open _root_.Moulin.Engine (Spot)
open _root_.Glaze.Game (Score Four)

/-- If bijections that keep the test carry each value of φ to each other one, then φ of a uniform value that passes is uniform. -/
theorem even_unif {α Z : Type} [Fintype α] [Nonempty α] [Fintype Z] [Nonempty Z] {P : α → Prop} {φ : α → Z} (some : ∃ x, P x)
    (h : ∀ z z', ∃ e : α ≃ α, ∀ x, (P (e x) ↔ P x) ∧ (P x → (φ (e x) = z' ↔ φ x = z))) : (given (unif α) P).map φ = unif Z := by
  have pos : (unif α).toOuterMeasure {x | P x} ≠ 0 := event_ne_zero_iff.2 (some.imp fun x hx => ⟨hx, PMF.mem_support_uniformOfFintype _⟩)
  set q := (given (unif α) P).map φ with hq
  have same (z z') : q z' = q z := by
    obtain ⟨e, he⟩ := h z z'
    rw [hq, PMF.map_apply, PMF.map_apply, ← e.tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [given_apply pos, unif_apply, (he x).1, eq_comm (a := z), eq_comm (a := z')]
    by_cases p : P x
    · simp only [(he x).2 p]
    · simp [p]
  ext z
  have one := q.tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl fun z' _ => same z z', Finset.sum_const, nsmul_eq_mul, mul_comm] at one
  rw [unif_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left one
/-- The value lies below P/2. -/
def low (a : Fp) : Bool := 2 * a.val < Moulin.P
theorem low_neg {a : Fp} (h : a ≠ 0) : low (-a) = !low a := by
  have lt : a.val < Moulin.P := a.val_lt
  have p : Moulin.P % 2 = 1 := by decide
  have := NeZero.mk h
  rw [low, low, ZMod.val_neg_of_ne_zero, ← decide_not, decide_eq_decide]
  omega
/-- The sign change that carries the bit b to b'. -/
def flipped (b b' : Bool) : Fp ≃ Fp := if b = b' then .refl _ else .neg _
theorem turn_ne (b b' a) : flipped b b' a ≠ 0 ↔ a ≠ 0 := by unfold flipped; split_ifs <;> simp
theorem turn_low (b b') {a : Fp} (h : a ≠ 0) : low (flipped b b' a) = b' ↔ low a = b := by
  unfold flipped
  split_ifs with e
  · rw [e]; rfl
  · rw [Equiv.neg_apply, low_neg h]; revert e; cases b <;> cases b' <;> cases low a <;> simp

variable (r : Request)
/-- The values that fix the coin of an attempt, and what the coin reads of them. -/
def fixed : (Fin r.n ⊕ Fin 7) ⊕ Fin 4 ⊕ Fin 3 → Fresh
  | .inl (.inl i) => source (bit i) | .inl (.inr i) => source (index i) | .inr (.inl j) => mask (1 + j) | .inr (.inr l) => key false l
def free (τ : Spot → Fp) (k : Fin r.A) : Free r.n :=
  ((fun i => low (τ (r.spot k (source (bit i)))), fun i => low (τ (r.spot k (source (index i))))),
    fun j => τ (r.spot k (mask (1 + j))), fun l => τ (r.spot k (key false l)))
theorem fixed_used (x) : (fixed r x).Used r.n := by
  rcases x with (i | i) | j | l
  exacts [mem_signs.2 (.inl ⟨i, rfl⟩), mem_signs.2 (.inr ⟨i, rfl⟩), show 1 + j.val < 5 by omega, l.2]
theorem fixed_inj : Injective (fixed r) := by
  rintro ((i | i) | i | i) ((j | j) | j | j) e <;> simp [fixed, Fin.ext_iff] at e ⊢ <;> exact e
theorem spot_inj (ok : Fits r) {k k' x y} (hk : k < r.A) (hk' : k' < r.A) (hx : x.Used r.n) (hy : y.Used r.n) (e : r.spot k x = r.spot k' y) :
    k = k' ∧ x = y := by
  have val {k} (hk : k < r.A) {x : Fresh} (hx : x.Used r.n) : (r.spot k x).1.val = (r.place k x).1 :=
    Nat.mod_eq_of_lt ((Request.place_lt ok.2.1 hk hx).trans_le ok.2.2.1)
  refine Request.place_inj ok.2.1 hk hk' hx hy (Prod.ext (by rw [← val hk hx, e, val hk' hy]) ?_)
  have : (r.place k x).2 % 16384 = (r.place k' y).2 % 16384 := congrArg (·.2.val) e
  exact (Nat.mod_mod _ _).symm.trans (this.trans (Nat.mod_mod _ _))
theorem free_unif' (ok : Fits r) : (given (unif (Spot → Fp)) fun τ => ∀ k < r.A, ∀ s ∈ signs r.n, τ (r.spot k (source s)) ≠ 0).map (free r) =
    unif _ := by
  refine even_unif ⟨1, fun _ _ _ _ => one_ne_zero⟩ fun z z' => ?_
  let pl (p : Fin r.A × _) := r.spot p.1 (fixed r p.2)
  let g : Fin r.A × ((Fin r.n ⊕ Fin 7) ⊕ Fin 4 ⊕ Fin 3) → Fp ≃ Fp
    | (k, .inl (.inl i)) => flipped ((z k).1.1 i) ((z' k).1.1 i) | (k, .inl (.inr i)) => flipped ((z k).1.2 i) ((z' k).1.2 i)
    | (k, .inr (.inl j)) => .addRight ((z' k).2.1 j - (z k).2.1 j) | (k, .inr (.inr l)) => .addRight ((z' k).2.2 l - (z k).2.2 l)
  let e : (Spot → Fp) ≃ (Spot → Fp) := .piCongrRight fun s => if h : ∃ p, pl p = s then g h.choose else .refl _
  have at' (x p) : e x (pl p) = g p (x (pl p)) := by
    have h : ∃ p', pl p' = pl p := ⟨p, rfl⟩
    have := spot_inj r ok h.choose.1.2 p.1.2 (fixed_used r _) (fixed_used r _) h.choose_spec
    show (if h : ∃ p', pl p' = pl p then g h.choose else .refl _) _ = _
    rw [dif_pos h, show h.choose = p from Prod.ext (Fin.ext this.1) (fixed_inj r this.2)]
  have shift (a b b' : Fp) : a + (b' - b) = b' ↔ a = b := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := a), show a + (b' - b) - b' = a - b by ring]
  refine ⟨e, fun x => ⟨forall₂_congr fun k hk => forall₂_congr fun s hs => ?_, fun p => ?_⟩⟩
  · obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := mem_signs.1 hs
    exacts [(at' x (⟨k, hk⟩, .inl (.inl i))).symm ▸ turn_ne .., (at' x (⟨k, hk⟩, .inl (.inr i))).symm ▸ turn_ne ..]
  simp only [funext_iff, Prod.ext_iff, free]
  refine forall_congr' fun k => and_congr (and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_))
    (and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_))
  · exact (at' x (k, .inl (.inl i))).symm ▸ turn_low _ _ (p k k.2 _ (mem_signs.2 (.inl ⟨i, rfl⟩)))
  · exact (at' x (k, .inl (.inr i))).symm ▸ turn_low _ _ (p k k.2 _ (mem_signs.2 (.inr ⟨i, rfl⟩)))
  · exact (at' x (k, .inr (.inl i))).symm ▸ shift ..
  · exact (at' x (k, .inr (.inr i))).symm ▸ shift ..
/-- The coin of the free values z. -/
def coinFrom (n : ℕ) (far : Score) (z : Free n) : Glaze.Game.Coin :=
  let K := ((List.ofFn z.1.1).takeWhile id).length; let J := ∑ i : Fin 7, if z.1.2 i then 2 ^ i.val else 0
  let E : Score := (if K < n then (K : Score) * (3 * 2 ^ 37) else far) + (Glaze.combIntegers.getD J 0 : ℤ)
  let μ : Four := fun j => (z.2.1 j).val; let Δ : Glaze.Game.Ext := fun l => (z.2.2 l).val
  (E, μ, Δ, E • Δ, fun j => μ j • Δ)
theorem trueCoin_eq (τ) (k : Fin r.A) : trueCoin r τ k = coinFrom r.n r.far.val (free r τ k) := by
  have K (f : ℕ → Bool) : ((List.range r.n).takeWhile f).length = ((List.ofFn fun i : Fin r.n => f i).takeWhile id).length := by
    rw [List.ofFn_eq_map, show (fun i : Fin r.n => f i) = f ∘ Fin.val from rfl, ← List.map_map, List.map_coe_finRange_eq_range,
      List.takeWhile_map, List.length_map]
    rfl
  have J (f : ℕ → Bool) : ∑ i ∈ Finset.range 7 with f i, 2 ^ i = ∑ i : Fin 7, if f i then 2 ^ i.val else 0 := by
    rw [Finset.sum_filter, Finset.sum_range]
  have E : (trueCoin r τ k).1 = (coinFrom r.n r.far.val (free r τ k)).1 :=
    congrArg₂ (fun a b : ℕ => (if a < r.n then (a : Score) * (3 * 2 ^ 37) else (r.far.val : Score)) +
      (Glaze.combIntegers.getD b 0 : ℤ)) (K _) (J _)
  exact Prod.ext E (Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg (· • _) E) rfl)))
attribute [local irreducible] Glaze.combIntegers in
theorem ideal_eq (n far) : (unif _).map (coinFrom n far) = ideal n far := ext_mean fun g => by
  simp only [ideal, mean_map, mean_bind', mean_pure', mean_unif_prod]
  refine congrArg _ (funext fun bits => ?_)
  rw [← mean_unif_congr indexOf]
  refine congrArg _ (funext fun z => ?_)
  rw [← mean_unif_congr (Equiv.piCongrRight fun _ : Fin 4 => toScore.toEquiv)]
  refine congrArg _ (funext fun μ => ?_)
  rw [← mean_unif_congr (Equiv.piCongrRight fun _ : Fin 3 => toScore.toEquiv)]
  refine congrArg _ (funext fun Δ => ?_)
  simp only [coinFrom, val_eq_toScore, indexOf_val]
  rfl
theorem coinFrom_row (ρ : Glaze.Game.Row) (z) : coinFrom ρ.chain (ρ.far : Fp).val z = coinOf ρ z := by
  have E : (coinFrom ρ.chain (ρ.far : Fp).val z).1 = (coinOf ρ z).1 := by
    simp only [coinFrom, coinOf, val_eq_toScore, map_intCast]
    rw [Int.cast_add]
    split_ifs
    · rw [Int.cast_mul, Int.cast_mul, Int.cast_pow]; rfl
    · rfl
  exact Prod.ext E (Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg (· • _) E) rfl)))
theorem law : Law := ⟨fun r ok => by
    rw [← ideal_eq, Ladder.each_map _ _ fun _ => coinFrom r.n r.far.val, Ladder.each_unif, ← free_unif' r ok, PMF.map_comp]
    simp only [trueCoin_eq]; rfl,
  fun ρ => by rw [← ideal_eq, ← drawn ρ, funext (coinFrom_row ρ)]⟩
end Refine.GlazeEngine
