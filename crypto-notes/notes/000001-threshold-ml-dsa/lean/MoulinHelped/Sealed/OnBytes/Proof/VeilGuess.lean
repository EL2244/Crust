import MoulinHelped.Sealed.OnBytes.Proof.VeilBase
/-! # Guesses at a verdict, and the exchange of a string with hidden values -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Veil
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess MoulinHelped.Sessions
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open scoped ENNReal
section Tools
variable {α Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P P' : Z → Prop} {p : Prog Z V α}
theorem only_mono (h : ∀ z, P z → P' z) (o : Only P p) : Only P' p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (o b)
  | ask z k ih => exact ⟨h z o.1, fun v => ih v (o.2 v)⟩
/-- Reads whose values nothing uses change no chance. -/
theorem dropped (p : Prog Z V α) (q : Prog Z V Bool) : ∀ T : Tab V, lazy ν (p >>= fun _ => q) T true = lazy ν q T true := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw r k ih => exact fun T => (lazy_drawn r _ T).trans ((congrArg _ (funext fun b => ih b T)).trans (avg_const _ _))
  | ask z k ih =>
    intro T
    show lazy ν (.ask z fun v => k v >>= fun _ => q) T true = _
    rcases e : T z with _ | v
    · rw [lazy_new _ e, ← fill_true q e]; exact congrArg _ (funext fun v => ih v _)
    · rw [lazy_ask_some _ e]; exact ih v T
theorem avg_pair {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (e : X × Y → X × Y) (h : Involutive e) (Φ : Y → ℝ≥0∞) :
    avg (unif Y) Φ = avg (unif X) fun x => avg (unif Y) fun y => Φ (e (x, y)).2 := by
  have u (Ψ : X → Y → ℝ≥0∞) : avg (unif X) (fun x => avg (unif Y) (Ψ x)) =
      ∑' p : X × Y, (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card Y : ℝ≥0∞)⁻¹ * Ψ p.1 p.2) := by
    simp only [avg, unif, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
  rw [u, ← avg_const (unif X) (avg (unif Y) Φ), u fun _ y => Φ y]
  exact ((h.toPerm e).tsum_eq fun p => (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card Y : ℝ≥0∞)⁻¹ * Φ p.2)).symm
theorem avg_point {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (hf : Surjective f)
    (b : Y) (E : X → Prop) (h : ∀ x, E x → f x = b) : avg (unif X) (fun x => if E x then 1 else 0) ≤ (Nat.card Y : ℝ≥0∞)⁻¹ := by
  refine (avg_le_avg (F' := (fun y => if y = b then 1 else 0) ∘ f) fun x _ => ?_).trans ?_
  · split_ifs with c
    exacts [(if_pos (h x c)).ge, zero_le]
  rw [← avg_map, Moulin.Proof.map_unif_onto f hf]
  simp only [avg, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single b fun y u => if_neg u, if_pos rfl, Nat.card_eq_fintype_card]
theorem avg_places {N : ℕ} {A F : Type} [AddCommGroup A] [AddCommGroup F] [Fintype (Fin N → A × F)] [Finite F] (e : Fin 8 → Fin N) (inj : Injective e)
    (b : Fin 8 → F) (E : (Fin N → A × F) → Prop) (h : ∀ x, E x → ∀ t, (x (e t)).2 = b t) :
    avg (unif (Fin N → A × F)) (fun x => if E x then 1 else 0) ≤ ((Nat.card F ^ 8 : ℕ) : ℝ≥0∞)⁻¹ := by
  have := Fintype.ofFinite (Fin 8 → F)
  have := avg_point (⟨⟨fun h t => (h (e t)).2, rfl⟩, fun _ _ => rfl⟩ : (Fin N → A × F) →+ Fin 8 → F)
    (fun d => ⟨fun c => (0, extend e d 0 c), funext fun t => inj.extend_apply d 0 t⟩) b E fun x u => funext (h x u)
  rwa [Nat.card_fun, Nat.card_fin] at this
end Tools
variable {G : Setup} {S : Finset (Party G)} {n : ℕ × ℕ} {i j : Party G}

theorem owns_once {c} (hi : i ∈ S) (h : Owns S n i c) (h' : Owns S n j c) : i = j :=
  (List.idxOf_inj ((mem_sort _).2 hi)).1 (h.2.symm.trans h'.2)
/-- A test on at least 8 places passes for a uniform lane with a chance of at most 2^-183. -/
theorem guess (hi : i ∈ S) (lo : 8 * #S ≤ n.2) (hi' : n.2 ≤ 2 ^ 21) (a : ℕ → Fq) :
    avg (unif Lane) (fun h => if ∀ k, Owns S n i k → a k + (nth h k).2 = 0 then 1 else 0) ≤ .ofReal (1 / 2 ^ 183) := by
  have lt : (S.sort (· ≤ ·)).idxOf i < #S := by rw [← length_sort (· ≤ ·)]; exact List.idxOf_lt_length_of_mem ((mem_sort _).2 hi)
  have low (t : Fin 8) : (S.sort (· ≤ ·)).idxOf i + #S * t < n.2 :=
    (Nat.add_lt_add_right lt _).trans_le (le_trans (by rw [Nat.add_comm, ← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ t.2) lo)
  refine (avg_places (fun t => ⟨_, (low t).trans_le hi'⟩) (fun t t' e => Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt lt)
    (Nat.add_left_cancel (Fin.mk.inj e)))) (fun t => -a ((S.sort (· ≤ ·)).idxOf i + #S * t)) _ fun x c t => ?_).trans ?_
  · have := c _ ⟨low t, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]⟩
    rw [nth, dif_pos ((low t).trans_le hi')] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Nat.card_zmod, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
  refine ENNReal.inv_le_inv.2 ?_
  rw [show ENNReal.ofReal 2 = (2 : ℕ) by norm_num, ← Nat.cast_pow]
  exact Nat.cast_le.2 (by norm_num)

/-- The exchange of a string with the values of the other honest parties at their own places. -/
def swap (S : Finset (Party G)) (n : ℕ × ℕ) (own : Bool) (i : Party G) (a : Party G → ℕ → Fq) (x : Lane × (Party G → Lane)) : Lane × (Party G → Lane) :=
  (fun c => ((x.1 c).1, if own ∧ ∃ j ∈ rest S i, Owns S n j c then ∑ j ∈ rest S i with Owns S n j c, (a j c - (x.2 j c).2) else (x.1 c).2),
    fun j c => if own ∧ j ∈ rest S i ∧ Owns S n j c then ((x.2 j c).1, a j c - (x.1 c).2) else x.2 j c)
theorem filter_owns {c} (m : j ∈ rest S i) (o : Owns S n j c) : {k ∈ rest S i | Owns S n k c} = {j} :=
  eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨m, o⟩, fun _ u =>
    (owns_once (mem_sdiff.1 (mem_of_mem_erase m)).1 o (mem_filter.1 u).2).symm⟩
theorem swap_swap (own : Bool) (a) : Involutive (swap S n own i a) := fun x => by
  refine Prod.ext (funext fun c => Prod.ext rfl ?_) (funext fun j => funext fun c => ?_)
  · simp only [swap]
    split_ifs with h
    · obtain ⟨o, j, m, u⟩ := h
      rw [filter_owns m u, sum_singleton, if_pos ⟨o, m, u⟩, sub_sub_cancel]
    · rfl
  · simp only [swap]
    split_ifs with h h'
    · rw [filter_owns h.2.1 h.2.2, sum_singleton, sub_sub_cancel]
    · exact (h' ⟨h.1, j, h.2⟩).elim
    · rfl

end MoulinHelped.Sealed.OnBytes.Veil
