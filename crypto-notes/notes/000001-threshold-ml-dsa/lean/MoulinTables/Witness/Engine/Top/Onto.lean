import MoulinTables.Witness.Engine.Top.World

/-! # Builds whose readers miss no value -/
noncomputable section
namespace MoulinTables.Top
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified Opened Opened.Witness
open SeedEngine.Setup.Witness SeedEngine.Setup.Witness.Serving
open scoped ENNReal

theorem modulo_onto {V T : Type} [Fintype V] [Nonempty V] [Fintype T] (h : Fintype.card V ≤ Fintype.card T) : Surjective (modulo V T) := fun v =>
  ⟨(Fintype.equivFin T).symm ((Fintype.equivFin V v).castLE h), by
    simp only [modulo, Equiv.apply_symm_apply, Fin.val_castLE, Nat.mod_eq_of_lt (Fintype.equivFin V v).2, Fin.eta, Equiv.symm_apply_apply]⟩
/-- `Opened.Witness.exists_build`, with a reader under seeds that misses no value. -/
theorem exists_onto (G : Setting) [G.Chosen] (n w : ℕ) (join : (reach 1 n).Pages Page ≃ G.Tail) (a : G.f + 2 ≤ Fintype.card G.H)
    (b : ∀ B ∈ G.family, 2 ≤ #B) (c : Bits (Seeded G) w) (d : w + 300 ≤ 8704 * (n * 4)) (kem : Bool) : ∃ V : Build G, onKem V.O = kem ∧ Onto V ∧ AsSpecified V ∧
    ∀ (X : G.Profile) (k l : ℕ) (η : ℝ), Suffices X η → V.Ok X ⟨k, l, 1, 4, 1 / 2 ^ 300, η⟩ (4 * n) := by
  have : Nonempty G.H := Fintype.card_pos_iff.1 (by omega)
  have most (l) : keysAt G l ≤ 4 := by rcases l with (_ | _ | _ | _ | _) | _ <;> simp [keysAt]
  refine ⟨build G n join kem, by cases kem <;> rfl, fun _ rid U => modulo_onto ?_, ⟨card_page, ?_, ?_, rfl, ?_, fun _ _ => ⟨rfl, Fintype.card_fin _⟩, ⟨(), ?_⟩,
    rfl, ⟨(), trivial⟩, ⟨id, injective_id⟩, ?_⟩, fun X k l η h =>
    (fun r => ⟨under_ok a b, r, Proof.timed_of_const r _ fun _ _ _ => rfl, h, most, ?_, fun l => ?_⟩ : (build G n join kem).S.long.Reads X _ _ → _)
      ⟨by positivity, fun x y _ u => modulo_near ?_, .inl rfl⟩⟩
  · have e : Fintype.card ((reach 4 n).Pages Page × Fin (2 ^ 0)) = 2 ^ (8704 * (n * 4)) := by rw [Fintype.card_prod, card_pages, Fintype.card_fin, pow_zero, mul_one]
    exact (c.card.trans (Nat.pow_le_pow_right two_pos (by omega))).trans_eq ((Fintype.card_congr (.refl _)).trans e).symm
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · exact (Fintype.card_fun ..).trans (by rw [Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul])
  · exact (Fintype.card_fun ..).trans (by rw [ZMod.card, Fintype.card_fin])
  · change Nat.card ((Fin 0 → Fin n → Page) × Fin (2 ^ 256)) = _
    rw [Nat.card_prod, Nat.card_unique, Nat.card_fin, one_mul]
  · cases kem
    · exact div_nonneg (sq_nonneg _) (by positivity)
    · have e : Fintype.card (Fin 64 → Fin 256) = 2 ^ 512 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
      change _ * toyKem.failure + (Fintype.card G.H : ℝ) * Fintype.card G.H / Fintype.card (Fin 64 → Fin 256) ≤ _
      rw [toy_failure, mul_zero, zero_add, e, sq, Nat.cast_pow, Nat.cast_ofNat]
  · have e : Fintype.card ((reach (keysAt G (.inl u)) n).Pages Page × Fin (2 ^ plainBits G (.inl u))) =
        2 ^ (8704 * (n * keysAt G (.inl u)) + plainBits G (.inl u)) := by rw [Fintype.card_prod, card_pages, Fintype.card_fin, pow_add]
    refine le_of_le_of_eq ?_ ((Fintype.card_congr (.refl _)).trans e).symm
    have plain (u : G.Use) : Fintype.card (Use.Ans G u) * 2 ^ 300 ≤ 2 ^ (Nat.clog 2 (Fintype.card (Use.Ans G u)) + 300) := by
      rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _)
    cases u with
    | seed rid U =>
      refine (Nat.mul_le_mul_right _ c.card).trans ?_
      rw [← pow_add]; exact Nat.pow_le_pow_right two_pos d
    | _ => exact (plain _).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; exact Nat.mul_le_mul_right _ (most l)
/-- **The premises on a build do not read the KEM, the dealer or `F` under pair keys.** Each other set-up on the same data serves in place of the toys. -/
theorem any_origin {G : Setting} [G.Chosen] {V : Build G} {X z b} (h : V.Ok X z b) (O : Origin V.P) : Build.Ok { V with O := O } X z b :=
  ⟨h.setup, h.reads, h.timed, h.suffices', h.most, h.pages⟩

theorem drawn_from {T U α : Type} [Fintype T] [Nonempty T] {f : T → U → α} {μ : U → PMF α} (e : ∀ u, (unif T).map (f · u) = μ u) (u) :
    ∀ y ∈ (μ u).support, ∃ w, f w u = y := fun _ hy => ((PMF.mem_support_map_iff ..).1 (e u ▸ hy)).imp fun _ h => h.2
theorem chance_small {a : ℝ≥0∞} (ha : a ≤ 26 * (15 / ((2 ^ 256 : ℕ) : ℝ≥0∞))) : a + .ofReal (1 / 2 ^ 300) < 1 := by
  have := small_enough (c := 1) (by norm_num) ha
  rw [Nat.cast_one, one_mul] at this
  exact this.trans_lt (ENNReal.ofReal_lt_one.2 (by norm_num))
theorem loss_small {G : Setting} [G.Chosen] {V : Build G} (h : Runs V) (n : Fintype.card G.H ≤ 25) : loss V.O < 1 := by
  have : (Fintype.card G.H : ℝ) ^ 2 / 2 ^ 512 ≤ 25 ^ 2 / 2 ^ 512 := by gcongr; exact_mod_cast n
  refine (h.loss.trans this).trans_lt ?_
  set_option exponentiation.threshold 512 in norm_num
theorem sets_few {N f : ℕ} (h : N ≤ 25) : Fintype.card (Sets (Fin N) f) * 4 ≤ 2 ^ 512 := by
  have : Fintype.card (Sets (Fin N) f) ≤ 2 ^ 25 := ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (Nat.pow_le_pow_right two_pos h)
  exact (Nat.mul_le_mul_right _ this).trans ((by norm_num : 2 ^ 25 * 4 ≤ 2 ^ 27).trans (Nat.pow_le_pow_right two_pos (by norm_num)))

end MoulinTables.Top
