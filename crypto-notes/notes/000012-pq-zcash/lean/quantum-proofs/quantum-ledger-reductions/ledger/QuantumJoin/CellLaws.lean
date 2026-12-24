import FlatLedger.ParameterSet
/-! Cells that hold raw symbols, challenges and grinding bits: the challenges are uniform, also given zero grinding bits. -/
open Finset Classical
set_option autoImplicit false
noncomputable section
namespace LedgerJoin
open TapeTheorems FlatLedger.PaymentProof
theorem P_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (e : α ≃ β) (E : β → Prop) :
    (Law.uniform α).P (fun a => E (e a)) = (Law.uniform β).P E := by
  rw [P_uniform, P_uniform, Fintype.card_congr e]
  exact congrArg (fun x : ℕ => (x : ℝ) / _) (card_equiv e fun _ => by simp)
/-- Raw symbols written over the coordinates key t of a uniform challenge leave it uniform. -/
theorem patch_law {Ty J B : Type} {A I : Ty → Type} [Fintype Ty] [Fintype J] [Fintype B] [Nonempty B] [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (key : ∀ t, J ↪ I t) (t : Ty) (get : A t → I t → B) (put : A t → (I t → B) → A t)
    (gp : ∀ a x, get (put a x) = x) (pp : ∀ a x y, put (put a x) y = put a y) (pg : ∀ a, put a (get a) = a) (E : A t → Prop) {f} :
    @Law.P _ f (@Law.uniform ((J → B) × ∀ t, A t) f _) (fun c => E (put (c.2 t) (Function.extend (key t) c.1 (get (c.2 t))))) =
      (Law.uniform _).P E := by
  obtain rfl : f = instFintypeProd _ _ := Subsingleton.elim _ _
  let s : ((J → B) × ∀ t, A t) → (J → B) × ∀ t, A t := fun c =>
    (get (c.2 t) ∘ key t, Function.update c.2 t (put (c.2 t) (Function.extend (key t) c.1 (get (c.2 t)))))
  have i : Function.Involutive s := fun c => by
    have : Function.extend (key t) (get (c.2 t) ∘ key t) (Function.extend (key t) c.1 (get (c.2 t))) = get (c.2 t) := funext fun i => by
      by_cases h : ∃ j, key t j = i
      · obtain ⟨j, rfl⟩ := h; exact (key t).injective.extend_apply _ _ _
      · exact (Function.extend_apply' _ _ _ h).trans (Function.extend_apply' _ _ _ h)
    simp only [s, Function.update_self, Function.update_idem, gp, pp, this, pg, Function.extend_comp (key t).injective, Prod.mk.eta,
      Function.update_eq_self]
  refine Eq.trans ?_ ((P_equiv i.toPerm fun c => E (c.2 t)).trans ((P_snd fun c : ∀ t, A t => E (c t)).trans (P_coord t E)))
  simp only [Function.Involutive.coe_toPerm, s, Function.update_self]
theorem count {A D G : Type} [Fintype A] [Fintype D] [Fintype G] (s : Finset G) (E : A × D → Prop) {fV : Fintype (A × D × G)} {d} :
    #(@filter (A × D × G) (fun v => v.2.2 ∈ s ∧ E (v.1, v.2.1)) d univ) = #{c | E c} * #s := by
  rw [← card_product]
  exact card_equiv (Equiv.prodAssoc _ _ _).symm fun v => by simp [and_comm]
theorem zero_law {A D G : Type} [Fintype A] [Fintype D] [Fintype G] [Nonempty A] [Nonempty D] (s : Finset G) (E : A × D → Prop)
    {fV : Fintype (A × D × G)} {d d'} : (#(@filter (A × D × G) (fun v => E (v.1, v.2.1)) d (@filter _ (fun v => v.2.2 ∈ s) d' univ)) : ℝ) ≤
      (Law.uniform _).P E * #(@filter (A × D × G) (fun v => v.2.2 ∈ s) d' univ) := by
  have b := count (A := A) (D := D) s (fun _ => True) (fV := fV) (d := fun _ => inferInstance)
  simp only [and_true, filter_true] at b
  rw [filter_filter, count, show #(@filter (A × D × G) (fun v => v.2.2 ∈ s) d' univ) = _ by convert b, P_uniform, Nat.cast_mul, Nat.cast_mul,
    ← mul_assoc, card_univ, div_mul_cancel₀ _ (by simp)]
theorem zero_dens {A D G : Type} [Fintype A] [Fintype D] [Fintype G] [Nonempty A] [Nonempty D] (s : Finset G)
    {fV : Fintype (A × D × G)} {d} : (#(@filter (A × D × G) (fun v => v.2.2 ∈ s) d univ) : ℝ) / Fintype.card (A × D × G) =
      #s / Fintype.card G := by
  have b := count (A := A) (D := D) s (fun _ => True) (fV := fV) (d := fun _ => inferInstance)
  simp only [and_true, filter_true] at b
  rw [show #(@filter (A × D × G) (fun v => v.2.2 ∈ s) d univ) = _ by convert b, Fintype.card_congr (Equiv.prodAssoc A D G).symm,
    Fintype.card_prod _ G, card_univ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by simp)]
/-- The first b of 32 grinding bits are zero. -/
def zero (G : Type) [Fintype G] (b : ℕ) : Finset ((Fin 32 → Bool) × G) :=
  (Fintype.piFinset fun j : Fin 32 => if j.1 < b then {false} else univ) ×ˢ univ
theorem zero_mem {G : Type} [Fintype G] (x : G) (b) : (fun _ => false, x) ∈ zero G b :=
  mem_product.2 ⟨Fintype.mem_piFinset.2 fun _ => by split_ifs <;> simp, mem_univ _⟩
theorem mem_zero0 {G : Type} [Fintype G] {b} (h : b = 0) (x : (Fin 32 → Bool) × G) : x ∈ zero G b := by
  rw [h, zero, mem_product, Fintype.mem_piFinset]
  exact ⟨fun _ => by rw [if_neg (Nat.not_lt_zero _)]; exact mem_univ _, mem_univ _⟩
theorem zero_card (G : Type) [Fintype G] [Nonempty G] {b} (h : b ≤ 32) :
    (#(zero G b) : ℝ) / Fintype.card ((Fin 32 → Bool) × G) = 1 / 2 ^ b := by
  have p : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have : ∏ j : Fin 32, #(if j.1 < b then {false} else univ : Finset Bool) = 2 ^ (32 - b) := by
    interval_cases b <;> decide
  rw [zero, card_product, card_univ, Fintype.card_piFinset, this, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    show 32 = 32 - b + b by omega, pow_add, Nat.add_sub_cancel]
  push_cast; field_simp
end LedgerJoin
