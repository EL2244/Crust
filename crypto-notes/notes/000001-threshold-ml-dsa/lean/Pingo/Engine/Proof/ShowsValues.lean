import Pingo.Engine.Proof.Basic
/-! The values of a table as bits, and shifts of the matched pieces. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting}


/-- The drawn bits of an attempt. -/
def xb (L : G.Lay) (t : G.Table) (pid : G.Dg) (a : G.Att) : In G.circ.Fair G.T' → Bit
  | .inl i => value fun U => (t.draw pid (group L U)).fair a i
  | .inr (s, l) => value (without (L.act a s) fun U => ((t.bits pid (group L U) a s l).toNat : Bit))

/-- The masks of an attempt. -/
def mb (L : G.Lay) (t : G.Table) (pid : G.Dg) (a : G.Att) (p : G.circ.P) : Bit :=
  value fun U => (t.draw pid (group L U)).mask a p

theorem values_x (L : G.Lay) (t : G.Table) (pid : G.Dg) (a : G.Att) :
    (values L t pid).x a = fun i => up G.F (xb L t pid a i) := by
  funext i
  rcases i with i | ⟨s, l⟩
  · simp [values, inputs, xb, value, map_sum]
  · simp only [values, inputs, xb, value, map_sum, without]
    refine sum_congr rfl fun U _ => ?_
    split_ifs <;> simp
theorem values_μ (L : G.Lay) (t : G.Table) (pid : G.Dg) (a : G.Att) :
    (values L t pid).μ a = fun p => up G.F (mb L t pid a p) := by
  funext p; simp [values, inputs, mb, value, map_sum]

section Circuit
variable {T' : ℕ} {C : Circuit T'} {R : Type} [CommRing R] [CharP R 2] (x : In C.Fair T' → Bit) (μ e : C.P → Bit)
theorem up_self (b : Bit) : up Bit b = b := by simp [up]
theorem mask_up (p : C.P) : C.mask (fun p => up R (μ p)) p = up R (C.mask μ p) := by
  unfold Circuit.mask; split_ifs <;> simp
theorem wire_up (w : Wire (In C.Fair T') C.P) :
    C.wire (fun i => up R (x i)) (fun p => up R (μ p)) e w = up R (C.wire x μ e w) := by
  unfold Circuit.wire
  rw [map_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  cases s with
  | one => simp [Circuit.src]
  | drawn i => rfl
  | shown p => simp [Circuit.src, mask_up, up_self]
theorem opened_up (p : C.P) : C.opened (fun i => up R (x i)) (fun p => up R (μ p)) e p = up R (C.opened x μ e p) := by
  simp only [Circuit.opened, Circuit.form, Circuit.linear, map_add, map_list_sum, List.map_map, wire_up, mask_up, comp_def,
    map_mul, up_self]

variable {x μ e} {μ' : C.P → Bit}
theorem wire_mask {w : Wire (In C.Fair T') C.P} (h : ∀ q, .shown q ∈ w → C.mask μ q = C.mask μ' q) :
    C.wire x μ e w = C.wire x μ' e w := by
  unfold Circuit.wire
  refine congrArg _ (List.map_congr_left fun s hs => ?_)
  cases s with
  | shown q => simp only [Circuit.src, h q hs]
  | _ => rfl
theorem form_mask {p : C.P} (h : ∀ q, C.Uses p q → C.mask μ q = C.mask μ' q) : C.form x μ e p = C.form x μ' e p := by
  unfold Circuit.form Circuit.linear
  rw [wire_mask fun q hq => h q (.inr (.inl hq))]
  congr 2
  · refine List.map_congr_left fun t ht => ?_
    rw [wire_mask fun q hq => h q (.inl ⟨t, ht, .inl hq⟩), wire_mask fun q hq => h q (.inl ⟨t, ht, .inr hq⟩)]
  · refine congrArg _ (List.map_congr_left fun s hs => ?_)
    rw [wire_mask fun q hq => h q (.inr (.inr ⟨s, hs, .inr hq⟩))]
/-- With the drawn bits fixed, the true replies at the masked places fix the masks, round by round. -/
theorem masks_fixed (hR : C.Reads) (h : ∀ p, ¬ C.Open p → C.opened x μ e p = C.opened x μ' e p) (p : C.P) :
    C.mask μ p = C.mask μ' p := by
  induction hn : C.round p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases o : C.Open p
    · simp [Circuit.mask, o]
    · have := h p o
      unfold Circuit.opened at this
      rw [form_mask fun q hq => ih _ (hn ▸ hR.2.2.2.2 p q hq) q rfl] at this
      exact add_left_cancel this
end Circuit

theorem truth_on_bits (ok : G.Ok) (L : G.Lay) (r : ℕ) (v : G.Seen) (t : G.Table) (pid : G.Dg) (p : G.circ.P) (a : G.Att) :
    (truth L r v (values L t pid)).1 p a =
      if G.circ.round p = r ∧ a ∈ L.atts then G.circ.opened (xb L t pid a) (mb L t pid a) (replies v a) p else 0 := by
  simp only [truth, term, keep, one_mul, values_x, values_μ, opened_up, bit_up ok]

variable (G) in
/-- A choice of hidden sets: one for the masks, and for each attempt a slot and a set without its signer. -/
structure Match (L : G.Lay) where
  U : Sets G.T G.f
  slot : G.Att → Fin G.T'
  V : G.Att → Sets G.T G.f
  hU : G.Secret (group L U)
  hV : ∀ a, G.Secret (group L (V a))
  out : ∀ a, L.act a (slot a) ∉ (V a).1

theorem exists_match (ok : G.Ok) (L : G.Lay) : Nonempty (Match G L) := by
  choose s hs using exists_honest_slot ok L
  choose V hV hV' using fun a => exists_secret_without ok L (hs a)
  obtain ⟨j, -, -, hj, -⟩ := exists_two_honest ok L
  obtain ⟨U, hU, -⟩ := exists_secret_without ok L hj
  exact ⟨⟨U, s, V, hU, hV, hV'⟩⟩

variable {L : G.Lay}

/-- The table with the matched pieces under `pid` shifted by `δ`, which lists a message for each round. -/
def Match.shift (m : Match G L) (pid : G.Dg) (δ : ℕ → G.Msg) (t : G.Table) : G.Table :=
  { t with
    draw := fun n A => if n = pid ∧ A = group L m.U then
      { fair := (t.draw n A).fair
        mask := fun a p => (t.draw n A).mask a p + (δ (G.circ.round p)).1 p a
        level := fun i k => (t.draw n A).level i k +
          if IsLevel L (G.circ.depth + i + 1) then (δ (G.circ.depth + i + 1)).2 k else 0
        last := (t.draw n A).last + (δ (last L)).2 0 } else t.draw n A
    bits := fun n A a s l => if n = pid ∧ A = group L (m.V a) ∧ s = m.slot a then
      xor (t.bits n A a s l) (decide ((δ (G.circ.round (G.circ.out l))).1 (G.circ.out l) a = 1)) else t.bits n A a s l }

variable (m : Match G L) (pid : G.Dg) (δ : ℕ → G.Msg) (t k : G.Table)

theorem Match.shift_shift : m.shift pid δ (m.shift pid δ t) = t := by
  obtain ⟨d, b, x, y, z⟩ := t
  simp only [Match.shift]
  congr 1
  · funext n A
    split_ifs with h
    · simp only [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rfl
  · funext n A a s l
    split_ifs with h
    · simp
    · rfl

theorem Match.shift_fair (A : G.Group) : ((m.shift pid δ t).draw pid A).fair = (t.draw pid A).fair := by
  simp only [Match.shift]; split_ifs <;> rfl

theorem Match.shift_bits (h : ∀ r l a, (δ r).1 (G.circ.out l) a = 0) : (m.shift pid δ t).bits = t.bits := by
  funext n A a s l
  simp [Match.shift, h]

theorem value_at {R : Type} [AddCommMonoid R] {p p' : Sets G.T G.f → R} (U : Sets G.T G.f) (x : R) (h : p' U = p U + x)
    (h' : ∀ V, V ≠ U → p' V = p V) : value p' = value p + x := by
  unfold value
  rw [← add_sum_erase _ _ (mem_univ U), ← add_sum_erase _ p (mem_univ U), h,
    sum_congr rfl fun V hV => h' V (ne_of_mem_erase hV)]
  abel

theorem Match.draw_self : ((m.shift pid δ t).mix k).draw pid (group L m.U) =
    { fair := ((t.mix k).draw pid (group L m.U)).fair
      mask := fun a p => ((t.mix k).draw pid (group L m.U)).mask a p + (δ (G.circ.round p)).1 p a
      level := fun i j => ((t.mix k).draw pid (group L m.U)).level i j +
        if IsLevel L (G.circ.depth + i + 1) then (δ (G.circ.depth + i + 1)).2 j else 0
      last := ((t.mix k).draw pid (group L m.U)).last + (δ (last L)).2 0 } := by
  simp [Table.mix, pick, m.hU, Match.shift]
theorem Match.draw_ne {V : Sets G.T G.f} (h : V ≠ m.U) :
    ((m.shift pid δ t).mix k).draw pid (group L V) = (t.mix k).draw pid (group L V) := by
  simp [Table.mix, pick, Match.shift, (group_injective L).eq_iff, h]

theorem Match.xb_fair (a : G.Att) (i : G.circ.Fair) :
    xb L ((m.shift pid δ t).mix k) pid a (.inl i) = xb L (t.mix k) pid a (.inl i) := by
  refine (value_at m.U 0 ?_ fun V h => ?_).trans (add_zero _)
  · rw [m.draw_self, add_zero]
  · rw [m.draw_ne _ _ _ _ h]
theorem toNat_xor (b : Bool) (c : Bit) : ((xor b (decide (c = 1))).toNat : Bit) = (b.toNat : Bit) + c := by
  revert b c; decide
theorem Match.xb_bit (a : G.Att) (s : Fin G.T') (l : Fin 13) :
    xb L ((m.shift pid δ t).mix k) pid a (.inr (s, l)) = xb L (t.mix k) pid a (.inr (s, l)) +
      if s = m.slot a then (δ (G.circ.round (G.circ.out l))).1 (G.circ.out l) a else 0 := by
  refine value_at (m.V a) _ ?_ fun V h => ?_
  · by_cases e : s = m.slot a
    · subst e
      simp [without, m.out a, Table.mix, pick, m.hV a, Match.shift, toNat_xor]
    · simp [without, Table.mix, pick, Match.shift, e, m.hV a]
  · by_cases s' : G.Secret (group L V) <;> simp [without, Table.mix, pick, Match.shift, (group_injective L).eq_iff, h, s']
theorem Match.mb_eq (a : G.Att) (p : G.circ.P) :
    mb L ((m.shift pid δ t).mix k) pid a p = mb L (t.mix k) pid a p + (δ (G.circ.round p)).1 p a := by
  refine value_at m.U _ ?_ fun V h => ?_
  · rw [m.draw_self]
  · rw [m.draw_ne _ _ _ _ h]
theorem Match.last_eq : (values L ((m.shift pid δ t).mix k) pid).last = (values L (t.mix k) pid).last + (δ (last L)).2 0 := by
  refine value_at m.U _ ?_ fun V h => ?_
  · rw [m.draw_self]
  · rw [m.draw_ne _ _ _ _ h]
theorem Match.level_eq {r : ℕ} (hr : IsLevel L r) (j : Fin 14) :
    (values L ((m.shift pid δ t).mix k) pid).level (r - G.circ.depth) (j + 1) =
      (values L (t.mix k) pid).level (r - G.circ.depth) (j + 1) + (δ r).2 j := by
  have lt : r - G.circ.depth - 1 < G.top := by
    have := levels_le_top L; have := hr.1; have := hr.2; unfold last at this; omega
  have e : G.circ.depth + (r - G.circ.depth - 1) + 1 = r := by have := hr.1; omega
  refine value_at m.U _ ?_ fun V h => ?_
  · simp only [m.draw_self, entry, dif_pos lt, Nat.add_sub_cancel, dif_pos j.2, e, if_pos hr]
  · rw [m.draw_ne _ _ _ _ h]

end Pingo.Engine.Proof
