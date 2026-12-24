import Graupel.Proof.BindWitSizes
import Graupel.Proof.NoiseSlotClass
import Graupel.Trace.Statement.Block
/-! # The tests on constants, and their form on coefficients -/
noncomputable section
namespace Graupel.Trace
open Classical Finset Function
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise.Slots

/-! ## The tests -/
theorem point_power (g b : ℕ) (a : Fin 256) : point (power g b a) = point (slotExponent a * (giant g ^ 127 % 512) * rotate a b) :=
  point_mod (Nat.mod_mod ..)
theorem passed : Passed := fun C α h c => by
  cases c with
  | scalar n k => exact h.scalar n k
  | plain e p => exact h.plain e _
  | diagonal g b => exact fun s => (h.equal _ s).trans (point_power ..).symm
  | stream i g b => exact fun s => h.stream _ s
  | _ => exact fun _ => rfl
theorem exists_fits : ∃ C : Short, C.Fits :=
  ⟨⟨fun _ k => k.val, fun _ f => (onto f).choose, fun f => (onto fun s => f s.2.2).choose,
    fun h => (onto fun s => ⟨(h s.2.2).1.val, (h s.2.2).2.val⟩).choose⟩,
    fun _ _ => by simp, fun _ f => ⟨0, by rw [mul_zero]; exact sub_eq_zero.2 (onto f).choose_spec⟩,
    fun f s => congrFun (onto fun s => f s.2.2).choose_spec s, fun h s => by
      rw [(onto fun s => ⟨(h s.2.2).1.val, (h s.2.2).2.val⟩).choose_spec, low_eq]
      simp only [FieldP2.toSlot, map_natCast, ZMod.natCast_zmod_val]⟩
section
variable {β γ : Type} {used : Set (Streams × Constant)} {pick : Streams → Constant → RingSk} {mk : γ → Constant}
  {arg : Streams × γ → β} {other : β → RingSk}
/-- The picked element of a constant in use that has the argument x in some block, if there is one. -/
def choice (used : Set (Streams × Constant)) (pick : Streams → Constant → RingSk) (mk : γ → Constant) (arg : Streams × γ → β)
    (other : β → RingSk) (x : β) : RingSk := if h : ∃ y, (y.1, mk y.2) ∈ used ∧ arg y = x then pick h.choose.1 (mk h.choose.2) else other x
theorem choice_meets (p : β → RingSk → Prop) (a : ∀ y : Streams × γ, (y.1, mk y.2) ∈ used → p (arg y) (pick y.1 (mk y.2))) (b : ∀ x, p x (other x)) (x) :
    p x (choice used pick mk arg other x) := by
  unfold choice
  split_ifs with h
  · have := a _ h.choose_spec.1
    rwa [h.choose_spec.2] at this
  · exact b x
theorem choice_eq (y : Streams × γ) (hy : (y.1, mk y.2) ∈ used)
    (same : ∀ z : Streams × γ, (z.1, mk z.2) ∈ used → arg z = arg y → pick z.1 (mk z.2) = pick y.1 (mk y.2)) :
    choice used pick mk arg other (arg y) = pick y.1 (mk y.2) := by
  have h : ∃ z : Streams × γ, (z.1, mk z.2) ∈ used ∧ arg z = arg y := ⟨y, hy, rfl⟩
  rw [choice, dif_pos h]
  exact same _ h.choose_spec.1 h.choose_spec.2
end
def diagonalAt (x : Streams × ℕ × ℕ) (a : Fin 256) : PairRing := point (slotExponent a * (giant x.2.1 ^ 127 % 512) * rotate a x.2.2)
def streamAt (x : Streams × Fin 8 × Fin 8 × Fin 48) (a : Fin 256) : SlotField := x.1 x.2.1 x.2.2.1 x.2.2.2 a
theorem taken : Taken := fun used pick ⟨meets, same⟩ => by
  obtain ⟨C, fits⟩ := exists_fits
  refine ⟨⟨fun n => choice used pick (.scalar n) (·.2) (C.scalar n),
    fun e => choice used pick (.plain e) (fun p s => ⟨p.2.value s, 0⟩) (C.plain e),
    choice used pick (fun x : ℕ × ℕ => .diagonal x.1 x.2) diagonalAt C.equal,
    choice used pick (fun x : Fin 8 × Fin 8 × Fin 48 => .stream x.1 x.2.1 x.2.2) streamAt C.stream⟩,
    ⟨fun n => choice_meets (fun (k : ZMod P4) y => Proof.Rows.tp ^ n ∣ y - k.val) ?_ (fits.scalar n),
      fun e => choice_meets (fun f y => Near e (slots y) f) ?_ (fits.plain e),
      choice_meets (used := used) (pick := pick) (mk := fun x : ℕ × ℕ => .diagonal x.1 x.2) (arg := diagonalAt) (other := C.equal)
        (fun f y => ∀ s, slots y s = f s.2.2) ?_ fits.equal,
      choice_meets (used := used) (pick := pick) (mk := fun x : Fin 8 × Fin 8 × Fin 48 => .stream x.1 x.2.1 x.2.2)
        (arg := streamAt) (other := C.stream) (fun h y => ∀ s, FieldP2.toSlot (low (slots y s)) = h s.2.2) ?_ fits.stream⟩,
    fun (α, c) hc => ?_⟩
  · exact fun _ h => meets _ h
  · exact fun _ h => meets _ h
  · exact fun _ h s => (meets _ h s).trans (point_power ..)
  · exact fun _ h => meets _ h
  cases c with
  | scalar n k => exact choice_eq (arg := (·.2)) (α, k) hc fun z hz e => same _ hz _ hc fun C => congrArg (C.scalar n) e
  | plain e p => exact choice_eq (α, p) hc fun z hz k => same _ hz _ hc fun C => congrArg (C.plain e) k
  | diagonal g b =>
    exact choice_eq (pick := pick) (mk := fun x : ℕ × ℕ => .diagonal x.1 x.2) (arg := diagonalAt) (α, g, b) hc fun z hz k =>
      same _ hz _ hc fun C => congrArg C.equal k
  | stream i g b =>
    exact choice_eq (pick := pick) (mk := fun x : Fin 8 × Fin 8 × Fin 48 => .stream x.1 x.2.1 x.2.2) (arg := streamAt) (α, i, g, b) hc
      fun z hz k => same _ hz _ hc fun C => congrArg C.stream k
  | _ => exact (meets _ hc _).symm
theorem steps_congr {k k' : Constant → RingSk} (c : Line) (h : ∀ x, c.call.Uses x → k x = k' x) : c.steps k = c.steps k' := by
  obtain ⟨n, c, l, s, e⟩ := c
  have terms {t : List (ℕ × Constant)} (h : ∀ x ∈ t.map (·.2), k x = k' x) :
      (t.map fun x => (x.1, k x.2)) = t.map fun x => (x.1, k' x.2) :=
    List.map_congr_left fun x hx => congrArg _ (h _ (List.mem_map_of_mem hx))
  cases c with
  | lin t k0 => simp only [Line.steps, terms fun x hx => h x (.inr hx), h k0 (.inl rfl)]
  | mixsum t => simp only [Line.steps, terms h]
  | absorb x i => simp only [Line.steps, fun g b => h (.stream i g b) ⟨g, b, rfl⟩]
  | _ => rfl
theorem joined (reads : Reads lines) : Joined := fun _ pick h => (taken _ pick h).imp fun C k => ⟨k.1, fun α a =>
  (reads C α).trans (List.flatMap_congr fun c hc => steps_congr c fun x hx => k.2 (α, x) ⟨a, c, hc, hx⟩)⟩

/-! ## Coefficients -/
theorem on_rows (f : Fin 256 → ℤ) (g : Fin 6 → ℤ) (v : Coefficients) (h : ∀ a b i, v (RingOk.place ((a, b), i)) = f i * g a) :
    RingSk.element (fun _ => v) = RingSk.ofOk ((∑ i, f i * RingOk.X ^ i.val) * ∑ a, g a * RingOk.zeta7 ^ 3 ^ a.val) := by
  rw [← neg_neg v, ring_held.2.2.2.1, RingOk.element, ← RingOk.place.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← neg_neg (_ * _ : RingOk), ← mul_neg_one (_ * _ : RingOk),
    ← Proof.Bind.sum_zeta (n := 10) (g := 2) RingOk.zeta11_prim (by norm_num) (by decide) (by decide)]
  simp only [Pi.neg_apply, h, RingOk.basis_place, zsmul_eq_mul, mul_comm (∑ i, (f i : RingOk) * _), sum_mul, mul_sum, ← sum_neg_distrib]
  refine congrArg _ (sum_comm.trans (sum_congr rfl fun b _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_)))
  push_cast; ring
theorem numbers : Numbers := by
  refine ⟨fun v s => by rw [slots, leftInverse_invFun elt_bijective.1], fun e => ⟨?_, ?_⟩, fun n hn t k => ?_, fun k => ?_,
    fun _ => ?_⟩
  · rw [point_eq, point_one]; exact congrArg (· ^ e) (by decide +kernel)
  · rw [pairRoot, fast_eq _ 70 _ (by norm_num : 3 * 769 ^ 6 * 512 < 2 ^ 70)]; exact congrArg (· ^ e) (by decide +kernel)
  · have key (s : Slot) : slots (five t - k) s = ∑ a, t a * pairRoot (77 * 2 ^ (1 + 2 * (s.2.1.val / 10) + a.val)) - k := by
      simp only [slots_apply, map_sub, map_natCast, wide_five, zsmul_eq_mul, pow_add _ _ (Fin.val _), mul_assoc]
    rw [← apart n hn, pi_dvd_iff]
    simp only [key]
    exact ⟨fun h x => by simpa using h (0, ⟨10 * x, by omega⟩, 0), fun h s => h ⟨s.2.1 / 10, by omega⟩⟩
  · rw [← mul_one (k : RingSk), ← five_neg_one, five, five, mul_sum]; simp
  · rw [on_rows (Pi.single 0 1) (fun a => (-1) ^ a.val) _ fun a b i => ?_]
    · simp [Pi.single_apply, Constant.element, Finset.sum_range]
    · rw [RingOk.place_val, show (i.val + 256 * (b.val + 10 * a.val)) % 256 = i by omega,
        show (i.val + 256 * (b.val + 10 * a.val)) / 2560 = a by omega]
      simp only [Pi.single_apply, Fin.ext_iff, ite_mul, one_mul, zero_mul]; rfl
end Graupel.Trace
