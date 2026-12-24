import KeyMoves.Proof.SizesGalois
import MoulinTables.Witness.Wire.Prime

/-! # The rings of Table 1 exist, and their figures -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical Module
open MoulinTables (prime)

/-- A check ring of each shape over a given ring of points. -/
theorem exists_check (s : Shape) (hp : s.p.Prime) {A : Type} [CommRing A] [Finite A] (hA : IsGalois A s.p s.n s.w) (d : ℕ) [NeZero d] (hd : s.w * d = s.l)
    (low : ∀ x ∈ s.forms, x.1 ≤ s.n) {room : ℕ} (pt : ℕ → A) (zero : pt 0 = 0) (units : ∀ i ≤ room, ∀ j ≤ room, i ≠ j → IsUnit (pt i - pt j)) :
    ∃ c : Check, (c.Has s ∧ c.Ok room) ∧ ∃ e : A ≃+* c.A, ∀ j, e (pt j) = c.pt j := by
  obtain ⟨Λ, _, _, b, hΛ⟩ := hA.step hp d
  have := hΛ.isLocal
  have : Fintype Λ := have := Finite.of_equiv _ b.equivFun.symm.toEquiv; Fintype.ofFinite _
  let e (φ : Fin s.forms.length) := (s.forms.get φ).1
  have he (φ) : e φ ≤ s.n := low _ (List.get_mem ..)
  let I (φ) := Ideal.span {(s.p : A) ^ e φ}
  let times (φ) : A →ₗ[A] Λ := (Algebra.linearMap A Λ).comp (LinearMap.mulLeft A (s.p ^ (s.n - e φ)))
  have ker (φ) (a : A) : times φ a = 0 ↔ a ∈ I φ := by
    rw [Ideal.mem_span_singleton]
    refine (map_eq_zero_iff _ (faithful_of_basis b)).trans ⟨hA.dvd_of_mul hp (he φ), fun ⟨t, z⟩ => ?_⟩
    rw [LinearMap.mulLeft_apply, z, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (he φ), hA.nil, zero_mul]
  let m := ∑ φ, (s.forms.get φ).2
  obtain ⟨pair⟩ : Nonempty (Fin m ↪ Fin (m.sqrt + 1) × Fin (m.sqrt + 1)) :=
    Embedding.nonempty_of_card_le (by simpa using (Nat.lt_succ_sqrt m).le)
  refine ⟨{ A := A, Λ := Λ, rank := d, forms := s.forms.length, side := m.sqrt + 1, basis := b, pt, count φ := (s.forms.get φ).2, E φ := A ⧸ I φ
            finE φ := have := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := I φ)); Fintype.ofFinite _
            read φ := (I φ).liftQ (times φ) fun a => (ker φ a).2, pair },
    ⟨⟨hA, hd ▸ hΛ, ⟨e, List.ofFn_get _, fun φ => ⟨(I φ).mkQ, (I φ).mkQ_surjective, fun a => ⟨?_, rfl⟩⟩⟩, rfl⟩, zero, units, fun φ => ?_⟩, .refl _, fun _ => rfl⟩
  · exact (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton
  · exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ fun a => (ker φ a).1)
/-- A check ring of each shape, with as many points as there are residues. -/
theorem exists_check' (s : Shape) (hp : s.p.Prime) (hn : s.n ≠ 0) (hl : s.l ≠ 0) (hd : s.w ∣ s.l) (low : ∀ x ∈ s.forms, x.1 ≤ s.n) {room : ℕ}
    (hr : room < s.p ^ s.w) : ∃ c : Check, c.Has s ∧ c.Ok room := by
  obtain ⟨d, hd⟩ := hd
  have : NeZero s.w := ⟨fun z => hl (by rw [hd, z, zero_mul])⟩
  have : NeZero d := ⟨fun z => hl (by rw [hd, z, mul_zero])⟩
  obtain ⟨A, _, _, hA⟩ := exists_isGalois hp hn s.w
  obtain ⟨pt, zero, units⟩ := hA.points hp hr
  exact (exists_check s hp hA d hd.symm low pt zero units).imp fun _ h => h.1

theorem ringsExist : RingsExist := by
  intro large n hn w l room hw hl h2 hq
  have qp : q.Prime := by norm_num [q]
  obtain ⟨cq, hq'⟩ := exists_check' ⟨q, 1, 1, 11, [(1, 1280)]⟩ qp one_ne_zero (by simp) (by simp) (by simp) (room := room) (by simpa using hq)
  cases large
  · obtain ⟨c₀, h₀⟩ := exists_check' ⟨2, n, w, l, [(n, 1280 ⌈/⌉ w), (n - 1, 1536 ⌈/⌉ w)]⟩ Nat.prime_two (by simp at hn ⊢; omega) (by simp; omega) hw
      (by simp) h2
    obtain ⟨c₂, h₂⟩ := exists_check' ⟨prime, 1, 1, 6, [(1, 128)]⟩ MoulinTables.Wire.Witness.prime_prime one_ne_zero (by simp) (by simp) (by simp)
      (room := room) (by simp only [prime, pow_one]; omega)
    exact ⟨![c₀, cq, c₂], fun i => by fin_cases i <;> assumption, nofun⟩
  · obtain ⟨d, hd⟩ := hw
    have : NeZero w := ⟨fun z => by rw [hd, z] at hl; omega⟩
    have : NeZero d := ⟨fun z => by rw [hd, z] at hl; omega⟩
    obtain ⟨A, _, _, hA⟩ := exists_isGalois Nat.prime_two (n := 64) (by simp) w
    obtain ⟨pt, zero, units⟩ := hA.points Nat.prime_two h2
    let red := Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : A) ^ 17})
    have := Finite.of_surjective red Ideal.Quotient.mk_surjective
    obtain ⟨c₁, h₁, e₁, he₁⟩ := exists_check ⟨2, 64, w, l, [(64, 128 ⌈/⌉ w)]⟩ Nat.prime_two hA d hd.symm (by simp) pt zero units
    obtain ⟨c₀, h₀, e₀, he₀⟩ := exists_check ⟨2, 17, w, l, [(17, 5 * (256 ⌈/⌉ w)), (17, 6 * (256 ⌈/⌉ w))]⟩ Nat.prime_two
      (hA.quot Nat.prime_two (e := 17) (by simp) (by simp)) d hd.symm (by simp) (fun j => red (pt j)) (by rw [zero, map_zero])
      fun i hi j hj ne => map_sub red .. ▸ (units i hi j hj ne).map red
    refine ⟨![c₀, c₁, cq], fun i => by fin_cases i <;> assumption, fun _ => ⟨(e₀.toRingHom.comp red).comp e₁.symm.toRingHom, fun j => ?_⟩⟩
    change e₀ (red (e₁.symm (c₁.pt j))) = c₀.pt j
    rw [← he₁, ← he₀, e₁.symm_apply_apply]

theorem Check.Has.k_eq {c : Check} {s : Shape} (h : c.Has s) : c.k = s.p ^ s.l := h.check.card_residues
theorem Check.Has.m_eq {c : Check} {s : Shape} (h : c.Has s) : c.m = (s.forms.map (·.2)).sum := by
  obtain ⟨e, he, -⟩ := h.forms
  rw [← he, List.map_ofFn, List.sum_ofFn]; rfl

set_option exponentiation.threshold 400 in
theorem sizeFigures : SizeFigures := by
  refine ⟨fun large n w l c hw hl h => ?_, by decide +kernel⟩
  have el (a : ℕ) : a ⌈/⌉ w ≤ a := (ceilDiv_le_iff_le_mul hw).2 (Nat.le_mul_of_pos_left _ hw)
  have two {a b : ℕ} (h : a ≤ b) : (a : ℝ) / (2 ^ l : ℕ) ≤ b / 2 ^ 256 := by
    push_cast; gcongr; norm_num
  have k (i) := (h i).k_eq
  have m (i) := (h i).m_eq
  simp only [rate, Fin.sum_univ_three, k, m]
  have a := el 256; have b := el 128; have c := el 1280; have d := el 1536
  cases large <;> simp only [shapes, Bool.false_eq_true, if_true, if_false, Matrix.cons_val, List.map, List.sum_cons, List.sum_nil]
  · have := two (a := 1280 ⌈/⌉ w + (1536 ⌈/⌉ w + 0)) (b := 2816) (by omega)
    have := two (le_refl 2); have := two (le_refl 1)
    refine ⟨?_, ?_, ?_⟩ <;> refine (add_le_add_left (add_le_add_left ‹_› _) _).trans_lt ?_ <;> norm_num [q, prime]
  · have := two (a := 5 * (256 ⌈/⌉ w) + (6 * (256 ⌈/⌉ w) + 0)) (b := 2816) (by omega)
    have := two (a := 128 ⌈/⌉ w + 0) (b := 128) (by omega)
    have := two (le_refl 2); have := two (le_refl 1)
    refine ⟨?_, ?_, ?_⟩ <;> refine (add_le_add_left (add_le_add ‹_› ‹_›) _).trans_lt ?_ <;> norm_num [q]

end KeyMoves
