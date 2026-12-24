import PackedAdder.Proof.Masks

/-! # Step (E2): the counts -/

namespace PackedAdder

open Polynomial Finset Packed

section Gate

variable {F V : Type} [Field F] [CharP F 2] [Fintype V] {n κ K M P : ℕ} {J : Finset (Fin M)}
  (q : Past F V n K M P J) (L : Layout F n κ K M P) {A B : Finset V}

theorem two_poly (w : F[X]) : w + w = 0 := by
  ext i
  simp [CharTwo.add_self_eq_zero]

theorem eq_of_add_zero {ι : Type} {y y' : ι → F} (h : y + y' = 0) : y = y' := by
  have := congrArg (· + y') h
  simpa [add_assoc, two_vec] using this

omit [Fintype V] in
/-- Words in the cosets of the members whose values add up make the sum fit. -/
theorem Past.fits_of_words (Γ : Finset V) (r : V → F[X])
    (hr : ∀ h ∈ Γ, r h ∈ L.coset J (L.fixed (q.v h)))
    (hs : ∑ h ∈ Γ, L.values (r h) = ∑ h ∈ Γ, (q.a h + L.values (q.b h))) :
    q.Fits L Γ (∑ h ∈ Γ, r h + ∑ h ∈ Γ, q.b h) := by
  refine ⟨?_, degLt_add (degLt_sum _ _ fun h hh => (hr h hh).1) (degLt_sum _ _ fun h _ => q.b_degree h),
    ?_⟩
  · rw [L.values_add, L.values_sum, L.values_sum, hs, sum_add_distrib, add_assoc, two_vec, add_zero]
  · rw [L.on_add, L.on_sum, L.on_sum, sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun h hh => (hr h hh).2)

omit [Fintype V] in
/-- The word that the masks of `Γ` must add up to. -/
theorem Past.Fits.target {Γ : Finset V} {w : F[X]} (hw : q.Fits L Γ w) :
    (w + ∑ h ∈ Γ, q.b h) ∈ L.coset J (∑ h ∈ Γ, L.fixed (q.v h)) ∧
      L.values (w + ∑ h ∈ Γ, q.b h) = ∑ h ∈ Γ, (q.a h + L.values (q.b h)) := by
  refine ⟨⟨degLt_add hw.2.1 (degLt_sum _ _ fun h _ => q.b_degree h), ?_⟩, ?_⟩
  · rw [L.on_add, hw.2.2, L.on_sum, sum_add_distrib, add_assoc, two_vec, add_zero]
  · rw [L.values_add, hw.1, L.values_sum, sum_add_distrib]

/-- A solution adds up on each component. -/
theorem Past.Solves.sum {d : (V → Pair F n K P) × (V → V → Fin M → F)} (hd : q.Solves L A B d)
    (Γ : (joins A B).ConnectedComponent) :
    ∑ h ∈ members Γ, L.values (L.R (d.1 h)) = ∑ h ∈ members Γ, (q.a h + L.values (q.b h)) := by
  rw [← sum_congr rfl fun h _ => hd.2.2 h, sum_add_distrib, sum_padSum two_vec hd.2.1, add_zero]

theorem Past.Solves.fits (hP : 0 < P) {d : (V → Pair F n K P) × (V → V → Fin M → F)}
    (hd : q.Solves L A B d) (Γ : (joins A B).ConnectedComponent) :
    q.Fits L (members Γ) (∑ h ∈ members Γ, L.R (d.1 h) + ∑ h ∈ members Γ, q.b h) :=
  q.fits_of_words L _ _ (fun h _ => (hd.1 h).2 ▸ L.R_mem hP (d.1 h)) (hd.sum q L Γ)

omit [CharP F 2] [Fintype V] in
theorem Past.Fits.unique (room : 2 * (K + P) - 1 ≤ M) {Γ : Finset V} {w w' : F[X]}
    (hw : q.Fits L Γ w) (hw' : q.Fits L Γ w') : w = w' :=
  L.values_inj room hw.2.1 hw'.2.1 (hw.1.trans hw'.1.symm)

/-- Where the sums fit, each tuple of bits with the right sums has a solution. -/
theorem Past.exists_solution (hL : L.Sound J) (w : (joins A B).ConnectedComponent → F[X])
    (hw : ∀ Γ, q.Fits L (members Γ) (w Γ)) (lam : V → Fin K → Fin κ → ZMod 2)
    (hl : ∀ Γ k, ∑ h ∈ members Γ, lam h k = L.φ' ((w Γ + ∑ h ∈ members Γ, q.b h).eval (L.sec k))) :
    ∃ d, q.Solves L A B d ∧ ∀ h, L.bits (d.1 h) = lam h := by
  classical
  choose z hz hzs hzJ using fun h => exists_row L.toPacking hL.given
    (fun k => L.φ (lam h k) * L.φ 1) (L.fixed (q.v h))
  have hzd : ∀ h, (z h).degree < (2 * (K + P) - 1 : ℕ) := fun h =>
    (hz h).trans_le (by have := hL.pos; exact_mod_cast (by omega : K + P ≤ 2 * (K + P) - 1))
  have hzo : ∀ h, L.on J (z h) = L.fixed (q.v h) := fun h => funext (hzJ h)
  have hzb : ∀ h k, L.φ' ((z h).eval (L.sec k)) = lam h k := fun h k => by
    rw [hzs, hL.embeds, mul_one]
  let e : (joins A B).ConnectedComponent → F[X] := fun Γ =>
    (w Γ + ∑ h ∈ members Γ, q.b h) - ∑ h ∈ members Γ, z h
  have he : ∀ h, (spread e h).degree < (2 * (K + P) - 1 : ℕ) ∧ L.on J (spread e h) = 0 ∧
      ∀ k, L.φ' ((spread e h).eval (L.sec k)) = 0 := by
    intro h
    rcases spread_cases e h with h0 | ⟨Γ, h0⟩ <;> rw [h0]
    · exact ⟨degLt_zero _, L.on_zero, by simp⟩
    · have ht := (hw Γ).target q L
      refine ⟨degLt_sub ht.1.1 (degLt_sum _ _ fun h _ => hzd h), ?_, fun k => ?_⟩
      · rw [L.on_sub, ht.1.2, L.on_sum, sum_congr rfl fun h _ => hzo h, sub_self]
      · rw [eval_sub, map_sub, ← hl, eval_finsetSum, map_sum, sum_congr rfl fun h _ => hzb h k,
          sub_self]
  choose c hc hcol hR using fun h => L.reach hL (q.v h) (w := z h + spread e h)
    ⟨degLt_add (hzd h) (he h).1, by rw [L.on_add, hzo, (he h).2.1, add_zero]⟩
  obtain ⟨π, hπ, hs⟩ := (reached_iff (A := A) (B := B) two_vec
    fun h => L.values (L.R (c h)) + (q.a h + L.values (q.b h))).2 fun Γ => by
      rw [sum_add_distrib, ← ((hw Γ).target q L).2, ← L.values_sum, sum_congr rfl fun h _ => hR h,
        sum_add_distrib, sum_spread, add_sub_cancel, two_vec]
  refine ⟨(c, π), ⟨fun h => ⟨hc h, hcol h⟩, hπ, fun h => ?_⟩, fun h => funext fun k => ?_⟩
  · simp only [hs]
    rw [← add_assoc, two_vec, zero_add]
  · simp only [Layout.bits, hR]
    rw [eval_add, map_add, hzb, (he h).2.2, add_zero]

/-- The bits of a solution have the stated sums. -/
theorem Past.Solves.bits (hL : L.Sound J) {d : (V → Pair F n K P) × (V → V → Fin M → F)}
    (hd : q.Solves L A B d) {Γ : (joins A B).ConnectedComponent} {w : F[X]}
    (hw : q.Fits L (members Γ) w) (k : Fin K) :
    ∑ h ∈ members Γ, L.bits (d.1 h) k = L.φ' ((w + ∑ h ∈ members Γ, q.b h).eval (L.sec k)) := by
  rw [hw.unique q L hL.room (hd.fits q L hL.pos Γ), add_assoc, two_poly, add_zero, eval_finsetSum,
    map_sum]
  rfl

/-- The draws of a gate: mask pairs and pads. -/
def IsDraw (A B : Finset V) (d : (V → Pair F n K P) × (V → V → Fin M → F)) : Prop :=
  (∀ h, L.IsPair (d.1 h)) ∧ IsPads A B d.2

/-- What the equations fix of a draw. -/
noncomputable def shows (J : Finset (Fin M)) (d : (V → Pair F n K P) × (V → V → Fin M → F)) :
    (V → Given F n J) × (V → Fin M → F) :=
  (fun h => L.columns J (d.1 h), fun h => L.values (L.R (d.1 h)) + padSum d.2 h)

omit [CharP F 2] [Fintype V] in
theorem isDraw_zero : IsDraw L A B 0 := ⟨fun _ => L.isPair_zero, isPads_zero⟩

omit [Fintype V] in
theorem IsDraw.add {d d' : (V → Pair F n K P) × (V → V → Fin M → F)} (h : IsDraw L A B d)
    (h' : IsDraw L A B d') : IsDraw L A B (d + d') :=
  ⟨fun i => Layout.IsPair.add L (h.1 i) (h'.1 i), h.2.add h'.2⟩

omit [Fintype V] in
theorem IsDraw.neg {d : (V → Pair F n K P) × (V → V → Fin M → F)} (h : IsDraw L A B d) :
    IsDraw L A B (-d) :=
  ⟨fun i => Layout.IsPair.neg L (h.1 i), h.2.neg⟩

omit [CharP F 2] in
theorem shows_add (d d' : (V → Pair F n K P) × (V → V → Fin M → F)) :
    shows L J (d + d') = shows L J d + shows L J d' := by
  refine Prod.ext (funext fun h => ?_) (funext fun h => ?_)
  · simp [shows, L.columns_add]
  · simp only [shows, Prod.fst_add, Prod.snd_add, Pi.add_apply, L.R_add, L.values_add, padSum_add]
    abel

omit [CharP F 2] in
theorem solves_iff (d : (V → Pair F n K P) × (V → V → Fin M → F)) :
    q.Solves L A B d ↔ IsDraw L A B d ∧ shows L J d = (q.v, fun h => q.a h + L.values (q.b h)) := by
  simp only [Past.Solves, IsDraw, shows, Prod.mk.injEq, funext_iff (f := fun h : V => _), forall_and]
  tauto

end Gate

theorem gateCount : GateCount := by
  intro F V _ _ _ _ n κ K M P L J A B hL
  classical
  obtain ⟨N, hN, h⟩ := fibre (IsDraw L A B) (shows L J) (isDraw_zero L) (fun _ _ => IsDraw.add L)
    (fun _ => IsDraw.neg L) (shows_add L)
  refine ⟨N, hN, fun q => h _ _ _ (solves_iff q L) ⟨fun hw => ?_, ?_⟩⟩
  · choose w hw using hw
    obtain ⟨d, hd, -⟩ := q.exists_solution L hL w hw
      (spread fun Γ k => L.φ' ((w Γ + ∑ h ∈ members Γ, q.b h).eval (L.sec k)))
      fun Γ k => by rw [← Finset.sum_apply, sum_spread]
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩ Γ
    exact ⟨_, hd.fits q L hL.pos Γ⟩

theorem newMasks : NewMasks := by
  intro F V _ _ _ _ n κ K M P L J A B hL
  classical
  obtain ⟨N, hN, h⟩ := fibre (IsDraw L A B) (fun d => (shows L J d, fun i => L.bits (d.1 i)))
    (isDraw_zero L) (fun _ _ => IsDraw.add L) (fun _ => IsDraw.neg L)
    (fun a b => Prod.ext (shows_add L a b) (funext fun i => L.bits_add _ _))
  refine ⟨N, hN, fun q w hw lam => h ((q.v, fun h => q.a h + L.values (q.b h)), lam) _ _
    (fun d => ?_) ⟨q.exists_solution L hL w hw lam, ?_⟩⟩
  · rw [solves_iff, Prod.mk.injEq _ _ _ lam, funext_iff (g := lam), and_assoc]
  · rintro ⟨d, hd, hb⟩ Γ k
    rw [← hd.bits q L hL (hw Γ) k]
    exact sum_congr rfl fun i _ => by rw [hb i]

theorem tupleCount : TupleCount := by
  intro F V _ _ _ _ _ n κ K M P L J q hL
  classical
  refine ⟨(Set.finite_range (rowOf (F := F) (n := 2 * (K + P) - 1))).subset
    fun w hw => ⟨_, rowOf_coeff hw.1⟩, ?_⟩
  split_ifs with hw
  · obtain ⟨w, hw⟩ := hw
    have ht := hw.target q L
    set t := w + ∑ h, q.b h
    obtain ⟨h₀⟩ := ‹Nonempty V›
    choose z hz _hzs hzJ using fun h => exists_row L.toPacking hL.given 0 (L.fixed (q.v h))
    have hzm : ∀ h, z h ∈ L.coset J (L.fixed (q.v h)) := fun h =>
      ⟨(hz h).trans_le (by have := hL.pos; exact_mod_cast (by omega : K + P ≤ 2 * (K + P) - 1)),
        funext (hzJ h)⟩
    have hsum : ∀ r : V → F[X], (∀ h, r h ∈ L.coset J (L.fixed (q.v h))) →
        (∑ h, L.values (r h) = ∑ h, (q.a h + L.values (q.b h)) ↔ ∑ h, r h = t) := by
      intro r hr
      rw [← ht.2, ← L.values_sum]
      exact ⟨L.values_inj hL.room (degLt_sum _ _ fun h _ => (hr h).1) ht.1.1, congrArg _⟩
    have hsplit : ∀ r : V → F[X], ∑ h, r h = r h₀ + ∑ h : {h // h ≠ h₀}, r h :=
      fun r => Fintype.sum_eq_add_sum_subtype_ne r h₀
    have hsplit' : ∀ r : V → J → F, ∑ h, r h = r h₀ + ∑ h : {h // h ≠ h₀}, r h :=
      fun r => Fintype.sum_eq_add_sum_subtype_ne r h₀
    have hcard : Nat.card {h // h ≠ h₀} = Fintype.card V - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [← hcard, ← Nat.card_fun]
    refine Nat.card_congr (Equiv.ofBijective (fun r h => ⟨r.1 h - z h,
      degLt_sub (r.2.1 h).1 (hzm h).1, by rw [L.on_sub, (r.2.1 h).2, (hzm h).2, sub_self]⟩) ⟨?_, ?_⟩)
    · intro r r' e
      have e1 : ∀ h : {h // h ≠ h₀}, r.1 h = r'.1 h := fun h => by
        simpa using congrArg Subtype.val (congrFun e h)
      refine Subtype.ext (funext fun h => ?_)
      by_cases hh : h = h₀
      · have a := (hsum _ r.2.1).1 r.2.2
        have b := (hsum _ r'.2.1).1 r'.2.2
        rw [hsplit] at a b
        rw [sum_congr rfl fun h _ => e1 h] at a
        rw [hh]
        exact add_right_cancel (a.trans b.symm)
      · exact e1 ⟨h, hh⟩
    · intro y
      let r : V → F[X] := fun h =>
        if hh : h = h₀ then t - ∑ h : {h // h ≠ h₀}, (z h + y h) else z h + y ⟨h, hh⟩
      have hne : ∀ h : {h // h ≠ h₀}, r h = z h + y h := fun h => dif_neg h.2
      have heq : r h₀ = t - ∑ h : {h // h ≠ h₀}, (z h + y h) := dif_pos rfl
      have hm : ∀ h : {h // h ≠ h₀}, (z h + y h : F[X]) ∈ L.coset J (L.fixed (q.v h)) := fun h =>
        ⟨degLt_add (hzm h).1 (y h).2.1, by rw [L.on_add, (hzm h).2, (y h).2.2, add_zero]⟩
      have hr : ∀ h, r h ∈ L.coset J (L.fixed (q.v h)) := by
        intro h
        by_cases hh : h = h₀
        · rw [hh, heq]
          refine ⟨degLt_sub ht.1.1 (degLt_sum _ _ fun h _ => (hm h).1), ?_⟩
          rw [L.on_sub, ht.1.2, L.on_sum, sum_congr rfl fun h _ => (hm h).2, hsplit',
            add_sub_cancel_right]
        · exact hne ⟨h, hh⟩ ▸ hm ⟨h, hh⟩
      refine ⟨⟨r, hr, (hsum r hr).2 ?_⟩, funext fun h => Subtype.ext ?_⟩
      · rw [hsplit, heq, sum_congr rfl fun h _ => hne h, sub_add_cancel]
      · simp [hne h]
  · have : IsEmpty {r : V → F[X] // (∀ h, r h ∈ L.coset J (L.fixed (q.v h))) ∧
        ∑ h, L.values (r h) = ∑ h, (q.a h + L.values (q.b h))} :=
      ⟨fun r => hw ⟨_, q.fits_of_words L univ r.1 (fun h _ => r.2.1 h) r.2.2⟩⟩
    exact Nat.card_of_isEmpty

end PackedAdder
