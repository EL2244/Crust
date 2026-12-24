import Digest.Family.Statement.Formats
import Digest.Proof.Decode
import Digest.Proof.Plant
import Digest.Proof.Round
import Digest.Proof.Short

/-! # Formats of the ring members -/

namespace Digest.Family

open Finset

variable {n m limit : ℕ}

/-! ## Streams: exchanging the values in a stream with given ones is an involution -/

def drawn (x : Draws n) : List ℕ := List.ofFn fun i => (x i).val
def listed (v : Fin m → ZMod P) : List ℕ := List.ofFn fun i => (v i).val

theorem keptIn_eq (x : Draws n) : keptIn x = keptOf (drawn x) := by rw [keptIn, keptOf, drawn, List.map_ofFn]; rfl
theorem listed_length (v : Fin m → ZMod P) : (listed v).length = m := List.length_ofFn
theorem listed_lt (v : Fin m → ZMod P) : ∀ y ∈ listed v, y < P := fun y hy => by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact ZMod.val_lt _

theorem drawn_plantIn (x : Draws n) (v : Fin m → ZMod P) (h : ¬ (keptIn x).length < m) :
    drawn (plantIn x v) = overwrite (drawn x) (listed v) := by
  have hlt := overwrite_lt (drawn x) (listed v) (fun d hd => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd; exact (x i).isLt) (listed_lt v)
  rw [plantIn, if_neg h]
  refine List.ext_getElem (by simp [drawn, length_overwrite]) fun i h1 h2 => ?_
  refine (List.getElem_ofFn _).trans ?_
  show (overwrite (drawn x) (listed v)).getD i 0 % 2 ^ 48 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  exact Nat.mod_eq_of_lt (hlt _ (List.getElem_mem _))

theorem keptIn_plantIn (x : Draws n) (v : Fin m → ZMod P) (h : ¬ (keptIn x).length < m) :
    keptIn (plantIn x v) = listed v ++ (keptIn x).drop m := by
  rw [keptIn_eq, drawn_plantIn x v h, keptOf_overwrite _ _ (listed_lt v), listed_length, keptIn_eq]
  rw [listed_length, ← keptIn_eq]; omega

theorem valuesOf_plantIn (x : Draws n) (v : Fin m → ZMod P) :
    valuesOf m (plantIn x v) = (valuesOf m x).map fun _ => v := by
  by_cases h : (keptIn x).length < m
  · rw [plantIn, if_pos h, valuesOf, if_pos h]; rfl
  · have hk := keptIn_plantIn x v h
    rw [valuesOf, if_neg (by rw [hk, List.length_append, listed_length]; omega), valuesOf, if_neg h,
      Option.map_some, Option.some_inj]
    funext i
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [listed_length]; exact i.isLt)]
    simp [listed]

theorem listed_valuesOf (x : Draws n) (h : ¬ (keptIn x).length < m) :
    listed (fun i : Fin m => (((keptIn x).getD i 0 : ℕ) : ZMod P)) = (keptIn x).take m := by
  refine List.ext_getElem (by rw [listed_length, List.length_take]; omega) fun i h1 h2 => ?_
  have hi : i < (keptIn x).length := by rw [listed_length] at h1; omega
  simp only [listed, List.getElem_ofFn, List.getElem_take]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact keptOf_lt (ds := drawn x) (by rw [← keptIn_eq]; exact List.getElem_mem hi)

def exchangeIn (z : Draws n × (Fin m → ZMod P)) : Draws n × (Fin m → ZMod P) :=
  (plantIn z.1 z.2, (valuesOf m z.1).getD z.2)

theorem exchangeIn_involutive : Function.Involutive (exchangeIn (n := n) (m := m)) := by
  rintro ⟨x, v⟩
  simp only [exchangeIn, valuesOf_plantIn]
  by_cases h : (keptIn x).length < m
  · simp [valuesOf, plantIn, h]
  · have hl : ¬ (keptIn (plantIn x v)).length < m := by
      rw [keptIn_plantIn x v h, List.length_append, listed_length]; omega
    simp only [valuesOf, if_neg h, Option.map_some, Option.getD_some, Prod.mk.injEq, and_true]
    have back := overwrite_back (drawn x) _ (listed_lt v) (by rw [listed_length, ← keptIn_eq]; omega)
    rw [listed_length, ← keptIn_eq, ← listed_valuesOf x h, ← drawn_plantIn _ _ h, ← drawn_plantIn _ _ hl] at back
    exact funext fun i => Fin.ext (congrFun (List.ofFn_injective back) i)

theorem pair_bijective (limit : ℕ) : Function.Bijective (pair (limit := limit)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun G i =>
    G (if i.val < 4096 then .inl 0 else .inr 0) 0 (.ofNat 4096 i.val), fun v => funext fun i => ?_, fun G => ?_⟩
  · have := i.isLt
    simp only [pair, Matrix.of_apply, Poly.of_apply]
    congr 1
    split_ifs <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff, Fin.val_ofNat] <;> omega
  · ext t c u
    have hu : u.val < 4096 := u.isLt
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rcases t with t | t <;> obtain rfl : t = 0 := Subsingleton.elim _ _
    · show G (if (0 + u.val) % 8192 < 4096 then _ else _) 0 (.ofNat 4096 ((0 + u.val) % 8192)) = _
      rw [if_pos (by omega)]
      exact congrArg _ (Fin.ext (show (0 + u.val) % 8192 % 4096 = u.val by omega))
    · show G (if (4096 + u.val) % 8192 < 4096 then _ else _) 0 (.ofNat 4096 ((4096 + u.val) % 8192)) = _
      rw [if_neg (by omega)]
      exact congrArg _ (Fin.ext (show (4096 + u.val) % 8192 % 4096 = u.val by omega))

theorem pair_numbers : 371 ^ 8600 * 2 ^ 240 ≤ 60 ^ 8600 * (6 ^ 8191 * 17 ^ 409) := by decide +kernel

theorem isNone_valuesOf (x : Draws n) : (valuesOf m x).isNone = true ↔ (keptIn x).length < m := by
  unfold valuesOf; split <;> simp [*]

theorem streams : Streams := by
  refine ⟨fun n m => ⟨valuesOf_plantIn, ?_⟩, pair_bijective, ?_⟩
  · have : (fun z : Draws n × (Fin m → ZMod P) => plantIn z.1 z.2) = Prod.fst ∘ exchangeIn_involutive.toPerm := by
      funext z; rw [Function.comp_apply, Function.Involutive.coe_toPerm, exchangeIn]
    rw [this, ← PMF.map_comp, uniform_map_equiv, uniform_map_fst]
  · obtain ⟨s, h, hs⟩ := count_short (N := 2 ^ 48) (n := 8600) (c := 8192) rfl (by norm_num) (by norm_num) pair_numbers
    refine chance_map (z := 240) s _ (fun x => ?_) h
    rw [isNone_valuesOf, ← hs, keptIn]

/-! ## Digits -/

/-- The bound of digit i, in the two layouts. -/
theorem bound_digit : ∀ i < 11, Digest.bound (.ofNat _ (i / 6)) (.ofNat _ i) =
    if i < 5 then 1654 else if i < 10 then 1022 else if i = 10 then 255 else 0 := by decide

theorem place_digit : ∀ (c : Fin 2) (g : Fin 6), 6 * c.val + g.val < 11 →
    Fin.ofNat 2 ((6 * c.val + g.val) / 6) = c ∧ Fin.ofNat 6 (6 * c.val + g.val) = g := by decide

theorem no_digit : ∀ (c : Fin 2) (g : Fin 6), ¬ (6 * c.val + g.val < 11) → Digest.bound c g = 0 := by
  intro c g; fin_cases c <;> fin_cases g <;> simp [Digest.bound]

theorem interleaving : Interleaving := by
  refine fun limit => ⟨fun X hX => ⟨fun c g u => ?_, ?_⟩, fun Y hY c g v => ?_⟩
  · simp only [interleave, Matrix.of_apply, Poly.of_apply]
    by_cases h : u.val % 16 < 11
    · have := hX (.ofNat _ (u.val % 16 / 6)) (.ofNat _ (u.val % 16)) (.ofNat _ (u.val / 16))
      rw [bound_digit _ h] at this
      rw [if_pos h]
      exact this
    · rw [if_neg h]
      exact ⟨le_rfl, by positivity⟩
  · ext c g v
    have hv := v.isLt
    simp only [spread, interleave, Matrix.of_apply, Poly.of_apply, Fin.val_ofNat]
    by_cases h : 6 * c.val + g.val < 11
    · rw [if_pos h, Nat.mod_eq_of_lt (a := 16 * v.val + (6 * c.val + g.val)) (by omega),
        show (16 * v.val + (6 * c.val + g.val)) % 16 = 6 * c.val + g.val by omega,
        show (16 * v.val + (6 * c.val + g.val)) / 16 = v.val by omega, if_pos h, digit, (place_digit c g h).1,
        (place_digit c g h).2, Fin.ofNat_val_eq_self]
    · have := hX c g v
      rw [no_digit c g h] at this
      rw [if_neg h]
      omega
  · have hv := v.isLt
    simp only [spread, Matrix.of_apply, Poly.of_apply]
    split_ifs with h
    · have := hY 0 0 (.ofNat _ (16 * v.val + (6 * c.val + g.val)))
      have b := bound_digit _ h
      rw [(place_digit c g h).1, (place_digit c g h).2] at b
      simp only [Fin.val_ofNat, show (16 * v.val + (6 * c.val + g.val)) % 4096 % 16 = 6 * c.val + g.val by omega] at this
      rw [b]
      exact this
    · exact ⟨le_rfl, by positivity⟩

/-! ## Rounding -/

theorem rounds {p : Params} {k k' : ℕ} (h : ∀ x < p.P, let a := 64 * clear k (x % Ω / 64) + Ω * (x / Ω)
    let b := Ω * clear k' (x / Ω); (a ≤ x ∧ x ≤ a + p.ρ) ∧ b ≤ x ∧ x ≤ b + p.ρ') : Rounds p k k' := by
  intro ι M s X hX
  refine ⟨hX, fun t g u b hb => ?_⟩
  generalize ∑ j ∈ s, M j * red p (X j) = S
  obtain ⟨up, low⟩ := h _ (ZMod.val_lt (S t g u))
  have close : ∀ y : ℕ, y ≤ (S t g u).val → (S t g u).val ≤ y + b → ∃ τ : ℕ, τ ≤ b ∧ (y : ZMod p.P) + τ = S t g u :=
    fun y h1 h2 => ⟨(S t g u).val - y, by omega, by
      rw [← Nat.cast_add, Nat.add_sub_cancel' h1, ZMod.natCast_zmod_val]⟩
  rcases t with t | t
  · obtain rfl := Option.some.inj hb
    exact close _ up.1 up.2
  · simp only [allowance] at hb
    split_ifs at hb
    · simp at hb
    · obtain rfl := Option.some.inj hb
      exact close _ low.1 low.2

theorem rounding : Rounding := fun limit => by
  have hP := P_eq
  have hΩ : Ω = 67083712 := by norm_num [Ω]
  refine ⟨rounds fun x hx => ?_, rounds fun x hx => ?_⟩ <;>
  · have : x < 69201603452929 := hP ▸ hx
    simp only [clear, code, uncode, hΩ]
    split_ifs <;> omega

end Digest.Family
