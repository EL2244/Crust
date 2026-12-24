import Ml87.Glaze.Centred.Game.Proof.Argument.LiftSound
-- A copy of `Glaze.Centred.Game.Proof.Argument.Lifts` at the constants of ML-DSA-87.
/-! # A leaf that meets the relation has later entries that meet all constraints -/
noncomputable section
namespace Glaze.Game.Argument
open Finset Classical JointTest

/-! ## The entries of a witness by their numbers -/
section
variable (x : Leaf) (y : Later) {n : ℕ}
theorem at_leaf (h : n < 1088 ∧ n % 272 < 257 ∨ 1088 ≤ n ∧ n < 1095) : x.witness y (spot n) =
    if n < 1088 then (digit 4 (n / 272) (x.1.a (Fin.ofNat _ (n % 272))) : Score) else if n = 1088 then x.1.j.val
    else if n = 1089 then x.1.j'.val else if n = 1090 then x.2.1 else x.2.2 (Fin.ofNat _ (n - 1091)) := by
  have a := number_spot (n := n) (by omega); have b := row_spot (n := n) (by omega)
  rw [Leaf.witness, if_neg (by unfold IsKey; omega), offset, dif_pos (by unfold IsLeaf; omega)]
  simp only [Leaf.entries, a]
theorem at_key (h : 1104 ≤ n ∧ n < 1632) : x.witness y (spot n) =
    if n < 1232 then (x.1.κ (Fin.ofNat _ (n - 1104)) : Score) else if n < 1237 then digit 5 (n - 1232) (x.1.κ 0)
    else if n < 1618 then digit 3 ((n - 1237) % 3) (x.1.κ (Fin.ofNat _ ((n - 1234) / 3))) else 0 := by
  have a := number_spot (n := n) (by omega); have b := row_spot (n := n) (by omega)
  rw [Leaf.witness, if_pos (by unfold IsKey; omega)]
  simp only [keyEntry, a]
theorem at_later (g : ℕ → ℤ) (h : 1632 ≤ n ∧ n < 1691 ∨ 1696 ≤ n ∧ n < 2050 ∨ 2064 ≤ n ∧ n < 2322) :
    x.witness (fun c => g c.1.number) (spot n) = g n := by
  have a := number_spot (n := n) (by omega); have b := row_spot (n := n) (by omega)
  rw [Leaf.witness, if_neg (by unfold IsKey; omega), offset, dif_neg (by unfold IsLeaf; omega), dif_pos (by unfold IsLater; omega), a]
theorem at_zero (h : n < 1088 ∧ 257 ≤ n % 272 ∨ 1691 ≤ n ∧ n < 1696) : x.witness y (spot n) = 0 := by
  have a := number_spot (n := n) (by omega); have b := row_spot (n := n) (by omega)
  rw [Leaf.witness, if_neg (by unfold IsKey; omega), offset, dif_neg (by unfold IsLeaf; omega), dif_neg (by unfold IsLater; omega)]
end

theorem digit_rule {x : Score} {z : ℤ} (e : x = z) (h : |z| ≤ 4) : x * (x ^ 2 - 1) * (x ^ 2 - 4) * (x ^ 2 - 9) * (x ^ 2 - 16) = 0 := by
  obtain ⟨a, b⟩ := abs_le.1 h
  subst e; interval_cases z <;> norm_num
theorem sum_cast_digit {d : ℕ → Score} {m : ℕ} {x : ℤ} (h : ∀ k < m, d k = digit m k x) (b : -reach m ≤ x ∧ x ≤ reach m) :
    ∑ k ∈ range m, 9 ^ k * d k = x := by
  rw [← sum_digit (abs_le.2 b), sum_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]]
  push_cast; rfl
theorem abs_ite_le {p : Prop} [Decidable p] {a b : ℤ} (h : |a| ≤ 4) (h' : |b| ≤ 4) : |if p then a else b| ≤ 4 := by
  split_ifs <;> assumption
theorem ofNat_val {m : ℕ} [NeZero m] (t : Fin m) : Fin.ofNat m t = t := Fin.ext (Nat.mod_eq_of_lt t.2)

/-! ## The later entries -/
variable (ρ : Row) (e : Entry) {Rot : Rotation} (ω : Twist Rot) (c : Chal) (r σ : ℤ)
def padded : Fin 257 → ℤ := Fin.snoc (α := fun _ => ℤ) (polyMul (selfAdjoint e.κ) c) (e.room ρ c).sqrt
def turned (i : Fin 257) : ℤ := ∑ t, ω.rounded i t * e.a t
/-- The top digit of the slack. -/
def tip : ℤ := if 0 ≤ σ then 4 else -4
def later (n : ℕ) : ℤ :=
  if n < 1640 then digit 8 (n - 1632) (4101 ^ 2 - ∑ t, e.a t ^ 2 - reach 8)
  else if n < 1644 then digit 4 (n - 1640) (r - lowEnd (e.shell ω) - reach 4)
  else if n < 1648 then digit 4 (n - 1644) (highEnd (e.shell ω) - r - reach 4)
  else if n < 1654 then digit 6 (n - 1648) ((e.room ρ c).sqrt - reach 6)
  else if n < 1660 then digit 6 (n - 1654) (e.room ρ c - (e.room ρ c).sqrt ^ 2 - reach 6)
  else if n < 1666 then digit 6 (n - 1660) (2 * (e.room ρ c).sqrt - (e.room ρ c - (e.room ρ c).sqrt ^ 2) - reach 6)
  else if n < 1674 then digit 8 (n - 1666) (e.top ρ ω c)
  else if n < 1680 then digit 6 (n - 1674) (∑ i, padded ρ e c i * turned e ω i - 9 ^ 6 * e.top ρ ω c)
  else if n < 1690 then digit 10 (n - 1680) (σ - 99514690 * tip σ)
  else if n < 1696 then tip σ
  else if n < 1728 then if n - 1696 = (e.j + ω.shift).val then 1 else 0
  else if n < 1760 then if n - 1728 = (e.j' + ω.shift').val then 1 else 0
  else if n < 1792 then (if 31 = (e.j + ω.shift).val then 1 else 0) * if n - 1760 = (e.j' + ω.shift').val then 1 else 0
  else if n < 2049 then padded ρ e c (Fin.ofNat _ (n - 1792))
  else if n < 2064 then r
  else if n < 2321 then turned e ω (Fin.ofNat _ (n - 2064))
  else e.top ρ ω c

theorem later_rules (x : Leaf) : Rules fun n => x.witness (fun p => later ρ e ω c r σ p.1.number) (spot n) := by
  refine ⟨fun n h => ?_, fun n a b => ?_, fun u h => ?_⟩
  · by_cases a : n < 1088 ∧ n % 272 < 257
    · exact digit_rule (by rw [at_leaf _ _ (.inl a), if_pos a.1]) (abs_digit_le ..)
    by_cases b : 1232 ≤ n ∧ n < 1632
    · rw [at_key _ _ (by omega), if_neg (by omega)]
      split_ifs
      iterate 2 exact digit_rule rfl (abs_digit_le ..)
      simp
    by_cases d : 1632 ≤ n ∧ n < 1691
    · refine digit_rule (at_later _ _ (.inl d)) ?_
      unfold later
      iterate 9 refine abs_ite_le (abs_digit_le ..) ?_
      rw [if_pos (by omega)]
      exact abs_ite_le (by norm_num) (by norm_num)
    · rw [at_zero _ _ (by omega)]; simp
  · rw [at_later _ _ (by omega)]
    rcases lt_or_ge n 1728 with d | d <;> simp (disch := omega) only [later, if_pos, if_neg] <;> split_ifs <;> simp
  · rw [at_later _ _ (by omega), at_later _ _ (by omega)]
    simp (disch := omega) only [later, if_pos, if_neg, Nat.add_sub_cancel_left]
    split_ifs <;> simp

/-- A leaf that meets the relation has later entries that meet all constraints. -/
theorem complete {Γ : Setting} (s : FullClaim Γ) (x : Leaf) (r : ℤ) (h : x.Proves s r) :
    ∃ y : Later, Solves (Γ.row s.size) s.shown (x.witness y) ∧ x.witness y (spot 2049) = r := by
  obtain ⟨⟨⟨fits, short, norm, room, top⟩, low, high, σ, slack, score⟩, link⟩ := h
  obtain ⟨r3, r4, r5, r6, r8, r10⟩ := reach_values
  rw [Set.mem_Icc] at low high
  rw [abs_le] at top slack
  unfold Game.slack at slack
  set g := later (Γ.row s.size) x.1 s.w s.c r σ with hg
  have rules := later_rules (Γ.row s.size) x.1 s.w s.c r σ x
  refine ⟨fun p => g p.1.number, ⟨(rules_iff _).2 rules, fun l => ?_⟩, ?_⟩
  swap
  · rw [at_later _ _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg]
  rw [eval_form]
  generalize hv : (fun n => x.witness (fun p => g p.1.number) (spot n)) = v
  have get (n : ℕ) (h : 1632 ≤ n ∧ n < 1691 ∨ 1696 ≤ n ∧ n < 2050 ∨ 2064 ≤ n ∧ n < 2322) : v n = g n := hv ▸ at_later x g h
  have block (n m : ℕ) (X : ℤ) (b : -reach m ≤ X ∧ X ≤ reach m)
      (h : ∀ k < m, v (n + k) = digit m k X := by
        intro k hk; rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg, Nat.add_sub_cancel_left]) :
      dig v n m = X := sum_cast_digit h b
  have a (t : Fin 257) : dir v t = x.1.a t := sum_cast_digit (fun k hk => by
    have : (272 * k + t) % 272 = t := by omega
    rw [← hv]; dsimp only
    rw [at_leaf _ _ (by omega), if_pos (by omega), this, ofNat_val, show (272 * k + t) / 272 = k by omega]) (r4 ▸ abs_le.1 (fits t))
  have κ (t : Fin 128) : v (1104 + t) = x.1.κ t := by
    rw [← hv]; dsimp only
    rw [at_key _ _ (by omega), if_pos (by omega), Nat.add_sub_cancel_left, ofNat_val]
  have E : v 1090 = x.2.1 := by rw [← hv]; exact at_leaf _ _ (by omega)
  have rad : v 2049 = r := by rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg]
  have n₁ : v 2321 = x.1.top (Γ.row s.size) s.w s.c := by rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg]
  have k (t : Fin 257) : v (1792 + t) = padded (Γ.row s.size) x.1 s.c t := by
    rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg, Nat.add_sub_cancel_left, ofNat_val]
  have f (t : Fin 257) : v (2064 + t) = turned x.1 s.w t := by
    rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg, Nat.add_sub_cancel_left, ofNat_val]
  have j := (x.1.j + s.w.shift).val_lt; have j' := (x.1.j' + s.w.shift').val_lt
  have J (t) (h : t < 32) : v (1696 + t) = if t = (x.1.j + s.w.shift).val then 1 else 0 := by
    rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg, Nat.add_sub_cancel_left]; simp
  have J' (t) (h : t < 32) : v (1728 + t) = if t = (x.1.j' + s.w.shift').val then 1 else 0 := by
    rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg, Nat.add_sub_cancel_left]; simp
  have H (u : ℕ → Score) : ∑ t ∈ range 32, u t * v (1760 + t) = u (x.1.j' + s.w.shift').val * v 1727 := by
    refine (sum_congr rfl fun t ht => ?_).trans ((sum_hot (fun _ _ => rfl) fun t => u t * v 1727).trans (if_pos j'))
    rw [mem_range] at ht
    rw [get _ (by omega), mul_assoc, show v 1727 = _ from J 31 (by omega)]
    simp (disch := omega) only [hg, later, if_pos, if_neg, Nat.add_sub_cancel_left]; simp
  have ends (e : ℕ → ℤ) : endOf v e = e (x.1.shell s.w) := by
    rw [endOf, sum_hot fun t ht => J t (by omega), H, show v 1727 = _ from J 31 (by omega), Entry.shell, shell]
    split_ifs <;> first | omega | simp
  have root := sqrt_mem room
  have b : (Γ.row s.size).b ^ 2 ≤ 65536 ^ 2 := pow_le_pow_left₀ (b_mem _).1 (b_mem _).2.le 2
  have room' : x.1.room (Γ.row s.size) s.c ≤ (Γ.row s.size).b ^ 2 := sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  have root' : (x.1.room (Γ.row s.size) s.c).sqrt ≤ 65536 := (abs_le.1 (abs_le_of_sq_le_sq (by omega) (by norm_num))).2
  have pad : v 2048 = (x.1.room (Γ.row s.size) s.c).sqrt := by rw [show v 2048 = _ from k (Fin.last _), padded, Fin.snoc_last]
  have kc (t : Fin 256) : v (1792 + t) = polyMul (selfAdjoint x.1.κ) s.c t := by
    rw [show v (1792 + t) = _ from k t.castSucc, padded, Fin.snoc_castSucc]
  have length : (Γ.row s.size).b ^ 2 - len v = (x.1.room (Γ.row s.size) s.c - (x.1.room (Γ.row s.size) s.c).sqrt ^ 2 : ℤ) := by
    rw [len, sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun t => v (1792 + t) ^ 2), pad]
    simp only [kc, Entry.room]; push_cast; ring
  rcases l with t | _ | b | b | _ | (_ | _) | t | _ | (_ | _) | t | _ | _ | _ | i <;> simp only [value]
  · have := abs_le.1 (short t)
    rw [κ, sub_eq_zero]
    split_ifs at this ⊢ with d
    · refine (block _ _ _ (by omega) fun k hk => ?_).symm
      rw [← hv]; dsimp only
      rw [at_key _ _ (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, d]
    · have : t.val ≠ 0 := fun e => d (Fin.ext e)
      refine (block _ _ _ (by omega) fun k hk => ?_).symm
      rw [← hv]; dsimp only
      rw [at_key _ _ (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show (1234 + 3 * t + k - 1237) % 3 = k by omega, show (1234 + 3 * t + k - 1234) / 3 = t by omega, ofNat_val]
  · have : 0 ≤ ∑ t, x.1.a t ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [block 1632 8 (4101 ^ 2 - ∑ t, x.1.a t ^ 2 - reach 8) (by omega), ← Fin.sum_univ_eq_sum_range (fun t => dir v t ^ 2)]
    simp only [a]; push_cast; ring
  · cases b
    · simpa [base, j, sub_eq_zero] using sum_hot J 1
    · simpa [base, j', sub_eq_zero] using sum_hot J' 1
  · cases b
    · have : v 1088 = x.1.j.val := by rw [← hv]; exact at_leaf _ _ (by omega)
      simp only [base, Bool.false_eq_true, if_false, sum_hot J, if_pos j, ZMod.natCast_zmod_val, add_sub_cancel_right, this, sub_self]
    · have : v 1089 = x.1.j'.val := by rw [← hv]; exact at_leaf _ _ (by omega)
      simp only [base, if_true, sum_hot J', if_pos j', ZMod.natCast_zmod_val, add_sub_cancel_right, this, sub_self]
  · simpa [sub_eq_zero] using H 1
  · rw [ends, rad, block 1640 4 (r - lowEnd (x.1.shell s.w) - reach 4) (by omega)]; push_cast; ring
  · rw [ends, rad, block 1644 4 (highEnd (x.1.shell s.w) - r - reach 4) (by omega)]; push_cast; ring
  · have : keyAt v = fun t => (selfAdjoint x.1.κ t : Score) := by
      funext t; unfold keyAt selfAdjoint
      split_ifs with d d'
      · exact κ ⟨t, d⟩
      · simp
      · rw [Int.cast_neg, ← κ]
    rw [kc, this]
    exact sub_eq_zero.2 (map_polyMul (Int.castRingHom Score) ..)
  · rw [pad, block 1648 6 ((x.1.room (Γ.row s.size) s.c).sqrt - reach 6) (by omega)]; push_cast; ring
  · rw [length, block 1654 6 (x.1.room (Γ.row s.size) s.c - (x.1.room (Γ.row s.size) s.c).sqrt ^ 2 - reach 6) (by omega)]; push_cast; ring
  · rw [length, pad, block 1660 6 (2 * (x.1.room (Γ.row s.size) s.c).sqrt - (x.1.room (Γ.row s.size) s.c - (x.1.room (Γ.row s.size) s.c).sqrt ^ 2) - reach 6) (by omega)]
    push_cast; ring
  · simp only [f, a, turned]; push_cast; ring
  · have : x.1.top (Γ.row s.size) s.w s.c = (∑ i, padded (Γ.row s.size) x.1 s.c i * turned x.1 s.w i + 265720) / 9 ^ 6 := rfl
    rw [n₁, block 1674 6 (∑ i, padded (Γ.row s.size) x.1 s.c i * turned x.1 s.w i - 9 ^ 6 * x.1.top (Γ.row s.size) s.w s.c) (by omega),
      ← Fin.sum_univ_eq_sum_range (fun t => v (1792 + t) * v (2064 + t))]
    simp only [k, f]; push_cast; ring
  · rw [n₁, block 1666 8 (x.1.top (Γ.row s.size) s.w s.c) (by omega), sub_self]
  · have : v 1690 = tip σ := by rw [get _ (by omega)]; simp (disch := omega) only [hg, later, if_pos, if_neg]
    rw [E, rad, n₁, this, block 1680 10 (σ - 99514690 * tip σ) (by unfold tip; split_ifs <;> omega)]
    push_cast at score ⊢; linear_combination score
  · have : v (1091 + i) = x.2.2 i := by
      rw [← hv]; dsimp only
      rw [at_leaf _ _ (by omega)]; simp (disch := omega) only [if_neg, Nat.add_sub_cancel_left, ofNat_val]
    rw [this, E, link, sub_self]

/-- **The constraints lift to the integers.** -/
theorem lifts : Lifts := fun _ s _ T hc => ⟨sound s T hc, complete s⟩

end Glaze.Game.Argument
