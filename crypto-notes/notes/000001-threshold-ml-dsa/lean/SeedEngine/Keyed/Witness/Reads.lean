import SeedEngine.Keyed.Proof.PartsBase
import SeedEngine.Witness.GameSmall
import Common.Tools.StatDistBind
/-! # From keys to streams: the premises on reading can be met -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting
open scoped ENNReal

/-- A number below `n`, read modulo `m`, lies within `m / n` of uniform. -/
theorem mod_near (n m : ℕ) [NeZero n] [NeZero m] :
    statDist ((unif (Fin n)).map fun i : Fin n => (⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m)) (unif (Fin m)) ≤ m / n := by
  have n0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne n
  have m0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne m
  have pt (x : Fin m) : ((unif (Fin n)).map fun i : Fin n => (⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m)) x ≤ unif (Fin m) x + 1 / n := by
    rw [← mean_ind_eq, mean_map]
    refine (mean_unif_set {i : Fin n | (⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = x} (n / m + 1) ?_).trans ?_
    · have : Set.InjOn (fun i : Fin n => i.val / m) {i | (⟨i.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = x} := fun i hi j hj e => by
        have a := congrArg Fin.val (hi.trans hj.symm)
        exact Fin.ext (by rw [← Nat.div_add_mod i.val m, ← Nat.div_add_mod j.val m]; simp only at a e; rw [a, e])
      rw [← this.encard_image]
      refine (Set.encard_le_encard (t := ↑(range (n / m + 1))) ?_).trans (by rw [Set.encard_coe_eq_coe_finsetCard, card_range])
      rintro _ ⟨i, -, rfl⟩
      exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)))
    · rw [unif_apply, Fintype.card_fin, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ENNReal.add_div]
      gcongr
      rw [ENNReal.div_le_iff n0 (ENNReal.natCast_ne_top n), mul_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (.inl m0) (.inl (ENNReal.natCast_ne_top m))]
      exact_mod_cast Nat.div_mul_le_self n m
  refine (statDist_le_iff (by positivity)).2 ?_
  rw [excess, tsum_fintype, ENNReal.ofReal_div_of_pos (by exact_mod_cast NeZero.pos n), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  refine (sum_le_card_nsmul _ _ (1 / (n : ℝ≥0∞)) fun x _ => tsub_le_iff_left.2 (pt x)).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

/-- Keys of 256 bits, streams of bits that are 300 bits longer than the values under their label, read as a number modulo the count
of values, and one label of another step with a stream of 256 bits. -/
def bitKeying (G : Setting) : G.Keying where
  Key := Fin (2 ^ 256)
  Raw u := Fin (2 ^ (Nat.clog 2 (Fintype.card (Use.Ans G u)) + 300))
  read _ u r := (Fintype.equivFin _).symm ⟨r.val % Fintype.card (Use.Ans G u), Nat.mod_lt _ Fintype.card_pos⟩
  Other := Unit
  Out _ := Fin (2 ^ 256)

/-- **The premise on reading can be met by strings of bits.** For each setting and profile, streams of bits give values within
`2⁻³⁰⁰` of uniform, and keys have 256 bits. -/
theorem bits_meet (G : Setting) (X : G.Profile) :
    (bitKeying G).Reads X (1 / 2 ^ 300) 1 ∧ Fintype.card (bitKeying G).Key = 2 ^ 256 := by
  refine ⟨⟨by positivity, fun x y _ u => ?_, .inl rfl⟩, Fintype.card_fin _⟩
  have : NeZero (Fintype.card (Use.Ans G u)) := ⟨Fintype.card_ne_zero⟩
  have h := mod_near (2 ^ (Nat.clog 2 (Fintype.card (Use.Ans G u)) + 300)) (Fintype.card (Use.Ans G u))
  rw [← unif_map_equiv (Fintype.equivFin (Use.Ans G u)).symm]
  refine le_trans (le_of_eq_of_le ?_ (statDist_map _ _ (Fintype.equivFin (Use.Ans G u)).symm)) (h.trans ?_)
  · rw [PMF.map_comp]; rfl
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    push_cast
    rw [pow_add]
    gcongr
    exact_mod_cast Nat.le_pow_clog one_lt_two _

/-- Streams that are the values themselves. A program with holder 3 among its targets adds 1 to each MAC. -/
@[reducible] def twoWays : Witness.Small.G.Keying where
  Key := Bool
  Raw := Use.Ans _
  read P
    | .join .. => fun r => if 3 ∈ P.targets then r + 1 else r
    | _ => id
  Other := Unit
  Out _ := Bool

/-- Two programs with no place, among four targets or three. -/
def idle (four : Bool) : Witness.Small.G.Program :=
  Witness.Small.prog (if four then univ else {0, 1, 2}) Witness.Small.Role.idle.get none fun _ => none

/-- The profile in which a name picks one of them. -/
def twoPrograms : Witness.Small.G.Profile := Witness.Small.profile fun x => idle x.choice

theorem twoPrograms_shaped : twoPrograms.Shaped := fun x y h => by
  obtain rfl := Option.some.inj h
  exact Witness.Small.shape (T := if x.choice then univ else {0, 1, 2}) (ρ := .idle) (a := none) (out := fun _ => none)
    (by cases x.choice <;> simp) _ fun _ _ k => nomatch k

theorem mem_hidden_pair {G : Setting} {S : Finset G.Sets} {a : Sym2 G.H} : .inr (.inl a) ∈ hiddenKeys S ↔ Quiet a ∧ ¬ a.IsDiag := by
  simp [hiddenKeys]

theorem mem_hidden_seed {G : Setting} {S : Finset G.Sets} {U : G.Sets} : .inl U ∈ hiddenKeys S ↔ U ∈ S := by
  simp [hiddenKeys]

theorem pair_hidden {S : Finset Witness.Small.G.Sets} : (.inr (.inl s(1, 2)) : Witness.Small.G.KeyName) ∈ hiddenKeys S :=
  mem_hidden_pair.2 ⟨fun j h => by rcases Sym2.mem_iff.1 h with rfl | rfl <;> decide, by rw [Sym2.mk_isDiag_iff]; decide⟩

theorem read_four (n : Witness.Small.Dg) (r : ZMod (2 ^ 64)) : twoWays.read (idle true) (.join n 1 2) r = r + 1 := by
  have : (3 : Fin 4) ∈ (idle true).targets := mem_univ _
  simp only [this, if_true]

theorem read_three (n : Witness.Small.Dg) (r : ZMod (2 ^ 64)) : twoWays.read (idle false) (.join n 1 2) r = r := by
  have : (3 : Fin 4) ∉ (idle false).targets := (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)))
  simp only [this, if_false]

/-- **Two ways to read streams.** On four holders, a profile with two programs meets the premise on reading with `δ = 0` and
`apart = 1`, and its programs do not read all streams alike. -/
theorem two_ways : twoPrograms.Shaped ∧ twoWays.Reads twoPrograms 0 1 ∧ ¬ ∃ P, twoWays.Alike twoPrograms P := by
  refine ⟨twoPrograms_shaped, ⟨le_rfl, fun x y _ u => (statDist_eq_zero.2 ?_).le, .inl rfl⟩, fun ⟨P, h⟩ => ?_⟩
  · cases u with
    | join n j v =>
      by_cases c : 3 ∈ y.prog.targets
      · simp only [twoWays, if_pos c]
        exact unif_map_equiv (Equiv.addRight (1 : ZMod (2 ^ 64)))
      · simp only [twoWays, if_neg c]
        exact PMF.map_id _
    | _ => exact PMF.map_id _
  · have := congrFun (congrFun ((h ⟨true, fun _ => default, default, default, false⟩ _ rfl).trans
      (h ⟨false, fun _ => default, default, default, false⟩ _ rfl).symm) (.join default 1 2)) (0 : ZMod (2 ^ 64))
    exact absurd ((read_four _ _).symm.trans (this.trans (read_three _ _))) (by decide : ¬ (0 : ZMod (2 ^ 64)) + 1 = 0)

/-- The base labels for three streams under each seed and name. -/
def threeParts (G : Setting) (K : G.Keying) (A B C : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C] [Nonempty C]
    (e : ∀ n U, K.Raw (.seed n U) ≃ A × B × C) : Parts K.Label K.Ans where
  B := K.Label × Fin 3
  Z b := match b with
    | (.inl (.seed ..), 0) => A
    | (.inl (.seed ..), 1) => B
    | (.inl (.seed ..), 2) => C
    | (l, _) => K.Ans l
  fin b := match b with
    | (.inl (.seed ..), 0) | (.inl (.seed ..), 1) | (.inl (.seed ..), 2) => inferInstance
    | (.inl (.join ..), _) | (.inl (.pad ..), _) | (.inl (.verdict ..), _) | (.inl (.cover ..), _) | (.inr _, _) => K.fin _
  some b := match b with
    | (.inl (.seed ..), 0) | (.inl (.seed ..), 1) | (.inl (.seed ..), 2) => inferInstance
    | (.inl (.join ..), _) | (.inl (.pad ..), _) | (.inl (.verdict ..), _) | (.inl (.cover ..), _) | (.inr _, _) => K.some _
  count l := match l with
    | .inl (.seed ..) => 3
    | _ => 1
  part l := match l with
    | .inl (.seed n U) => fun i => (.inl (.seed n U), i)
    | l => fun _ => (l, 0)
  apart := by
    rintro ⟨l, i⟩ ⟨l', i'⟩ h
    obtain rfl : l = l' := by
      have := congrArg Prod.fst h
      rcases l with (_ | _ | _ | _ | _) | _ <;> rcases l' with (_ | _ | _ | _ | _) | _ <;> exact this
    rcases l with (_ | _ | _ | _ | _) | _
    · exact congrArg _ (congrArg Prod.snd h)
    all_goals exact congrArg _ (Subsingleton.elim (α := Fin 1) _ _)
  join l := match l with
    | .inl (.seed n U) => Equiv.trans ⟨fun v => (v 0, v 1, v 2), fun y i => match i with | 0 => y.1 | 1 => y.2.1 | 2 => y.2.2,
        fun v => funext fun i => match i with | 0 => rfl | 1 => rfl | 2 => rfl, fun _ => rfl⟩ (e n U).symm
    | .inl (.join ..) | .inl (.pad ..) | .inl (.verdict ..) | .inl (.cover ..) | .inr _ => Equiv.piUnique _

/-- **Three streams under a seed.** If the stream of a seed under a name is a triple, there are base labels with three parts for each
such label and one for all others, and the parts of seeds meet the premises on long base labels with `c = 3`. -/
theorem three_parts (G : Setting) (K : G.Keying) (A B C : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype C]
    [Nonempty C] (e : ∀ n U, K.Raw (.seed n U) ≃ A × B × C) :
    let π := threeParts G K A B C e
    (∀ l i, K.Seeded (π.part l i).1 → K.Seeded l) ∧ (∀ l, π.count l ≤ 3) ∧ ∀ n U, π.count (.inl (.seed n U)) = 3 := by
  refine ⟨fun l i h => ?_, fun l => ?_, fun _ _ => rfl⟩
  · rcases l with (_ | _ | _ | _ | _) | _ <;> exact h
  · rcases l with (_ | _ | _ | _ | _) | _ <;> simp [threeParts]

/-- **The counts at 25 holders and `f = 12`.** With one hidden seed and no covers there are 79 terms if 12 holders are corrupt and 301 if none is, and a
party holds 2,704,156 seeds. -/
theorem counts_at_25 : 1 + (25 - 12).choose 2 = 79 ∧ 1 + (25 - 0).choose 2 = 301 ∧ Nat.choose 24 12 = 2704156 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
  norm_num [Nat.factorial]

end SeedEngine.Keyed.Witness
