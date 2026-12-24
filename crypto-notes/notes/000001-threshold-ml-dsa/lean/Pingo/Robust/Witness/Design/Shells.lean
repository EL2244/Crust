import Pingo.Robust.Statement.Design
import Pingo.Robust.Proof.Design.Served
import Pingo.Relation.Witness.Honest

/-! # The equations with both ends can be met, and each lower end is needed

One proof on each of the three rows, with the challenge, direction, matrix and shift of the scene in lean/Pingo/Relation/Witness/Scene.lean, a `κ` with 128 coefficients that fits
the rows, masks whose pieces are a quarter of their step, and the mask 8,191 of the score. The rank lies in shell 2. -/
noncomputable section
namespace Pingo.Robust.Witness.Shells
open Finset Coin Scores Robust.Proof.Design
open Pingo.Relation hiding left Holds allowed Sound
open Pingo.Relation.Witness (c dir matrix pub LengthsBut turn turn_last dir_sq value_const ranged)

/-- The values that vary. -/
abbrev Tuple := Relation.Witness.Pick
def kappa (t : Fin 128) : ℤ := if t = 0 then 36000 else ((53 * t.val ^ 2 + 7 * t.val) % 601 : ℕ) - 300
/-- The shared values of a tuple. -/
def shared (k : Tuple) : Shared ℤ := { k.shared with kappa := kappa }
/-- The early values. -/
def early : Early := (shared {}).early
/-- The masks on a row with `n` sets for each owner. -/
def quarter (n : ℤ) : Shared ℤ :=
  ⟨fun _ => n * (Relation.step kappaSize / 4), fun e => n * (Relation.step e.size / 4), fun e => n * (Relation.step e.size / 4), 1⟩

theorem kc_sums : ∑ k, spin c (Relation.whole kappa) k ^ 2 = 64338653560 ∧ ∑ k, spin c (Relation.whole kappa) k = 35194 ∧
    ∑ k : Fin 256, spin c (Relation.whole kappa) k * dir k.castSucc = 145587257 := by decide +kernel

theorem turned' (g x : ℤ) : ∑ i, Fin.snoc (α := fun _ => ℤ) (spin c (Relation.whole kappa)) x i * ∑ t, matrix i t * (g * dir t) =
    g * (-2464448622903960 + x * 8722650820) := by
  have head : ∑ k : Fin 256, spin c (Relation.whole kappa) k * ∑ t, matrix k.castSucc t * dir t = -2464448622903960 := by
    have : ∀ k : Fin 256, spin c (Relation.whole kappa) k * (130562 * -4766 - 2 ^ 24 * dir k.castSucc) =
        130562 * -4766 * spin c (Relation.whole kappa) k - 2 ^ 24 * (spin c (Relation.whole kappa) k * dir k.castSucc) := fun k => by ring
    simp only [turn, this, sum_sub_distrib, ← mul_sum, kc_sums.2.1, kc_sums.2.2]
    norm_num
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_left_comm _ g, ← mul_sum, head, turn_last]
  ring

/-- The two sides, with the long sums written out. -/
def left' (r : Row) (o : Score) (k : Tuple) : Rule → ℤ
  | .r1 => 4 * (8200 ^ 2 - k.g ^ 2 * 67145600) + 1
  | .r5 => 4 * (r.Bt ^ 2 - (64338653560 + k.pad ^ 2)) + 1
  | .r6 => 4 * (2 * k.pad - r.Bt ^ 2 + (64338653560 + k.pad ^ 2)) + 1
  | ρ => left r (pub o) (shared k) ρ
def right' (r : Row) (o : Score) (k : Tuple) : Rule → ℤ
  | .r7 => k.g * (-2464448622903960 + k.pad * 8722650820)
  | ρ => right r (pub o) (shared k) ρ

theorem left_eq (r : Row) (o : Score) (k : Tuple) : left r (pub o) (shared k) = left' r o k := funext fun ρ => by
  have key : ∑ i, (shared k).key (pub o) i ^ 2 = 64338653560 + k.pad ^ 2 := by rw [sum_key, ← kc_sums.1]; rfl
  cases ρ
  case r1 =>
    have : ∑ t, (shared k).a t ^ 2 = k.g ^ 2 * 67145600 := by
      rw [← dir_sq, mul_sum]; exact sum_congr rfl fun t _ => mul_pow _ _ _
    simp only [left, Relation.left, left', this]
  case r5 => simp only [left, Relation.left, left', key]
  case r6 => simp only [left, Relation.left, left', key]; rfl
  all_goals rfl
theorem right_eq (r : Row) (o : Score) (k : Tuple) : right r (pub o) (shared k) = right' r o k := funext fun ρ => by
  cases ρ
  case r7 => exact turned' k.g k.pad
  all_goals rfl

theorem row_sizes : ∀ r ∈ rows, r ∈ Coin.rows ∧ r.f + 1 ≤ r.T := by decide

/-- Pieces and bits for an owner on a row. -/
theorem pieces_met {r : Row} (hr : r ∈ rows) : ∃ (i : Fin r.T) (b : Fin 13 → Sets r.T r.f → Bool) (p : Shared (Sets r.T r.f → ℤ)),
    p.Pieces i b ∧ mask i b = 8191 ∧ masks i p = quarter r.sets := by
  have := (row_sizes r hr).2
  let i : Fin r.T := ⟨0, by omega⟩
  obtain ⟨U, hU, n⟩ := exists_subset_card_eq (s := univ.erase i) (n := r.f) (by simp; omega)
  have out : i ∉ U := fun h => by simpa using hU h
  let b (_ : Fin 13) (V : Sets r.T r.f) : Bool := decide (V = ⟨U, n⟩)
  have short (m) : |Relation.step m / 4| < 17 * Relation.step m := by
    have : 0 < Relation.step m := by rw [Relation.step]; positivity
    rw [abs_lt]; omega
  have one {R : Type} [Semiring R] : value (without i fun V => ((b 0 V).toNat : R)) = 1 := by
    rw [value_without, sum_eq_single ⟨U, n⟩ (fun V _ h => by simp [b, h]) fun h => (h (by simpa using out)).elim]
    simp [b]
  have all (w : ℤ) : value (without i fun _ : Sets r.T r.f => w) = r.sets * w := value_const i w
  refine ⟨i, b, ⟨fun _ _ => Relation.step kappaSize / 4, fun e _ => Relation.step e.size / 4, fun e _ => Relation.step e.size / 4, fun l V => (b l V).toNat⟩,
    ⟨fun _ _ _ => short _, fun _ _ _ => short _, fun _ _ _ => short _, fun _ _ _ => rfl⟩, ?_,
    Shared.ext (funext fun _ => all _) (funext fun _ => all _) (funext fun _ => all _) (funext fun _ => one)⟩
  have s (l) : bitSum i (b l) = 1 := one (R := ℕ)
  simp only [mask, maskBit, s]; decide

/-- The premises of `Sound` on public values, pieces and lengths hold for sent values that stand for `s`, under a mask other than zero. -/
def Sendable (r : Row) (P : Relation.Public) (s : Shared ℤ) : Prop := Tuned r ∧ P.Ranged ∧
  ∃ i b p v, Shared.Pieces i b p ∧ Sent.Lengths r v ∧ values (T := r.T) (f := r.f) i p v = s ∧ mask i b = 8191

theorem sendable {r : Row} (hr : r ∈ rows) (o : Score) {k : Tuple} (s : k.sums = 1) (h : LengthsBut r [] ((shared k).masked (quarter r.sets))) :
    Sendable r (pub o) (shared k) := by
  obtain ⟨i, b, p, a, m, e⟩ := pieces_met hr
  exact ⟨allTuned r (row_sizes r hr).1, ranged o, i, b, p, _, a, e ▸ h.all, undone _ _ _ _ _ (by rw [e]; exact s), m⟩

theorem of_table {t : List (Score × Tuple)} (n : t.length = 3) {E : Row → Score × Tuple → Prop} (h : ∀ x ∈ rows.zip t, E x.1 x.2) :
    ∀ r ∈ rows, ∃ x, E r x := fun r hr => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have hj' : j < (rows.zip t).length := by rw [List.length_zip, n]; exact lt_min hj hj
  exact ⟨_, by simpa only [List.getElem_zip] using h _ (List.getElem_mem hj')⟩

instance (s : Shared ℤ) (l : Fin 16) : Decidable (Names s l) := inferInstanceAs (Decidable (∀ _, _ = _))

/-- Honest tuples, by row. -/
def honest : List (Score × Tuple) := [
  (11,
    { shell := 2, radius := 66000, pad := 114630, product := -1464571159407360, gap := -823951113240069192,
      root3 := ![516059304, 16539, 22, 126], root4 := ![921, 24, 44], root5 := ![357, 6, 26], root6 := ![888, 9, 16],
      y1 := 12772242218464290988, y2 := 2026747306, z := 1642236581, sums := 1 }),
  (8,
    { shell := 2, radius := 66000, pad := 159307, product := -1074869288722220, gap := -2204435201955777652,
      root3 := ![516059304, 16539, 22, 126], root4 := ![921, 24, 44], root5 := ![996, 7, 8], root6 := ![530, 23, 30],
      y1 := 12880974081100755985, y2 := 4358920001, z := 3444504895, sums := 1 }),
  (7,
    { shell := 2, radius := 66000, pad := 182078, product := -876245806900000, gap := 2042946377468832405,
      root3 := ![516059304, 16539, 22, 126], root4 := ![921, 24, 44], root5 := ![1033, 32, 64], root6 := ![620, 1, 4],
      y1 := 13071225683956511331, y2 := 3906789629, z := 1151214222, sums := 1 })]
/-- Tuples with the radius one under the lower end of shell 2. -/
def under : List (Score × Tuple) := [
  (11,
    { shell := 2, radius := 65577, pad := 114630, product := -1464571159407360, gap := -204437512810755912,
      root3 := ![516059304, 16539, 22, 126], root4 := ![15589, 114, 360], root5 := ![357, 6, 26], root6 := ![888, 9, 16],
      y1 := 12797158748233411470, y2 := 2817048290, z := 3143606481, sums := 1 }),
  (8,
    { shell := 2, radius := 65577, pad := 159307, product := -1074869288722220, gap := -1749765492826278592,
      root3 := ![516059304, 16539, 22, 126], root4 := ![15589, 114, 360], root5 := ![996, 7, 8], root6 := ![530, 23, 30],
      y1 := 12950573290697430960, y2 := 4649924123, z := 7916955032, sums := 1 }),
  (7,
    { shell := 2, radius := 65577, pad := 182078, product := -876245806900000, gap := 2413598353787532405,
      root3 := ![516059304, 16539, 22, 126], root4 := ![15589, 114, 360], root5 := ![1033, 32, 64], root6 := ![620, 1, 4],
      y1 := 13007886598857306538, y2 := 3850668682, z := 7164400856, sums := 1 })]
/-- Tuples that name shell 1. -/
def below : List (Score × Tuple) := [
  (11,
    { shell := 1, radius := 65000, pad := 114630, product := -1464571159407360, gap := 640620046167290808,
      root3 := ![3197670564, 50404, 81, 600], root4 := ![1776, 21, 82], root5 := ![357, 6, 26], root6 := ![888, 9, 16],
      y1 := 12782749026738333055, y2 := 2806649787, z := 5091971967, sums := 1 }),
  (8,
    { shell := 1, radius := 65000, pad := 159307, product := -1074869288722220, gap := -1129565913233557652,
      root3 := ![3197670564, 50404, 81, 600], root4 := ![1776, 21, 82], root5 := ![996, 7, 8], root6 := ![530, 23, 30],
      y1 := 13019335954082762440, y2 := 3732959291, z := 2592568840, sums := 1 }),
  (7,
    { shell := 1, radius := 65000, pad := 182078, product := -876245806900000, gap := 2919192184368832405,
      root3 := ![3197670564, 50404, 81, 600], root4 := ![1776, 21, 82], root5 := ![1033, 32, 64], root6 := ![620, 1, 4],
      y1 := 12903832290170905553, y2 := 4680869645, z := 8215901590, sums := 1 })]

/-- **On each of the three rows all premises of `Sound` hold together**, at a challenge of 49 signs, in shell 2 and at a score above zero. So the
new equations allow some score. -/
theorem sound_met : ∀ r ∈ rows, ∃ P s, Sendable r P s ∧ Holds r P (s.map (Int.cast : ℤ → ZMod prime)) ∧ Names s 2 ∧ ∑ k, P.c k ^ 2 = 49 ∧
    0 < s.score P ∧ s.score P ∈ allowed r P.c P.matrix P.shift (some s.early) := fun r hr => by
  obtain ⟨⟨o, k⟩, s, l, H, n, p, z⟩ := of_table (t := honest) rfl (E := fun r x => x.2.sums = 1 ∧
    LengthsBut r [] ((shared x.2).masked (quarter r.sets)) ∧ (∀ ρ, left' r x.1 x.2 ρ = right' r x.1 x.2 ρ) ∧ Names (shared x.2) 2 ∧
    0 < (shared x.2).score (pub x.1) ∧ |x.2.z| ≤ rest) (by decide +kernel) r hr
  rw [← left_eq, ← right_eq] at H
  exact ⟨pub o, shared k, sendable hr o s l, (mod_iff _ _ _).2 fun ρ => by rw [H ρ, sub_self]; exact dvd_zero _, n,
    Relation.Witness.challenge.2.1, p, _, o, rfl, H, z, rfl⟩

/-- All new equations but `skip` hold, and the form of `skip` in proofs/pingo.md holds in its place. -/
def HoldsBut (skip : Rule) (r : Row) (P : Relation.Public) (s : Shared ℤ) : Prop :=
  (∀ ρ ≠ skip, left r P s ρ = right r P s ρ) ∧ Relation.left r P s skip = right r P s skip

/-- **Control on (R4).** In each shell, a radius one under the lower end misses the new equation for all roots, and (R4) of proofs/pingo.md admits it. A radius at
the lower end meets the new one. On each row such values meet all other premises of `Sound`, so its bound on the radius fails with (R4) of that file. -/
theorem radius_under : (∀ (r : Row) P (s : Shared ℤ) (l : Fin 16), Names s l →
      (s.later .radius = lows l - 1 → (∀ g : Fin 3 → ℤ, left r P s .r4 ≠ ∑ j, g j ^ 2) ∧ ∃ g : Fin 3 → ℤ, Relation.left r P s .r4 = ∑ j, g j ^ 2) ∧
      (s.later .radius = lows l → left r P s .r4 = ∑ j, ![1, 0, 0] j ^ 2)) ∧
    ∀ r ∈ rows, ∃ P s, Sendable r P s ∧ HoldsBut .r4 r P s ∧ Names s 2 ∧ s.later .radius = lows 2 - 1 := by
  refine ⟨fun r P s l hl => ⟨fun e => ⟨fun g h => ?_, ?_⟩, fun e => ?_⟩, fun r hr => ?_⟩
  · have := nonneg_of_squares h; have := lows_mem l
    rw [hl.lastRadius, firstRadius_eq hl, e] at *
    omega
  · have := lows_mem l
    have : (ends l : ℤ) ≤ 98377 := by omega
    rw [Relation.left, hl.lastRadius, e]
    exact three (mul_nonneg (by omega) (by omega)) (by nlinarith [sq_nonneg (ends l - 2 * (lows l - 1) : ℤ)])
  · simp [left, firstRadius_eq hl, e, Fin.sum_univ_three]
  obtain ⟨⟨o, k⟩, s, l, H, H', n, p⟩ := of_table (t := under) rfl (E := fun r x => x.2.sums = 1 ∧
    LengthsBut r [] ((shared x.2).masked (quarter r.sets)) ∧ (∀ ρ ≠ .r4, left' r x.1 x.2 ρ = right' r x.1 x.2 ρ) ∧
    Relation.left r (pub x.1) (shared x.2) .r4 = right r (pub x.1) (shared x.2) .r4 ∧ Names (shared x.2) 2 ∧
    x.2.radius = lows 2 - 1) (by decide +kernel) r hr
  rw [← left_eq, ← right_eq] at H
  exact ⟨pub o, shared k, sendable hr o s l, ⟨H, H'⟩, n, p⟩

/-- **Control on (R3).** A shell below that of the rank misses the new equation for all roots, and (R3) of proofs/pingo.md admits it. On each row such values meet all
other premises of `Sound`, so its claim on the shell fails with (R3) of that file. -/
theorem shell_below : (∀ (r : Row) P (s : Shared ℤ) (l : Fin 16), Names s l → 0 ≤ s.rank P → s.rank P < start (l + 1) →
      (∀ g : Fin 4 → ℤ, left r P s .r3 ≠ ∑ j, g j ^ 2) ∧ ∃ g : Fin 4 → ℤ, Relation.left r P s .r3 = ∑ j, g j ^ 2) ∧
    ∀ r ∈ rows, ∃ P s, Sendable r P s ∧ HoldsBut .r3 r P s ∧ Names s 1 ∧ shell (rank (s.leaf .u) P.shift) = 2 := by
  refine ⟨fun r P s l hl h0 h1 => ⟨fun g h => ?_, ?_⟩, fun r hr => ?_⟩
  · have := nonneg_of_squares h; have := starts l
    rw [hl.lastRank, firstRank_eq hl] at *
    have := both_ends (a := start (l + 1)) (b := start l - 1) (by omega) ‹_›
    omega
  · have := starts l
    rw [Relation.left, hl.lastRank]
    exact four (by have := mul_nonneg h0 (show 0 ≤ start l - 1 - s.rank P by omega); omega)
  obtain ⟨⟨o, k⟩, s, l, H, H', n, p⟩ := of_table (t := below) rfl (E := fun r x => x.2.sums = 1 ∧
    LengthsBut r [] ((shared x.2).masked (quarter r.sets)) ∧ (∀ ρ ≠ .r3, left' r x.1 x.2 ρ = right' r x.1 x.2 ρ) ∧
    Relation.left r (pub x.1) (shared x.2) .r3 = right r (pub x.1) (shared x.2) .r3 ∧ Names (shared x.2) 1 ∧
    shell (rank ((shared x.2).leaf .u) (pub x.1).shift) = 2) (by decide +kernel) r hr
  rw [← left_eq, ← right_eq] at H
  exact ⟨pub o, shared k, sendable hr o s l, ⟨H, H'⟩, n, p⟩

/-- **The new equations allow fewer scores.** On each row, for the early values of the scene, the equations of proofs/pingo.md allow the score 0, and the new ones
allow only scores from 5 to 11. -/
theorem fewer_scores : ∀ r ∈ rows, 0 ∈ Relation.allowed r c matrix 3100000000 (some early) ∧
    allowed r c matrix 3100000000 (some early) ⊆ Set.Icc 5 11 := fun r hr => by
  have tu := allTuned r (row_sizes r hr).1
  have ψ : early.product r c matrix = -2464448622903960 + Int.sqrt (r.Bt ^ 2 - 64338653560) * 8722650820 := by
    rw [← kc_sums.1]; exact (turned' 1 (padOf r c kappa)).trans (one_mul _)
  have num : ∀ r ∈ rows, let ψ := -2464448622903960 + Int.sqrt (r.Bt ^ 2 - 64338653560) * 8722650820
      64338653560 ≤ (r.Bt : ℤ) ^ 2 ∧ |(r.half : ℤ)| ≤ slack r ∧ ψ ≤ 0 ∧ slack r < 2 ^ 63 * 12 + r.half + 66504 * ψ ∧
        2 ^ 63 * 4 + r.half + 65578 * ψ < -slack r := by decide +kernel
  obtain ⟨n1, n2, n3, n4, n5⟩ := num r hr
  refine ⟨(mem_allowed tu 0).2 ⟨⟨?_, kc_sums.1.trans_le n1⟩, 0, le_rfl, Int.natCast_nonneg _, by simpa using n2⟩, ?_⟩
  · exact (sum_congr rfl fun t _ => congrArg (· ^ 2) (one_mul (dir t))).trans_le (dir_sq.trans_le (by norm_num))
  rintro n ⟨s, o, e, H, hz, rfl⟩
  have e := Option.some.inj e
  obtain ⟨g, g', H'⟩ := rerooted H
  obtain ⟨_, F⟩ := integers_holds r _ _ H'
  obtain ⟨l, -, ⟨a, b⟩, lo, hi⟩ := named H
  have rk : s.rank ⟨c, matrix, 3100000000, o⟩ = rank (s.early.leaf .u) 3100000000 := F.rank.1
  rw [← e] at rk
  have two : shell (rank (early.leaf .u) 3100000000) = 2 := by decide +kernel
  have l2 : l.val = 2 := by rw [shell_eq a b, rk, two]
  obtain rfl : l = 2 := Fin.ext l2
  have h7 : s.later .product = s.early.product r c matrix := (H .r7).trans (by
    have k : s.key ⟨c, matrix, 3100000000, o⟩ = keyOf r c s.kappa := F.key.1
    simp only [right, k, Int.cast_id]; rfl)
  have gap : |s.later .gap| ≤ slack r := (abs_le_sqrt (add_nonneg (sq_nonneg _) ((abs_nonneg _).trans hz))).2 (by
    have : s.later .gap ^ 2 ≤ r.theta ^ 2 - s.later .z := F.gap
    have := abs_le.1 hz; omega)
  have h8 : s.later .gap = _ := H .r8
  simp only [right, h7, ← e, ψ] at h8
  replace lo : 65578 ≤ s.later .radius := lo
  replace hi : s.later .radius ≤ 66504 := hi
  have := mul_le_mul_of_nonpos_right lo n3; have := mul_le_mul_of_nonpos_right hi n3
  rw [h8, abs_le] at gap
  rw [Set.mem_Icc]
  omega

end Pingo.Robust.Witness.Shells
