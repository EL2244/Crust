import ExactSeeds.SlotBatch.Proof.Prep.KeyComputedStep
/-! # The ties, tests and outputs of a run of key generation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Values
open Classical Finset Function KeyBatch Lines Matrix Key.Design
open Common hiding shown part weight
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (known)
open ExactSeeds.Proof
open ExactSeeds.Prep.Design (bits)
open scoped BigOperators
open ExactSeeds.Proof.KeyBatch

variable {D : Design}
theorem up_ne (b : Bit) : up D b ≠ 0 ↔ b = 1 := by
  rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b with rfl | rfl
  · simp
  · exact ⟨fun _ => rfl, fun _ c => by simpa [c] using pr_up (D := D) 1⟩
/-- A number with weights `2^i` on its first `w` bits. -/
theorem number_eq {w : ℕ} (hw : w ≤ 23) (z : Fin 23 → D.base.E) (b : Fin 23 → Bit) (h : ∀ i : Fin 23, i.val < w → z i = up D (b i)) :
    SeedEngine.number (fun i : Fin 23 => if i.val < w then 2 ^ i.val else 0) (fun i => z i ≠ 0) = bits w b := by
  unfold SeedEngine.number bits num
  refine Eq.trans (sum_congr rfl fun i _ => ?_) ((Fin.sum_univ_eq_sum_range
    (fun e => if e < w then (if h : e < 23 then b ⟨e, h⟩ else 0).val * 2 ^ e else 0) 23).trans ?_)
  swap
  · rw [← sum_filter]; exact sum_congr (by ext; simp; omega) fun _ _ => rfl
  dsimp only
  split_ifs with c d
  · rw [h i c, mul_comm]
    congr 1
    rcases (by decide : ∀ b : Bit, b = 0 ∨ b = 1) (b i) with e | e <;> simp only [up_ne, Fin.eta, e] <;> decide
  · exact (d i.2).elim
  · exact zero_mul _
theorem bits_congr {w : ℕ} {b b' : Fin 23 → Bit} (h : ∀ i : Fin 23, i.val < w → b i = b' i) : bits w b = bits w b' :=
  num_congr fun i hi => dite_congr rfl (fun a => h ⟨i, a⟩ hi) fun _ => rfl
/-- A sum over dealers and their numbers with one factor that is not zero. -/
theorem sum_dealt {H L R : Type} [Fintype H] [Fintype L] [Semiring R] (U : L → Prop) (dealer : L → H) (a : L) (g : H → L → R)
    {_ : DecidablePred fun j => ∃ x, U x ∧ dealer x = j} {_ : ∀ j, DecidablePred fun x => U x ∧ dealer x = j}
    {_ : ∀ x, Decidable (a = x)} : ∑ j with ∃ x, U x ∧ dealer x = j, ∑ x with U x ∧ dealer x = j, (if a = x then 1 else 0) * g j x =
      if U a then g (dealer a) a else 0 := by
  by_cases u : U a
  · rw [if_pos u, sum_eq_single (dealer a), sum_eq_single a, if_pos rfl, one_mul]
    · exact fun x _ ne => by rw [if_neg ne.symm, zero_mul]
    · exact fun z => (z (mem_filter.2 ⟨mem_univ _, u, rfl⟩)).elim
    · exact fun j _ ne => sum_eq_zero fun x hx => by rw [if_neg fun e : a = x => ne (e ▸ (mem_filter.1 hx).2.2).symm, zero_mul]
    · exact fun z => (z (mem_filter.2 ⟨mem_univ _, a, u, rfl⟩)).elim
  · rw [if_neg u]
    exact sum_eq_zero fun j _ => sum_eq_zero fun x hx => by rw [if_neg fun e : a = x => u (e ▸ (mem_filter.1 hx).2.1), zero_mul]
/-- The gap of a tie is the number of its column, less its side. -/
theorem gap_eq (y : D.Order) (h : D.setting.Hand) (e : D.setting.Replies) (a : Col D.n D.ι) : (flat y).gap h e ⟨_, a, rfl⟩ =
    (if D.Used a then ((flat y).num h e (y.dealer a.2.2) a : D.base.Res (D.mod a.1)) else 0) -
      val y h ((flat y).before (D.times.tied + 1) e) ((flat y).side ⟨_, a, rfl⟩) :=
  congrArg (· - _) (sum_dealt D.Used (y.dealer ·.2.2) a fun j x => ((flat y).num h e j x : D.base.Res (D.mod a.1)))

namespace Scene
variable {c : Scene D} (k : c.Ok)
/-- What the number of a column lacks to meet its tie. -/
def lack (c : Scene D) (a : Col D.n D.ι) : D.base.Res (D.mod a.1) :=
  ((bits (width a.1) fun i => c.v (a, i) : ℕ) : D.base.Res (D.mod a.1)) - c.due a
theorem lack_inside {a : Col D.n D.ι} (d : c.y.dealer a.2.2 ∈ D.base.plus.1) : c.lack a = slip c.y (known c.h.t) c.e c.δ a := by
  simp only [lack, slip, v, due, column, Design.value, if_pos d, add_zero]
theorem lack_outside {a : Col D.n D.ι} (d : c.y.dealer a.2.2 ∉ D.base.plus.1) : c.lack a = 0 := by
  simp only [lack, v, if_neg d]
  exact sub_eq_zero.2 (cast_bits (c.due a))
include k
/-- If the dealers in `C⁺` meet their ties, the run on the entered bits is true. -/
theorem Ok.true (tie : ∀ a, D.Used a → c.y.dealer a.2.2 ∈ D.base.plus.1 → slip c.y (known c.h.t) c.e c.δ a = 0) :
    ∀ F, c.X.True F := lines_true _ c.ξ c.κ k.design k.inverts c.v c.δ fun a u => sub_eq_zero.1 (by
  by_cases d : c.y.dealer a.2.2 ∈ D.base.plus.1
  exacts [(lack_inside d).trans (tie a u d), lack_outside d])
variable (done : D.times.depth ≤ c.r)
include done
theorem Ok.gap (a : Col D.n D.ι) : c.P.gap c.h c.run ⟨_, a, rfl⟩ = if D.Used a then c.lack a else 0 := by
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅⟩ := k.design.times
  have u : c.Until (D.times.tied + 1) := k.until (by omega)
  rw [gap_eq]
  by_cases b : D.Used a
  · have n : c.P.num c.h c.run (c.y.dealer a.2.2) a = bits (width a.1) fun i => c.v (a, i) :=
      number_eq (width_le _) _ _ fun i hi => by
        have s : D.since (.inl (a, i)) = some (D.times.enter a.1) := if_pos ⟨b, hi⟩
        obtain ⟨-, pos, w⟩ := k.since_pos s
        have lt := w.trans_lt (Nat.lt_succ_of_le (t₀ _).2.1)
        refine (congrArg (val c.y c.h _) (if_pos hi)).trans ?_
        rw [val_input _ _ _ (role_enter s), masked_input _ _ (role_enter s), before_at (ρ := c.P.tied + 1) lt,
          ← u (.enter (a, i)) (w ▸ pos) lt, map_add, map_tot]
    have := (t₀ .wide).2.1
    rw [if_pos b, if_pos b, show c.P.side ⟨_, a, rfl⟩ = _ from if_pos b, val_add _ _ _ (by rfl), val_times, val_public, val_column,
      k.column_eq, k.decode_eq u, n, seen_diff c.X (by omega)]
    rfl
  · rw [if_neg b, if_neg b, show c.P.side ⟨_, a, rfl⟩ = _ from if_neg b, val_public]
    exact sub_self _
/-- The public tests pass if and only if the run gives a key. -/
theorem Ok.tests : (∀ ρ, 1 ≤ ρ → ρ ≤ c.P.depth → c.P.test ρ (c.P.pub (c.P.before (ρ + 1) c.run))) ↔ c.X.early.Full := by
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅⟩ := k.design.times
  have t₆ := (t₀ .wide).2.2
  have d {ρ : ℕ} (le : ρ ≤ D.times.depth) : D.decode (c.P.pub (c.P.before (ρ + 1) c.run)) = seen D c.X.opened (ρ + 1) :=
    (decode_pub ..).trans (k.decode_eq (k.until (by omega)))
  have full := seen_full c.X k.design.times (Nat.lt_succ_self _)
  refine ⟨fun a => full.1 ?_, fun a ρ _ le => ⟨?_, ?_⟩⟩
  · have le : D.times.high ≤ D.times.depth := by omega
    exact d le ▸ (a _ (by omega) le).2 rfl
  · rintro rfl l
    rw [d le, seen_cube c.X (Nat.lt_succ_self _)]
    by_cases z : c.X.cube l = 0
    · rw [z, root, zero_pow (by norm_num), zero_pow three_ne_zero]
    · exact root_cube z
  · rintro rfl
    exact d le ▸ full.2 a
omit done in
theorem Ok.whole : c.P.before (D.times.depth + 1) c.run = c.run := funext fun p => before_at (Nat.lt_succ_of_le (k.late p))
theorem Ok.decode_run : D.decode c.run = seen D c.X.opened (D.times.depth + 1) :=
  k.whole ▸ k.decode_eq (k.until (Nat.succ_le_succ done))
omit done in
/-- The forms of the coefficients have the residues of the key as values, once all digits have opened. -/
theorem Ok.forms {key : Sharings} (a : c.X.key = some key) {ρ : ℕ} (u : c.Until ρ) (lt : D.times.high + 1 < ρ) (o : Fin 2816) (t) :
    val c.y c.h (c.P.before ρ c.run) (keyQ o) = D.reading.wire c.P key .large (o, t) ∧
    val c.y c.h (c.P.before ρ c.run) (keyP c.y o) = D.reading.wire c.P key .small (o, t) := by
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅⟩ := k.design.times
  have t₆ := (t₀ .wide).2.2
  have early := seen_early c.X k.design.times lt
  unfold Run.key at a
  split_ifs at a with f
  obtain rfl := Option.some.inj a
  constructor
  · refine (k.combine_eq u (by omega) (fun o' i => if Stands o'.toEarly i o then 1 else 0) 0).trans (congrArg _ ?_)
    simp only [early, add_zero, ite_mul, one_mul, zero_mul]
    exact (sum_stands f _ _).trans (getD_lay ..).symm
  · refine (val_rows c.y c.h _ .small ..).trans ?_
    rw [k.decode_eq u, early]
    refine Eq.trans ?_ (congrArg D.toP ((sum_stands f _ _).trans (getD_lay ..).symm))
    rw [sum_filter, map_sum]
    refine sum_add_distrib.symm.trans (sum_congr rfl fun i _ => ?_)
    split_ifs with z
    · obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 z.2.1
      have e' : (c.X.early.top i).getD 0 = c.X.ten i := (congrArg (·.getD 0) e).trans (top_some c.X e).1
      rw [one_mul, (k.row_eq (F := .small) i.2).trans (dif_pos i.2), add_comm]
      exact (congrArg (fun n : ℕ => D.toP ((n : Fp) - 7) + _) e').trans (map_add ..).symm
    · rw [zero_mul, add_zero, map_zero]
/-- The outputs are the residues of the key. -/
theorem Ok.outputs {key : Sharings} (a : c.X.key = some key) (s : Ring) (o : Fin 2816) (t) {w} (b : out c.y s o = some w) :
    val c.y c.h c.run w = D.reading.wire c.P key s (o, t) := by
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅⟩ := k.design.times
  have u := k.until (Nat.succ_le_succ done)
  have late := k.forms a u (by omega) o t
  have last := k.forms a (k.until (Nat.le_succ_of_le done)) (by omega) o t
  rw [k.whole] at late
  cases s <;> simp only [out, reduceCtorEq, Option.some.injEq] at b <;> subst b <;> split_ifs with g
  · have w : D.when (.againQ o) = D.times.depth := if_pos g
    rw [val_kept _ _ _ (role_againQ g o), masked_kept _ _ (role_againQ g o)]
    exact (u (.againQ o) (by omega) (by omega)).trans last.1
  · exact late.1
  · have w : D.when (.againP o) = D.times.depth := if_pos g
    rw [val_kept _ _ _ (role_againP g o), masked_kept _ _ (role_againP g o)]
    exact (u (.againP o) (by omega) (by omega)).trans last.2
  · exact late.2
end Scene
end ExactSeeds.SlotBatch.Prep.Key.Values
