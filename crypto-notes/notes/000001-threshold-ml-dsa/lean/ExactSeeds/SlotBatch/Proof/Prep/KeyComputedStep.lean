import ExactSeeds.SlotBatch.Proof.Prep.KeyComputedDecode
import ExactSeeds.Prep.Proof.ComputedStep
/-! # The run of the program, place by place, against key generation on values -/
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
open SeedEngine.Proof.Promise (run_later run_true)
open ExactSeeds.Prep.Proof (truth_input truth_kept truth_opened form_eq run_named)

variable {D : Design}
/-- An order, a hand with private and named values and a stage, and the values from which the hidden stream is built. -/
structure Scene (D : Design) where
  (y : D.Order) (h : D.setting.Hand) (x : D.setting.H → D.setting.Priv) (e : D.setting.Replies) (r : ℕ)
  (ξ : Residues D.c D.g) (κ : Rest D)
namespace Scene
variable (c : Scene D)
abbrev P := flat c.y
/-- The value of a column. -/
def column (a : Col D.n D.ι) : D.base.Res (D.mod a.1) := value c.y (known c.h.t) (build c.y (known c.h.t) c.ξ c.κ).1.1 a
/-- The differences. They do not read the entries. -/
def δ : Fin D.g → Fq := Run.diff ⟨D.expandA, c.ξ, 0, 0⟩
/-- The residue that the number of a column must meet. -/
def due (a : Col D.n D.ι) : D.base.Res (D.mod a.1) := Design.sign a.1 * c.column a + shift c.δ a
/-- All entered bits: the named ones, and those of the values of the other dealers. -/
def v (i : In D.n D.ι) : Bit := if c.y.dealer i.1.2.2 ∈ D.base.plus.1 then
  c.e (.enter i) + part (known c.h.t) (c.y.dealer i.1.2.2) (·.2 (.enter i))
  else bit (c.due i.1).val i.2
def X : Run D.c D.g := ⟨D.expandA, c.ξ, D.entries c.v⟩
def run : D.setting.Replies := c.P.run c.h c.x c.e c.r
structure Ok : Prop where
  (design : D.Ok) (inverts : Inverts c.y) (nodes : ∀ n, 1 ≤ D.round n)
  late : ∀ p, D.when p ≤ D.times.depth
  built : c.h.t D.base.plus = build c.y (known c.h.t) c.ξ c.κ
/-- The reply `z` is the one that key generation on values gives. -/
def Right : (p : Place D.c D.g D.n D.ι D.Node) → (D.kind p.ring).V → Prop
  | .enter i, z => tot c.h (c.y.dealer i.1.2.2) (·.2 (.enter i)) + z = c.v i
  | .node n, z => tot c.h none (·.2 (.node n)) + z = D.through c.X.opened c.v (D.round n) (.inr n)
  | .square l, z => tot c.h none (·.2 (.square l)) + z = D.toQ (c.ξ.drawn l ^ 2)
  | .opens o, z => z = D.read c.X.opened (.opens o)
  | .cube l, z => z = D.read c.X.opened (.cube l)
  | .diff j, z => z = D.read c.X.opened (.diff j)
  | .seed i k, z => z = D.read c.X.opened (.seed i k)
  | .image k, z => z = D.read c.X.opened (.image k)
  | .againQ x, z => tot c.h none (·.2 (.againQ x)) + z = val c.y c.h (c.P.before D.times.depth c.run) (keyQ x)
  | .againP x, z => tot c.h none (·.2 (.againP x)) + z = val c.y c.h (c.P.before D.times.depth c.run) (keyP c.y x)
/-- All places of the rounds before `ρ` have these replies. -/
def Until (ρ : ℕ) : Prop := ∀ p, 1 ≤ D.when p → D.when p < ρ → c.Right p (c.run p)
variable {c} (k : c.Ok)
theorem before_at {ρ : ℕ} {p} (hp : D.when p < ρ) : c.P.before ρ c.run p = c.run p := if_pos hp
theorem role_enter {i : In D.n D.ι} {b : ℕ} (a : D.since (.inl i) = some b) : role c.y (.enter i) =
    .input (c.y.dealer i.1.2.2) fun o e =>
      bit (Design.sign i.1.1 * ∑ U, ((o.t U).map fun t => t.1.1 i.1).getD 0 + shift (D.decode e).diff i.1).val i.2 :=
  if_neg (by rw [a]; nofun)
include k

theorem Ok.column_eq (a : Col D.n D.ι) : tot c.h (c.y.dealer a.2.2) (·.1.1 a) = c.column a := by
  rw [tot_eq, k.built, column, value]
  by_cases d : c.y.dealer a.2.2 ∈ D.base.plus.1
  · rw [if_neg (by simpa using d), if_pos d]
  · rw [if_pos (by simpa using d), if_neg d]
theorem Ok.row_eq {F : Family} {l : ℕ} (hl : l < D.count F) : row c.y c.h F l = residue D c.ξ F l := by
  simp only [row, dif_pos (group_lt k.design hl), fun a d => k.column_eq (F, a, d)]
  exact rows_hidden _ _ _ k.inverts hl rfl
theorem Ok.opens_pos (o : Opening D.g) : D.times.high ≤ D.times.opens o ∧ 1 ≤ D.times.high := by
  have := (k.design.times.1 .wide).2.2
  obtain ⟨i, _ | _⟩ := o <;> simp only [Times.opens, Sum.elim_inl, Sum.elim_inr] <;> omega
theorem Ok.decode_eq {ρ : ℕ} (u : c.Until ρ) : D.decode (c.P.before ρ c.run) = seen D c.X.opened ρ := by
  obtain ⟨-, a, -, b, -⟩ := k.design.times
  exact decode_congr (fun o => if_ctx_congr Iff.rfl (u (.opens o) ((k.opens_pos o).2.trans (k.opens_pos o).1)) fun _ => rfl)
    (fun l => if_ctx_congr Iff.rfl (u (.cube l) one_le_two) fun _ => rfl)
    (fun j => if_ctx_congr Iff.rfl (u (.diff j) (show 1 ≤ D.times.diff by omega)) fun _ => rfl)
    (fun i e => if_ctx_congr Iff.rfl (u (.seed i e) (show 1 ≤ D.times.seed by omega)) fun _ => rfl)
    fun n => if_ctx_congr Iff.rfl (u (.image n) (Nat.le_add_left ..)) fun _ => rfl
theorem Ok.since_pos {i : In D.n D.ι} {b : ℕ} (a : D.since (.inl i) = some b) :
    b = D.times.enter i.1.1 ∧ 1 ≤ b ∧ D.when (.enter i) = b := by
  have w : D.when (.enter i) = b := by rw [when, a]; rfl
  simp only [since] at a
  split_ifs at a
  obtain rfl := Option.some.inj a
  exact ⟨rfl, (k.design.times.1 _).1, w⟩
theorem Ok.val_sum {ρ : ℕ} (u : c.Until ρ) (x : Lin D.c D.g (In D.n D.ι ⊕ D.Node)) :
    val c.y c.h (c.P.before ρ c.run) (bitWire c.y ρ x) = up D (D.eval c.X.opened ρ (D.through c.X.opened c.v (ρ - 1)) x) := by
  rw [val_bits _ _ _ ρ x (D.through c.X.opened c.v (ρ - 1)), k.decode_eq u]; · rfl
  · rintro i ⟨b, a, lt⟩
    obtain ⟨-, pos, w⟩ := k.since_pos a
    rw [through_in, val_input _ _ _ (role_enter a), masked_input _ _ (role_enter a), before_at (w ▸ lt),
      ← u (.enter i) (w ▸ pos) (w ▸ lt), map_add, map_tot]
  · intro n lt
    rw [val_kept _ _ _ (p := .node n) rfl, masked_kept _ _ (p := .node n) rfl, before_at lt,
      through_node _ _ (Nat.le_sub_one_of_lt lt), ← u (.node n) (k.nodes n) lt, map_add, map_tot]
theorem Ok.drawn_eq (l : Fin D.c) (e) : val c.y c.h e (drawn l) = D.toQ (c.ξ.drawn l) := by
  refine (val_drawn ..).trans ((map_tot c.h D.toQ none (·.1.2.1 l)).symm.trans (congrArg _ ?_))
  rw [tot_eq, if_pos nofun, k.built]
  exact add_sub_cancel ..
omit k in
theorem square_eq {ρ : ℕ} (u : c.Until ρ) (lt : 1 < ρ) (l : Fin D.c) :
    val c.y c.h (c.P.before ρ c.run) (Design.kept (.square l) none) = D.toQ (c.ξ.drawn l ^ 2) := by
  rw [val_kept _ _ _ (p := .square l) rfl, masked_kept _ _ (p := .square l) rfl, before_at lt]
  exact u (.square l) le_rfl lt
theorem Ok.combine_eq {ρ : ℕ} (u : c.Until ρ) (lt : 2 < ρ) (a z) : val c.y c.h (c.P.before ρ c.run) (combine a z) =
    D.toQ (∑ i, a (seen D c.X.opened ρ) i * c.X.wire i + z) := by
  rw [val_combine _ _ _ c.ξ.drawn (k.drawn_eq · _) (square_eq u (by omega)) (k.decode_eq u ▸ seen_cube c.X lt), k.decode_eq u]
  rfl

/-! ## Each place -/

theorem Ok.right_named {i : In D.n D.ι} {b : ℕ} (a : D.since (.inl i) = some b) (lt : b ≤ c.r)
    (d : c.y.dealer i.1.2.2 ∈ D.base.plus.1) : c.Right (.enter i) (c.run (.enter i)) := by
  obtain ⟨eb, pos, w⟩ := k.since_pos a
  have f : ¬ c.P.Formed (.enter i) := by
    have : c.P.role (.enter i) = _ := role_enter a
    simp only [SeedEngine.Setting.Program.Formed, this]
    exact not_not.2 d
  rw [Right, run, run_named _ _ f (pos.trans w.ge) (w.le.trans lt), tot_eq, if_neg (by simpa using d), v, if_pos d, add_zero,
    add_comm]
theorem Ok.right_enter {i : In D.n D.ι} {b : ℕ} (a : D.since (.inl i) = some b) (u : c.Until b)
    (d : c.y.dealer i.1.2.2 ∉ D.base.plus.1) : c.Right (.enter i) (c.P.truth c.h c.x c.run (.enter i)) := by
  obtain ⟨eb, pos, w⟩ := k.since_pos a
  rw [Right, truth_input _ _ _ (role_enter a), masked_input _ _ (role_enter a), show c.P.round (.enter i) = b from w, decode_pub,
    k.decode_eq u, own_eq, k.column_eq, v, if_neg d, due,
    shift_congr (δ' := c.δ) _ fun e => seen_diff c.X (by rw [eb, e]; exact k.design.times.2.2.1)]
  have m := (congrArg D.base.prE (map_tot c.h (up D) (c.y.dealer i.1.2.2) (·.2 (.enter i))).symm).trans (pr_up _)
  exact (congrArg (fun z : Bit => _ + (_ - z)) m).trans (add_sub_cancel ..)
theorem Ok.right_node (n : D.Node) (u : c.Until (D.round n)) : c.Right (.node n) (c.P.truth c.h c.x c.run (.node n)) := by
  obtain ⟨m, e⟩ : ∃ m, D.round n = m + 1 := ⟨D.round n - 1, by have := k.nodes n; omega⟩
  rw [Right, truth_kept (P := c.P) c.h _ _ (p := .node n) rfl, masked_kept _ _ (p := .node n) rfl, form_eq,
    show c.P.round (.node n) = D.round n from rfl, List.map_map]
  simp only [comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fun x => k.val_sum u x, ← map_mul]
  rw [← map_tot _ (up D), ← comp_def (up D), ← List.map_map, ← map_list_sum, ← map_add, ← map_sub]
  refine (congrArg (_ + ·) (pr_up _)).trans ((add_sub_cancel ..).trans ?_)
  rw [e, through, Sum.elim_inr, if_pos e, Nat.add_sub_cancel]
theorem Ok.right_square (l : Fin D.c) : c.Right (.square l) (c.P.truth c.h c.x c.run (.square l)) := by
  rw [Right, truth_kept (P := c.P) c.h _ _ (p := .square l) rfl, masked_kept _ _ (p := .square l) rfl, form_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, k.drawn_eq]
  exact (add_sub_cancel ..).trans ((map_mul ..).symm.trans (congrArg _ (sq _).symm))
omit k in
theorem role_againQ (a : D.again) (x) : role c.y (.againQ x) = .kept c.y.frame.narrow ⟨[], [keyQ x]⟩ := if_pos a
omit k in
theorem role_againP (a : D.again) (x) : role c.y (.againP x) = .kept c.y.frame.narrow ⟨[], [keyP c.y x]⟩ := if_pos a
omit k in
theorem right_againQ (a : D.again) (x) : c.Right (.againQ x) (c.P.truth c.h c.x c.run (.againQ x)) := by
  rw [Right, truth_kept (P := c.P) c.h _ _ (p := .againQ x) (role_againQ a x), masked_kept _ _ (role_againQ a x), form_eq,
    show c.P.round (.againQ x) = D.times.depth from if_pos a]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  exact add_sub_cancel ..
omit k in
theorem right_againP (a : D.again) (x) : c.Right (.againP x) (c.P.truth c.h c.x c.run (.againP x)) := by
  rw [Right, truth_kept (P := c.P) c.h _ _ (p := .againP x) (role_againP a x), masked_kept _ _ (role_againP a x), form_eq,
    show c.P.round (.againP x) = D.times.depth from if_pos a]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
  exact add_sub_cancel ..
/-- The true reply of an open place is the value that opens. -/
theorem Ok.right_open {p how} (a : c.P.Opens p how) (u : c.Until (D.when p)) :
    c.P.truth c.h c.x c.run p = D.read c.X.opened p := by
  obtain ⟨S, φ, a⟩ := a
  obtain ⟨t₀, t₁, t₂, t₃, t₄, t₅⟩ := k.design.times
  have t₆ := (t₀ .wide).2.2
  cases p with
  | enter i => simp only [flat, role] at a; split_ifs at a
  | node n | square l => cases a
  | againQ x | againP x => simp only [flat, role] at a; split_ifs at a
  | opens o =>
    rw [truth_opened (P := c.P) c.h _ _ (p := .opens o) rfl, form_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
    exact ((congrArg D.base.prE (k.val_sum u _)).trans (pr_up _)).trans ((k.design.computes c.ξ c.v o).trans (by obtain ⟨i, _ | _⟩ := o <;> rfl))
  | cube l =>
    rw [truth_opened (P := c.P) c.h _ _ (p := .cube l) rfl, form_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (congrArg₂ (· * ·) (k.drawn_eq ..) (square_eq u one_lt_two l)).trans
      ((map_mul ..).symm.trans (congrArg _ (pow_succ' _ 2).symm))
  | diff j =>
    rw [truth_opened (P := c.P) c.h _ _ (p := .diff j) rfl, form_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
    refine (congrArg₂ (fun a b : D.base.Res D.large => a + b) (k.combine_eq u t₁ ..) (val_rows c.y c.h _ .wide ..)).trans ?_
    rw [packed_eq, Pi.zero_apply, add_zero]
    refine (congrArg (_ + ·) (sum_eq_single (show Fin (D.count .wide) from j) (fun l _ ne => ?_) fun z => (z (mem_univ _)).elim)).trans ?_
    · exact (congrArg (· * _) (if_neg ne)).trans (zero_mul _)
    · refine (congrArg (_ + ·) (congrArg₂ (· * ·) (if_pos rfl) ((k.row_eq (F := .wide) j.2).trans (dif_pos j.2)))).trans ?_
      rw [neg_one_mul, ← sub_eq_add_neg]
      exact (map_sub ..).symm
  | seed i e =>
    rw [truth_opened (P := c.P) c.h _ _ (p := .seed i e) rfl, form_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
    refine (congrArg D.base.prE ((val_drawn ..).trans (map_tot c.h (up D) none (·.1.2.2 i e)).symm)).trans ((pr_up _).trans ?_)
    rw [tot_eq, if_pos nofun, k.built]
    exact (add_sub_cancel ..).trans (bit_rho c.X i e).symm
  | image n =>
    rw [truth_opened (P := c.P) c.h _ _ (p := .image n) rfl, form_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add]
    refine (k.combine_eq (ρ := D.times.seed + 1) u (by omega) ..).trans (congrArg _ ?_)
    rw [add_zero, seen_early c.X k.design.times (by omega), seen_rho c.X (Nat.lt_succ_self _)]
    exact image_eq c.X n
/-- All named rounds have these replies. -/
theorem Ok.until {ρ : ℕ} (le : ρ ≤ c.r + 1) : c.Until ρ := by
  induction ρ with
  | zero => exact fun _ _ a => (Nat.not_lt_zero _ a).elim
  | succ ρ ih =>
    have u := ih (by omega)
    intro p pos lt
    rcases Nat.lt_succ_iff_lt_or_eq.1 lt with lt | rfl
    · exact u p pos lt
    have formed (f : c.P.Formed p) : c.run p = c.P.truth c.h c.x c.run p := run_true f pos (by show D.when _ ≤ _; omega)
    cases p with
    | enter i =>
      obtain ⟨b, a⟩ : ∃ b, D.since (.inl i) = some b := by
        cases a : D.since (.inl i) with
        | none => rw [when, a] at pos; cases pos
        | some b => exact ⟨b, rfl⟩
      obtain ⟨eb, -, w⟩ := k.since_pos a
      by_cases d : c.y.dealer i.1.2.2 ∈ D.base.plus.1
      · exact k.right_named a (by omega) d
      · have : c.P.role (.enter i) = _ := role_enter a
        rw [formed (by simpa only [SeedEngine.Setting.Program.Formed, this, Key.Design.plus_eq] using d)]
        exact k.right_enter a (w ▸ u) d
    | node n => rw [formed trivial]; exact k.right_node n u
    | square l => rw [formed trivial]; exact k.right_square l
    | againQ x =>
      have a : D.again := by_contra fun a => by rw [when, if_neg a] at pos; cases pos
      rw [formed (by simp only [SeedEngine.Setting.Program.Formed, show c.P.role (.againQ x) = _ from role_againQ (c := c) a x])]
      exact right_againQ a x
    | againP x =>
      have a : D.again := by_contra fun a => by rw [when, if_neg a] at pos; cases pos
      rw [formed (by simp only [SeedEngine.Setting.Program.Formed, show c.P.role (.againP x) = _ from role_againP (c := c) a x])]
      exact right_againP a x
    | opens _ | cube _ | diff _ | seed _ _ | image _ => exact (formed trivial).trans (k.right_open ⟨_, _, rfl⟩ u)
end Scene
end ExactSeeds.SlotBatch.Prep.Key.Values
