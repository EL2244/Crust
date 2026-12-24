import LargeTables.Proof.Rings.Wide
import LargeTables.Proof.Engine.Values

/-! # Rows on points that fit -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting
variable {G : Setting} {ρ : G.Rg}
variable (G) in
/-- A set of wires. -/
abbrev Among := (ρ : G.Rg) → G.Held ρ → Prop
variable {U U' : G.Among}
/-- Each wire in U has a polynomial of degree at most f' through the points y of S, with the values m at the slots. -/
def Fit (U : G.Among) (S : Finset G.H) (y : G.H → G.Pts) (m : G.σ → G.Pts) : Prop := ∀ ρ x, U ρ x → (G.kind ρ).Has (.id _) S G.f' (y · ρ x) (m · ρ x)
/-- A function of the points on U that keeps polynomials of degree at most f'. -/
structure Low (U : G.Among) (e : G.Pts → G.P ρ) : Prop where
  has : ∀ {S y m}, Fit U S y m → (G.kind ρ).Has (.id _) S G.f' (fun j => e (y j)) fun s => e (m s)
  congr : ∀ {y y' : G.Pts}, (∀ ρ x, U ρ x → y ρ x = y' ρ x) → e y = e y'
theorem Fit.mono {S y m} (h : Fit U' S y m) (le : ∀ ρ x, U ρ x → U' ρ x) : Fit U S y m := fun ρ x hx => h ρ x (le ρ x hx)
theorem Low.mono {e : G.Pts → G.P ρ} (h : Low U e) (le : ∀ ρ x, U ρ x → U' ρ x) : Low U' e :=
  ⟨fun f => h.has (f.mono le), fun a => h.congr fun ρ x hx => a ρ x (le ρ x hx)⟩
theorem Low.wire {x : G.Held ρ} (h : U ρ x) : Low U fun y => y ρ x := ⟨fun f => f ρ x h, fun a => a ρ x h⟩
theorem Low.const (c : G.P ρ) : Low U fun _ => c := ⟨fun _ => .const .., fun _ => rfl⟩
theorem Low.add {e e' : G.Pts → G.P ρ} (h : Low U e) (h' : Low U e') : Low U fun y => e y + e' y :=
  ⟨fun f => (h.has f).add (h'.has f), fun a => by rw [h.congr a, h'.congr a]⟩
theorem Low.sub {e e' : G.Pts → G.P ρ} (h : Low U e) (h' : Low U e') : Low U fun y => e y - e' y :=
  ⟨fun f => (h.has f).sub (h'.has f), fun a => by rw [h.congr a, h'.congr a]⟩
theorem Low.const_mul (c : G.P ρ) {e : G.Pts → G.P ρ} (h : Low U e) : Low U fun y => c * e y := ⟨fun f => (h.has f).const_mul c, fun a => by rw [h.congr a]⟩
theorem Low.smul (c : G.V ρ) {e : G.Pts → G.P ρ} (h : Low U e) : Low U fun y => c • e y := ⟨fun f => (h.has f).smul c, fun a => by rw [h.congr a]⟩
theorem Low.red (l : G.Lift ρ) {e : G.Pts → G.P ρ} (h : Low U e) : Low U fun y => (G.down ρ l).red (e y) :=
  ⟨fun f => (h.has f).red _, fun a => by rw [h.congr a]⟩
theorem Low.line (a : G.Line ρ) (h : ∀ t ∈ a.terms, U ρ (.prog t.2)) : Low U fun y => a.at (y ρ <| .prog ·) :=
  ⟨fun f => (Ring.Has.list_sum a.terms fun t ht => (f ρ (.prog t.2) (h t ht)).const_mul t.1).add (.const ..), fun e => by
    simp only [Line.at]; rw [List.map_congr_left fun t ht => by rw [e ρ _ (h t ht)]]⟩
/-- The wires that a term reads lie in U. -/
def Term.In (U : G.Among) : G.Term ρ → Prop
  | .prod a b => ∀ t ∈ a.terms ++ b.terms, U ρ (.prog t.2)
  | .lifted l _ => U ρ (.iota l) ∧ U ρ (.seed l) ∧ U ρ (.root l)
theorem Term.in_all (t : G.Term ρ) : t.In fun _ _ => True := by cases t <;> simp [Term.In]
theorem Low.left {t : G.Term ρ} (h : t.In U) : Low U fun y => (t.factors y).1 := by
  cases t
  exacts [.line _ fun t ht => h t (by simp [ht]), (Low.wire h.1).smul _]
theorem Low.right {t : G.Term ρ} (h : t.In U) : Low U fun y => (t.factors y).2 := by
  cases t
  exacts [.line _ fun t ht => h t (by simp [ht]), (Low.wire h.2.1).sub (.wire h.2.2)]
theorem Fit.form {S y m} (h : Fit U S y m) {φ : G.Form ρ} (hφ : ∀ t ∈ φ, t.In U) :
    (G.kind ρ).Has (.id _) S (2 * G.f') (fun j => Form.at φ (y j)) fun s => Form.at φ (m s) :=
  Ring.Has.list_sum φ fun t ht => two_mul G.f' ▸ ((Low.left (hφ t ht)).has h).mul ((Low.right (hφ t ht)).has h)
theorem Form.at_congr {φ : G.Form ρ} (hφ : ∀ t ∈ φ, t.In U) {y y' : G.Pts} (h : ∀ ρ x, U ρ x → y ρ x = y' ρ x) : Form.at φ y = Form.at φ y' := by
  simp only [Form.at]; rw [List.map_congr_left fun t ht => by rw [(Low.left (hφ t ht)).congr h, (Low.right (hφ t ht)).congr h]]

variable (G) in
/-- A product in a row, with its factors as functions of the points. -/
abbrev Symbol (ρ : G.Rg) := G.P ρ × G.σ × (G.Pts → G.P ρ) × (G.Pts → G.P ρ)
def Symbol.at (e : G.Symbol ρ) (y : G.Pts) : G.Summand ρ := (e.1, e.2.1, e.2.2.1 y, e.2.2.2 y)
/-- The products of a row are fixed functions of the points that keep polynomials. -/
def Symbolic (U : G.Among) (r : G.Pts → List (G.Summand ρ)) : Prop :=
  ∃ L : List (G.Symbol ρ), (∀ e ∈ L, Low U e.2.2.1 ∧ Low U e.2.2.2) ∧ ∀ y, r y = L.map (·.at y)
theorem Symbolic.nil : Symbolic U (ρ := ρ) fun _ => [] := ⟨[], by simp, fun _ => rfl⟩
theorem Symbolic.cons (θ : G.P ρ) (s : G.σ) {a b : G.Pts → G.P ρ} (ha : Low U a) (hb : Low U b) {r} (h : Symbolic U r) :
    Symbolic U fun y => (θ, s, a y, b y) :: r y :=
  let ⟨L, l, e⟩ := h; ⟨(θ, s, a, b) :: L, List.forall_mem_cons.2 ⟨⟨ha, hb⟩, l⟩, fun y => congrArg (_ :: ·) (e y)⟩
theorem Symbolic.map {ι : Type} (l : List ι) (θ : ι → G.P ρ) (s : ι → G.σ) {a b : ι → G.Pts → G.P ρ} (ha : ∀ i ∈ l, Low U (a i)) (hb : ∀ i ∈ l, Low U (b i)) :
    Symbolic U fun y => l.map fun i => (θ i, s i, a i y, b i y) :=
  ⟨l.map fun i => (θ i, s i, a i, b i), List.forall_mem_map.2 fun i hi => ⟨ha i hi, hb i hi⟩, fun y => by simp [Symbol.at, Function.comp_def]⟩
theorem symbols_ext {L L' : List (G.Symbol ρ)} (h : ∀ y, L.map (·.at y) = L'.map (·.at y)) : L = L' := by
  refine List.ext_getElem (by simpa using congrArg List.length (h 0)) fun i a b => ?_
  have e (y) : (L[i]).at y = (L'[i]).at y := by simpa [a, b] using congrArg (·[i]?) (h y)
  simp only [Symbol.at, Prod.mk.injEq] at e
  exact Prod.ext (e 0).1 (Prod.ext (e 0).2.1 (Prod.ext (funext fun y => (e y).2.2.1) (funext fun y => (e y).2.2.2)))
namespace Program
variable (P : G.Program)
/-- The rows read wires in U only. -/
structure RowsIn (U : G.Among) : Prop where
  value : ∀ ρ v u, P.value ρ v = some u → U ρ (.prog u.wire) ∧ ∀ t ∈ P.reads u.how, t.2.2.In U
  slice : ∀ ρ x, P.slice x ≠ 0 → (∀ t, x ≠ .form t) → U ρ x
  seed : ∀ ρ l, P.liftRound l ≠ 0 ∨ (P.lift ρ l).isSome → U ρ (.seed l) ∧ U ρ (.root l) ∧ U ρ (.iota l)
  form : ∀ ρ l u φ, P.lift ρ l = some u → u.form = some φ → ∀ t ∈ φ, t.In U
  further : ∀ ρ e, ∀ t ∈ P.further ρ e, t.2.2.In U
theorem rowsIn_all : P.RowsIn fun _ _ => True :=
  ⟨fun _ _ _ _ => ⟨trivial, fun _ _ => Term.in_all _⟩, fun _ _ _ _ => trivial, fun _ _ _ => ⟨trivial, trivial, trivial⟩, fun _ _ _ _ _ _ _ _ => Term.in_all _,
    fun _ _ _ _ => Term.in_all _⟩
variable {P} in
theorem RowsIn.bits (h : P.RowsIn U) (l : G.Lift ρ) (a : G.Pos G.bit) : Symbolic U fun y => P.bitsRow y l a := by
  unfold bitsRow
  rcases e : P.lift ρ l with _ | ⟨m, r, _ | φ⟩
  · exact .nil
  · exact .cons _ _ ((Low.wire (h.seed ρ l (.inr (by simp [e]))).2.1).red l) (.const _) .nil
  · have s := h.seed ρ l (.inr (by simp [e]))
    exact .cons _ _ (((Low.wire s.1).add (.wire s.2.1)).red l) (.const _)
      (.map φ _ _ (fun t ht => .left (h.form ρ l _ φ e rfl t ht)) fun t ht => .right (h.form ρ l _ φ e rfl t ht))
variable {P} in
theorem RowsIn.symbolic (h : P.RowsIn U) (z : G.Row ρ) : Symbolic U fun y => P.row y z := by
  cases z with
  | value v =>
    simp only [row]
    rcases e : P.value ρ v with _ | u
    · exact .nil
    · have a := h.value ρ v u e
      exact .cons _ _ (.wire a.1) (.const _) (.map (P.reads u.how) _ _ (fun t ht => Low.left (a.2 t ht)) fun t ht => Low.right (a.2 t ht))
  | guard x i =>
    simp only [row]; split_ifs with c
    exacts [.nil, .map _ _ id (fun _ _ => .wire (h.slice ρ x (fun e => c (.inl e)) fun t e => c (.inr (by subst e; rfl)))) fun _ _ => .const 1]
  | square l a =>
    simp only [row]; split_ifs with c
    · exact .nil
    · have s := h.seed ρ l (.inl c)
      exact .cons _ _ ((Low.wire s.2.1).sub (.wire s.1)) (((Low.wire s.2.1).add (.wire s.1)).add (.const _)) .nil
  | inverse l a =>
    simp only [row]; split_ifs with c
    · exact .nil
    · have s := h.seed ρ l (.inl c)
      exact .cons _ _ (.wire s.2.2) ((Low.const 1).add ((Low.wire s.2.1).const_mul 2)) (.cons _ _ (.const 1) (.const 1) .nil)
  | bits ρ' l e a => cases e; exact h.bits l a
  | further e => exact .map (P.further ρ e) _ _ (fun t ht => Low.left (h.further ρ e t ht)) fun t ht => Low.right (h.further ρ e t ht)
/-- The products of a row, as functions of the points. -/
def symbols (z : G.Row ρ) : List (G.Symbol ρ) := (P.rowsIn_all.symbolic z).choose
theorem row_eq (y : G.Pts) (z : G.Row ρ) : P.row y z = (P.symbols z).map (·.at y) := (P.rowsIn_all.symbolic z).choose_spec.2 y
variable {P} in
theorem RowsIn.low (h : P.RowsIn U) (z : G.Row ρ) : ∀ e ∈ P.symbols z, Low U e.2.2.1 ∧ Low U e.2.2.2 := by
  obtain ⟨L, l, e⟩ := h.symbolic z
  rwa [symbols_ext (L := P.symbols z) (L' := L) fun y => (P.row_eq y z).symm.trans (e y)]

/-- The wires that stand after round r. -/
def Stands (r : ℕ) : G.Among := fun _ => fun | .prog x => P.round x ≤ r | x => P.slice x ≠ 0 ∧ P.slice x ≤ r
variable {P}
theorem Stands.mono {r r' : ℕ} (h : r ≤ r') (ρ : G.Rg) (x : G.Held ρ) (hx : P.Stands r ρ x) : P.Stands r' ρ x := by
  cases x <;> first | exact le_trans hx h | exact ⟨hx.1, hx.2.trans h⟩
theorem isSome_of_liftRound {l : G.Lift ρ} (h : P.liftRound l ≠ 0) : (P.lift ρ l).isSome := by
  unfold liftRound at h; cases e : P.lift ρ l <;> simp_all
theorem Reads.in {r : ℕ} {S : Finset G.σ} {t : G.Term ρ} (h : P.Reads (r + 1) S t) : t.In (P.Stands r) := by
  cases t with
  | prod a b => exact fun t ht => Nat.le_of_lt_succ (h t ht).2.1
  | lifted l c =>
    have a := h.1; have b := h.2.1
    exact ⟨⟨a, Nat.le_of_lt_succ b⟩, by simp only [Stands, slice, isSome_of_liftRound a, if_true]; omega, a, Nat.le_of_lt_succ b⟩
theorem Reads.in' {r r' : ℕ} {S : Finset G.σ} {t : G.Term ρ} (h : P.Reads r S t) (le : r ≤ r' + 1) : t.In (P.Stands r') := by
  refine Reads.in (S := S) ?_
  cases t with
  | prod a b => exact fun t ht => ⟨(h t ht).1, (h t ht).2.1.trans_le le, (h t ht).2.2⟩
  | lifted l c => exact ⟨h.1, h.2.1.trans_le le, h.2.2⟩
theorem Good.liftRound (g : P.Good) {l : G.Lift ρ} {u : G.Lifting} (h : P.lift ρ l = some u) : P.liftRound l = u.round ∧ 2 ≤ u.round ∧ u.round ≤ P.depth :=
  ⟨by simp [Program.liftRound, h], (g.lifts ρ l u h).2.2.2.2.1, (g.lifts ρ l u h).2.2.2.2.2.1⟩
theorem Good.liftRound_le (g : P.Good) (l : G.Lift ρ) : P.liftRound l ≤ P.depth := by
  cases e : P.lift ρ l with
  | none => simp [Program.liftRound, e]
  | some u => have := g.liftRound e; omega
theorem Good.round_le (g : P.Good) (x : G.Wire ρ) : P.round x ≤ P.depth := by
  have w := (g.wires ρ x).2.2; have d := g.depth
  unfold round; split
  exacts [by omega, by omega, by rename_i e; rw [e] at w; exact w.2, g.liftRound_le _, by omega]
theorem Good.slice_le (g : P.Good) (x : G.Held ρ) : P.slice x ≤ P.depth := by
  have d := g.depth
  cases x with
  | prog x =>
    have := g.round_le x; unfold round at this; simp only [slice]; split
    exacts [by omega, by omega, by rename_i e; rwa [e] at this, by omega]
  | root l | iota l => exact g.liftRound_le l
  | _ => simp only [slice]; split_ifs <;> omega
theorem Good.stands (g : P.Good) {x : G.Held ρ} (h : P.slice x ≠ 0) : P.Stands P.depth ρ x := by
  cases x <;> first | exact g.round_le _ | exact ⟨h, g.slice_le _⟩
variable (P) in
/-- The wires that the check reads: all that stand at the end, but b_y. -/
def Checked : G.Among := fun ρ x => P.Stands P.depth ρ x ∧ ∀ t, x ≠ .form t
theorem Term.In.and {t : G.Term ρ} (h : t.In U) : t.In fun ρ x => U ρ x ∧ ∀ t, x ≠ .form t := by
  cases t
  exacts [fun t ht => ⟨h t ht, nofun⟩, ⟨⟨h.1, nofun⟩, ⟨h.2.1, nofun⟩, h.2.2, nofun⟩]
/-- The rows of a program that meets the rules read these wires only. -/
theorem Good.rowsIn (g : P.Good) : P.RowsIn P.Checked where
  value ρ v u e := ⟨⟨g.round_le _, nofun⟩, fun t ht => Term.In.and (((g.values ρ v u e).2.2.2.2.1 t ht).in' ((g.round_le _).trans (Nat.le_succ _)))⟩
  slice _ _ h h' := ⟨g.stands h, h'⟩
  seed ρ l h := by
    obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 (h.elim isSome_of_liftRound id)
    have a := g.liftRound e
    exact ⟨⟨g.stands (by simp [slice, e]), nofun⟩, ⟨g.stands (by simp only [slice]; omega), nofun⟩, g.stands (by simp only [slice]; omega), nofun⟩
  form ρ l u φ e e' t ht := Term.In.and (((g.lifts ρ l u e).2.2.2.2.2.2 φ e' t ht).in' ((g.liftRound e).2.2.trans (Nat.le_succ _)))
  further ρ e t ht := Term.In.and (((g.further ρ e).1 t ht).in' le_rfl)
/-- If all other rows vanish, so do the further rows. -/
theorem Good.hold (g : P.Good) {w : G.Slotted} (h : ∀ z : G.Row ρ, (∀ e, z ≠ .further e) → P.rowValue w z = 0) (z : G.Row ρ) : P.rowValue w z = 0 := by
  cases z
  case further e => exact Ideal.mem_bot.1 (Ideal.span_le.2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) ((g.further ρ e).2 w))
  all_goals exact h _ nofun
variable (P)

theorem rowValue_eq (m : G.Slotted) (z : G.Row ρ) : P.rowValue m z =
    ∑ s, ((P.row (m s) z).map fun t => if t.2.1 = s then (G.kind ρ).tr (t.1 * (t.2.2.1 * t.2.2.2)) else 0).sum := by simp only [rowValue, mul_assoc]
/-- Each product reads its own slot. -/
theorem rowValue_symbols (m : G.Slotted) (z : G.Row ρ) : P.rowValue m z =
    ((P.symbols z).map fun e => (G.kind ρ).tr (e.1 * (e.2.2.1 (m e.2.1) * e.2.2.2 (m e.2.1)))).sum := by
  simp only [row_eq, rowValue_eq, List.map_map, Function.comp_def, Symbol.at]
  induction P.symbols z with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← ih, sum_ite_eq, mem_univ, if_true]
theorem rowValue_idle (m : G.σ → G.Pts) {z : G.Row ρ} (h : ∀ y, P.row y z = []) : P.rowValue m z = 0 := by simp [rowValue_eq, h]

/-! ## The value of each kind of row -/
theorem rowValue_value (m : G.σ → G.Pts) {v : G.Value ρ} {u : G.Kept ρ} (h : P.value ρ v = some u) : P.rowValue m (.value v) =
    ((P.reads u.how).map fun t => t.1 * (G.kind ρ).out ((t.2.2.factors (m t.2.1.1)).1 * (t.2.2.factors (m t.2.1.1)).2) t.2.1.2).sum -
      (G.kind ρ).out (m u.pos.1 ρ (.prog u.wire)) u.pos.2 := by
  simp only [rowValue_eq, row, h, Option.map_some, Option.getD_some, List.map_cons, List.sum_cons, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
    List.map_map, Function.comp_def, mul_one, neg_mul, map_neg, Ring.tr_lane, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [neg_add_eq_sub]; congr 1
  induction P.reads u.how with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih, sum_ite_eq, mem_univ, if_true]
theorem rowValue_guard (m : G.σ → G.Pts) {x : G.Held ρ} (h : P.slice x ≠ 0) (i) : P.rowValue m (.guard x i) =
    Ring.guarded ((P.held x).guards i) fun s => if s ∈ (P.held x).used then m s ρ x else 0 := by
  by_cases z : (P.held x).guards i = 0
  · rw [P.rowValue_idle m fun y => by simp [row, z], z]; simp [Ring.guarded]
  simp only [rowValue_eq, row, h, z, or_self, if_false, List.map_map, Function.comp_def, sum_map_toList, mul_one, sum_ite_eq', Ring.guarded]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp
theorem rowValue_square (m : G.σ → G.Pts) {l : G.Lift ρ} (h : P.liftRound l ≠ 0) (a : G.Pos ρ) : P.rowValue m (.square l a) =
    P.gap l * (G.kind ρ).out ((m a.1 ρ (.root l) - m a.1 ρ (.seed l)) * (m a.1 ρ (.root l) + m a.1 ρ (.seed l) + 1)) a.2 := by
  simp [rowValue_eq, row, h, Ring.tr_lane]
theorem rowValue_inverse (m : G.σ → G.Pts) {l : G.Lift ρ} (h : P.liftRound l ≠ 0) (a : G.Pos ρ) : P.rowValue m (.inverse l a) =
    P.gap l * ((G.kind ρ).out (m a.1 ρ (.iota l) * (1 + 2 * m a.1 ρ (.root l))) a.2 + 1) := by
  have one : (G.kind ρ).tr ((G.kind ρ).lane a.2) = 1 := by simpa [Ring.out_one] using (G.kind ρ).tr_lane a.2 1
  simp [rowValue_eq, row, h, Ring.tr_lane, sum_add_distrib, one, mul_add (P.gap l)]
theorem rowValue_bits (m : G.σ → G.Pts) {l : G.Lift ρ} {u : G.Lifting} (h : P.lift ρ l = some u) (a : G.Pos G.bit) :
    P.rowValue m (.bits ρ l rfl a) = match u.form with
      | some φ => (G.kind G.bit).out ((G.down ρ l).red (m a.1 ρ (.seed l) + m a.1 ρ (.root l)) + Form.at φ (m a.1)) a.2
      | none => (G.kind G.bit).out ((G.down ρ l).red (m a.1 ρ (.root l))) a.2 := by
  simp only [rowValue_eq, row, bitsRow, h, Option.map_some, Option.getD_some]
  rcases u.form with _ | φ
  · simp [Ring.tr_lane]
  · simp only [List.map_cons, List.sum_cons, sum_add_distrib, sum_ite_eq, mem_univ, if_true, List.map_map, Function.comp_def, mul_one, Ring.tr_lane,
      map_add _ _ (Form.at φ _), Pi.add_apply]
    congr 1
    induction φ with
    | nil => simp [Form.at]
    | cons e L ih => simp only [Form.at, List.map_cons, List.sum_cons, sum_add_distrib, sum_ite_eq, mem_univ, if_true, map_add, Pi.add_apply] at ih ⊢; rw [ih]
end Program
end Setting
end LargeTables
