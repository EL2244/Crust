import NistP.Small.Aeneas.Portable.Ends
import NistP.Small.Aeneas.Portable.Control
import NistP.Small.Macro
/-! # A machine whose runs pass the checks obeys -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp
open NistP.SmallBase NistP.SmallBase.Trace
open Isa (W)

/-- Facts on the dump, by evaluation. -/
def Static (C : Curve) (D : Dump) (L R : ℕ) : Prop :=
  let E := env D (writing 0)
  (D.form.limbs = L ∧ D.form.unit = L ∧ D.form.step = 1 ∧ 0 < L ∧ L ≤ 9) ∧ D.constants.length = 170 ∧ D.form.size ≤ 72 ∧
  (0 < E.words ∧ E.words ≤ 9 ∧ C.n < 2 ^ (64 * E.words) ∧ C.n < 2 ^ 575 ∧ R = 2 ^ (64 * E.words) ∧ C.p < 2 ^ 576) ∧ (0 < E.limbs ∧ E.limbs ≤ 9) ∧
  ((C.p, 0, E.limbs, E.passes) ∈ moduli ∧ Slots C.p 0 E.limbs D.constants) ∧ ((C.n, 64 * E.words - 1, E.limbs, E.passes) ∈ moduli ∧ Slots C.n (64 * E.words - 1) E.limbs (D.constants.drop 40)) ∧
  ∀ c ∈ (if D.method = 0 then [1, 2, 3] else [1, 2, 3, 4]), (D.comb c).at'.length = (D.comb c).shape.count + (if c = 2 ∨ c = 4 then 0 else (D.comb c).shape.starts) + 1 ∧ ∀ m < (D.comb c).at'.length - 1,
    let (a, z) := ((D.comb c).at'.getD m 0, ((D.comb c).at'.getD (m + 1) 0 - (D.comb c).at'.getD m 0) / 2 / D.form.limbs)
    (m < (D.comb c).shape.count → z = 2 ^ ((D.comb c).shape.first (m + 1) - (D.comb c).shape.first m - 1)) ∧ 0 < z ∧ z % 4 = 0 ∧ z ≤ 16384 ∧ a + 2 * L * z ≤ (D.comb c).at'.getLastD 0

variable {C : Curve} {D : Dump} {X : Format C.p} {R : ℕ} {T : Type} {L : Usize} {inst : words.Element T L} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod C.p} {A : Atoms}

/-- No routines, no windows, and zero is an element like others. -/
def Plain (D : Dump) : Prop := D.has 2 = false ∧ D.has 3 = false ∧ D.windows = 0 ∧ D.zeros = 0 ∧ D.has 6 = false
/-- Comb 4 has the tables of the method. -/
def Wide (D : Dump) : Prop := D.method ≠ 0 → (D.comb 4).shape.count = D.chain.tables ∧ ∀ m < D.chain.tables, (D.comb 4).shape.first (m + 1) - (D.comb 4).shape.first m = D.chain.teeth
/-- The runs of the portable machine -/
def Reached (D : Dump) (i : ℕ) : Prop := i < 15 ∨ D.method ≠ 0 ∧ i < 18

/-- The tables are in groups of four. -/
def Fours (X : Format C.p) (L : ℕ) : Prop := ∀ k l t, X.is k l t → ∀ i < t.length, X.rep 0 (words l ((List.range L).map (inFours L k i))) (t.getD i 0 : ℕ)

theorem element_eq (s : Static C D L.val R) (i) : D.form.element i = List.range' (504 + i * L.val) L.val := by
  obtain ⟨⟨a, b, c, -⟩, -⟩ := s
  simp [Form.element, Form.cells, a, b, c, fieldAt, List.range'_eq_map_range]

theorem cells_eq (s : Static C D L.val R) (x) : D.cells x = List.range' (range D x).1 ((range D x).2 - (range D x).1) := by
  have (a n : ℕ) : List.range' a n = List.range' ((List.range' a n).headD 0) n := by cases n <;> rfl
  cases x <;> simp only [range, Nat.add_sub_cancel_left, Dump.cells, element_eq s, number9, List.length_range'] <;> exact this ..

theorem run_eq (pl : Plain D) {i} (hi : Reached D i) : D.run i = { D.make i (job D i).before (job D i).after (job D i).comb (job D i).in0 (job D i).in1 (job D i).out (job D i).secret with
    keeps := (job D i).keeps.flatMap D.cells, prog := prog D i } := by
  have a : D.ahead = 0 := by simp [Dump.ahead, pl.1]
  have lt : i < 18 := by unfold Reached at hi; omega
  by_cases z : D.method = 0 <;> interval_cases i <;> first | (exfalso; unfold Reached at hi; omega) | simp only [job, prog, z, a, Dump.make, Dump.place, Dump.idle, Bool.and_self, and_false, ite_self, Dump.run, Dump.plain, Dump.quarter, pl.1, pl.2.1, pl.2.2.1, pl.2.2.2.2, Bool.and_false, Bool.false_eq_true, if_false, if_true, List.append_nil] <;> rfl

theorem fixed (s : Static C D L.val R) (ok : D.Ok C R) {j : Job} {m : machine.Memory} {t a b h} (k : Constant D m [119] h)
    (tb : ∀ x ∈ (env D j).tabs, x.1 + 2 * D.form.limbs * x.2.1 ≤ t.length ∧ x.2.1 % 4 = 0 ∧ x.2.1 ≤ 16384 ∧
      Lists X (env D j) t x.1 x.2.1 (x.2.2 = (env D j).lone) (ι x.2.2) ∧ Lists X (env D j) t (x.1 + D.form.limbs * x.2.1) x.2.1 (x.2.2 = (env D j).lone) (ι (x.2.2 + 1)))
    (st : ∀ x ∈ j.strings, let i := (if x.1 = 0 then a else b).val
      x.2.1 + x.2.2.2 ≤ i.length ∧ ∀ k < x.2.2.2, ((ι x.2.2.1).map ([·])).getD k [] = [(i[x.2.1 + k]!).val]) : Fixed X R ι (env D j) m.val L t a b := by
  obtain ⟨⟨l, -, -, l0, l9⟩, len, -, ⟨w0, w1, w2, w3, w4, w5⟩, c, ⟨p1, p2⟩, ⟨n1, n2⟩, -⟩ := s
  refine ⟨⟨l, l0.trans_eq l.symm, l.le.trans l9⟩, ok.1.1, ok.1.2.1, ⟨w0, w1, w2, w3, by rw [w4]; simp [env], w5⟩, c, ⟨_, List.mem_cons_self, rfl, by dsimp only; split <;> decide⟩,
    ⟨p1, Slots.congr (fun c _ => k.1 c (by omega) (by simp; omega)) p2⟩, ⟨n1, Slots.congr (fun c _ => ?_) n2⟩, tb, st⟩
  simpa [nl] using k.1 (40 + c) (by omega) (by simp; omega)

def Bound (L : ℕ) : Dump.Item → Prop
  | .number i => i < 8
  | .element i .. | .fixed i _ => 504 + i * L + L ≤ 7704
  | .digits _ | .point _ | .work _ => True

theorem items (s : Static C D L.val R) (z : D.zeros = 0) {m : machine.Memory} {l rest i af cb i0 i1 o se} (b : ∀ x ∈ l, Bound L.val x)
    (g : ∀ x ∈ (D.make i l af cb i0 i1 o se).given, x.Holds X ι (words (wl m.val) (l.flatMap D.cells) ++ rest)) : ∀ x ∈ l, In X ι L.val m.val x := fun x hx => by
  have fst : ∀ (l : List Dump.Item) pos, (D.places pos l).map (·.1) = l := fun l => by induction l <;> simp_all [Dump.places]
  obtain ⟨⟨x, p⟩, hp, rfl⟩ := List.mem_map.1 (fst l 0 ▸ hx)
  have w := (placed (D := D) (wl m.val) l [] rest rfl _ hp).2
  have g (y) (hy) := g y (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hp, hy⟩))))
  have b := b x hx
  have lm := mem_length m
  rw [List.nil_append] at w
  cases x
  case digits | point | work => trivial
  all_goals
    have := g _ List.mem_cons_self
    simp only [Bound] at b
    simp only [Given.Holds, w, Dump.cells, element_eq s, number9, slot, t0, z, ite_self] at this
    rw [words_seg (by omega)] at this
    exact this

theorem make_want (z : D.zeros = 0) {i be af cb i0 i1 o se} : (D.make i be af cb i0 i1 o se).want =
    .data 0 [0] :: ((List.range o).map (fun j => .bits (1 + j / 8) (8 * (j % 8)) 8) ++ (D.places (1 + cellsOf o) af).flatMap wanted) := by
  simp only [Dump.make, List.cons_append, z, ite_self]; congr 3

theorem enters_in {look back E small} : ∀ {l σ σ'}, enters (m := Option) E look back small l σ = some σ' → ∀ x ∈ l, Bound E.L x
  | x :: _, _, _, e, y, hy => by
    obtain ⟨_, a, b⟩ := peel e
    rcases List.mem_cons.1 hy with rfl | hy
    · cases y <;> (try opens [enter] a)
      exacts [a.1, (isEl_iff.1 a.1.1).1.2, (isEl_iff.1 a.1).1.2, trivial, trivial, trivial]
    · exact enters_in b y hy

/-- What Meets gives beside the values. -/
theorem meets (pl : D.has 3 = false) {i} (hi : Reached D i) (h : Meets C D.consts ι i ∨ i = 3) : (∀ h ∈ (job D i).small, ∀ v, ι h = [v] → v < C.p) ∧ ∀ c, (job D i).comb = some c →
    c ∈ [1, 2, 3] ∧ (∃ P : C.Point, HasComb D.consts c ι P) ∨ c = 4 ∧ D.method ≠ 0 ∧ ∃ P : C.Point, HasWindows D.consts ι P := by
  rcases h with h | rfl
  swap; · simp [job]
  simp only [Meets, not_forall] at h
  obtain ⟨r, h⟩ := h
  by_cases one : i = 1
  · subst one
    simp only [Says, Offered, show D.consts.times = false from pl, Bool.false_eq_true, if_false, not_forall] at h
    obtain ⟨_, _, _, _, _, k, _⟩ := h
    unfold job; split at k <;> rename_i z <;> simp only [show D.method = D.consts.method from rfl, z, if_true, if_false] <;> refine ⟨nofun, ?_⟩ <;> rintro _ ⟨⟩
    exacts [.inl ⟨by decide, _, k⟩, .inr ⟨rfl, z, _, k⟩]
  by_cases big : 15 ≤ i
  · obtain ⟨z, lt⟩ := hi.resolve_left (by omega)
    interval_cases i <;> simp only [job, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, reduceCtorEq]
    simp only [Says, show ¬ D.consts.method = 0 from z, if_false, not_forall] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, c, _⟩ := h; obtain ⟨_, c⟩ := c le_rfl; simp_all
  replace hi : i < 15 := by omega
  interval_cases i <;> simp only [Says, Offered, show D.consts.times = false from pl, Bool.false_eq_true, if_false, not_forall, Nat.reduceLeDiff, false_and] at h <;> simp only [job, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, true_and, and_true, Option.some.injEq, forall_eq', reduceCtorEq]
  · obtain ⟨_, _, _, k, _⟩ := h; exact .inl ⟨by decide, _, k⟩
  · exact absurd rfl one
  · obtain ⟨_, _, _, _, _, _, _, _, _, k, _⟩ := h; exact .inl ⟨by decide, _, k⟩
  · obtain ⟨_, _, _, k, _⟩ := h; exact .inl ⟨by decide, _, k⟩
  · obtain ⟨_, _, _, a, b, _⟩ := h; simp_all
  · obtain ⟨_, _, _, _, a, b, c, _⟩ := h; have := ZMod.val_lt (4 * C.b : C.F); generalize (4 * C.b : C.F).val = v at *; simp_all
  · obtain ⟨_, _, _, _, _, _, _, _, _, c, _⟩ := h; obtain ⟨_, c⟩ := c le_rfl; simp_all
  · obtain ⟨_, _, _, _, _, k, _⟩ := h
    refine ⟨fun v e => ?_, .inl ⟨by decide, _, k⟩⟩
    obtain ⟨F, _, _, _, z⟩ := k
    have : ι 12 = [F.val] := z.2
    cases this.symm.trans e; exact ZMod.val_lt F
  · obtain ⟨_, _, _, _, _, _, k, _⟩ := h; exact .inl ⟨by decide, _, k⟩

theorem kept_const (s : Static C D L.val R) {j : Job} {σ G} {m : machine.Memory} {st} (h : Rel X R ι ρ (env D j) m.val G σ st) (n : j.secret = false) {v} (k : Constant D m [119] v) : Constant D st.m [119] v :=
  k.of' (fun c hc => h.kept _ List.mem_cons_self c (Nat.zero_le _) (by simpa [n, s.2.1] using hc)) s.2.1

/-- The inputs for the tables of comb c have their lengths; that for the start is not empty. -/
def Long (D : Dump) (ι : ℕ → List ℕ) (c : ℕ) : Prop := ∀ n < (D.comb c).at'.length - 1, ∀ h ∈ [0, 1],
  if n < (D.comb c).shape.count then (ι (100 + 2 * n + h)).length = 2 ^ ((D.comb c).shape.first (n + 1) - (D.comb c).shape.first n - 1) else 0 < (ι (100 + 2 * n + h)).length

theorem among {c} (h : c ∈ [1, 2, 3]) : c ∈ (if D.method = 0 then [1, 2, 3] else [1, 2, 3, 4]) := by split <;> simp_all <;> omega

theorem long_wide (s : Static C D L.val R) (wd : Wide D) (z : D.method ≠ 0) {P : C.Point} (k : HasWindows D.consts ι P) : Long D ι 4 := fun n hn h hh => by
  obtain ⟨Z, tt, -, sc, de, -⟩ := k
  obtain ⟨a, b⟩ := wd z
  have z4 := (s.2.2.2.2.2.2.2 4 (by simp [z])).1
  have q : n < D.chain.tables := by simp only [or_true, if_true] at z4; omega
  rw [if_pos (a ▸ q), b n q, show 2 ^ (D.chain.teeth - 1) = _ from (sc n q).1.symm]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · simp [(de n q).1]
  · rw [show 100 + 2 * n + 1 = 101 + 2 * n by omega, (de n q).2]; simp

theorem long_of (s : Static C D L.val R) {c} (c3 : c ∈ [1, 2, 3]) {P : C.Point} (k : HasComb D.consts c ι P) : Long D ι c := fun n hn h hh => by
  obtain ⟨Z, tt, -, sc, de⟩ := k
  obtain ⟨z4, -⟩ := s.2.2.2.2.2.2.2 c (among c3)
  have c4 : c ≠ 4 := by simp at c3; omega
  replace de : Describes ((D.comb c).at'.length - 1) ι tt := by rw [z4, Nat.add_sub_cancel]; by_cases c2 : c = 2 <;> simp only [c2, c4, if_true, if_false, true_or, or_self] at de ⊢ <;> exact de.1
  have len : (ι (100 + 2 * n + h)).length = (tt.getD n []).length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · simp [(de n hn).1]
    · rw [show 100 + 2 * n + 1 = 101 + 2 * n by omega, (de n hn).2]; simp
  rw [len]
  split
  · exact (sc.1 n ‹_›).1
  · obtain rfl : n = (D.comb c).shape.count := by
      have : (D.comb c).shape.starts ≤ 1 := by unfold Shape.starts; split <;> omega
      split at z4 <;> omega
    exact sc.2.1.symm ▸ one_pos

/-- Run r is what j describes. -/
structure Shaped (D : Dump) (r : Run) (j : Job) : Prop where
  memIn : r.memIn = j.before.flatMap D.cells
  memOut : r.memOut = j.after.flatMap D.cells
  tables : r.tables = (j.comb.map fun c => (D.comb c).at'.getLastD 0).getD 0
  sizes : r.in0 = j.in0 ∧ r.in1 = j.in1 ∧ r.out = j.out
  want : r.want = (D.make 99 j.before j.after j.comb j.in0 j.in1 j.out j.secret).want
  given : (D.make 99 j.before [] j.comb 0 0 0 false).given ⊆ r.given
  strings : ∀ x ∈ j.strings, x.2.1 % 8 = 0 ∧ x.2.1 + x.2.2.2 ≤ (if x.1 = 0 then j.in0 else j.in1) ∧ Dump.bytesGiven ((if x.1 = 0 then r.in0At else r.in1At) + x.2.1 / 8) x.2.2.1 x.2.2.2 ⊆ r.given
  keeps : r.keeps = j.keeps.flatMap D.cells ∨ j.secret = false ∧ ∀ c ∈ r.keeps, c < 170
  secret : j.secret → r.secret ∧ j.after = [] ∧ j.keeps = []

theorem run_job (ar : Arith inst X) (tot : Total inst X) (fo : Fours X L.val) (s : Static C D L.val R) (ok : D.Ok C R) (z0 : D.zeros = 0) {r : Run} {j : Job} (sh : Shaped D r j) {watch N vs}
    (H : Agrees (ideal C R) ι ρ A) (e : treeFor A.look A.back D r.prog j watch = some (.ret N vs)) (sm : ∀ h ∈ j.small, ∀ v, ι h = [v] → v < C.p) (cb : ∀ c, j.comb = some c → c ∈ (if D.method = 0 then [1, 2, 3] else [1, 2, 3, 4]) ∧ Long D ι c)
    (S : j.strong → Met R ι ρ N) {prog m t a b out v} (k : Asked D r prog m t a b out [119] v) (g : ∀ g ∈ r.given, g.Holds X ι (argsOf r m t a b)) :
    words.run inst prog m t (a, b) out ⦃ y => y.2.2.length = out.length ∧ (∀ c ∈ r.keeps, y.2.1.val[c]? = m.val[c]?) ∧ (¬ r.secret → Constant D y.2.1 [119] v) ∧
      (Met R ι ρ N → Shows X (resultsOf r y) r.want (vs.map (·.eval (ideal C R) ι ρ))) ∧
      ∀ x ∈ watch, Port.Bad R ι ρ x → y.1 = false ∧ (j.after = [] → Shows X (resultsOf r y) r.want ([1] :: .replicate (r.want.length - 1) [0])) ⦄ := by
  opens [treeFor] e
  obtain ⟨⟨ops, clear⟩, eu, σ0, e0, σ, e1, ⟨cl, wa⟩, o, eo, rs, er, e⟩ := e
  cases e
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  obtain ⟨s1, s2, s3, ⟨s4, s5, s6⟩, s7, s8, s9, kp, sec⟩ := sh
  have l := s.1.1
  have eL : (env D j).L = L.val := l
  have g0 := fun x hx => g x (s8 hx)
  replace g := fun x hx y hy => g y ((s9 x hx).2.2 hy)
  simp only [argsOf, resultsOf, List.cons_append, Run.in1At, Run.in0At, Run.tableAt, s1, s2, s3, s4, s5, s6, s7, make_want z0] at g0 g k3 k4 k5 k6 ⊢
  have ins := items (X := X) (ι := ι) (m := m) s z0 (eL ▸ enters_in e0) (by simp only [List.append_assoc] at g0; exact g0)
  simp only [Dump.make, List.forall_mem_append, Run.tableAt] at g0
  obtain ⟨⟨⟨-, g2⟩, -⟩, -⟩ := g0
  have lt : ((wl t.val).take ((j.comb.map fun c => (D.comb c).at'.getLastD 0).getD 0)).length = (j.comb.map fun c => (D.comb c).at'.getLastD 0).getD 0 := by
    rw [List.length_take, wl, List.length_map]; exact min_eq_left k3
  have F : Fixed X R ι (env D j) m.val L t a b := by
    refine fixed s ok k2 (fun x hx => ?_) fun x hx => ?_; swap
    · obtain ⟨a1, a2, -⟩ := s9 x hx
      have g := g x hx
      obtain ⟨w, ew⟩ := Nat.dvd_of_mod_eq_zero a1
      rw [ew, Nat.mul_div_cancel_left _ (by decide)] at g
      rw [ew] at a2 ⊢
      split <;> rename_i q <;> simp only [q, if_true, if_false] at a2 g
      · exact ⟨a2.trans k4, string_bytes (X := X) (Eq.trans List.length_append (by rw [lt, words_length])) k4 a2 g⟩
      · exact ⟨a2.trans k5, string_bytes (X := X) (rest := []) (pre := words (wl m.val) (j.before.flatMap D.cells) ++ (wl t.val).take ((j.comb.map fun c => (D.comb c).at'.getLastD 0).getD 0) ++ packed a.val j.in0)
          (by rw [List.length_append, List.length_append, words_length, packed_length, lt]) k5 a2 (by rw [List.append_nil]; exact g)⟩
    cases ec : j.comb <;> simp only [env, ec, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, List.not_mem_nil] at hx
    rename_i c
    obtain ⟨c3, lg⟩ := cb c ec
    simp only [ec, Option.map_some, Option.getD_some] at g2 k3 lt
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    have hn := List.mem_range.1 hn
    obtain ⟨z4, z⟩ := s.2.2.2.2.2.2.2 c c3
    obtain ⟨z0, zp, z1, z2, z3⟩ := z n hn
    have half (h) (hh : h ∈ [0, 1]) := g2 _ (List.mem_flatMap.2 ⟨n, List.mem_range.2 hn, List.mem_map_of_mem hh⟩)
    dsimp only at *
    generalize ((D.comb c).at'.getD (n + 1) 0 - (D.comb c).at'.getD n 0) / 2 / D.form.limbs = z at *
    have two : 2 * L.val * z = L.val * z + L.val * z := by ring
    have lists (h) (hh : h ∈ [0, 1]) : Lists X (env D j) t ((D.comb c).at'.getD n 0 + h * L.val * z) z (100 + 2 * n = (env D j).lone) (ι (100 + 2 * n + h)) := by
      have q := half h hh
      have hz : h * L.val * z ≤ L.val * z := by simp at hh; rcases hh with rfl | rfl <;> simp
      simp only [Given.Holds, half_shift, Format.has, if_neg zp.ne', List.append_assoc _ (packed ..)] at q
      rw [words_mid _ _ _ (words_length ..) (by simp only [Form.half, if_pos s.1.2.2.1, l, List.mem_range'_1, lt]; omega), Form.half, if_pos s.1.2.2.1, l, wl, ← List.map_take, ← wl,
        words_seg (by rw [List.length_take, min_eq_left k3]; omega), seg_congr (l := t.val) fun c _ _ => List.getElem?_take_of_lt (by omega)] at q
      refine ⟨?_, fun e he => by simpa only [env, l] using fo _ _ _ q e he⟩
      have := lg n hn h hh
      split at this
      · exact .inl (this.trans (z0 ‹_›).symm)
      · obtain rfl : n = (D.comb c).shape.count := by
          have : (D.comb c).shape.starts ≤ 1 := by unfold Shape.starts; split <;> omega
          split at z4 <;> omega
        exact .inr ⟨by simp only [env, ec, Option.getD_some], this, zp⟩
    refine ⟨by rw [l]; exact z3.trans k3, z1, z2, by simpa using lists 0 (by simp), ?_⟩
    have := lists 1 (by simp)
    rwa [one_mul, ← l] at this
  refine spec_mono (run_spec s.1.2.2.2 k1 (eL ▸ eu) fun o ho => steps_sound ar tot S F H (G := Met R ι ρ σ.needs) id e1
    (enters_rel H sm e0 (eL.symm ▸ ins) (F.p ▸ start_rel s.2.1 k2 ho k6))) ?_
  rintro ⟨y1, y2, y3⟩ ⟨st, h, rfl, rfl, ym⟩
  have pub (n : j.secret = false) : y2 = st.m := ym (by cases clear <;> simp_all)
  have lo : st.out.val.length = j.out := h.len
  have outs {f : ℕ → List ℕ} {y0 rest} (hf : ∀ k d, σ.out.get k = some d → f k = [(st.out.val[k]!).val]) :
      Sh X (y0 :: packed st.out.val j.out ++ rest) ((List.range j.out).map fun k => .bits (1 + k / 8) (8 * (k % 8)) 8) ((List.range j.out).map f) := by
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun k hk => ⟨0, ?_⟩))
    have lt := List.mem_range.1 hk
    obtain ⟨d, ed⟩ : ∃ d, σ.out.get k = some d := by
      have := (each_some eo).get (i := k) (by simpa) (by simpa [← (each_some eo).length_eq])
      simp only [List.get_eq_getElem, List.getElem_range] at this; exact ⟨_, this⟩
    have := getD_mid [y0] (packed st.out.val j.out) rest (k := k / 8) (by rw [packed_length, cellsOf]; omega)
    show f k = [(List.getD ([y0] ++ packed st.out.val j.out ++ rest) ([y0].length + _) 0).toNat / _ % _]
    rw [this, hf k d ed, ← lo, packed_byte _ (lo ▸ lt)]; simp [lo, lt]
  refine ⟨h.len.trans k6.symm, fun c hc => ?_, fun n => ?_, fun G => ?_, fun x hx B => ?_⟩
  · rcases kp with kp | ⟨n, kp⟩
    · obtain ⟨x, hx, hc⟩ := List.mem_flatMap.1 (kp ▸ hc)
      rw [pub (by by_contra n; simp [(sec (by simpa using n)).2.2] at hx)]
      rw [cells_eq s, List.mem_range'_1] at hc
      exact h.kept _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) c hc.1 (by omega)
    · exact pub n ▸ h.kept _ List.mem_cons_self c (Nat.zero_le _) (by simpa [n] using kp c hc)
  · have n : j.secret = false := by by_contra q; exact n (sec (by simpa using q)).1
    exact pub n ▸ kept_const s h n k2
  · rw [List.map_cons, List.map_append]
    refine Sh.shows (.cons ⟨0, ?_⟩ (List.rel_append ?_ ?_))
    · show _ = [number _]
      rw [ev_call, List.map_cons, h.ok G]
      rcases h.mask with z | z <;> simp [words, number, z, ones] <;> rfl
    · have : o.map (·.eval (ideal C R) ι ρ) = (List.range j.out).map fun k => ((σ.out.get k).getD .nil).eval (ideal C R) ι ρ := by
        have := each_some eo
        clear * - this
        generalize List.range j.out = l at this
        induction this <;> simp_all
      rw [this]
      exact outs fun k d ed => by rw [ed]; exact (h.out k d ed).1 G
    · cases hs : j.secret
      · refine h.leaves_all G ar.rises H er fun x hx => ?_
        have := (placed (D := D) (wl st.m.val) j.after ((if decide (st.ok.val % 2 = 1) then 0 else 1) :: packed st.out.val j.out) [] (by simp [packed, add_comm]) x hx).2
        rw [List.append_nil] at this; rw [pub hs]; exact this
      · rw [(sec hs).2.1] at er ⊢; cases er; exact .nil
  · have := List.all_eq_true.1 wa _ hx
    simp only [Bool.and_eq_true, List.contains_iff_mem] at this
    have z := h.passed _ this.1 B
    refine ⟨by simp [z], fun e => Sh.shows (.cons ⟨0, by simp [Arg.Holds, Format.has, words, number, z]⟩ ?_)⟩
    have := outs (f := fun _ => [0]) (y0 := if decide (st.ok.val % 2 = 1) then 0 else 1) (rest := []) fun k d ed => by rw [(h.out k d ed).2.1 _ this.2 B]
    simpa [Sh, e, Dump.places, words, List.map_const'] using this

theorem held (H : Agrees (ideal C R) ι ρ A) {i N vs r} (ft : fits noNeed [] (Expect.program A.sig D.consts i) (.ret N vs) = true)
    (hr : (Expect.program (real C.p (ideal C R) ι) D.consts i).Holds (ideal C R) r) : Met R ι ρ N ∧ vs.map (·.eval (ideal C R) ι ρ) = r :=
  have hold := fits_real basic.toBasic H (Expect.natural _ i) free_asks ft hr
  ⟨fun x hx => hold.1 _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.map (·.eval (ideal C R) ι ρ))) hx), hold.2⟩

theorem tree_ret {look back prog j watch tr} (e : treeFor (m := Option) look back D prog j watch = some tr) : ∃ N vs, tr = .ret N vs := by
  opens [treeFor] e
  obtain ⟨_, -, _, -, _, -, -, _, -, _, -, rfl⟩ := e
  exact ⟨_, _, rfl⟩

theorem runs (ar : Arith inst X) (tot : Total inst X) (fo : Fours X L.val) (s : Static C D L.val R) (ok : D.Ok C R) (pl : Plain D) (wd : Wide D) {i} (hi' : Reached D i) (c : runOk D i A) {prog m t a b out v}
    (k : Asked D (D.run i) prog m t a b out [119] v) (g : ∀ g ∈ (D.run i).given, g.Holds X ι (argsOf (D.run i) m t a b)) (me : Meets C D.consts ι i ∨ i = 3) :
    words.run inst prog m t (a, b) out ⦃ y => y.2.2.length = out.length ∧
      (∀ c ∈ (D.run i).keeps, y.2.1.val[c]? = m.val[c]?) ∧ (¬ (D.run i).secret → Constant D y.2.1 [119] v) ∧
      (Meets C D.consts ι i → ∃ r, Shows X (resultsOf (D.run i) y) (D.run i).want r ∧ Says C D.consts ι i r) ∧
      (i = 3 → ∀ u v, ι 0 = values u → ι 1 = values v → u.length = C.bytes → v.length = C.bytes → ¬ (InRange C u ∧ InRange C v) → y.1 = false) ⦄ := by
  simp only [runOk, Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨c0, tr, e, ft⟩ := c
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) (ideal C R) ι _ c0
  obtain ⟨N, vs, rfl⟩ := tree_ret e
  obtain ⟨sm, cb⟩ := meets (D := D) pl.2.1 hi' me
  have hi : i < 18 := by unfold Reached at hi'; omega
  have rf : watched D i ≠ [] → i ≠ 3 → (job D i).after = [] := by interval_cases i <;> simp only [job] <;> (try split) <;> simp [watched]
  have pc : (D.run i).prog = Port.prog D i := by rw [run_eq pl hi']
  have jb : (job D i).strings = [(0, 0, 0, (job D i).in0), (1, 0, 1, (job D i).in1)] ∧ (job D i).strong = false ∧ ((job D i).secret → (job D i).after = [] ∧ (job D i).keeps = []) := by
    interval_cases i <;> simp only [job] <;> (try split) <;> simp
  have sh : Shaped D (D.run i) (job D i) := by
    have ah : (if i ∈ [0, 2, 15] then D.ahead else 0) = 0 := by simp [Dump.ahead, pl.1]
    rw [run_eq pl hi']
    refine ⟨rfl, rfl, by simp only [Dump.make, ah], ⟨rfl, rfl, rfl⟩, rfl, fun x hx => ?_, ?_, .inl rfl, fun h => ⟨h, jb.2.2 h⟩⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (((List.mem_append.1 hx).resolve_right nofun |> List.mem_append.1).resolve_right nofun))
    · simp only [jb.1, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, if_true, one_ne_zero, if_false, Nat.zero_add, le_refl, true_and]
      exact ⟨fun x hx => List.mem_append_left _ (List.mem_append_right _ hx), fun x hx => List.mem_append_right _ hx⟩
  replace e : treeFor A.look A.back D (D.run i).prog (job D i) (watched D i) = some (.ret N vs) := by rw [pc]; exact e
  refine spec_mono (run_job ar tot fo s ok pl.2.2.2.1 sh H e sm (fun c ec => (cb c ec).elim (fun ⟨a, _, b⟩ => ⟨among a, long_of s a b⟩) fun ⟨a, z, _, b⟩ => by subst a; exact ⟨by simp [z], long_wide s wd z b⟩) (by simp [jb.2.1]) k g) fun y ⟨a1, a2, a3, a4, a5⟩ => ?_
  have pa := promise_one (ι := ι) (X := X) (i := i) ok false (y := resultsOf (D.run i) y) (fun _ h => let ⟨_, hr, q⟩ := h ι fun _ _ => rfl
    ⟨_, (held H ft hr).2 ▸ a4 (held H ft hr).1, q⟩) (fun x hx _ l bad => by
      have wt : (loaded x D.form.size, DT.num (D.constant 4)) ∈ watched D i := List.mem_map_of_mem hx
      obtain ⟨b1, b2⟩ := a5 _ wt fun u v eu ev => by rw [loaded_eval l] at eu; cases eu; cases ev; exact bad
      dsimp only
      split
      · exact Sh.shows (.cons ⟨0, by simp [Arg.Holds, Format.has, words, resultsOf, number, b1]⟩ .nil)
      · exact b2 (rf (List.ne_nil_of_mem wt) ‹_›)) (by simp [inRows, show i ≠ 21 by omega, show i ≠ 22 by omega])
  refine ⟨a1, a2, a3, pa.1, fun e u v a b c d f => ?_⟩
  have := Shows.sh (pa.2 e u v a b c d f)
  cases this with | cons x _ => obtain ⟨_, x⟩ := x; by_contra n; simp [Arg.Holds, Format.has, words, resultsOf, number, show y.1 = true by simpa using n] at x

theorem chain_needs {look back E} : ∀ {l σ} {r : Sym × List DT}, chain (m := Option) look back E l σ = some r → σ.needs ⊆ r.1.needs
  | [], _, _, e => by cases e; exact List.Subset.refl _
  | _ :: _, _, _, e => by
    opens [chain] e
    obtain ⟨_, -, -, _, a, _, -, _, b, rfl⟩ := e
    have := chain_needs b
    have h := steps_needs a
    exact List.Subset.trans h this

theorem chain_sound (ar : Arith inst X) (tot : Total inst X) (s : Static C D L.val R) (ok : D.Ok C R) (H : Agrees (ideal C R) ι ρ A) {i} :
    ∀ {l σ st} {m0 : machine.Memory} {r : Sym × List DT}, Constant D m0 [119] → chain A.look A.back (env D (writing i)) l σ = some r → Met R ι ρ r.1.needs → Rel X R ι ρ (env D (writing i)) m0.val True σ st →
      Chain C D X (words.run inst) [119] l st.m (r.2.map (·.eval (ideal C R) ι ρ))
  | [], _, _, _, _, _, _, _, _ => trivial
  | x :: l, σ, st, m0, _, k, e, N, h => by
    opens [chain] e
    obtain ⟨⟨ops, clear⟩, eu, cl, σ', e1, v, ev, r, e2, rfl⟩ := e
    intro prog t a b out p lo
    have F : Fixed X R ι (env D (writing i)) m0.val L t a b := fixed s ok k nofun (by simp [writing])
    refine spec_mono (run_spec s.1.2.2.2 p (F.limbs.1 ▸ eu) fun o ho => steps_sound ar tot (fun _ => trivial) F H (G := True) (fun _ y hy => N y (chain_needs e2 hy)) e1
      ⟨h.el, h.nm, h.dg, lo, fun j d e => (Nat.not_lt_zero _ (h.out j d e).2.2).elim, .inr ho, fun _ => by rw [ho]; rfl, nofun, h.kept⟩) ?_
    rintro ⟨y1, y2, y3⟩ ⟨st', h', -, -, ym⟩
    obtain rfl : y2 = st'.m := ym (by simpa using cl)
    have lv : x.2.length = (v.map (·.eval (ideal C R) ι ρ)).length := by rw [List.length_map, (each_some ev).length_eq]
    rw [List.map_append, lv, List.take_left, List.drop_left]
    refine ⟨kept_const s h' rfl k, Sh.shows ?_, fun m' w => chain_sound (st := { st' with m := m' }) ar tot s ok H ((kept_const s h' rfl k).warm w) e2 N (h'.warm w)⟩
    simpa using each_sh (k := id) ev fun a _ d ed => h'.shows trivial ar.rises H ed

theorem builds (ar : Arith inst X) (tot : Total inst X) (s : Static C D L.val R) (ok : D.Ok C R) {i} (hi : i ∈ [0, 1, 3]) (c : writerOk D i A) {m} {P : C.Point} (k : Constant D m [119])
    (hx : slotOf m 17 < C.p) (hy : slotOf m 18 < C.p) (hb : slotOf m 20 = (4 * C.b : C.F).val) (hP : IsAff P (slotOf m 17 : C.F) (slotOf m 18)) (hF : i = 3 → 0 < slotOf m 19 ∧ slotOf m 19 < C.p) :
    ∃ r, Spread C D.consts (if i = 3 then slotOf m 19 else 1) i P r ∧ Chain C D X (words.run inst) [119] (D.pieces i) m r := by
  simp only [writerOk, Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨c0, tr, e, ft⟩ := c
  let ι (h : ℕ) := [slotOf m (h + 7)]
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) (ideal C R) ι _ c0
  opens [writerTree] e
  obtain ⟨σ, e0, r, e1, rfl⟩ := e
  obtain ⟨v, hold, sp⟩ := Small.written (ι := ι) ok (i := i) (by simp at hi; omega) hx hy rfl rfl (congrArg ([·]) hb) hP (fun h => ⟨_, rfl, hF (by simp at hi; omega)⟩) ι fun _ _ => rfl
  have hold := fits_real' basic.toBasic H (Expect.writer_natural _ i) free_asks ft hold
  have sl (j) (hj : j < 24) : slotOf m j = num (seg m.val (10 * j) 9) := by rw [slotOf, number9, slot, words_seg (by rw [mem_length]; omega)]; rfl
  refine ⟨v, sp, hold.2 ▸ chain_sound (st := ⟨m, .from [] (by simp), ⟨.ofNat 64 ones⟩⟩) ar tot s ok H k e1
    (fun x hx => hold.1 _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.map (·.eval (ideal C R) ι ρ))) hx)) (enters_rel H (fun h hh v e => ?_) e0 ?_ (ok.1.1 ▸ start_rel s.2.1 k rfl rfl))⟩
  · cases e
    have := ZMod.val_lt (4 * C.b : C.F)
    simp only [writing] at hh
    split at hh <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    · rcases hh with rfl | rfl | rfl | rfl
      exacts [hx, hy, (hF ‹_›).2, hb ▸ this]
    · rcases hh with rfl | rfl | rfl
      exacts [hx, hy, hb ▸ this]
  · simp only [writing, List.forall_mem_cons, In]
    exact ⟨congrArg ([·]) (sl 17 (by decide)), congrArg ([·]) (sl 18 (by decide)), congrArg ([·]) (sl 20 (by decide)), congrArg ([·]) (sl 19 (by decide)), nofun⟩

theorem obeys (ar : Arith inst X) (tot : Total inst X) (fo : Fours X L.val) (s : Static C D L.val R) (ok : D.Ok C R) (pl : Plain D) (wd : Wide D) (c : ∀ i, Reached D i → ∃ A, runOk D i A) (w : ∀ i ∈ [0, 1, 3], ∃ A, writerOk D i A) :
    Obeys C D X (words.run inst) [119] where
  runs i hi _ _ _ _ _ _ _ _ _ k g me := have hi : Reached D i := by unfold Reached; simp only [Dump.count, pl.2.1, pl.2.2.2.2, Bool.false_eq_true, if_false] at hi; split at hi <;> omega
    let ⟨_, c⟩ := c i hi; runs ar tot fo s ok pl wd hi c k g me
  builds i hi _ _ k a b c d e := let ⟨_, w⟩ := w i hi; builds ar tot s ok hi w k a b c d e
  wipe _ _ _ _ _ _ _ _ k := spec_mono (run_spec (Q := fun _ => True) (ops := []) s.1.2.2.2 k.program rfl fun _ _ => trivial) fun _ _ => trivial
  digest n hn _ _ prog m t a b out k := by
    have n72 : n ≤ 72 := hn.trans s.2.2.1
    have u : ∀ L ≤ 9, ∀ n ≤ 72, unroll L none [2 + 2 ^ 8 * n + 2 ^ 16 * slot 19, 0] = some ([.load 190 0 0 n], false) := by decide +kernel
    refine spec_mono (run_spec (Q := fun st => ∃ z : Nine, num z.val = beNat (bl (seg a.val 0 n)) ∧ st.m.val = put m.val 190 z.val) s.1.2.2.2 k.program (u _ s.1.2.2.2.2 n n72) fun o _ =>
      ⟨(Nat.zero_add n).symm ▸ k.in0, fun x ex => spec_mono (from_bytes_spec x (by simp [Slice.length, ex, seg]; omega)) fun z r => ⟨by simp, fun m' e => ⟨z, by rw [r, ex]; rfl, e⟩⟩⟩) ?_
    rintro ⟨_, y, _⟩ ⟨st, ⟨z, v, e⟩, -, -, ym⟩
    obtain rfl : y = st.m := ym rfl
    have lz : z.val.length = 9 := z.property
    have b : 190 + z.val.length ≤ m.val.length := by rw [mem_length]; omega
    refine ⟨?_, fun c hc => ?_⟩
    · have := seg_written b
      rw [lz] at this
      rw [slotOf, number9, words_seg (by rw [mem_length]; decide), e, show slot 19 = 190 from rfl, this, bl, ← List.map_take]; exact v
    · simp only [digestRun, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, slot] at hc
      rw [e, put_off b (by rcases hc.2 with h | h <;> have := of_decide_eq_true h <;> omega)]

end NistP.Small.Aeneas.Port
