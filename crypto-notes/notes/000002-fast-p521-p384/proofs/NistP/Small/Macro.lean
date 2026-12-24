import NistP.Small.Check.Macro
import NistP.Small.Api
/-! # Runs as single calls: what a run computes (statement), and the soundness of Check/Macro.lean -/
namespace NistP.Small
variable [rt : Routines]
open Isa (W Calls Fn Stmt)
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p}

def Bad (D : Dump) (b : List ℕ) : Prop := b.length = D.form.size ∧ ¬ (0 < bigEndian b ∧ bigEndian b < D.constant 4)

/-- Out of range, as run i reads it -/
def Spoilt (D : Dump) (i : ℕ) (b : List ℕ) : Prop := if i = 21 ∨ i = 22 then Bad8 D b else Bad D b

/-- For inputs ι that the words x hold, the words y hold what the tree of run i gives; and strings out of range are refused. -/
def Computes (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (i : ℕ) (x y : List W) : Prop :=
  ∀ ι, (∀ g ∈ D.givenOf i, g.Holds X ι x) →
    (∀ r, (∀ ι', (∀ h < rawBase, ι' h = ι h) → (treeOf D.consts i (real C.p (ideal C R) ι')).Holds (ideal C R) r) → Shows X y (D.wantOf i) r) ∧
    ∀ h ∈ refusable i, Spoilt D i (ι h) → Shows X y (D.refusing i) ([1] :: .replicate ((D.refusing i).length - 1) [0])

omit rt in
theorem tree_natural (K : Consts) (i : ℕ) : Expected.Natural (treeOf K i) := fun H => by
  unfold treeOf
  split
  · exact natural K i H
  · simp [RTree.map, fine_map H, f_map H, all_map H, H.call, H.inp, Function.comp_def]

variable {ι : ℕ → List ℕ} {ρ : ℕ → ZMod C.p} {σ : ℕ → W} {A : Atoms} {base : ℕ → ℕ}
local notation "I" => ideal C R

def Side.Holds (D : Dump) (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) : Side → Prop
  | .bad d => Bad D (d.eval (ideal C R) ι ρ)
  | .bad8 d => Bad8 D (d.eval (ideal C R) ι ρ)
  | .stops s a b => s.eval (ideal C R) ι ρ ≠ [0] ∧ (a.eval (ideal C R) ι ρ).length = D.form.size ∧ (b.eval (ideal C R) ι ρ).length = D.form.size

/-- The values of the inputs. -/
noncomputable def inputsOf (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (l : List (ℕ × Value)) (h : ℕ) : List ℕ := ((l.lookup h).map fun v => (valueOf (ideal C R) ι ρ v).2).getD []

omit rt in
theorem spelt_fields (l : List ℕ) : ∀ (n w k), (l.drop k).take n = bytesOf w n → Fields w ((List.range n).map fun j => (8, (l.map ([·])).getD (k + j) []))
  | 0, _, _, _ => trivial
  | n + 1, w, k, h => by
    have lt : k < l.length := by_contra fun c => by simp [List.drop_eq_nil_of_le (not_lt.1 c), bytesOf] at h
    rw [List.drop_eq_getElem_cons lt, List.take_succ_cons, bytesOf, List.cons.injEq] at h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact ⟨by simp [lt, h.1], by simpa only [Function.comp_def, Nat.succ_eq_add_one, add_assoc, add_comm 1] using spelt_fields l n (w / 2 ^ 8) (k + 1) h.2⟩

theorem has_holds (Rw : ∀ i, ι (base i) = [(σ i).toNat]) {s : Net} (ok : s.Ok X I ι ρ σ) {x : Nodes} {y} (V : Sees σ x y) {l} {g : Given} (h : g.has s X.le base x l = true) :
    g.Holds X (inputsOf R ι ρ l) y := by
  cases g with
  | elem c pos k =>
    simp only [Given.has, Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨q, e, lk⟩ := h
    have := (ok.arg basic Rw V (a := .elem c pos) (v := .inl q) (by simp [Net.arg, e])).1
    simpa [Given.Holds, inputsOf, lk, valueOf] using this
  | data k pos j =>
    simp only [Given.has, Option.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, e, lk⟩ := h
    have := ok.arg basic Rw V (a := .data k pos) (v := .inr d) (by simp [Net.arg, e])
    simpa [Given.Holds, inputsOf, lk, valueOf, Arg.Holds] using this
  | num c pos n =>
    simp only [Given.has, beq_iff_eq] at h
    have := (ok.arg basic Rw V (a := .elem c pos) (v := .inl (constPoly n)) (by simp [Net.arg, h])).1
    rwa [show (valueOf I ι ρ (.inl (constPoly n))).1 = n by simp only [valueOf, constPoly]; split <;> simp [Poly.eval, Mono.eval, *]] at this
  | bytes pos k first count =>
    simp only [Given.has] at h
    split at h
    case h_2 => cases h
    rename_i d lk
    rcases Bool.or_eq_true_iff.1 h with h | h; swap
    · split at h <;> [skip; cases h]
      rename_i t e _
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have := (ok.cover basic Rw (x pos) 0 (8 * count)).1
      rw [h.2] at this
      rw [h.1] at lk
      simp only [Given.Holds, V pos, inputsOf, lk, valueOf, Option.map_some, Option.getD_some]
      simp only [behind, evalFields, List.map_map, Function.comp_def, pow_zero, Nat.div_one] at this
      convert this using 3 with j
      simp only [tagged, DT.eval, DT.evals_list, List.map_cons, List.map_nil, (basic (C := C) (R := R)).table, List.getD_cons_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append]
      cases first + j <;> simp [DT.eval, DT.evals_list, (basic (C := C) (R := R)).items]
    rcases Bool.or_eq_true_iff.1 h with h | h; swap
    · split at h <;> [skip; cases h]
      rename_i v e
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have z : d.eval I ι ρ = DT.nums d := by
        rw [h.1, ← h.1]; conv_lhs => rw [h.1]
        simp only [spelt, DT.eval, DT.evals_list, List.map_map, Function.comp_def, (basic (C := C) (R := R)).table, List.getD_cons_zero]
        generalize DT.nums d = L; induction L <;> simp [*]
      simp only [Given.Holds, V pos, e, inputsOf, lk, valueOf, Option.map_some, Option.getD_some, z]
      exact spelt_fields _ _ _ _ h.2
    have := (ok.cover basic Rw (x pos) 0 (8 * count)).1
    rw [beq_iff_eq.1 h] at this
    simp only [Given.Holds, V pos]
    simpa [inputsOf, lk, valueOf, evalFields, items, Function.comp_def, DT.eval, DT.list, DT.evals, (basic (C := C) (R := R)).items] using this

/-- What is known of a value is true of it. -/
def Knows (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (x : (Option DT × Option (Option Poly)) × List ℕ) : Prop :=
  (∀ d, x.1.1 = some d → d.eval (ideal C R) ι ρ = x.2) ∧ ∀ q, x.1.2 = some (some q) → x.2 = [(q.eval ρ).val]

theorem both_sides (H : Agrees I ι ρ A) (l : List (ℕ × Value)) {ι' : ℕ → List ℕ} (same : ∀ h v, l.lookup h = some v → ι' h = (valueOf I ι ρ v).2) {E : Expected} (N : E.Natural) :
    ∃ T : RTree {x // Knows R ι ρ x}, T.map (·.1.1) = E (onInputs A l) ∧ T.map (·.1.2) = E (real C.p I ι') := by
  let P := Trace.pairs H (basic (C := C) (R := R)).toBasic
  let U : Sig (Both ρ) {x // Knows R ι ρ x} :=
    { P.toOps with
      cast := fun d => ⟨((onInputs A l).cast d.1.1, (d.1.2.headD 0 : ℕ)), fun q e => by
        obtain ⟨⟨⟨a, b⟩, v⟩, k⟩ := d
        cases b with
        | none => exact (P.cast ⟨(a, v), k.1⟩).2 q e
        | some b => obtain rfl : b = some q := e; have : v = _ := k.2 q rfl; show _ = ((v.headD 0 : ℕ) : ZMod C.p); simp [this]⟩
      get := fun a => ⟨((onInputs A l).get a.1.1, [a.1.2.val]), (P.get a).2, fun q e => by rw [a.2 q (Option.some.inj e)]⟩
      num := fun n => ⟨((some (.num n), none), [n]), (P.num n).2, nofun⟩
      call := fun f j x => ⟨((onInputs A l).call f j (x.map (·.1.1)), ((ideal C R).fn f (x.map (·.1.2))).getD j []),
        fun d e => by
          have := (P.call f j (x.map fun y => ⟨(y.1.1.1, y.1.2), y.2.1⟩)).2 d (by simpa [P, Trace.pairs, onInputs, lift, Function.comp_def] using e)
          simpa [P, Trace.pairs, Function.comp_def] using this,
        fun q e => by
          simp only [onInputs, lift] at e
          split at e
          · rename_i c
            obtain ⟨rfl, rfl, c⟩ := c
            obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (show x.length = 1 by simpa using c)
            simp [show y.1.2 = _ from y.2.2 q (by simpa using e), (basic (C := C) (R := R)).set]
          · cases e⟩
      inp := fun h => ⟨((onInputs A l).inp h, ι' h), by
        simp only [Knows, onInputs]
        cases e : l.lookup h with
        | none => simp
        | some v =>
          rw [same h v e]
          cases v with
          | inl q => exact ⟨fun d e => getOf_eval H e, by rintro _ ⟨⟩; rfl⟩
          | inr d => exact ⟨by rintro _ ⟨⟩; rfl, nofun⟩⟩ }
  exact ⟨E U, N (S := U) (T := onInputs A l) (f := (·.1.1)) ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    N (S := U) (T := real C.p I ι') (f := (·.1.2)) ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-- The group holds the value. -/
def Held (X : Format C.p) (R : C.S) (ι : ℕ → List ℕ) (ρ : ℕ → ZMod C.p) (y : List W) (a : Arg × Value) : Prop := ∃ v, a.1.Holds X y v ∧ v.2 = (valueOf (ideal C R) ι ρ a.2).2

theorem adjoining_fields {y : List W} {pos} {w : DT} (hw : w.eval I ι ρ = [(y.getD pos 0).toNat]) : ∀ (l : List (Arg × Value)) (lo), (∀ a ∈ l, Held X R ι ρ y a) →
    Fields ((y.getD pos 0).toNat / 2 ^ lo) (evalFields I ι ρ (adjoining w pos lo l)) := by
  intro l lo
  fun_induction adjoining w pos lo l with
  | case1 lo p k len d r c ih =>
    intro h
    obtain ⟨rfl, rfl⟩ := c
    obtain ⟨v, a, b⟩ := h _ (.head _)
    refine ⟨b.symm.trans a, ?_⟩
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact ih fun a ha => h a (.tail _ ha)
  | case2 lo p k len d r _ c ih =>
    intro h
    obtain ⟨rfl, rfl⟩ := c
    obtain ⟨v, a, b⟩ := h _ (.head _)
    refine ⟨by simp only [DT.eval, DT.evals_list, List.map, hw]; rfl, ?_, ?_⟩
    · rw [Nat.div_div_eq_div_mul, ← pow_add]; exact b.symm.trans a
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add, ← add_assoc]
      exact ih fun a ha => h a (.tail _ ha)
  | _ => intro _; trivial

theorem factsOf_hold (Rw : ∀ i, ι (base i) = [(σ i).toNat]) {y : Nodes} {z} (V : Sees σ y z) : ∀ (l : List (Arg × Value)), (∀ a ∈ l, Held X R ι ρ z a) → ∀ f ∈ factsOf base y l, f.Holds X I ι ρ σ
  | [], _ => nofun
  | a :: r, h => by
    refine List.forall_mem_append.2 ⟨?_, factsOf_hold Rw V r fun a ha => h a (.tail _ ha)⟩
    obtain ⟨v, h1, h2⟩ := h a (.head _)
    split
    · refine List.forall_mem_singleton.2 ?_
      have : v.1 = _ := ZMod.val_injective _ (List.singleton_inj.1 (h1.2.symm.trans h2))
      simpa only [Fact.Holds, ← this, ← words_pick V] using h1.1
    · refine List.forall_mem_singleton.2 ?_
      simp only [Arg.Holds, words_pick V, h2, valueOf] at h1
      simp only [Fact.Holds]
      split
      · rename_i z; subst z; simpa [Format.has, number_trim] using h1
      · exact h1
    · refine List.forall_mem_singleton.2 ?_
      simpa only [Fact.Holds, ← V _, pow_zero, Nat.div_one] using adjoining_fields (by rw [raw_eval Rw, V]) _ 0 h
    · exact nofun

theorem held_of {y : List W} : ∀ {w : List Arg} {vs : List Value}, Shows X y w (vs.map fun v => (valueOf I ι ρ v).2) → ∀ a ∈ w.zip vs, Held X R ι ρ y a
  | [], _, _ | _ :: _, [], _ => by simp
  | a :: w, v :: vs, ⟨_, .cons h t, e⟩ => by
    simp only [List.map_cons, List.cons.injEq] at e
    exact List.forall_mem_cons.2 ⟨⟨_, h, e.1⟩, held_of ⟨_, t, e.2⟩⟩

theorem settled_all : ∀ {w : List Arg} {v : List {x // Knows R ι ρ x}} {z}, v.length = w.length → each settled (w.zip (v.map (·.1.1))) = some z →
    ∃ vs : List Value, z = w.zip vs ∧ vs.map (fun v => (valueOf I ι ρ v).2) = v.map (·.1.2)
  | [], [], _, _, e => by cases e; exact ⟨[], rfl, rfl⟩
  | a :: w, x :: v, _, l, e => by
    simp only [List.map_cons, List.zip_cons_cons, each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, h, t, h', rfl⟩ := e
    obtain ⟨vs, rfl, e⟩ := settled_all (by simpa using l) h'
    obtain ⟨⟨⟨d, q⟩, r⟩, k⟩ := x
    suffices ∃ u, b = (a, u) ∧ (valueOf I ι ρ u).2 = r by obtain ⟨u, rfl, z⟩ := this; exact ⟨u :: vs, rfl, by simp [z, e]⟩
    unfold settled at h
    split at h
    · rename_i z; cases z; cases h; exact ⟨_, rfl, (k.2 _ rfl).symm⟩
    · cases h
    · rename_i z; cases z
      obtain ⟨d, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨_, rfl, k.1 _ rfl⟩

theorem needs_all {n : Needs {x // Knows R ι ρ x}} {z} (e : needsOf (n.map fun x => (x.1, x.2.map (·.1.1))) = some z) (M : Met I ι ρ z) :
    ∀ x ∈ n.map fun x => (x.1, x.2.map (·.1.2)), (ideal C R).pre x.1 x.2 := by
  have all := List.forall₂_map_left_iff.1 (each_some e)
  clear e
  induction all with
  | nil => nofun
  | @cons a b _ _ h _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih fun x hx => M x (.tail _ hx)⟩
    replace h := Option.map_eq_some_iff.1 h
    obtain ⟨ds, h, rfl⟩ := h
    have := M _ (.head _)
    suffices e : ds.map (·.eval I ι ρ) = a.2.map (·.1.2) by rw [e] at this; exact this
    have k := List.forall₂_map_left_iff.1 (each_some (l := a.2.map (·.1.1)) h)
    clear this h M ih
    generalize a.2 = u at k
    induction k with
    | nil => rfl
    | cons h _ ih => simp [ih, Subtype.property (p := Knows R ι ρ) _ |>.1 _ h]

theorem load_big {K : Consts} {h} (l : (ι h).length = K.size) : Expect.load (real C.p I ι) K h = [bigEndian (ι h)] :=
  (loaded_eval (R := R) (ρ := fun _ => 0) l).symm ▸ by simp [Expect.load, f, loaded, real, DT.eval, DT.evals_list, Function.comp_def]

theorem call_sound (H : Agrees I ι ρ A) (Rw : ∀ i, ι (base i) = [(σ i).toNat]) {s : Net} (ok : s.Ok X I ι ρ σ) {x y : Nodes} {x' y'} (U : Sees σ x x') (V : Sees σ y y') {i mode u l}
    (e : s.callAt A D X.le base x y i mode l = some u) (c : Computes C D R X i x' y')
    (M : Met I ι ρ u.1) (S : ∀ a ∈ u.2.2, a.Holds D R ι ρ) : ∀ f ∈ u.2.1, f.Holds X I ι ρ σ := by
  simp only [Net.callAt, Option.bind_eq_bind, Option.bind_eq_some_iff, _root_.guard] at e
  obtain ⟨_, g, e⟩ := e
  split at g
  case isFalse => cases g
  clear g; rename_i g
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at g
  obtain ⟨c1, c2⟩ := c (inputsOf R ι ρ l) fun a ha => has_holds Rw ok U (g.1 a ha)
  have two {ι'} (same : ∀ h < rawBase, ι' h = inputsOf R ι ρ l h) := both_sides H l (ι' := ι') (fun h v e => by
    rw [same h (g.2 (h, v) (by obtain ⟨a, b, e, -⟩ := List.lookup_eq_some_iff.1 e; simp [e])), inputsOf, e]; rfl) (tree_natural D.consts i)
  split at e
  · rename_i n v et
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨_, len, ns, en, z, ez, rfl⟩ := e
    split at len
    case isFalse => cases len
    clear len; rename_i len
    have key {ι'} (same : ∀ h < rawBase, ι' h = inputsOf R ι ρ l h) : ∃ vs : List Value, z = (D.wantOf i).zip vs ∧ vs.length = (D.wantOf i).length ∧
        (treeOf D.consts i (real C.p I ι')).Holds I (vs.map fun v => (valueOf I ι ρ v).2) := by
      obtain ⟨T, t1, t2⟩ := two same
      rw [et] at t1
      rcases T with ⟨n', v'⟩ | _ | _ <;> cases t1
      obtain ⟨vs, a, b⟩ := settled_all (by simpa using len) ez
      exact ⟨vs, a, by simpa [← beq_iff_eq.1 len] using congrArg List.length b, t2 ▸ ⟨needs_all en M, b.symm⟩⟩
    obtain ⟨vs, rfl, lv, -⟩ := key fun _ _ => rfl
    refine factsOf_hold Rw V _ (held_of (c1 _ fun ι' same => ?_))
    obtain ⟨vs', a, lv', b⟩ := key same
    rwa [show vs = vs' by rw [← List.map_snd_zip (l₁ := D.wantOf i) lv.le, a, List.map_snd_zip lv'.le]]
  · rename_i h
    split at e
    case h_2 => cases e
    rename_i d lk
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨_, hh, rfl⟩ := e
    split at hh
    case isFalse => cases hh
    clear hh; rename_i hh
    have := c2 h hh.1 (by have := S _ (.head _); unfold spoilt at this; unfold Spoilt; split <;> simpa [inputsOf, lk, valueOf, Side.Holds, *] using this)
    rw [Dump.refusing, if_neg hh.2] at this
    exact factsOf_hold Rw V _ (held_of (by simpa [valueOf, DT.eval] using this))
  · rename_i n st q v et
    split at e
    case h_2 => cases e
    rename_i a la
    split at e
    case h_2 => cases e
    rename_i b lb
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨_, hh, rfl⟩ := e
    split at hh
    case isFalse => cases hh
    clear hh; rename_i hh
    subst hh
    obtain ⟨s0, s1, s2⟩ := S _ (.head _)
    obtain ⟨T, t1, t2⟩ := two fun _ _ => rfl
    rw [et] at t1
    rcases T with ⟨n', _ | ⟨w, v'⟩⟩ | _ | _ <;> simp only [RTree.map, List.map_cons, List.map_nil, RTree.ret.injEq, List.cons.injEq, reduceCtorEq, and_false] at t1
    have i0 : inputsOf R ι ρ l 0 = a.eval I ι ρ := by simp [inputsOf, la, valueOf]
    have i1 : inputsOf R ι ρ l 1 = b.eval I ι ρ := by simp [inputsOf, lb, valueOf]
    have ev := w.2.1 st (by rw [t1.2.1])
    simp only [treeOf, program, scalars, RTree.map, List.map_cons, RTree.ret.injEq, List.cons.injEq, show 3 < 100 by decide, if_true] at t2
    rw [t2.2.1, load_big (K := D.consts) (i0 ▸ s1), load_big (K := D.consts) (i1 ▸ s2), all_real, check_real, check_real, status_real] at ev
    have o : ones ≠ 0 := by decide
    have bad : ∃ h ∈ refusable 3, Bad D (inputsOf R ι ρ l h) := by
      by_contra z
      have in' (h) (m : h ∈ refusable 3) (s) : 0 < bigEndian (inputsOf R ι ρ l h) ∧ bigEndian (inputsOf R ι ρ l h) < D.consts.n := by_contra fun c => z ⟨h, m, s, c⟩
      rw [if_pos (in' 1 (by decide) (i1 ▸ s2)), if_pos (in' 0 (by decide) (i0 ▸ s1)), if_neg o] at ev
      exact s0 ev
    obtain ⟨h, hh, bad⟩ := bad
    refine factsOf_hold Rw V _ (held_of (w := [.data 0 [0]]) (vs := [.inr st]) ?_)
    have one : st.eval I ι ρ = [1] := by rw [ev] at s0 ⊢; split at s0 <;> simp_all
    simpa [valueOf, one, Dump.refusing] using c2 h hh bad
  · cases e

theorem Computes.cut {i x y k} (c : Computes C D R X i x y) (l : y.length = k) : Computes C D R X i x ((List.range k).map (y.getD · 0)) := by
  rwa [show (List.range k).map (y.getD · 0) = y from List.ext_getElem (by simp [l]) fun i h1 h2 => by simp [h2]]

/-- The sign of N may be applied after the table lookup. -/
theorem points_apart {K : Consts} (z : K.apart = false) (b : Bool) {l} (h : ∀ x ∈ found (real C.p I ι) K l, (ideal C R).pre x.1 x.2) :
    points (real C.p I ι) { K with apart := b } l = points (real C.p I ι) K l ∧ ∀ x ∈ found (real C.p I ι) { K with apart := b } l, (ideal C R).pre x.1 x.2 := by
  cases b
  · rw [show { K with apart := false } = K by rw [← z]]; exact ⟨rfl, h⟩
  simp only [found, z, List.forall_mem_flatMap, List.forall_mem_cons, if_true, Bool.false_eq_true, if_false] at h ⊢
  have one (x) (m : x ∈ l) : ∃ d, x.2 = [d] := by
    have := (h x m).1
    rcases e : x.2 with _ | ⟨d, _ | _⟩ <;> simp [e, ideal, asks] at this ⊢
  refine ⟨List.map_congr_left fun x m => ?_, fun x m => by obtain ⟨d, e⟩ := one x m; have := h x m; rw [e] at this ⊢; exact this⟩
  obtain ⟨d, e⟩ := one x m
  simp only [z, e, if_true, Bool.false_eq_true, if_false, f, real, ideal, gives, List.getD_cons_zero, List.headD_cons, ZMod.natCast_val, ZMod.cast_id', id]
  split
  · rw [Nat.cast_sub C.p_prime.one_le]; simp
  · simp

theorem sum_apart {K : Consts} (z : K.apart = false) (b : Bool) {i k} (h : ∀ x ∈ looked (real C.p I ι) K i k, (ideal C R).pre x.1 x.2) :
    points (real C.p I ι) { K with apart := b } (picks (real C.p I ι) K i (signs (real C.p I ι) K i k)) = points (real C.p I ι) K (picks (real C.p I ι) K i (signs (real C.p I ι) K i k)) ∧
      Expect.sum (real C.p I ι) { K with apart := b } i k = Expect.sum (real C.p I ι) K i k ∧ ∀ x ∈ looked (real C.p I ι) { K with apart := b } i k, (ideal C R).pre x.1 x.2 := by
  have p := (points_apart z b h).1
  simp only [points, List.map_append] at p
  obtain ⟨p1, p2⟩ := List.append_inj p (by simp)
  exact ⟨p1, congrArg₂ (fun s t => let r := if i = 2 ∧ K.windows ≠ 0 then (real C.p I ι).ladder t (pair (real C.p I ι) 24).1 else if (K.shape i).join = 1 then (real C.p I ι).topSum (K.shape i).columns t else if (K.shape i).join ≠ 0 then (real C.p I ι).twoSums (K.shape i).columns t else (real C.p I ι).rowsSum (K.shape i).columns (if i = 2 then pair (real C.p I ι) 26 else head (real C.p I ι) s) t
    if i = 2 then (r.1, (real C.p I ι).raise r.2 (pair (real C.p I ι) 24)) else if i = 3 then (r.1, (real C.p I ι).raise r.2 (factor (real C.p I ι))) else r) p2 p1, (points_apart z b h).2⟩

theorem eight_apart {K : Consts} (z : K.apart = false) (b : Bool) {j y} (h : ∀ x ∈ needs8 (real C.p I ι) K j y, (ideal C R).pre x.1 x.2) :
    sums8 (real C.p I ι) { K with apart := b } j = sums8 (real C.p I ι) K j ∧ ∀ x ∈ needs8 (real C.p I ι) { K with apart := b } j y, (ideal C R).pre x.1 x.2 := by
  simp only [needs8, List.forall_mem_append, List.forall_mem_flatMap] at h ⊢
  have one (i) (hi : i ∈ eight) := sum_apart z b fun x m => h.2 i hi x (.tail _ m)
  have e : sums8 (real C.p I ι) { K with apart := b } j = sums8 (real C.p I ι) K j := List.map_congr_left fun i hi => (one i hi).2.1
  refine ⟨e, h.1, fun i hi => List.forall_mem_cons.2 ⟨h.2 i hi _ (.head _), (one i hi).2.2⟩⟩

theorem keys8_apart {K : Consts} (z : K.apart = false) (b : Bool) {r} (h : (keys8 (real C.p I ι) K).Holds I r) : (keys8 (real C.p I ι) { K with apart := b }).Holds I r := by
  obtain ⟨e, n⟩ := eight_apart z b fun x m => h.1 x (List.mem_append_right _ m)
  simp only [keys8, RTree.Holds, List.forall_mem_append, e] at h n ⊢
  exact ⟨⟨h.1.1, n⟩, h.2⟩

theorem signs8_apart {K : Consts} (z : K.apart = false) (b : Bool) {r} (h : (signs8 (real C.p I ι) K).Holds I r) : (signs8 (real C.p I ι) { K with apart := b }).Holds I r := by
  obtain ⟨e, n⟩ := eight_apart z b fun x m => h.1 x (List.mem_append_left _ (List.mem_append_right _ m))
  have p : ∀ i, product (real C.p I ι) { K with apart := b } i = product (real C.p I ι) K i := fun i => by induction i <;> simp only [product, *] <;> rfl
  have t : ∀ i, rest (real C.p I ι) { K with apart := b } i = rest (real C.p I ι) K i := fun i => by induction i <;> simp only [rest, halfInverse, allNonces, *] <;> rfl
  unfold signs8 signing signNeeds at h ⊢
  simp only [RTree.Holds, List.forall_mem_append, s8, b8, a8, halfInverse, allNonces, e, p, t] at h n ⊢
  exact ⟨⟨⟨h.1.1.1, n⟩, h.1.2⟩, h.2⟩

theorem program_apart {K : Consts} (z : K.apart = false) (b : Bool) {i r} (h : (program (real C.p I ι) K i).Holds I r) : (program (real C.p I ι) { K with apart := b } i).Holds I r := by
  have parts {j k y} (h : ∀ x ∈ multipleNeeds (real C.p I ι) K j k y, (ideal C R).pre x.1 x.2) :
      Expect.multiple (real C.p I ι) { K with apart := b } j k y = Expect.multiple (real C.p I ι) K j k y ∧
      (∀ ok, Expect.guard (real C.p I ι) { K with apart := b } ok j k y = Expect.guard (real C.p I ι) K ok j k y) ∧
      ∀ x ∈ multipleNeeds (real C.p I ι) { K with apart := b } j k y, (ideal C R).pre x.1 x.2 := by
    obtain ⟨-, s, t⟩ := sum_apart z b fun x m => h x (List.mem_append_right _ m)
    simp only [Expect.multiple, Expect.guard, multipleNeeds, under, s, List.forall_mem_append] at h ⊢
    exact ⟨rfl, fun _ => trivial, h.1, t⟩
  have once (h : (onceKey (real C.p I ι) K).Holds I r) : (onceKey (real C.p I ι) { K with apart := b }).Holds I r := by
    obtain ⟨-, s, t⟩ := sum_apart z b fun x m => h.1 x (List.mem_append_right _ m)
    simp only [onceKey, RTree.Holds, List.forall_mem_append, s] at h ⊢
    exact ⟨⟨h.1.1, t⟩, h.2⟩
  have both (h : (bothSum (real C.p I ι) K).Holds I r) : (bothSum (real C.p I ι) { K with apart := b }).Holds I r := by
    obtain ⟨s, -, t⟩ := sum_apart z b fun x m => h.1 x (List.mem_append_right _ m)
    refine ⟨List.forall_mem_append.2 ⟨fun x m => h.1 x (List.mem_append_left _ m), t⟩, Eq.trans ?_ h.2⟩
    rw [← s]; rfl
  have chained (h : (byMethod (real C.p I ι) K).Holds I r) : (byMethod (real C.p I ι) { K with apart := b }).Holds I r := by
    obtain ⟨p, t⟩ := points_apart z b fun x m => h.1 x (List.mem_append_right _ m)
    simp only [points, List.map_append] at p
    obtain ⟨p1, p2⟩ := List.append_inj p (by simp)
    have e := congrArg₂ (fun s e => (real C.p I ι).windowSum K.chain (K.chain.columns K.bits) s (pair (real C.p I ι) 24) ((real C.p I ι).nth e 0).2 ((real C.p I ι).nth e 1).2) p1 p2
    generalize hk : wmul (real C.p I ι) K _ _ = k at e t
    replace e : windowed (real C.p I ι) { K with apart := b } k = windowed (real C.p I ι) K k := e
    simp only [byMethod, RTree.Holds, List.forall_mem_append, show ∀ x y, wmul (real C.p I ι) { K with apart := b } x y = wmul (real C.p I ι) K x y from fun _ _ => rfl,
      show ∀ x, Expect.load (real C.p I ι) { K with apart := b } x = Expect.load (real C.p I ι) K x from fun _ => rfl, hk, e] at h ⊢
    exact ⟨⟨h.1.1, t⟩, h.2⟩
  have hs (h : (halvesSum (real C.p I ι) K).Holds I r) : (halvesSum (real C.p I ι) { K with apart := b }).Holds I r := by
    obtain ⟨s, t⟩ := points_apart z b fun x m => h.1 x (List.mem_append_right _ m)
    refine ⟨List.forall_mem_append.2 ⟨fun x m => h.1 x (List.mem_append_left _ m), t⟩, Eq.trans ?_ h.2⟩
    rw [← s]; rfl
  have k8 := keys8_apart (C := C) (R := R) (ι := ι) z b (r := r)
  have s8 := signs8_apart (C := C) (R := R) (ι := ι) z b (r := r)
  generalize real C.p I ι = S at parts once both chained hs k8 s8 h ⊢
  have l (x) : Expect.load S { K with apart := b } x = Expect.load S K x := rfl
  have w (x y) : wmul S { K with apart := b } x y = wmul S K x y := rfl
  have c (x y) : Expect.check S { K with apart := b } x y = Expect.check S K x y := rfl
  have d (x) : reduce S { K with apart := b } x = reduce S K x := rfl
  have y (x y) : Expect.bytes S { K with apart := b } x y = Expect.bytes S K x y := rfl
  have tm {j y'} (h : (times S K j y').Holds I r) : (times S { K with apart := b } j y').Holds I r := by
    obtain ⟨m, g, n⟩ := parts fun x m => h.1 x (List.mem_append_right _ m)
    simp only [times, RTree.Holds, List.forall_mem_append, l, w, c, y, m, g] at h ⊢
    exact ⟨⟨h.1.1, n⟩, h.2⟩
  unfold program at h ⊢
  split at h
  · split at h <;> rename_i q <;> [(rw [if_pos q]; exact h); (rw [if_neg q]; exact tm h)]
  · split at h <;> rename_i q <;> [(rw [if_pos q]; exact h); rw [if_neg q]]
    split at h <;> rename_i q <;> [(rw [if_pos q]; exact tm h); (rw [if_neg q]; exact chained h)]
  · split at h <;> rename_i q <;> [(rw [if_pos q]; exact h); rw [if_neg q]]
    obtain ⟨m, g, n⟩ := parts fun x m => h.1 x (List.mem_append_right _ m)
    simp only [Expect.sign, RTree.Holds, List.forall_mem_append, l, w, c, d, y, m, g] at h ⊢
    exact ⟨⟨h.1.1, n⟩, h.2⟩
  iterate 3 exact h
  · exact once h
  iterate 4 exact h
  · exact tm h
  · exact h
  · exact both h
  iterate 4 exact h
  exact tm h; exact k8 h; exact s8 h
  all_goals first | exact hs h | exact h

/-- STATUS: a function on words that the checks accept computes its program, over units that mean their lanes. -/
theorem judged_computes {F : Calls} {i means f apart} (hi : i < 100) (c : D.judged i X.le means f apart = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X I (F.fn g) k (means g)) (x : List W) : Computes C D R X i x (f.eval F x) := by
  intro ι G
  simp only [Dump.judged, Bool.and_eq_true, List.all_eq_true] at c
  simp only [Dump.givenOf, Dump.wantOf, treeOf, if_pos hi] at G ⊢
  exact ⟨fun r h => netCheck_sound basic (natural _ i) free_asks c.1.1 M G fun ι' s => program_apart (K := D.consts) rfl apart (h ι' s),
    fun h hh bad => by
      by_cases q : i = 21 ∨ i = 22
      · rw [Spoilt, if_pos q] at bad
        rw [refusable, if_neg (by omega), if_neg (by omega)] at hh
        rw [Dump.refusing, if_neg (by omega)]; exact spurns_sound c.1.2 M hh G bad
      · rw [Spoilt, if_neg q] at bad
        have hh : h ∈ (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []) := by simpa only [refusable, inRows, (not_or.1 q).1, (not_or.1 q).2, if_false] using hh
        exact refuseCheck_sound (c.2 h hh) M G (by split_ifs at hh <;> simp at hh <;> unfold rawBase <;> omega) bad.1 bad.2⟩

/-- The same for the run that reads a digest. -/
theorem digest_computes {F : Calls} {n means f} (c : netCheck X.le means rawBase (Dump.bytesGiven 0 0 n) f [.data 0 [0], .data 0 (List.range' 1 9)] noNeed (treeOf D.consts (100 + n)) = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X I (F.fn g) k (means g)) (x : List W) : Computes C D R X (100 + n) x (f.eval F x) := by
  intro ι G
  have z : ¬ 100 + n < 100 := by omega
  simp only [Dump.givenOf, Dump.wantOf, if_neg z, Nat.add_sub_cancel_left] at G ⊢
  exact ⟨fun r h => netCheck_sound basic (tree_natural _ _) free_asks c M G h, by simp [refusable, show ¬ 100 + n < 2 by omega, show ¬ 100 + n < 4 by omega, show 100 + n ≠ 12 by omega, show 100 + n ≠ 20 by omega, show 100 + n ≠ 21 by omega, show 100 + n ≠ 22 by omega, inRows]⟩

variable {F : Calls} {means runs mode}

theorem withRuns_sound (H : Agrees I ι ρ A) (Rw : ∀ i, ι (base i) = [(σ i).toNat]) : ∀ {l : List Stmt} {i} {s t : Net × List Side},
    withRuns A.look A.back (some A) D X.le means runs mode base l i s = some t → Isa.Sat F σ i l →
    (∀ f args k, .app f args k ∈ l → Means X I (F.fn f) k (means f) ∧ ∀ j, runs f = some j → ∀ x, Computes C D R X j x (F.fn f x) ∧ (F.fn f x).length = k) →
    Met I ι ρ t.1.needs → (∀ a ∈ t.2, a.Holds D R ι ρ) → Met I ι ρ s.1.needs ∧ (∀ a ∈ s.2, a.Holds D R ι ρ) ∧ (s.1.Ok X I ι ρ σ → t.1.Ok X I ι ρ σ)
  | [], _, _, _, e, _, _, N, S => by cases e; exact ⟨N, S, id⟩
  | a :: l, i, s, t, e, T, M, N, S => by
    simp only [withRuns, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at e
    obtain ⟨u, e1, e2⟩ := e
    obtain ⟨k1, k2, k3⟩ := withRuns_sound H Rw e2 T.2 (fun f x k h => M f x k (.tail _ h)) N S
    have one (n : Met I ι ρ u.needs) := body_sound (X := X) basic Rw H (F := F) (means := means) (l := [a]) (i := i) (s := s.1) (t := u) (by simp [Net.body, e1]) ⟨T.1, trivial⟩
      (fun f x k h => (M f x k (by rw [List.mem_singleton.1 h]; exact .head _)).1) n
    split at k1
    · rename_i w ew
      simp only [ew] at k2 k3
      rw [needs_adds] at k1
      have b := one fun x hx => k1 x (List.mem_append_right _ hx)
      refine ⟨b.1, fun x hx => k2 x (List.mem_append_right _ hx), fun h => k3 (Net.Ok.adds (b.2 h) ?_)⟩
      split at ew
      case h_2 => cases ew
      rename_i g args k
      obtain ⟨j, ej, ew⟩ := Option.bind_eq_some_iff.1 ew
      obtain ⟨c, len⟩ := (M g args k (.head _)).2 j ej (args.map (·.eval σ))
      exact call_sound H Rw (b.2 h) (sees_nodesOf _) (sees_from T.1) ew (c.cut len) (fun x hx => k1 x (List.mem_append_left _ hx)) fun x hx => k2 x (List.mem_append_left _ hx)
    · rename_i ew
      simp only [ew] at k2 k3
      exact ⟨(one k1).1, k2, k3 ∘ (one k1).2⟩

theorem runsCheck_sound {first given f want sides x} {E : Expected} (N : E.Natural) (c : runsCheck first D X.le means runs mode given f want sides E = true)
    (M : ∀ g args k, .app g args k ∈ f.body → Means X I (F.fn g) k (means g) ∧ ∀ j, runs g = some j → ∀ x, Computes C D R X j x (F.fn g x) ∧ (F.fn g x).length = k)
    (G : ∀ g ∈ given, g.Holds X ι x) {r} (h : ∀ ι', (∀ i < rawBase, ι' i = ι i) → (E (real C.p I ι')).Holds I r)
    (S : ∀ ι' ρ vs a, (∀ i < rawBase, ι' i = ι i) → vs.map (·.eval I ι' ρ) = r → sides vs a → a.Holds D R ι' ρ) : Shows X (f.eval F x) want r := by
  obtain ⟨A, c⟩ := Isa.foundOk_elim c
  simp only [Bool.and_eq_true, Option.any_eq_true] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, T, e, sd, ft⟩ := c
  let ι' := extend rawBase ι (f.nodes F.fn x)
  have same : ∀ i < rawBase, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := C.p) I ι' _ c2
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at c1 sd
  have hold := fits_real basic.toBasic H N free_asks ft (h ι' same)
  simp only [netRuns, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨gs, eg, s, es, e⟩ := e
  split at e
  · cases e
  rename_i vs ev
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨ds, ed, rfl⟩ := e
  refine hold.2 ▸ ⟨_, ?_, (asData_eval H ed).symm⟩
  refine ((withRuns_sound H (extend_node ι _) es (f.nodes_sat F x c0) M (fun a ha => hold.1 _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.map (·.eval I ι' ρ))) ha))
    fun a ha => S ι' ρ ds a same hold.2 (sd a ha)).2.2 (Net.Ok.adds (fun i g hg => ?_) fun g hg => ?_)).args basic (extend_node ι _) (sees_nodesOf _) ev
  · cases hg
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have all := each_some eg
    have m : given[i]'(all.length_eq ▸ hi) ∈ given := List.getElem_mem _
    refine Given.fact_holds basic H (f.nodes_in F x) (c1 _ m).1 (all.get (i := i) (all.length_eq ▸ hi) hi) ?_
    have := G _ m
    have s := same _ (c1 _ m).2
    revert this s
    generalize given[i]'_ = g
    intro this s
    cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show ι' _ = ι _ from s) ▸ this

omit rt in
theorem refused_natural (K : Consts) (a n π) : Expected.Natural (Expect.refused · K a n π) := fun H => by
  simp only [Expect.refused, ← api_map K (lift_hom (cap_hom H)), ← along_map]
  cases along true _ π <;> simp [lower, RTree.map, Function.comp_def, fine_map H, H.num]

/-- STATUS: `api_sound` for functions that call runs of the machine, given that these compute their programs. -/
theorem runs_sound {R : ℕ} (good : D.Ok C R) {a n ok : ℕ} {d k h x y r s : Bytes} {given} {fn : List Bool → Fn} (ha : a < 6)
    (c : ∀ π ∈ paths (api unit D.consts a n), D.pathOk a n given X.le means runs π (fn π) = true)
    (M : ∀ π ∈ paths (api unit D.consts a n), ∀ g args k, .app g args k ∈ (fn π).body →
      Means X (ideal C R) (F.fn g) k (means g) ∧ ∀ j, runs g = some j → ∀ x, Computes C D R X j x (F.fn g x) ∧ (F.fn g x).length = k)
    {w : List W} (G : ∀ g ∈ given, g.Holds X ι w) (St : Strings C D.consts ι n d k h x y r s ok a) :
    ∃ π ∈ paths (api unit D.consts a n), ∃ ks out, Outcomes ks π ∧ Shows X (((fn π).eval F w).take π.length) (testsWant π.length) ks ∧
      Shows X (((fn π).eval F w).drop π.length) (resultWant (outBytes C.bytes a)) out ∧ Answer C d k h x y r s ok a out := by
  have o := good.of false
  let ι0 (i : ℕ) := if i < rawBase then ι i else [0]
  have cp (ι' : ℕ → List ℕ) (e : ∀ i < rawBase, ι' i = ι i) : cap (real C.p (ideal C R) ι') = real C.p (ideal C R) ι0 := by
    simp only [cap, real, ι0]; congr 1; funext i; split <;> simp [*]
  have ps (b) : paths (api (real C.p (ideal C R) ι0) D.consts a n b) = paths (api unit D.consts a n b) := by
    rw [← api_map _ (S := real C.p (ideal C R) ι0) (T := unit) (φ := fun _ => ()) (g := fun _ => ()) (by constructor <;> intros <;> first | rfl | constructor <;> intros <;> rfl), paths_map]
  have sz : D.consts.size = C.bytes := o.size
  simp only [Dump.pathOk, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, sz] at c
  have rest (π) : (restOf (fn π) π.length).eval F w = ((fn π).eval F w).drop π.length := by simp [restOf, Fn.eval, Fn.nodes, List.map_drop]
  have tests (π) (m : π ∈ paths (api unit D.consts a n)) {ks} (oc : Outcomes ks π) (t : (along false (api (real C.p (ideal C R) ι0) D.consts a n true) π).Holds (ideal C R) ks) :
      Shows X (((fn π).eval F w).take π.length) (testsWant π.length) ks := by
    obtain ⟨_, -, q⟩ := (c π m).1.1.2
    refine first_eval (List.all_eq_true.2 (c π m).1.1.1) w ▸ runsCheck_sound (expected_natural _ false a n π) q (fun g a k e => M π m g a k (List.mem_of_mem_take e)) G
      (fun ι' e => by simp only [expected, cp ι' e]; exact lower_real _ basic.toBasic _ _ _ _ _ _ _ t) fun ι' ρ vs sd e ev z => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at z
    obtain ⟨z, v, hv, tr, rfl⟩ := z
    obtain ⟨⟨er, lr⟩, es, ls⟩ := St.signature (by simpa using z)
    refine ⟨?_, by simp [DT.eval, e 5 (by decide), er, values, lr, ← sz, Dump.consts], by simp [DT.eval, e 6 (by decide), es, values, ls, ← sz, Dump.consts]⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    simp only [List.length_zip, lt_min_iff] at hi
    subst ev
    obtain ⟨u, a1, a2⟩ := oc.get (i := i) (by simpa using hi.1) hi.2
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zip] at a1 a2 tr ⊢
    rw [a1]; simpa using a2.2 tr
  have I0 : Strings C D.consts ι0 n d k h x y r s ok a := Strings.congr o (fun i hi => if_pos hi) St
  rcases api_real o (good.writable 2 (by decide)) ha I0 with ⟨out, t, q⟩ | ⟨t, q, bad⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    rw [ps] at m
    obtain ⟨_, -, z⟩ := (c π m).1.2
    exact ⟨π, m, ks, out, oc, tests π m oc ((early_along _ a n).2 π ▸ t1), rest π ▸ runsCheck_sound (expected_natural _ true a n π) z (M π m) G
      (fun ι' e => by simp only [expected, cp ι' e]; exact lower_real _ basic.toBasic _ _ _ _ _ _ _ t2) (by simp), q⟩
  · obtain ⟨π, m, ks, oc, t1, t2⟩ := holds_along t
    have all := opens_of ha (by omega) m t2
    rw [ps, (early_along _ a n).1] at m
    refine ⟨π, m, ks, _, oc, tests π m oc t1, rest π ▸ ?_, q⟩
    have rf := (c π m).2
    simp only [all, Bool.not_true, Bool.false_or, List.all_eq_true] at rf
    have go (j) (hj : j ∈ (if a < 2 ∨ a = 5 then [0] else if a = 2 then [0, 1] else [])) {b : Bytes} (e : ι j = values b) (l : b.length = C.bytes) (v : ¬ InRange C b) :
        Shows X ((restOf (fn π) π.length).eval F w) (resultWant (outBytes C.bytes a)) (refusal (outBytes C.bytes a)) :=
      runsCheck_sound (refused_natural _ a n π) (rf j hj) (M π m) G (fun ι' e => by
        have := lower_real D.consts (basic (C := C) (R := R)).toBasic _ _ _ _ _ _ _ t2
        simp only [Expect.refused, cp ι' e]
        split
        · rename_i z; rw [z] at this; exact ⟨List.forall_mem_append.2 ⟨fine_real, this.1⟩, by rw [sz]; rfl⟩
        · rename_i z
          revert this z
          cases along true (api (lift (real C.p (ideal C R) ι0)) D.consts a n true) π <;> simp [lower, RTree.Holds]) fun ι' ρ vs sd e' _ z => by
        obtain rfl := beq_iff_eq.1 z
        have lt : j < rawBase := by split_ifs at hj <;> simp at hj <;> unfold rawBase <;> omega
        simp only [Side.Holds, Bad, DT.eval, e' j lt, e, bigEndian_values]
        exact ⟨by rw [values, List.length_map, l]; exact sz.symm, (show D.constant 4 = C.n from o.n) ▸ v⟩
    rcases bad with ⟨z, v⟩ | ⟨rfl, v⟩
    · have := St.scalar (by simp; omega)
      exact go 0 (by split_ifs <;> simp; omega) this.1 this.2 v
    · exact go 1 (by simp) (St.nonce rfl).1 (St.nonce rfl).2 v

end NistP.Small
