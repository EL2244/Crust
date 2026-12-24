import NistP.GoSmall.Seam.Glue
import NistP.GoSmall.Trace.Link.Met
/-! # From a theorem on a text to a run on the memory of a call -/
namespace NistP.GoSmall.Seam
open Isa Words Trace Trace.Link Edge Edge.Sym

/-! ## Bytes -/

theorem At.plus_plus (a : At) (m n) : (a.plus m).plus n = a.plus (m + n) := by simp [At.plus, Nat.add_assoc]
theorem At.plus_zero (a : At) : a.plus 0 = a := rfl

theorem peek_lt (μ) : ∀ u a, peek μ a u < 256 ^ u
  | 0, _ => Nat.one_pos
  | u + 1, a => by have := peek_lt μ u (a.plus 1); have := ((μ a).getD 0).toNat_lt; rw [peek, Nat.pow_succ]; omega

theorem peek_congr {μ μ' : Bytes'} : ∀ {u} {a : At}, (∀ j < u, μ' (a.plus j) = μ (a.plus j)) → peek μ' a u = peek μ a u
  | 0, _, _ => rfl
  | u + 1, a, e => by
    rw [peek, peek, show μ' a = μ a from e 0 (by omega), peek_congr (μ := μ) (μ' := μ') (a := a.plus 1) fun j hj => by rw [At.plus_plus]; exact e _ (by omega)]

theorem peek_of {μ : Bytes'} : ∀ {u} {a : At} {x}, (∀ j < u, μ (a.plus j) = some (.ofNat (x >>> (8 * j)))) → peek μ a u = x % 256 ^ u
  | 0, _, _, _ => (Nat.mod_one _).symm
  | u + 1, a, x, e => by
    rw [peek, show μ a = _ from e 0 (by omega), peek_of (x := x / 256) fun j hj => by
      rw [At.plus_plus, e _ (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_add, Nat.pow_add]]
    simp only [Option.getD_some, Nat.mul_zero, Nat.shiftRight_zero, UInt8.toNat_ofNat']
    rw [show 256 ^ (u + 1) = 256 * 256 ^ u from Nat.pow_succ', Nat.mod_mul]

theorem peek_byte {μ : Bytes'} : ∀ {u} {a : At}, (∀ j < u, (μ (a.plus j)).isSome) → ∀ j < u, μ (a.plus j) = some (.ofNat (peek μ a u >>> (8 * j)))
  | u + 1, a, e, j, hj => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (e 0 (by omega))
    have lt := b.toNat_lt
    rw [peek, show μ a = some b from hb, Option.getD_some]
    cases j with
    | zero =>
      rw [hb]; congr 1
      exact UInt8.toNat_inj.1 (by simp only [Nat.mul_zero, Nat.shiftRight_zero, UInt8.toNat_ofNat']; omega)
    | succ j =>
      have := peek_byte (a := a.plus 1) (u := u) (fun j hj => by rw [At.plus_plus]; exact e _ (by omega)) j (by omega)
      rw [At.plus_plus, Nat.add_comm] at this
      rw [this, Nat.mul_succ, Nat.add_comm (8 * j), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 8, show (b.toNat + 256 * peek μ (a.plus 1) u) / 2 ^ 8 = peek μ (a.plus 1) u by omega]

theorem held_byte {m : Edge.Mem} {a : At} {x} : held m a = some x ↔ m.cell a.1 a.2 = .byte x := by
  unfold held; split <;> simp_all

theorem held_lt {m : Edge.Mem} {a : At} (h : (held m a).isSome) : a.1 < m.size := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 h
  have := held_byte.1 e
  by_contra c
  simp [Edge.Mem.cell, Array.getElem?_eq_none (Nat.le_of_not_lt c)] at this

theorem toNat_peek (μ a) {u} (h : u ≤ 8) : (BitVec.ofNat 64 (peek μ a u)).toNat = peek μ a u :=
  Nat.mod_eq_of_lt ((peek_lt ..).trans_le (Nat.pow_le_pow_right (by decide) h))

/-- n elements of u bytes. -/
def part (μ : Bytes') (a : At) (u n : ℕ) : List W := (List.range n).map fun t => .ofNat 64 (peek μ (a.plus (u * t)) u)

theorem words_part {m : Edge.Mem} {p : Ptr} {u n} (h8 : u ≤ 8) (s : ∀ o < u * n, (held m (At.plus (p.blk, p.off) o)).isSome) : Sym.Words m p u (part (held m) (p.blk, p.off) u n) := fun i w e => by
  simp only [part, List.getElem?_map, Option.map_eq_some_iff] at e
  obtain ⟨t, ht, rfl⟩ := e
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 ht
  simp only [List.length_range] at lt
  rw [List.getElem_range, toNat_peek _ _ h8]
  refine ⟨peek_lt .., fun j hj => held_byte (a := (p.blk, p.off + u * i + j)).1 ?_⟩
  exact peek_byte (a := At.plus (p.blk, p.off) (u * i)) (fun j hj => by
    rw [At.plus_plus]; exact s _ (by have := Nat.mul_le_mul_left u (Nat.succ_le_of_lt lt); rw [Nat.mul_succ] at this; omega)) j hj

theorem part_words {m : Edge.Mem} {p : Ptr} {u l} (w : Sym.Words m p u l) : part (held m) (p.blk, p.off) u l.length = l :=
  List.ext_getElem (by simp [part]) fun i _ hi => by
    have := w i _ (List.getElem?_eq_getElem hi)
    simp only [part, List.getElem_map, List.getElem_range]
    rw [peek_of (x := l[i].toNat) fun j hj => held_byte.2 (this.2 j hj), Nat.mod_eq_of_lt this.1]
    simp

theorem apart_run {a b : At} {n k} (n0 : 0 < n) (h : ∀ t < k, Apart a n (b.plus (8 * t)) 8) (k0 : 0 < k) : Apart a n b (8 * k) := by
  by_contra c
  simp only [Apart, not_or, not_not, not_le] at c
  have := h (min ((a.2 - b.2) / 8) (k - 1)) (by omega)
  simp only [Apart, At.plus] at this
  omega

/-! ## Calls -/

/-- `ActsOn` and `ActsWith` in one. -/
def Acting (P : Edge.Program) (X : Outside) (u : Sym.Sum) (Q : List W → Prop) (R : List W → List W → Prop) : Prop :=
  ∀ m args x, P.Loaded m → Ins m u.objs u.params args x → (u.params.zip args).Pairwise (PairOk u) → Q x →
    Edge.Call P X u.name args m fun v m' => Frame m m' (Outside' u args) ∧
      ∃ y, R x (y ++ if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else []) ∧ Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y ∧ (u.ret → v.nat.getD 0 < 2 ^ 64)

theorem Acting.on {P u Q R} (a : ActsOn P u Q R) (X) : Acting P X u Q R := fun m args x l i w q =>
  (a.2 X m args x l i w q).mono fun _ _ ⟨_, f, y, r, j, v⟩ => ⟨f, y, r, j, fun e => by
    rw [if_pos e] at v; obtain ⟨w, rfl⟩ := v; exact w.isLt⟩
theorem Acting.with {P X u R} (a : ActsWith P X u R) (n : u.ret = false) : Acting P X u (fun _ => True) R := fun m args x l i w _ =>
  (a m args x l i w).mono fun _ _ ⟨_, f, _, y, r, j⟩ => ⟨f, y, by simpa [n] using r, j, by simp [n]⟩

variable (env : ℕ → Data) (b : Prop) (u : Sym.Sum) (gs : List Given)

def One : Sym.Param × Given × ℕ → Prop
  | (.word, g, _) => g.pointer = false ∧ g.word env < 2 ^ 64
  | (.arr o r w, g, i) => g.pointer = true ∧ ∃ h, u.objs[o]? = some h ∧ h.ew = g.unit ∧ 0 < h.len ∧ 0 < h.ew ∧ h.ew ≤ 8 ∧ h.len % h.ew = 0 ∧ g.off % h.ew = 0 ∧ g.off + h.len ≤ g.bytes env ∧
      (w = true → h.out = true ∧ g.off = 0 ∧ h.len = g.bytes env ∧ if g.data then g.back.isSome = true else ∃ a n, g.runs = [(0, a, n)] ∧ h.len = 8 * n) ∧
      (h.out = true → g.data = false ∨ g.back.isSome ∨ b ∧ ∃ g' ∈ gs, g'.data = true ∧ g'.back.isSome ∧ g'.on = some i) ∧
      (r = true → if g.data then g.off + h.len ≤ g.unit * (g.elements env).length else g.off = 0 ∧ g.unit = 8 ∧ ∀ q ∈ g.runs, q.1 % 8 = 0)
  | _ => False

def Sep (g g' : Given) (j : ℕ) : Prop :=
  g.data = true ∧ g.back.isSome ∧ (g.on ≠ some j ∨ ¬b) ∨
    ∃ a n, g'.runs = [(0, a, n)] ∧ g'.bytes env = 8 * n ∧ (g.data = true ∨ g.runs ≠ [] ∧ ∀ q ∈ g.runs, a + n ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ a)

/-- The object is that of the result. -/
def Through (g : Given) (i j : ℕ) : Prop := b ∧ ∃ x ∈ gs.zipIdx, x.1.data = true ∧ x.1.back.isSome ∧ x.1.on = some i ∧ x.2 ≠ j ∧ x.1.bytes env = g.bytes env

def Two : Sym.Param × Given × ℕ → Sym.Param × Given × ℕ → Prop
  | (.arr o _ _, g, i), (.arr o' _ _, g', j) =>
    if o = o' then g.off = g'.off ∧ (b ∧ (g.on = some j ∨ g'.on = some i) ∨ ∃ a n n', g.runs = [(0, a, n + 1)] ∧ g'.runs = [(0, a, n' + 1)])
    else ∀ h ∈ u.objs[o]?, ∀ h' ∈ u.objs[o']?, (h.out = true ∨ h'.out = true) → (u.over = false ∨ h.out = true ∧ h'.out = true) → (Sep env b g g' j ∨ Sep env b g' g i) ∨ Through env b gs g i j ∨ Through env b gs g' j i
  | _, _ => True

/-- The call `u` can be made on what is given; `b`: the result lies on an argument. -/
def Match : Prop := u.params.length = gs.length ∧ (gs.filter (·.on.isSome)).length ≤ 1 ∧ (∀ x ∈ u.params.zip gs.zipIdx, One env b u gs x) ∧ (u.params.zip gs.zipIdx).Pairwise (Two env b u gs)

/-- What is read; `z`: in fields without cells. -/
def Given.input (mem : ℕ → W) (env : ℕ → Data) (z : ℕ → W) (g : Given) (n : ℕ) : List W := match g.content with
  | .word .. => [.ofNat 64 (g.word env)]
  | .cells l => (List.range n).map fun t => match l.find? fun r => r.1 ≤ 8 * t && 8 * t < r.1 + 8 * r.2.2 with
    | some r => mem (r.2.1 + (t - r.1 / 8)) | none => z t
  | _ => (((g.elements env).drop (g.off / g.unit)).take n).map fun x => .ofNat 64 (x % 256 ^ g.unit)

def inputs (mem : ℕ → W) (env : ℕ → Data) (z : ℕ → ℕ → W) (u : Sym.Sum) : List (Sym.Param × Given × ℕ) → List W
  | (.arr o r _, g, i) :: l => (if r then g.input mem env (z i) (width (u.objs.getD o default)) else []) ++ inputs mem env z u l
  | (_, g, i) :: l => g.input mem env (z i) 1 ++ inputs mem env z u l
  | [] => []
def outputs (o : ℕ → List W) : List (Sym.Param × Given × ℕ) → List W
  | (.arr _ _ true, _, i) :: l => o i ++ outputs o l
  | _ :: l => outputs o l
  | [] => []
/-- The cells that are written. -/
def changed : List (Sym.Param × Given × ℕ) → List ℕ
  | (.arr _ _ true, g, _) :: l => g.runs.flatMap (fun r => Link.span r.2.1 r.2.2) ++ changed l
  | _ :: l => changed l
  | [] => []

def Given.named (g : Given) (l : List W) : List (ℕ × Data) := match g.back with
  | some (n, .number) => [(n, .num (val 64 l))]
  | some (n, .each) => l.zipIdx.map fun x => (n + x.2, .num x.1.toNat)
  | some (n, .table) => [(n, .table l)]
  | none => []

variable {env b u gs}
variable {F : Forms} {C : Curve} {h : Pair C F} {lanes : Bool} {T : Target} {Φ : Trace.Call → St (impl h lanes) → Option (St (impl h lanes))} {k : Trace.Call} {s : St (impl h lanes)}

/-- The state after the call, by the contents `o i` of the objects and the value. -/
structure Outcome (s t : St (impl h lanes)) (gs : List Given) (r : Option ℕ) (W' : List ℕ) (o : ℕ → List W) (v : W) : Prop where
  cells : ∀ i g a n, gs[i]? = some g → g.runs = [(0, a, n)] → g.unit = 8 → g.bytes s.env = 8 * n → o i = (Link.span a n).map t.mem
  length : ∀ i g, gs[i]? = some g → (o i).length = g.bytes s.env / g.unit
  rest : ∀ c, c ∉ W' → t.mem c = s.mem c
  env : t.env = fun j => ((gs.zipIdx.flatMap (fun x => x.1.named (o x.2)) ++ (r.map (·, Data.num v.toNat)).toList).lookup j).getD (s.env j)

def arg (env : ℕ → Data) (L : Lay) (x : Given × ℕ) : Edge.Val :=
  if x.1.pointer then .ptr ⟨(L.object x.2).1, L.low x.2, L.high x.2, (L.object x.2).2 + x.1.off⟩ else .int (x.1.word env)

section
variable {mem : ℕ → W} {m : Edge.Mem} {L : Lay} (laid : Laid mem env gs (held m) L)
include laid

theorem Laid.cell {c} (hc : c < L.count) : BitVec.ofNat 64 (peek (held m) (L.cell c) 8) = mem c := by
  rw [peek_of (x := (mem c).toNat) fun j hj => by simpa using laid.cells c hc 0 _ rfl j hj, Nat.mod_eq_of_lt (show _ < 256 ^ 8 from (mem c).isLt)]; simp

theorem Laid.input {i g n} (e : gs[i]? = some g) (p : g.pointer = true) (u0 : 0 < g.unit) (al : g.off % g.unit = 0)
    (c : if g.data then g.off + g.unit * n ≤ g.unit * (g.elements env).length else g.off = 0 ∧ g.unit = 8 ∧ ∀ q ∈ g.runs, q.1 % 8 = 0) :
    part (held m) ((L.object i).plus g.off) g.unit n = g.input mem env (fun t => .ofNat 64 (peek (held m) ((L.object i).plus (8 * t)) 8)) n := by
  have d (hd : g.data = true) : part (held m) ((L.object i).plus g.off) g.unit n = (((g.elements env).drop (g.off / g.unit)).take n).map fun x => .ofNat 64 (x % 256 ^ g.unit) := by
    rw [if_pos hd] at c
    obtain ⟨o, ho⟩ := Nat.dvd_of_mod_eq_zero al
    rw [ho, ← Nat.mul_add] at c
    have le := Nat.le_of_mul_le_mul_left c u0
    rw [ho, Nat.mul_div_cancel_left _ u0]
    refine List.ext_getElem (by simp [part]; omega) fun t h1 _ => ?_
    simp only [part, List.length_map, List.length_range] at h1
    simp only [part, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [peek_of (x := (g.elements env)[o + t]) fun j hj => by
      rw [At.plus_plus, At.plus_plus, ← Nat.add_assoc, ← Nat.mul_add]
      exact laid.data i g e (o + t) _ (List.getElem?_eq_getElem (by omega)) j hj]
  unfold Given.input
  split
  · rename_i w; simp [Given.pointer, w] at p
  · rename_i l w
    have r : g.runs = l := by simp [Given.runs, w]
    rw [if_neg (by simp [Given.data, w])] at c
    rw [c.1, c.2.1]
    refine List.map_congr_left fun t _ => ?_
    split
    · rename_i q hq
      have mq := List.mem_of_find?_eq_some hq
      have := List.find?_some hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have z := c.2.2 q (r ▸ mq)
      obtain ⟨a, b⟩ := laid.runs i g e q (r ▸ mq)
      rw [← laid.cell (c := q.2.1 + (t - q.1 / 8)) (by omega), b _ (by omega), At.plus_plus]
      congr 3; omega
    · rfl
  · rename_i w w'
    refine d ?_
    simp only [Given.data, p, Bool.true_and]
    cases x : g.content <;> simp_all

theorem Laid.sep {i j g g'} (e : gs[i]? = some g) (e' : gs[j]? = some g') (ne : i ≠ j) (p' : g'.pointer = true) (z : 0 < g.bytes env) (z' : 0 < g'.bytes env)
    (hb : ¬b → ∀ i j g, gs[i]? = some g → g.on = some j → L.object i ≠ L.object j) (s : Sep env b g g' j) : Apart (L.object i) (g.bytes env) (L.object j) (g'.bytes env) := by
  rcases s with ⟨d, k, n⟩ | ⟨a, n, r, l, c⟩
  · rcases (laid.written i g e d k).2 j g' e' p' ne with ⟨o, q⟩ | q
    · exact absurd q (n.elim (absurd o) fun n => hb n i j g e o)
    · exact q
  · have mem : (0, a, n) ∈ g'.runs := by simp [r]
    rw [l]
    refine apart_run z (fun t ht => ?_) (by omega)
    have := (laid.runs j g' e' _ mem).2 t ht
    simp only [Nat.zero_add] at this
    rw [← this]
    rcases c with c | c
    · exact laid.read i g e c g' (List.mem_of_getElem? e') _ mem t ht
    · refine (laid.alone i g e c.1 g' (List.mem_of_getElem? e') _ mem t ht).resolve_left fun ⟨q, hq, x⟩ => ?_
      have := c.2 q hq
      simp only at x; omega
end

theorem Apart.symm {a n b k} (h : Apart a n b k) : Apart b k a n := by unfold Apart at *; omega

theorem lone {gs : List Given} (h : (gs.filter (·.on.isSome)).length ≤ 1) {i j : ℕ} {g g' : Given} (e : gs[i]? = some g) (e' : gs[j]? = some g') (o : g.on.isSome) (o' : g'.on.isSome) : i = j := by
  induction gs generalizing i j with
  | nil => simp at e
  | cons a r ih =>
    have none (p : a.on.isSome) {i : ℕ} {g : Given} (e : r[i]? = some g) (o : g.on.isSome) : False := by
      rw [List.filter_cons_of_pos (by simpa using p), List.length_cons] at h
      have := List.length_pos_of_mem ((List.mem_filter (p := fun g : Given => g.on.isSome)).2 ⟨List.mem_of_getElem? e, o⟩)
      omega
    cases i <;> cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at e e'
    · rfl
    · exact (none (e ▸ o) e' o').elim
    · exact (none (e' ▸ o') e o).elim
    · exact congrArg _ (ih (by rw [List.filter_cons] at h; split at h <;> [(rw [List.length_cons] at h; omega); exact h]) e e')

theorem outs {m' : Edge.Mem} {L : Lay} {o : ℕ → List W} : ∀ {l : List (Sym.Param × Given × ℕ)} {y}, (∀ x ∈ l, One env b u gs x ∧ o x.2.2 = part (held m') (L.object x.2.2) x.2.1.unit (x.2.1.bytes env / x.2.1.unit)) →
    Ins m' u.objs (writtenVals (l.map (·.1)) (l.map (arg env L ·.2))).1 (writtenVals (l.map (·.1)) (l.map (arg env L ·.2))).2 y → y = outputs o l
  | [], _, _, h => h
  | (.word, _) :: l, _, a, h => outs (l := l) (fun x hx => a x (.tail _ hx)) h
  | (.num _, _) :: _, _, a, _ => (a _ (.head _)).1.elim
  | (.arr _ _ false, _) :: l, _, a, h => outs (l := l) (fun x hx => a x (.tail _ hx)) h
  | (.arr j r true, g, i) :: l, y, a, ⟨hh, p, x, rest, e, v, _, _, _, n, w, q, h⟩ => by
    obtain ⟨⟨pt, h', e', ew, -, -, -, -, -, -, wr, -⟩, ho⟩ := a _ (.head _)
    cases e.symm.trans e'
    obtain ⟨-, off, len, -⟩ := wr rfl
    simp only [arg, pt, if_true, Edge.Val.ptr.injEq] at v
    have := part_words w
    rw [← v, off, n, if_pos rfl, width, len, ew] at this
    rw [q, outputs, outs (l := l) (fun x hx => a x (.tail _ hx)) h]
    exact congrArg (· ++ _) (this.symm.trans ho.symm)

theorem text_acts {e : Entry} {r Q R} {x : (ℕ → ℕ → W) → List W} {Y : (ℕ → List W) → List W} {W' : List ℕ} (run : RunsText T Φ k s e gs r) (small : ∀ g ∈ gs, g.unit ≤ 8)
    (act : ∀ X, Serving T e.package X → ∀ b, ∃ u, u.name = key e.decl.name e.static [] ∧ u.ret = r.isSome ∧ Acting e.program X u Q R ∧ Match s.env b u gs ∧
      (∀ z, inputs s.mem s.env z u (u.params.zip gs.zipIdx) = x z) ∧ (∀ o, outputs o (u.params.zip gs.zipIdx) = Y o) ∧ ∀ c ∈ changed (u.params.zip gs.zipIdx), c ∈ W')
    (q : ∀ z, Q (x z)) : ∃ t z o v, Φ k s = some t ∧ R (x z) (Y o ++ (r.map fun _ => v).toList) ∧ Outcome s t gs r W' o v := by
  obtain ⟨X, m, L, sv, ld, laid, ok, fin⟩ := run
  obtain ⟨u, nm, rt, A, ⟨len, uniq, one, two⟩, hx, hY, hW⟩ := act X sv (∃ i j g, gs[i]? = some g ∧ g.on = some j ∧ L.object i = L.object j)
  generalize hb : (∃ i j g, gs[i]? = some g ∧ g.on = some j ∧ L.object i = L.object j) = b at one two
  have same (y : b) {i j g} (e : gs[i]? = some g) (o : g.on = some j) : L.object i = L.object j := by
    obtain ⟨i', j', g', e', o', q⟩ := hb ▸ y
    obtain rfl := lone uniq e e' (by simp [o]) (by simp [o'])
    cases e.symm.trans e'; cases o.symm.trans o'; exact q
  generalize hl : u.params.zip gs.zipIdx = l at *
  have at' (y) (hy : y ∈ l) : gs[y.2.2]? = some y.2.1 := List.mem_zipIdx_iff_getElem?.1 (List.of_mem_zip (hl ▸ hy : (y.1, y.2) ∈ _)).2
  have ps : u.params = l.map (·.1) := by rw [← hl]; exact (List.map_fst_zip (by simp [len])).symm
  have as : passed s.env gs L = l.map (arg s.env L ·.2) := by
    have : l.map (·.2) = gs.zipIdx := by rw [← hl]; exact List.map_snd_zip (by simp [len])
    rw [show l.map (arg s.env L ·.2) = (l.map (·.2)).map (arg s.env L) by simp, this]; rfl
  let z (i t : ℕ) : W := .ofNat 64 (peek (held m) ((L.object i).plus (8 * t)) 8)
  have ins : ∀ l' : List (Sym.Param × Given × ℕ), (∀ y ∈ l', y ∈ l) → Ins m u.objs (l'.map (·.1)) (l'.map (arg s.env L ·.2)) (inputs s.mem s.env z u l') := fun l' => by
    induction l' with
    | nil => exact fun _ => rfl
    | cons y l' ih =>
      intro sub
      have ih := ih fun y hy => sub y (.tail _ hy)
      have o := one y (sub y (.head _))
      have e := at' y (sub y (.head _))
      obtain ⟨p, g, i⟩ := y
      cases p with
      | num => exact o.elim
      | word =>
        refine ⟨.ofNat 64 (g.word s.env), _, ?_, by simp only [arg, o.1, Bool.false_eq_true, if_false, BitVec.toNat_ofNat, Nat.mod_eq_of_lt o.2], ih⟩
        have := o.1
        unfold Given.pointer at this
        have : ∀ zz, g.input s.mem s.env zz 1 = [.ofNat 64 (g.word s.env)] := fun _ => by unfold Given.input; split <;> simp_all
        simp only [inputs, this]; rfl
      | arr j r w =>
        obtain ⟨pt, hh, eo, ew, l0, e0, e8, dv, al, fit, wr, op, rd⟩ := o
        obtain ⟨k1, k2, -⟩ := ok i g e pt
        have wd : hh.ew * width hh = hh.len := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dv)
        refine ⟨hh, ⟨(L.object i).1, L.low i, L.high i, (L.object i).2 + g.off⟩, if r then part (held m) ((L.object i).plus g.off) hh.ew (width hh) else [], _, eo, by simp [arg, pt], ?_, fun out => ?_, fun x => (wr x).1, ?_, ?_, ?_, ih⟩
        · rw [Edge.Mem.ok_iff] at k1 ⊢
          refine ⟨k1.1, by have := k1.2.1; simp only at this ⊢; omega, by have := k1.2.2.1; simp only at this ⊢; omega, k1.2.2.2.1, Edge.Mem.aligned_of m k1.2.2.2.2 rfl (by simp [ew]) ?_⟩
          simp only; rw [Nat.add_mod, al]; simp
        · rcases op out with d | d | ⟨y, g', mg, d, bk, hon⟩
          · exact k2 (by simp [d])
          · exact k2 (by simp [d])
          · obtain ⟨i', e'⟩ := List.getElem?_of_mem mg
            rw [← same y e' hon]
            exact (ok i' g' e' (by simp only [Given.data, Bool.and_eq_true] at d; exact d.1)).2.1 (by simp [bk])
        · cases r <;> simp [part]
        · cases r
          · intro _ _ x; simp at x
          · exact words_part (p := ⟨_, _, _, _⟩) e8 fun o ho => by
              have := laid.set i g e pt (g.off + o) (by omega)
              rwa [← At.plus_plus] at this
        · cases r
          · rfl
          · simp only [inputs, if_true, List.getD_eq_getElem?_getD, eo, Option.getD_some]
            rw [ew, laid.input e pt (ew ▸ e0) (ew ▸ al) (by rw [← ew, wd, ew]; exact rd rfl)]
  have zip : u.params.zip (passed s.env gs L) = l.map fun y => (y.1, arg s.env L y.2) := by rw [as]; conv_lhs => rw [ps]; rw [List.zip_map']
  have ix : l.Pairwise fun a c => a.2.2 ≠ c.2.2 := by
    have : (l.map (·.2.2)).Nodup := by
      have : l.map (·.2) = gs.zipIdx := by rw [← hl]; exact List.map_snd_zip (by simp [len])
      rw [show l.map (·.2.2) = (l.map (·.2)).map (·.2) by simp, this, List.zipIdx_map_snd]; exact List.nodup_range' ..
    exact List.pairwise_map.1 this
  have pw : (u.params.zip (passed s.env gs L)).Pairwise (PairOk u) := by
    rw [zip, List.pairwise_map]
    refine (two.and ix).imp_of_mem fun {y y'} hy hy' ⟨t, ne⟩ j r w j' r' w' p q hh hh' ea eb eo eo' => ?_
    obtain ⟨_, g, i⟩ := y; obtain ⟨_, g', i'⟩ := y'
    simp only [Prod.mk.injEq] at ea eb
    obtain ⟨rfl, ea⟩ := ea; obtain ⟨rfl, eb⟩ := eb
    obtain ⟨pt, h1, e1, -, l0, -, -, -, -, fit, -⟩ := one _ hy
    obtain ⟨pt', h2, e2, -, l0', -, -, -, -, fit', -⟩ := one _ hy'
    cases eo.symm.trans e1; cases eo'.symm.trans e2
    have e := at' _ hy; have e' := at' _ hy'
    simp only [arg, pt, pt', if_true, Edge.Val.ptr.injEq] at ea eb
    subst ea eb
    simp only [Two] at t
    refine ⟨fun c => ?_, fun c o1 o2 => ?_⟩
    · rw [if_pos c] at t
      have : L.object i = L.object i' := by
        rcases t.2 with ⟨y, o | o⟩ | ⟨a, n, n', x, x'⟩
        · exact same y e o
        · exact (same y e' o).symm
        · exact ((laid.runs i g e (0, a, n + 1) (by simp [x])).2 0 (by simp)).symm.trans ((laid.runs i' g' e' (0, a, n' + 1) (by simp [x'])).2 0 (by simp))
      simp [this, t.1]
    · rw [if_neg c] at t
      have nb : ¬b → ∀ i j g, gs[i]? = some g → g.on = some j → L.object i ≠ L.object j := fun n i j g a c d => n (hb ▸ ⟨i, j, g, a, c, d⟩)
      have thr {i j : ℕ} {g g' : Given} (e' : gs[j]? = some g') (p : g'.pointer = true) (ne : i ≠ j) (t : Through s.env b gs g i j) : Apart (L.object i) (g.bytes s.env) (L.object j) (g'.bytes s.env) := by
        obtain ⟨y, ⟨g0, i0⟩, m0, d, bk, o, n0, l⟩ := t
        have e0 := List.mem_zipIdx_iff_getElem?.1 m0
        rw [← same y e0 o, ← l]
        exact ((laid.written i0 g0 e0 d bk).2 j g' e' p n0).resolve_left fun x => ne (Option.some.inj (o.symm.trans x.1))
      have : Apart (L.object i) (g.bytes s.env) (L.object i') (g'.bytes s.env) :=
        (t _ eo _ eo' o1 o2).elim (fun t => t.elim (laid.sep (g := g) (g' := g') e e' ne pt' (by omega) (by omega) nb) fun x => (laid.sep (g := g') (g' := g) e' e ne.symm pt (by omega) (by omega) nb x).symm) fun t => t.elim (thr e' pt' ne) fun x => (thr e pt ne.symm x).symm
      simp only [Apart] at this
      simp only [Ptr.apart, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
      omega
  obtain ⟨v, m', ran, frame, y, rel, out, lt⟩ := A m _ _ ld (by have := ins l fun _ => id; rwa [← ps, ← as] at this) pw (by rw [hx]; exact q z)
  let o (i : ℕ) : List W := (gs[i]?.map fun g : Given => part (held m') (L.object i) g.unit (g.bytes s.env / g.unit)).getD []
  have ho {i : ℕ} {g : Given} (e : gs[i]? = some g) : o i = part (held m') (L.object i) g.unit (g.bytes s.env / g.unit) := by simp [o, e]
  rw [ps, as] at out
  refine ⟨_, z, o, .ofNat 64 (v.nat.getD 0), fin v m' (nm ▸ ran) fun b' lb o' => ?_, ?_, fun i g a n e x u8 l8 => ?_, fun i g e => by simp [ho e, part], fun c hc => ?_, ?_⟩
  · refine (Classical.em (Outside' u (passed s.env gs L) b' o')).imp (fun ⟨i, rd, p, hh, mp, eo, b1, b2, b3⟩ => ?_) ((frame _ lb).2 o')
    rw [zip] at mp
    obtain ⟨⟨_, g, i'⟩, hy, ey⟩ := List.mem_map.1 mp
    simp only [Prod.mk.injEq] at ey
    obtain ⟨rfl, ey⟩ := ey
    obtain ⟨pt, h1, e1, -, -, -, -, -, -, -, wr, -⟩ := one _ hy
    cases eo.symm.trans e1
    obtain ⟨-, off, ln, kind⟩ := wr rfl
    simp only [arg, pt, if_true, Edge.Val.ptr.injEq] at ey
    subst ey
    simp only [off] at b1 b2 b3
    refine ⟨i', g, at' _ hy, ?_⟩
    split at kind
    · exact .inr ⟨kind, o' - (L.object i').2, by omega, Prod.ext b1 (by simp only [At.plus]; omega)⟩
    · obtain ⟨a, n, x, l8⟩ := kind
      exact .inl ⟨(0, a, n), by simp [x], o' - (L.object i').2, by simp only; omega, Prod.ext b1 (by simp only [At.plus]; omega)⟩
  · rw [← hx, ← hY, ← outs (fun y hy => ⟨one y hy, ho (at' y hy)⟩) out]
    cases r <;> simpa [rt] using rel
  · rw [ho e, u8, l8, Nat.mul_div_cancel_left _ (by decide), part, Link.span, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨c1, c2⟩ := laid.runs i g e (0, a, n) (by simp [x])
    have := List.mem_range.1 ht
    simp only [Function.comp, after]
    rw [if_pos (by simp only at c1; omega), c2 t this, Nat.zero_add]
  · simp only [after]
    split
    · rename_i lc
      rw [← laid.cell lc]
      refine congrArg _ (peek_congr fun j hj => ?_)
      have sm : (held m ((L.cell c).plus j)).isSome := by have := laid.cells c lc 0 _ rfl j hj; simp only [Nat.mul_zero, Nat.zero_add] at this; simp [this]
      have := (frame _ (held_lt sm)).2 ((L.cell c).plus j).2 fun ⟨i, rd, p, hh, mp, eo, b1, b2, b3⟩ => by
        rw [zip] at mp
        obtain ⟨⟨_, g, i'⟩, hy, ey⟩ := List.mem_map.1 mp
        simp only [Prod.mk.injEq] at ey
        obtain ⟨rfl, ey⟩ := ey
        obtain ⟨pt, h1, e1, -, -, -, -, -, -, -, wr, -⟩ := one _ hy
        cases eo.symm.trans e1
        obtain ⟨-, off, ln, kind⟩ := wr rfl
        have e := at' _ hy
        simp only [arg, pt, if_true, Edge.Val.ptr.injEq] at ey
        subst ey
        simp only [At.plus, off] at b1 b2 b3
        split at kind
        · have := (laid.written i' g e ‹_› kind).1 c lc
          simp only [Apart] at this; omega
        · obtain ⟨a, n, x, l8⟩ := kind
          obtain ⟨c1, c2⟩ := laid.runs i' g e (0, a, n) (by simp [x])
          have tn : ((L.cell c).2 + j - (L.object i').2) / 8 < n := by omega
          have ne : c ≠ a + ((L.cell c).2 + j - (L.object i').2) / 8 := fun q => hc (hW c (by
            have : ∀ l' : List (Sym.Param × Given × ℕ), (Sym.Param.arr i rd true, g, i') ∈ l' → c ∈ changed l' := fun l' => by
              induction l' with
              | nil => intro h; cases h
              | cons y l' ih =>
                intro h
                rcases List.mem_cons.1 h with rfl | h
                · exact List.mem_append_left _ (by rw [x]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact List.mem_map.2 ⟨_, List.mem_range.2 tn, q.symm⟩)
                · have := ih h
                  unfold changed; split
                  · rename_i w; cases w; exact List.mem_append_right _ this
                  · rename_i w; cases w; exact this
                  · rename_i w; cases w
            exact this l hy))
          have := laid.spaced c lc _ (by simp only at c1; omega) ne
          rw [c2 _ tn] at this
          simp only [Apart, At.plus] at this; omega
      simp only [held, this]
    · rfl
  · funext j
    simp only [after]
    congr 3
    · refine List.flatMap_congr fun ⟨g, i⟩ hy => ?_
      have e := List.mem_zipIdx_iff_getElem?.1 hy
      simp only [ho e, Given.results, Given.named, part]
      split <;> simp only [List.map_map, List.zipIdx_map, *]
      · rfl
      · exact List.map_congr_left fun _ _ => by simp [toNat_peek _ _ (small g (List.mem_of_getElem? e))]
      · rfl
    · cases r
      · rfl
      · simp only [Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt (by simp [rt]))]

end NistP.GoSmall.Seam
