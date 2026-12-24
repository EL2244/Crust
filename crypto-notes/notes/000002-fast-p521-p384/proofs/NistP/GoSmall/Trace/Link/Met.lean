import NistP.GoSmall.Trace.Link.Timed
import NistP.GoSmall.Trace.Link.Forms
/-! # The premises of `ActsOn` can be met; wrong entries of the table and secret digits are refused -/
set_option Elab.async false
namespace NistP.GoSmall.Words
open Isa NistP.Edge NistP.Edge.Sym

/-- The constant data, then the objects, of which number i has the elements c i. -/
def laid (P : Edge.Program) (objs : List Edge.Sym.Shape) (c : Nat → List W) : Edge.Mem :=
  (P.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Edge.Block)).toArray ++
    (objs.zipIdx.map fun x => (⟨Array.ofFn (n := x.1.len) fun o => .byte (UInt8.ofNat (((c x.2).getD (o.1 / x.1.ew) 0).toNat >>> (8 * (o.1 % x.1.ew)))), true, x.1.ew, none⟩ : Edge.Block)).toArray

def passed (P : Edge.Program) (objs : List Edge.Sym.Shape) (w : Nat → W) : List Edge.Sym.Param → List Edge.Val
  | .arr i .. :: ps => .ptr ⟨P.data.length + i, 0, (objs.getD i default).len, 0⟩ :: passed P objs w ps
  | _ :: ps => .int (w ps.length).toNat :: passed P objs w ps
  | [] => []

/-- What a call reads: the elements of the objects, and w j for an integer that j parameters follow. -/
def given (c : Nat → List W) (w : Nat → W) : List Edge.Sym.Param → List W
  | .arr i r _ :: ps => (if r then c i else []) ++ given c w ps
  | _ :: ps => w ps.length :: given c w ps
  | [] => []

/-- The elements fit the objects. -/
def Fit (objs : List Edge.Sym.Shape) (c : Nat → List W) : Prop := ∀ i h, objs[i]? = some h → (c i).length = width h ∧ ∀ x ∈ c i, x.toNat < 256 ^ h.ew

theorem Fit.of {objs : List Edge.Sym.Shape} {c : Nat → List W} (h : (objs.zipIdx.all fun x => (c x.2).length == width x.1 && (c x.2).all (·.toNat < 256 ^ x.1.ew)) = true) : Fit objs c := fun i o e => by
  simpa using List.all_eq_true.1 h (o, i) (List.mem_zipIdx_iff_getElem?.2 e)

theorem laid_loaded (P : Edge.Program) (objs c) : P.Loaded (laid P objs c) := fun g d h => by
  have : g < P.data.length := (List.getElem?_eq_some_iff.1 h).1
  rw [laid, Array.getElem?_append_left (by simpa using this)]
  simp [h]

theorem laid_block {P objs c i h} (e : objs[i]? = some h) : (laid P objs c)[P.data.length + i]? =
    some ⟨Array.ofFn (n := h.len) fun o => .byte (UInt8.ofNat (((c i).getD (o.1 / h.ew) 0).toNat >>> (8 * (o.1 % h.ew)))), true, h.ew, none⟩ := by
  rw [laid, Array.getElem?_append_right (by simp)]
  simp [List.getElem?_zipIdx, e]

theorem laid_ins {P objs c w} (f : Fit objs c) (s : ∀ h ∈ objs, 0 < h.ew ∧ h.len % h.ew = 0) : ∀ ps : List Edge.Sym.Param,
    (ps.all fun | .arr i _ w => objs[i]?.any (·.out || !w) | .word => true | .num _ => false) → Ins (laid P objs c) objs ps (passed P objs w ps) (given c w ps)
  | [], _ => rfl
  | .num _ :: _, h => by simp at h
  | .word :: ps, h => ⟨_, _, rfl, rfl, laid_ins f s ps (by simpa using h)⟩
  | .arr i r v :: ps, h => by
    simp only [List.all_cons, Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨⟨o, e, ho⟩, h⟩ := h
    have b := laid_block (P := P) (c := c) e
    have g : objs.getD i default = o := by simp [List.getD_eq_getElem?_getD, e]
    obtain ⟨z, d⟩ := s o (List.mem_of_getElem? e)
    refine ⟨o, _, _, _, e, rfl, ?_, fun _ => ?_, fun x => by simpa [x] using ho, ?_, fun j x hx => ?_, rfl, laid_ins f s ps h⟩
    · rw [g]; simp [Edge.Mem.ok, b, Edge.Block.aligned]
    · simp [Edge.Mem.opened, b]
    · cases r <;> simp [(f i o e).1]
    · cases r; · simp at hx
      simp only [if_true] at hx
      have lt : j < o.len / o.ew := by have := (List.getElem?_eq_some_iff.1 hx).1; rwa [(f i o e).1] at this
      refine ⟨(f i o e).2 x (List.mem_of_getElem? hx), fun k hk => ?_⟩
      have q : o.ew * j + k < o.len := by
        have := Nat.mul_le_mul_left o.ew (Nat.succ_le_of_lt lt)
        have := Nat.div_add_mod o.len o.ew
        rw [Nat.mul_succ] at *; omega
      have a1 : (o.ew * j + k) / o.ew = j := by rw [Nat.mul_add_div z, Nat.div_eq_of_lt hk]; rfl
      have a2 : (o.ew * j + k) % o.ew = k := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp [Edge.Mem.cell, b, q, a1, a2, List.getD_eq_getElem?_getD, hx]

theorem passed_mem {P objs w} : ∀ (ps : List Edge.Sym.Param) {i r v p}, (Edge.Sym.Param.arr i r v, Edge.Val.ptr p) ∈ ps.zip (passed P objs w ps) → p.blk = P.data.length + i ∧ p.off = 0
  | [], _, _, _, _, h => by simp at h
  | .arr .. :: ps, _, _, _, _, h | .word :: ps, _, _, _, _, h | .num _ :: ps, _, _, _, _, h => by
    simp only [passed, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨a, b⟩ | h
    · cases a <;> cases b <;> exact ⟨rfl, rfl⟩
    · exact passed_mem ps h

/-- STATUS: for every program, form of call and contents of the objects, there are a memory and arguments that meet the premises of `ActsOn`. -/
theorem premises (P : Edge.Program) {u : Edge.Sym.Sum} (h : formed u = true) {c} (f : Fit u.objs c) (w) : P.Loaded (laid P u.objs c) ∧
    Ins (laid P u.objs c) u.objs u.params (passed P u.objs w u.params) (given c w u.params) ∧ (u.params.zip (passed P u.objs w u.params)).Pairwise (PairOk u) := by
  simp only [formed, shaped, Bool.and_eq_true] at h
  refine ⟨laid_loaded _ _ _, laid_ins f (fun o ho => ?_) _ h.2, List.pairwise_of_forall_mem_list fun a ha b hb i r v j r' v' p q o o' ea eb _ _ => ?_⟩
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem ho
    have := List.all_eq_true.1 h.1 (o, i) (List.mem_zipIdx_iff_getElem?.2 hi)
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at this
    exact ⟨this.1.1.1, by simpa using this.1.2⟩
  · subst ea eb
    obtain ⟨a1, a2⟩ := passed_mem _ ha
    obtain ⟨b1, b2⟩ := passed_mem _ hb
    exact ⟨fun e => ⟨by omega, by omega⟩, fun e _ _ => by simp [Edge.Ptr.apart, a1, b1, e]⟩

/-- STATUS: so each theorem of this form speaks of a call that runs, for all contents that meet its condition. -/
theorem ActsOn.met {P u Q R} (a : ActsOn P u Q R) {c} (f : Fit u.objs c) (w) (q : Q (given c w u.params)) (X) :
    ∃ m args v m' y, P.Loaded m ∧ Ran P X u.name args m v m' ∧ R (given c w u.params) y :=
  have ⟨l, i, p⟩ := premises P a.1 f w
  have ⟨_, _, r, _, _, _, k, _⟩ := a.2 X _ _ _ l i p q
  ⟨_, _, _, _, _, l, r, k⟩

theorem has_unique {m b o ew n n'} (h : Has m b o ew n) (h' : Has m b o ew n') : n = n' := by
  have : le ew n = le ew n' := List.map_congr_left fun i hi => by
    have := (h.2 i (List.mem_range.1 hi)).symm.trans (h'.2 i (List.mem_range.1 hi)); exact Edge.Cell.byte.inj this
  rw [← Nat.mod_eq_of_lt h.1, ← Nat.mod_eq_of_lt h'.1, ← unle_le, ← unle_le, this]

theorem ins_unique {m objs} : ∀ {ps vs x y}, Ins m objs ps vs x → Ins m objs ps vs y → x = y
  | [], [], _, _, a, b => a.trans b.symm
  | .word :: _, _ :: _, _, _, ⟨_, _, a, e, h⟩, ⟨_, _, b, e', h'⟩ => by
    rw [a, b, ins_unique h h', BitVec.eq_of_toNat_eq (Edge.Val.int.inj (e.symm.trans e'))]
  | .num _ :: _, _ :: _, _, _, a, b => ins_unique a.2 b.2
  | .arr .. :: _, _ :: _, _, _, ⟨_, _, l, _, e, v, _, _, _, n, w, a, h⟩, ⟨_, _, l', _, e', v', _, _, _, n', w', b, h'⟩ => by
    cases e.symm.trans e'; cases v.symm.trans v'
    rw [a, b, ins_unique h h', show l = l' from List.ext_getElem (n.trans n'.symm) fun i p q =>
      BitVec.eq_of_toNat_eq (has_unique (w i _ (List.getElem?_eq_getElem p)) (w' i _ (List.getElem?_eq_getElem q)))]

/-- STATUS: two relations that are proved of one call hold of one result, for all contents: a text can't be entered under a relation that contradicts its own. -/
theorem ActsOn.both {P u Q Q' R R'} (a : ActsOn P u Q R) (b : ActsOn P u Q' R') {c} (f : Fit u.objs c) (w) (q : Q (given c w u.params)) (q' : Q' (given c w u.params)) :
    ∃ y, R (given c w u.params) y ∧ R' (given c w u.params) y := by
  obtain ⟨l, i, p⟩ := premises P a.1 f w
  obtain ⟨v, m, ⟨s, r⟩, -, -, y, k, j, -⟩ := a.2 (fun _ _ _ => none) _ _ _ l i p q
  obtain ⟨v', m', ⟨s', r'⟩, -, -, y', k', j', -⟩ := b.2 (fun _ _ _ => none) _ _ _ l i p q'
  cases r.symm.trans r'
  cases ins_unique j j'
  exact ⟨_, k, k'⟩

end NistP.GoSmall.Words

namespace NistP.GoSmall.Trace.Link.Tie
open Isa NistP.GoSmall.Words NistP.Edge NistP.Edge.Sym
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-- What a call shows on zeros, with d for its integers. -/
def shows (P : Edge.Program) (u : Edge.Sym.Sum) (d : W) : Option (List Edge.Event) :=
  match run P (fun _ _ _ => none) 100 u.name (passed P u.objs (fun _ => d) u.params) ⟨#[], laid P u.objs fun _ => [], []⟩ with
  | some (.ok _, s) => if s.vars == #[] then some s.seen else none
  | _ => none

/-- The places of all integers. -/
def integers (u : Edge.Sym.Sum) : List Nat := (u.params.zipIdx.filter (·.1 == .word)).map (·.2)

def leaks (P : Edge.Program) (u : Edge.Sym.Sum) : Bool :=
  let a (d : W) := passed P u.objs (fun _ => d) u.params
  ((a 0 ++ a 2).all (·.before (laid P u.objs fun _ => []).size) && publicArgs (integers u) (a 0) == publicArgs (integers u) (a 2)) &&
  match shows P u 0, shows P u 2 with
  | some a, some b => a != b
  | _, _ => false

theorem not_quiet {P u} (h : leaks P u = true) : ¬ Quiet P (fun _ _ _ => none) u.name (integers u) [] := fun ⟨shown, q⟩ => by
  simp only [leaks, Bool.and_eq_true, List.all_eq_true, List.mem_append, beq_iff_eq] at h
  obtain ⟨⟨a, p⟩, h⟩ := h
  have one (d : W) (hd : d = 0 ∨ d = 2) (s) (e : shows P u d = some s) : s = shown (laid P u.objs fun _ => []).size (publicArgs (integers u) (passed P u.objs (fun _ => d) u.params)) := by
    unfold shows at e
    split at e; swap; · cases e
    rename_i v t r
    obtain ⟨vars, m', seen⟩ := t
    split at e; swap; · cases e
    rename_i c
    cases (by simpa using c : vars = #[])
    cases e
    exact (q _ _ v m' _ (laid_loaded _ _ _) (fun x hx => a x (by rcases hd with rfl | rfl; exacts [.inl hx, .inr hx])) (runs_iff.2 ⟨_, r⟩)).1
  split at h; swap; · cases h
  rename_i s t hs ht
  exact bne_iff_ne.1 h ((one 0 (.inl rfl) s hs).trans (p ▸ (one 2 (.inr rfl) t ht).symm))

def pick4 : Edge.Sym.Sum := fn "pick384_4" [.o 6, .o 6, .i 48, .w]
def entry4 : Edge.Sym.Sum := fn "entryTrios384_4" [.x 9, .x 9, .i 64, .w]

/-- STATUS: with their digits taken as secret, `pick` and `entry` are not quiet, by the definition. -/
theorem digit_shows : ¬ Quiet (Elements.textOn false) (fun _ _ _ => none) "pick384_4" [3] [] ∧ ¬ Quiet Varm64.text (fun _ _ _ => none) "entryTrios384_4" [3] [] :=
  ⟨Elements.textOn_false.trans Elements.text_eq ▸ not_quiet (u := pick4) (by kernel_decide), Varm64.text_eq ▸ not_quiet (u := entry4) (by kernel_decide)⟩

/-- STATUS: a program without the function has no relation, not even the empty one. -/
theorem no_text {u R} : ¬ ActsOn ⟨[], []⟩ u (fun _ => True) R := fun a => by
  obtain ⟨l, i, p⟩ := premises ⟨[], []⟩ a.1 (c := fun i => .replicate (width (u.objs.getD i default)) 0)
    (fun i h e => ⟨by simp [List.getD_eq_getElem?_getD, e], fun x hx => by rw [List.eq_of_mem_replicate hx]; exact Nat.pow_pos (by decide)⟩) fun _ => 0
  obtain ⟨v, m, ⟨s, r⟩, -⟩ := a.2 (fun _ _ _ => none) _ _ _ l i p trivial
  obtain ⟨n, r⟩ := runs_iff.1 r
  cases n
  · cases r
  · simp only [run, List.lookup] at r; rw [bind_run] at r; cases r

def unit6 : ℕ → List W := fun _ => [1, 0, 0, 0, 0, 0]
def step9 : ℕ → List W := fun i => [BitVec.ofNat 64 i, 0, 0, 0, 0, 0, 0, 0, 0]

/-- STATUS: entries of the table with a wrong relation are false: the text of add under sub, that of `words.sub` with its operands exchanged, that of `isZero` under `inRange`. -/
theorem wrong_entries (arm) :
    ¬ ActsOn (Text.elements.program arm) (fn "element384.add" [.o 6, .i 6, .i 6] true) (fun _ => True) (Rel.flat params384 (forms384 {}) .sub) ∧
    ¬ ActsOn (Text.modulus.program arm) (fn "words.sub" [.o 9, .i 9, .i 9] false true) (fun _ => True) (fun x => Rel.flat params384 (forms384 {}) .diff (x.drop 9 ++ x.take 9)) ∧
    ¬ ActsOn (Text.modulus.program arm) (fn "words.isZero" [.i 9] false true) (fun _ => True) (Rel.flat params384 (forms384 {}) (.inRange params384.n)) := by
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_⟩
  · have a : ActsOn (Text.elements.program arm) (fn "element384.add" [.o 6, .i 6, .i 6] true) (fun _ => True) (Rel.flat params384 (forms384 {}) .add) := Elements.add384_acts.as (by closed)
    obtain ⟨y, p, q⟩ := a.both b (c := unit6) (.of (by decide +kernel)) (fun _ => 0) trivial trivial
    rw [show given _ _ _ = unit6 0 ++ unit6 0 by decide +kernel] at p q
    replace p : binary params384 (forms384 {}) (· + ·) _ _ := p
    replace q : binary params384 (forms384 {}) (· - ·) _ _ := q
    have o : Bounded (forms384 {}) params384.p 7 (unit6 0) := ⟨rfl, by decide +kernel⟩
    have := (p (unit6 0) (unit6 0) rfl rfl rfl o o).2.symm.trans (q (unit6 0) (unit6 0) rfl rfl rfl o o).2
    rw [show val (radix (forms384 {})) (unit6 0) = 1 by decide +kernel] at this
    beta_reduce at this
    rw [sub_self, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd (by decide) this) (by decide +kernel)
  · have a : ActsOn (Text.modulus.program arm) (fn "words.sub" [.o 9, .i 9, .i 9] false true) (fun _ => True) (Rel.flat params384 (forms384 {}) .diff) := Modulus.sub.as (by closed)
    obtain ⟨y, p, q⟩ := a.both b (c := step9) (.of (by decide +kernel)) (fun _ => 0) trivial trivial
    rw [show given _ _ _ = step9 1 ++ step9 2 by decide +kernel] at p q
    simp only [Rel.flat] at p q
    obtain ⟨z, k, e, l, a1, -⟩ := p (step9 1) (step9 2) rfl rfl rfl
    obtain ⟨z', k', e', l', a', -⟩ := q (step9 2) (step9 1) (by decide +kernel) rfl rfl
    have := List.append_inj_right (e.symm.trans e') (l.trans l'.symm)
    rw [a1, a'] at this; revert this; decide +kernel
  · have a : ActsOn (Text.modulus.program arm) (fn "words.isZero" [.i 9] false true) (fun _ => True) (Rel.flat params384 (forms384 {}) .isZero) := Modulus.isZero.as (by closed)
    obtain ⟨y, p, q⟩ := a.both b (c := step9) (.of (by decide +kernel)) (fun _ => 0) trivial trivial
    rw [show given _ _ _ = step9 0 by decide +kernel] at p q
    simp only [Rel.flat] at p q
    have := (p rfl).symm.trans (q rfl); revert this; decide +kernel

/-- STATUS: the conditions of `pick` and `entry`, and the bounds under which mul is stated, are met by calls that run. -/
theorem conditions (arm X) :
    (∃ m args v m', (Elements.textOn arm).Loaded m ∧ Ran (Elements.textOn arm) X "pick384_4" args m v m') ∧
    (∃ m args v m', Varm64.text.Loaded m ∧ Ran Varm64.text X "entryTrios384_4" args m v m') ∧
    (∃ m args v m' y, (Elements.textOn arm).Loaded m ∧ Ran (Elements.textOn arm) X "element521.mul" args m v m' ∧ Weight 1 y ∧ (val 58 y : ZMod params521.p) = val 58 (List.replicate 9 (2 ^ 59)) * val 58 (List.replicate 9 (2 ^ 59))) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, a, v, m', -, l, r, -⟩ := (Elements.pick384_4_acts (arm := arm)).met (c := fun i => .replicate (if i = 2 then 48 else 6) 0) (.of (by decide +kernel)) (fun _ => 7) (by unfold Digit; decide +kernel) X
    exact ⟨m, a, v, m', l, r⟩
  · obtain ⟨m, a, v, m', -, l, r, -⟩ := Varm64.entryTrios384_4.met (c := fun i => .replicate (if i = 2 then 64 else 9) 0) (.of (by decide +kernel)) (fun _ => 7) (by unfold Named; decide +kernel) X
    exact ⟨m, a, v, m', l, r⟩
  · obtain ⟨m, a, v, m', y, l, r, k⟩ := ActsOn.met (Elements.mul521_acts (arm := arm)) (c := fun _ => .replicate 9 (2 ^ 59)) (.of (by decide +kernel)) (fun _ => 0) trivial X
    have w : Weight 7 (List.replicate 9 (2 ^ 59 : W)) := by unfold Weight; decide +kernel
    exact ⟨m, a, v, m', y, l, r, k _ _ (by decide +kernel) rfl rfl w w⟩

end NistP.GoSmall.Trace.Link.Tie
