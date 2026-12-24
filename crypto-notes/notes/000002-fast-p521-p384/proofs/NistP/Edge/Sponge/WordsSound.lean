import NistP.Edge.Sponge.Words
import NistP.Edge.Layers
set_option linter.deprecated false
/-! # The evaluator on words is sound -/
namespace NistP.Edge

namespace Mem
/-- All of a block but its contents. -/
def shape (m : Mem) (b : Nat) : Option (Nat × Bool × Nat × Option Nat) :=
  m[b]?.map fun x => (x.cells.size, x.writable, x.align, x.addr)

theorem size_foldl_set (o : Nat) : ∀ (l : List (Cell × Nat)) (c : Array Cell),
    (l.foldl (fun c y => c.setIfInBounds (o + y.2) y.1) c).size = c.size
  | [], _ => rfl
  | _ :: l, c => by rw [List.foldl_cons, size_foldl_set o l]; simp

theorem shape_put (m : Mem) (p : Ptr) (l : List Cell) (b : Nat) : (m.write p l).shape b = m.shape b := by
  simp only [shape, getElem?_write, Option.map_map]
  congr 1; funext x
  simp only [Function.comp]
  split <;> simp [size_foldl_set]

theorem get_shrink (m : Mem) (k b : Nat) (h : b < k) : (m.shrink k)[b]? = m[b]? := by
  simp [Array.getElem?_extract]; omega

theorem shape_push (m : Mem) (x : Block) (b : Nat) (h : b < m.size) : Mem.shape (m.push x) b = m.shape b := by
  simp [shape, Array.getElem?_push, Nat.ne_of_lt h]

theorem ext_shape {m m' : Mem} (hs : m.size = m'.size) (h1 : ∀ b, b < m.size → m.shape b = m'.shape b)
    (h2 : ∀ b o, b < m.size → o < m.extent b → m.cell b o = m'.cell b o) : m = m' := by
  apply Array.ext hs
  intro b hb hb'
  have e := h1 b hb
  have c := fun o => h2 b o hb
  simp only [shape, extent, cell, Array.getElem?_eq_getElem hb, Array.getElem?_eq_getElem hb', Option.map_some, Option.some.injEq,
    Prod.mk.injEq, Option.getD_some, Option.bind_some] at e c
  generalize m[b] = x at *
  generalize m'[b] = y at *
  obtain ⟨c1, w1, a1, d1⟩ := x
  obtain ⟨c2, w2, a2, d2⟩ := y
  obtain ⟨e1, rfl, rfl, rfl⟩ := e
  congr 1
  apply Array.ext e1
  intro i hi hi'
  simpa [hi, hi'] using c i hi

theorem aligned_step {m : Mem} {b o : Nat} (h : m.aligned b o 8 = true) (j : Nat) : m.aligned b (o + 8 * j) 8 = true := by
  unfold aligned at h ⊢
  cases e : m[b]? with
  | none => simp [e] at h
  | some x =>
    simp only [e, Option.map_some, Option.getD_some, Block.aligned] at h ⊢
    split at h <;> simp at h ⊢ <;> omega
end Mem

namespace Words
open Sponge (byte)

/-- The words and the state at the start, and where the regions lie. -/
structure Ghost where
  σ : Nat → UInt64
  v0 : Array Val
  m0 : Mem
  blk : Nat → Nat
  off : Nat → Nat
  γ : Nat → Nat

structure Ghost.Ok (G : Ghost) (C : Ctx) : Prop where
  vars : G.v0.size = C.vars
  inj : ∀ j k, j < C.given → k < C.given → G.blk j = G.blk k → j = k
  old : ∀ k, k < C.given → G.blk k < G.m0.size
  new : ∀ k, C.given ≤ k → G.blk k = G.m0.size + (k - C.given) ∧ G.off k = 0
  globs : ∀ g k, C.globs.lookup g = some k → k < C.given ∧ G.blk k = G.γ g ∧ G.off k = 0
  pos : 0 < C.given
  name : ∀ j t, (C.name j t).den G.σ = t.den G.σ

variable (G : Ghost) (C : Ctx)

def cap (L : List Nat) (k : Nat) : Nat := if k < C.given then G.m0.extent (G.blk k) else 8 * L.getD k 0

def SVal.Rel (L : List Nat) : SVal → Val → Prop
  | .keep, _ | .junk, _ => True
  | .num n, x => x = .int n
  | .word t, x => x = .int (t.den G.σ).toNat
  | .ptr k lo hi off, x => ∃ q, x = .ptr q ∧ q.blk = G.blk k ∧ q.off = G.off k + off ∧ q.lo ≤ G.off k + lo ∧
      G.off k + hi ≤ q.hi ∧ q.hi ≤ cap G C L k ∧ hi ≤ 8 * L.getD k 0 ∧ k < L.length

structure Rel (L : List Nat) (S : St) (v : Array Val) (m : Mem) : Prop where
  lens : S.regs.map (·.1) = L
  nvars : v.size = C.vars
  vars : ∀ x w, x < C.vars → S.vars.get x = some w → ∃ y, v[x]? = some y ∧ w.Rel G C L y ∧ (w = .keep → G.v0[x]? = some y ∧ y.before G.m0.size = true)
  size : m.size = G.m0.size + (L.length - C.given) ∧ C.given ≤ L.length
  fit : ∀ k, k < L.length → m.extent (G.blk k) = cap G C L k ∧ G.off k + 8 * L.getD k 0 ≤ cap G C L k ∧
    m.aligned (G.blk k) (G.off k) 8 = true ∧ (k = 0 ∨ C.given ≤ k → m.opened (G.blk k) = true)
  words : ∀ k j t, S.at k j = some t → ∀ i, i < 8 →
    m.cell (G.blk k) (G.off k + 8 * j + i) = .byte (byte (t.den G.σ).toNat i)
  frame : ∀ b, b < G.m0.size → m.shape b = G.m0.shape b ∧
    ∀ o, ¬(b = G.blk 0 ∧ G.off 0 ≤ o ∧ o < G.off 0 + 8 * L.getD 0 0) → m.cell b o = G.m0.cell b o

variable {G C}

theorem Ghost.Ok.inj' (h : G.Ok C) {j k : Nat} (e : G.blk j = G.blk k) : j = k := by
  by_cases hj : j < C.given <;> by_cases hk : k < C.given
  · exact h.inj j k hj hk e
  · have := h.old j hj; have := (h.new k (by omega)).1; omega
  · have := h.old k hk; have := (h.new j (by omega)).1; omega
  · have := (h.new k (by omega)).1; have := (h.new j (by omega)).1; omega

theorem Rel.blk_lt (ok : G.Ok C) {L S v m} (r : Rel G C L S v m) {k : Nat} (hk : k < L.length) : G.blk k < m.size := by
  have := r.size
  by_cases h : k < C.given
  · have := ok.old k h; omega
  · have := (ok.new k (by omega)).1; omega

theorem term_rel {L w x t} (h : SVal.Rel G C L w x) (e : w.term = some t) : x = .int (t.den G.σ).toNat := by
  cases w with
  | word u => cases e; exact h
  | num n =>
    simp only [SVal.term] at e
    split at e
    · cases e; simp only [SVal.Rel] at h; rw [h, Term.den, UInt64.toNat_ofNat', Nat.mod_eq_of_lt ‹_›]
    · cases e
  | _ => cases e

theorem xor_ones (a : UInt64) : a.toNat ^^^ 18446744073709551615 = (~~~a).toNat := by
  have : ~~~a = a ^^^ 18446744073709551615 := by
    apply UInt64.toBitVec_inj.1
    simp only [UInt64.toBitVec_not, UInt64.toBitVec_xor]
    exact (BitVec.xor_allOnes (x := a.toBitVec)).symm
  rw [this, UInt64.toNat_xor]; rfl

theorem binop_rel {L o t a b w x y} (e : binop o t a b = some w) (ha : SVal.Rel G C L a x) (hb : SVal.Rel G C L b y) :
    ∃ p q r, x = .int p ∧ y = .int q ∧ o.eval t p q = some r ∧ w.Rel G C L (.int r) := by
  unfold binop at e
  split at e
  · obtain ⟨r, h, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨_, _, r, ha, hb, h, rfl⟩
  · split at e
    · cases e; exact ⟨_, _, _, term_rel ha ‹_›, hb, rfl, congrArg Val.int (xor_ones _)⟩
    · cases e; exact ⟨_, _, _, term_rel ha ‹_›, term_rel hb ‹_›, rfl, congrArg Val.int (UInt64.toNat_xor ..).symm⟩
    · cases e; exact ⟨_, _, _, term_rel ha ‹_›, term_rel hb ‹_›, rfl, congrArg Val.int (UInt64.toNat_and ..).symm⟩
    · cases e; exact ⟨_, _, _, term_rel ha ‹_›, term_rel hb ‹_›, rfl, congrArg Val.int (UInt64.toNat_or ..).symm⟩
    · split at e <;> cases e
      rename_i u n _ _ h
      simp only [u64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
      refine ⟨_, _, _, term_rel ha ‹_›, hb, Op.shl_wrap h.1.1.2 h.1.2 (by omega), congrArg Val.int ?_⟩
      rw [h.1.1.1, Term.den, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n) h.2]
    · split at e <;> cases e
      rename_i u n _ _ h
      simp only [u64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
      refine ⟨_, _, _, term_rel ha ‹_›, hb, Op.shr_unsigned h.1.2 (by omega) (by rw [h.1.1]; exact UInt64.toNat_lt _), congrArg Val.int ?_⟩
      rw [Term.den, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (a := n) h.2]
    · cases e

theorem at_lt {S : St} {k j t} (h : S.at k j = some t) : k < S.regs.length ∧ j < S.len k := by
  unfold St.at at h
  split at h
  · refine ⟨Nat.lt_of_not_le fun hk => ?_, ‹_›⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk, Tab.get] at h
  · cases h

theorem Rel.len {L S v m} (r : Rel G C L S v m) (k : Nat) : S.len k = L.getD k 0 := by
  rw [← r.lens, St.len]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases S.regs[k]? <;> rfl

theorem Rel.length {L S v m} (r : Rel G C L S v m) : S.regs.length = L.length := by rw [← r.lens]; simp

theorem at_put {S : St} {k j t k' j' u} (h : (S.put k j t).at k' j' = some u) :
    k' = k ∧ j' = j ∧ u = t ∨ ¬(k' = k ∧ j' = j) ∧ S.at k' j' = some u := by
  have hk := (at_lt h).1
  simp only [St.put, List.length_set] at hk
  simp only [St.at, St.put, St.len, List.getD_eq_getElem?_getD, List.getElem?_set] at h ⊢
  by_cases e : k = k'
  · subst e
    simp only [hk, ite_true, Option.getD_some, Tab.get_set] at h
    split at h
    · rename_i c
      by_cases e2 : j = j'
      · subst e2
        simp only [ite_true] at h
        generalize Tab.get _ j = z at h
        cases z <;> simp at h
        exact .inl ⟨rfl, rfl, h.symm⟩
      · simp only [e2, ite_false] at h; exact .inr ⟨fun x => e2 x.2.symm, by rw [if_pos c]; exact h⟩
    · cases h
  · simp only [e, ite_false] at h; exact .inr ⟨fun x => e x.1.symm, h⟩

theorem Rel.set {L S v m} (r : Rel G C L S v m) {x w y} (hx : x < C.vars) (hw : w ≠ .keep) (h : SVal.Rel G C L w y) :
    Rel G C L { S with vars := S.vars.set x w } (v.setIfInBounds x y) m :=
  { r with
    nvars := by simpa using r.nvars
    vars := fun z u hz e => by
      simp only [Tab.get_set, Array.getElem?_setIfInBounds] at e ⊢
      have := r.nvars
      by_cases c : x = z
      · subst c
        simp only [ite_true, show x < v.size by omega, Option.some.injEq, Option.map_eq_some_iff] at e ⊢
        obtain ⟨_, -, rfl⟩ := e; exact ⟨y, rfl, h, fun c => absurd c hw⟩
      · simp only [c, ite_false] at e ⊢; exact r.vars z u hz e }

theorem Rel.ok (ok : G.Ok C) {L S v m} (r : Rel G C L S v m) {k lo hi off q} (h : SVal.Rel G C L (.ptr k lo hi off) (.ptr q))
    (h1 : lo ≤ off) (h2 : off + 8 ≤ hi) (h3 : off % 8 = 0) : m.ok q 8 8 = true := by
  obtain ⟨q', e, a, b, c, d, f, g, hk⟩ := h
  cases e
  obtain ⟨f1, -, f3, -⟩ := r.fit k hk
  rw [Mem.ok_iff, a, b]
  refine ⟨r.blk_lt ok hk, by omega, by omega, by omega, ?_⟩
  have := Mem.aligned_step f3 (off / 8)
  rwa [show 8 * (off / 8) = off by omega] at this

theorem Rel.load {L S v m} (r : Rel G C L S v m) {k lo hi off q t} (h : SVal.Rel G C L (.ptr k lo hi off) (.ptr q))
    (h3 : off % 8 = 0) (e : S.at k (off / 8) = some t) : decode (m.read q 8) = some (.int (t.den G.σ).toNat) := by
  obtain ⟨q', e', a, b, -⟩ := h
  cases e'
  have : m.read q 8 = bytes (le 8 (t.den G.σ).toNat) := by
    simp only [Mem.read_eq, bytes, le, List.map_map]
    apply List.map_congr_left
    intro i hi
    have := r.words k _ t e i (by simpa using hi)
    rw [a, b, show G.off k + off + i = G.off k + 8 * (off / 8) + i by omega, this]; rfl
  rw [this, decode_bytes, unle_le, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]

theorem Rel.store (ok : G.Ok C) {L S v m} (r : Rel G C L S v m) {k lo hi off q} (t : Term)
    (h : SVal.Rel G C L (.ptr k lo hi off) (.ptr q)) (h2 : off + 8 ≤ hi) (h3 : off % 8 = 0) (h4 : k = 0 ∨ C.given ≤ k) :
    Rel G C L (S.put k (off / 8) t) v (m.write q (bytes (le 8 (t.den G.σ).toNat))) := by
  obtain ⟨q', e, a, b, c, d, f, g, hk⟩ := h
  cases e
  obtain ⟨f1, f2, -⟩ := r.fit k hk
  refine { r with lens := ?_, size := by simpa using r.size, fit := by simpa using r.fit, words := ?_, frame := ?_ }
  · rw [← r.lens, St.put]
    apply List.ext_getElem? ; intro i
    simp only [List.getElem?_map, List.getElem?_set]
    split
    · subst i; split <;> simp_all [St.len]
    · rfl
  · intro k' j' u e i hi
    rw [Mem.cell_write]
    rcases at_put e with ⟨rfl, rfl, rfl⟩ | ⟨n, e⟩
    · rw [if_pos ⟨a.symm, by omega, by simp; omega, by omega⟩, show G.off k' + 8 * (off / 8) + i - q.off = i by omega]
      simp [bytes, le, hi, byte]
    · rw [if_neg, r.words k' j' u e i hi]
      rintro ⟨x1, x2, x3, -⟩
      obtain rfl := ok.inj' (x1.trans a)
      simp at x3
      exact n ⟨rfl, by omega⟩
  · intro b' hb
    refine ⟨by rw [Mem.shape_put]; exact (r.frame b' hb).1, fun o ho => ?_⟩
    rw [Mem.cell_write, if_neg, (r.frame b' hb).2 o ho]
    rintro ⟨x1, x2, x3, -⟩
    simp at x3
    rcases h4 with rfl | h4
    · exact ho ⟨x1.trans a, by omega, by omega⟩
    · have := (ok.new k h4).1; omega

theorem getD_append {L : List Nat} {n k : Nat} (h : k < L.length) : (L ++ [n]).getD k 0 = L.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem cap_append {L : List Nat} {n k : Nat} (h : k < L.length) : cap G C (L ++ [n]) k = cap G C L k := by
  simp [cap, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem SVal.Rel.grow {L n w y} (h : SVal.Rel G C L w y) : SVal.Rel G C (L ++ [n]) w y := by
  cases w with
  | ptr k lo hi off =>
    obtain ⟨q, e, a, b, c, d, f, g, hk⟩ := h
    refine ⟨q, e, a, b, c, d, by rwa [cap_append hk], ?_, by simp; omega⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hk] using g
  | _ => exact h

theorem SVal.Rel.shrink (ok : G.Ok C) {L n w y b} (hb : b = G.m0.size + (L.length - C.given)) (hg : C.given ≤ L.length)
    (h : SVal.Rel G C (L ++ [n]) w y) : SVal.Rel G C L (w.outlive L.length) (y.outlive b) := by
  cases w with
  | ptr k lo hi off =>
    simp only [SVal.outlive]
    split
    · rename_i hk
      obtain ⟨q, rfl, a, b', c, d, f, g, -⟩ := h
      have : q.blk < b := by
        by_cases h : k < C.given
        · have := ok.old k h; omega
        · have := (ok.new k (by omega)).1; omega
      refine ⟨q, by simp [Val.outlive, Val.before, this], a, b', c, d, by rwa [cap_append hk] at f, ?_, hk⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hk] using g
    · trivial
  | num _ | word _ => simp only [SVal.Rel, SVal.outlive] at h ⊢; subst h; rfl
  | _ => trivial

theorem Rel.birth (ok : G.Ok C) {L S v m} (r : Rel G C L S v m) {x n al} (hx : x < C.vars) (hn : n % 8 = 0) (ha : al % 8 = 0) :
    Rel G C (L ++ [n / 8]) ⟨S.vars.set x (.ptr S.regs.length 0 n 0), S.regs ++ [(n / 8, .make (n / 8) fun _ => none)]⟩
      (v.setIfInBounds x (.ptr ⟨m.size, 0, n, 0⟩)) (m.push ⟨.replicate n .unset, true, al, none⟩) := by
  have hs := r.size
  have hl := r.length
  have new := ok.new L.length hs.2
  have pos := ok.pos
  have r1 : Rel G C (L ++ [n / 8]) ⟨S.vars, S.regs ++ [(n / 8, .make (n / 8) fun _ => none)]⟩ v (m.push ⟨.replicate n .unset, true, al, none⟩) := by
    refine ⟨by simp [r.lens], r.nvars, fun z u hz e => ?_, by simp; omega, fun k hk => ?_, fun k j t e i hi => ?_, fun b hb => ?_⟩
    · obtain ⟨y, a, b, c⟩ := r.vars z u hz e; exact ⟨y, a, b.grow, c⟩
    · rw [Mem.extent_push, Mem.aligned_push, Mem.opened_push]
      by_cases h : k < L.length
      · have := r.blk_lt ok h
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), cap_append h]
        simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left h] using r.fit k h
      · obtain rfl : k = L.length := by simp at hk; omega
        rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), new.2]
        simp [cap, show ¬ L.length < C.given by omega, Block.aligned, ha]; omega
    · have hk : k < L.length := by
        have := at_lt e
        by_cases h : k < L.length
        · exact h
        · obtain rfl : k = S.regs.length := by simp at this; omega
          simp [St.at, List.getD_eq_getElem?_getD] at e
          cases h : (Tab.make (n / 8) fun _ => (none : Option Term)).get j with
          | none => simp [h] at e
          | some z => rw [h, Tab.get_build _ _ _ _ h] at e; simp at e
      have := r.blk_lt ok hk
      rw [Mem.cell_push, if_neg (by omega)]
      refine r.words k j t ?_ i hi
      simpa [St.at, St.len, List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < S.regs.length by omega)] using e
    · rw [Mem.shape_push _ _ _ (by omega)]
      refine ⟨(r.frame b hb).1, fun o ho => ?_⟩
      rw [Mem.cell_push, if_neg (by omega)]
      refine (r.frame b hb).2 o ?_
      rwa [getD_append (by omega)] at ho
  refine r1.set hx (by simp) ⟨_, rfl, by rw [hl]; dsimp only; omega, by rw [hl, new.2], by simp, by rw [hl, new.2]; simp, ?_, ?_, by simp; omega⟩
  · simp [hl, cap, show ¬ L.length < C.given by omega]; omega
  · simp [hl]; omega

theorem Rel.end (ok : G.Ok C) {L n S v m b} (r : Rel G C (L ++ [n]) S v m) (hb : b = G.m0.size + (L.length - C.given))
    (hg : C.given ≤ L.length) :
    Rel G C L ⟨S.vars.map (·.outlive L.length), S.regs.take L.length⟩ (v.map (·.outlive b)) (m.shrink b) := by
  have hs := r.size
  have pos := ok.pos
  simp only [List.length_append, List.length_singleton] at hs
  have lt : ∀ k, k < L.length → G.blk k < b := fun k hk => by
    by_cases h : k < C.given
    · have := ok.old k h; omega
    · have := (ok.new k (by omega)).1; omega
  refine ⟨?_, by simpa using r.nvars, fun z u hz e => ?_, by simp; omega, fun k hk => ?_, fun k j t e i hi => ?_, fun b' hb' => ?_⟩
  · rw [List.map_take, r.lens]; simp
  · simp only [Tab.get_map, Option.map_eq_some_iff] at e
    obtain ⟨u', e, rfl⟩ := e
    obtain ⟨y, a, c, d⟩ := r.vars z u' hz e
    refine ⟨y.outlive b, by simp [a], c.shrink ok hb hg, fun h => ?_⟩
    have h' : u' = .keep := by cases u' <;> simp [SVal.outlive] at h ⊢; split at h <;> cases h
    obtain ⟨d1, d2⟩ := d h'
    rw [Ly.outlive_of (by cases y <;> simp [Val.before] at d2 ⊢; omega)]
    exact ⟨d1, d2⟩
  · have := r.fit k (by simp; omega)
    rw [cap_append hk] at this
    simpa [Mem.extent, Mem.aligned, Mem.opened, Mem.get_shrink _ _ _ (lt k hk), List.getD_eq_getElem?_getD,
      List.getElem?_append_left hk, -Array.shrink_eq_take] using this
  · have hk : k < L.length := by have := (at_lt e).1; simp at this; omega
    simp only [Mem.cell, Mem.get_shrink _ _ _ (lt k hk)]
    refine r.words k j t ?_ i hi
    simpa [St.at, St.len, List.getD_eq_getElem?_getD, List.getElem?_take, hk] using e
  · simp only [Mem.cell, Mem.shape, Mem.get_shrink _ _ _ (show b' < b by omega)]
    refine ⟨(r.frame b' hb').1, fun o ho => (r.frame b' hb').2 o ?_⟩
    rwa [getD_append (by omega)]

def Out.Post (G : Ghost) (C : Ctx) (L : List Nat) (Q : Val → Array Val → Mem → Prop) (J : Jump → Array Val → Mem → Prop) :
    Out → Array Val → Mem → Prop
  | .val w, v, m => ∀ x, w.Rel G C L x → Q x v m
  | .brk, v, m => J .brk v m

theorem withVal_some {r f o} (h : withVal r f = some o) : ∃ w S, r = some (.val w, S) ∧ f w S = some o := by
  unfold withVal at h; split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

theorem andThen_some {r f o} (h : andThen r f = some o) :
    (∃ w S, r = some (.val w, S) ∧ f w S = some o) ∨ ∃ S, r = some (.brk, S) ∧ o = (.brk, S) := by
  rcases r with _ | ⟨_ | _, S⟩
  · cases h
  · exact .inl ⟨_, _, rfl, h⟩
  · cases h; exact .inr ⟨_, rfl, rfl⟩

def Sound (G : Ghost) (C : Ctx) (P : Program) (X : Outside) (ρ : String → String) (f : Nat) : Prop :=
  ∀ c S o S' L v m Q J, ex C f c S = some (o, S') → Rel G C L S v m →
    (∀ v' m', Rel G C L S' v' m' → o.Post G C L Q J v' m') → Wp P X (c.rename ρ G.γ) v m Q J

theorem sound (ok : G.Ok C) (P : Program) (X : Outside) (ρ : String → String) (f : Nat) : Sound G C P X ρ f := by
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro c S o S' L v m Q J e r k
  cases f with
  | zero => cases e
  | succ f =>
  have ih := IH f (Nat.lt_succ_self f)
  rw [ex] at e
  unfold one at e
  split at e
  · cases e; exact Wp.unset (k _ _ r _ trivial)
  · cases e; exact Wp.num (k _ _ r _ rfl)
  · rename_i g
    obtain ⟨j, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨a, b, c⟩ := ok.globs g j h
    have hj : j < L.length := by have := r.size; omega
    obtain ⟨f1, f2, -⟩ := r.fit j hj
    have lt := r.blk_lt ok hj
    rw [b] at lt f1
    apply Wp.glob
    simp only [Mem.extent, Array.getElem?_eq_getElem lt, Option.map_some, Option.getD_some, Opt_some] at f1 ⊢
    exact k _ _ r _ ⟨_, rfl, b.symm, by simp [c], by simp, by rw [r.len]; dsimp only; omega, by dsimp only; omega, by rw [r.len]; omega, hj⟩
  · rename_i x
    unfold doGet at e
    cases hw : S.vars.get x with
    | none => simp [hw] at e
    | some w =>
    rw [hw, Option.getD_some] at e
    have hx : x < C.vars := Nat.lt_of_not_le fun h => by cases w <;> simp [Nat.not_lt.2 h] at e
    obtain ⟨y, a, b, -⟩ := r.vars x _ hx hw
    apply Wp.get
    have : y ≠ .unset := by
      rintro rfl
      cases w <;> simp [SVal.Rel] at e b
    rw [a, Option.filter_some, if_pos (by simpa using this)]
    simp only [hx, ite_true] at e
    split at e <;> cases e
    exact k _ _ r _ b
  · unfold doSet at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    split at e <;> cases e
    rename_i h
    exact Wp.set (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ⟨by have := r.nvars; omega, k _ _ (r.set h.1 h.2 hx) x hx⟩)
  · unfold doBin at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    obtain ⟨w2, S2, e2, e⟩ := withVal_some e
    obtain ⟨u, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    refine Wp.bin (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ?_)
    obtain ⟨p, rfl⟩ : ∃ p, x = .int p := by
      cases w <;> first | exact ⟨_, hx⟩ | (exfalso; unfold binop at h; simp [SVal.term] at h)
    refine ih _ _ _ _ _ _ _ _ _ e2 r fun v m r y hy => ?_
    obtain ⟨p', q, z, a, rfl, c, d⟩ := binop_rel h hx hy
    cases a
    simp only [Nat'_int, c, Opt_some]
    exact k _ _ r _ d
  · unfold doCast at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    refine Wp.cast (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ?_)
    split at e
    · cases e; cases hx; exact k _ _ r _ rfl
    · split at e <;> cases e
      rename_i h
      simp only [u64, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      cases hx
      refine k _ _ r _ (congrArg Val.int ?_)
      rw [cast_unsigned h.1.2, h.2, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
    · cases e
  · unfold doStep at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    obtain ⟨w2, S2, e2, e⟩ := withVal_some e
    split at e
    · split at e <;> cases e
      rename_i h
      refine Wp.step (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ?_)
      obtain ⟨q, rfl, a, b, c, d, g⟩ := hx
      refine ih _ _ _ _ _ _ _ _ _ e2 r fun v m r y hy => ?_
      cases hy
      simp only [Nat'_int]
      refine ⟨by omega, by omega, k _ _ r _ ⟨_, rfl, a, by dsimp only; omega, c, d, g⟩⟩
    · cases e
  · split at e
    case h_2 => cases e
    unfold doNarrow at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    split at e
    · split at e <;> cases e
      rename_i h
      refine Wp.narrow (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ?_)
      obtain ⟨q, rfl, a, b, c, d, g, g', hk⟩ := hx
      refine Wp.num ⟨by omega, by omega, k _ _ r _ ⟨_, rfl, a, b, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by omega, hk⟩⟩
    · cases e
  · split at e
    case isFalse => cases e
    subst_vars
    unfold doLoad at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    split at e
    · split at e
      · rename_i h
        obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 e
        cases e
        refine Wp.load (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ?_)
        obtain ⟨q, rfl, -⟩ := id hx
        refine ⟨r.ok ok hx h.1 h.2.1 h.2.2, ?_⟩
        rw [r.load hx h.2.2 ht]
        exact k _ _ r _ rfl
      · cases e
    · cases e
  · split at e
    case isFalse => cases e
    subst_vars
    unfold doStore at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    obtain ⟨w2, S2, e2, e⟩ := withVal_some e
    split at e
    · split at e <;> cases e
      rename_i t ht h _
      refine Wp.store (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ?_)
      obtain ⟨q, rfl, a, -, -, -, -, -, hk⟩ := id hx
      refine ih _ _ _ _ _ _ _ _ _ e2 r fun v m r y hy => ?_
      obtain rfl := term_rel hy ht
      rw [encode_int]
      refine ⟨?_, by simp [bytes, Cell.before], k _ _ (ok.name _ t ▸ r.store ok _ hx h.2.1 h.2.2.1 h.2.2.2) _ hy⟩
      rw [Mem.room_iff, length_bytes, length_le, a]
      exact ⟨r.ok ok hx h.1 h.2.1 h.2.2.1, (r.fit _ hk).2.2.2 h.2.2.2⟩
    · cases e
  · split at e
    case h_2 => cases e
    unfold doScope at e
    split at e
    · rename_i h
      obtain ⟨⟨o1, S1⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine Wp.scope (Wp.num ⟨by have := r.nvars; omega, ih _ _ _ _ _ _ _ _ _ e1 (r.birth ok h.1 h.2.1 h.2.2) fun v' m' r' => ?_⟩)
      have := k _ _ (r.length ▸ r'.end ok r.size.1 r.size.2)
      cases o1 with
      | val w => exact fun x hx => this _ (r.length ▸ hx.shrink ok r.size.1 r.size.2)
      | brk => exact this
    · cases e
  · rcases andThen_some e with ⟨w, S1, e1, e⟩ | ⟨S1, e1, e⟩
    · exact Wp.seq (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r _ _ => ih _ _ _ _ _ _ _ _ _ e r k)
    · cases e; exact Wp.seq (ih _ _ _ _ _ _ _ _ _ e1 r k)
  · unfold doIte at e
    obtain ⟨w, S1, e1, e⟩ := withVal_some e
    refine Wp.ite (ih _ _ _ _ _ _ _ _ _ e1 r fun v m r x hx => ?_)
    split at e
    · cases hx
      split at e
      · subst_vars; exact ih _ _ _ _ _ _ _ _ _ e r k
      · rename_i h
        simp only [Val.truth, Opt_some, bne_iff_ne, ne_eq, h, not_false_eq_true, ite_true]
        exact ih _ _ _ _ _ _ _ _ _ e r k
    · cases e
  · rename_i body next
    refine Wp.loop (fun a v m => a ≤ f + 1 ∧ ∃ S, Rel G C L S v m ∧ ex C a (.loop body next) S = some (o, S')) id
      (a := f + 1) ⟨Nat.le_refl _, S, r, e⟩ fun a v m ⟨ha, S, r, e⟩ => ?_
    cases a with
    | zero => cases e
    | succ a =>
    have ih := IH a (by omega)
    replace e : doLoop (ex C a) body next S = _ := e
    unfold doLoop at e
    split at e
    · rename_i h
      rcases andThen_some h with ⟨w, S1, e1, e2⟩ | ⟨S1, -, e2⟩
      · exact ih _ _ _ _ _ _ _ _ _ e1 r fun v m r _ _ => ih _ _ _ _ _ _ _ _ _ e2 r fun v m r _ _ =>
          ⟨a, Nat.lt_succ_self a, by omega, _, r, e⟩
      · cases e2
    · rename_i h
      cases e
      rcases andThen_some h with ⟨w, S1, e1, e2⟩ | ⟨S1, e1, e2⟩
      · exact ih _ _ _ _ _ _ _ _ _ e1 r fun v m r _ _ => ih _ _ _ _ _ _ _ _ _ e2 r fun v m r => k _ _ r _ trivial
      · cases e2; exact ih _ _ _ _ _ _ _ _ _ e1 r fun v m r => k _ _ r _ trivial
    · cases e
  · cases e; exact Wp.brk (k _ _ r)
  · cases e

attribute [local simp] length_words

theorem getD_words : ∀ (w : List UInt64) (j i : Nat), i < 8 → (words w).getD (8 * j + i) 0 = byte (w.getD j 0).toNat i
  | [], _, _, _ => by simp [words, byte]
  | x :: w, 0, i, hi => by
    simp [words, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi, le, byte]
  | x :: w, j + 1, i, hi => by
    have := getD_words w j i hi
    simp only [words, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at this ⊢
    rw [List.getElem?_append_right (by simp; omega), length_le, show 8 * (j + 1) + i - 8 = 8 * j + i by omega, this]

/-- At the end the memory is that of the start with the words of the first region written. -/
theorem Rel.final (ok : G.Ok C) {L S v m} (r : Rel G C L S v m) (hl : L.length = C.given) {ts : List Term}
    (h0 : S.len 0 = ts.length) (h : (List.range ts.length).map (S.at 0) = ts.map some) {p : Ptr} (h1 : p.blk = G.blk 0) (h2 : p.off = G.off 0) :
    m = G.m0.write p (bytes (Edge.words (ts.map (·.den G.σ)))) := by
  have hs : m.size = G.m0.size := by have := r.size; omega
  have len : L.getD 0 0 = ts.length := by rw [← r.len, h0]
  apply Mem.ext_shape (by simp [hs]) (fun b hb => by rw [Mem.shape_put]; exact (r.frame b (by omega)).1)
  intro b o hb ho
  have ex : m.extent b = G.m0.extent b := by
    have := (r.frame b (by omega)).1
    simp only [Mem.shape, Mem.extent] at this ⊢
    cases e : m[b]? <;> cases e' : G.m0[b]? <;> simp_all
  rw [Mem.cell_write]
  split
  · rename_i c
    simp only [length_bytes, length_words, List.length_map] at c
    obtain ⟨rfl, c1, c2, -⟩ := c
    have hj : (o - p.off) / 8 < ts.length := by omega
    have := r.words 0 ((o - p.off) / 8) ts[(o - p.off) / 8] (by simpa [hj] using congrArg (·[(o - p.off) / 8]?) h)
      ((o - p.off) % 8) (Nat.mod_lt _ (by decide))
    rw [← h1, ← h2, show p.off + 8 * ((o - p.off) / 8) + (o - p.off) % 8 = o by omega] at this
    have g := getD_words (ts.map (·.den G.σ)) ((o - p.off) / 8) ((o - p.off) % 8) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at g
    rw [this]
    simp only [bytes, List.getD_eq_getElem?_getD, List.getElem?_map] at g ⊢
    rw [List.getElem?_eq_getElem (by simp; omega)] at g ⊢
    simp only [Option.getD_some, Option.map_some, List.getElem?_eq_getElem hj] at g ⊢
    rw [g]
  · rename_i c
    refine (r.frame b (by omega)).2 o fun ⟨a1, a2, a3⟩ => c ⟨by omega, by omega, ?_, by omega⟩
    simp; omega

/-- A region holds the bytes of these words. -/
theorem words_of_read {m : Mem} {p : Ptr} {w : List UInt64} (h : m.read p (8 * w.length) = bytes (words w)) {j i : Nat}
    (hj : j < w.length) (hi : i < 8) : m.cell p.blk (p.off + 8 * j + i) = .byte (byte (w.getD j 0).toNat i) := by
  have := congrArg (·[8 * j + i]?) h
  simp only [Mem.read_eq, bytes, List.getElem?_map] at this
  rw [List.getElem?_range (by omega), List.getElem?_eq_getElem (by simp; omega)] at this
  simp only [Option.map_some, Option.some.injEq] at this
  rw [Nat.add_assoc, this, ← getD_words w j i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl

/-! ## Two regions -/

def start (nv : Nat) (V : List (Nat × SVal)) (n0 : Nat) (t0 : Nat → Option Term) (n1 : Nat) (t1 : Nat → Option Term) : St :=
  ⟨.make nv fun x => (V.lookup x).getD .junk, [(n0, .make n0 t0), (n1, .make n1 t1)]⟩

def two (σ : Nat → UInt64) (v : Array Val) (m : Mem) (p q : Ptr) (γ : Nat → Nat) : Ghost :=
  ⟨σ, v, m, fun k => if k = 0 then p.blk else if k = 1 then q.blk else m.size + (k - 2),
    fun k => if k = 0 then p.off else if k = 1 then q.off else 0, γ⟩

/-- The run ends with the words `ts` in the first region; the variables of `W` have these values. -/
def ends (C : Ctx) (c : Code) (S : St) (ts : List Term) (W : List (Nat × SVal)) : Bool :=
  match ex C 1000 c S with
  | some (.val _, S) => S.len 0 == ts.length && (List.range ts.length).map (S.at 0) == ts.map some &&
      W.all fun y => y.1 < C.vars && S.vars.get y.1 == some y.2
  | _ => false

theorem ends_sound {nv gl name c V n0 t0 n1 t1 ts W} (h : ends ⟨nv, 2, gl, name⟩ c (start nv V n0 t0 n1 t1) ts W = true)
    {P X ρ γ v m Q J} (σ : Nat → UInt64) {p q : Ptr} (hv : v.size = nv)
    (hp : m.room p (8 * n0) 8 = true) (hq : m.ok q (8 * n1) 8 = true) (ne : p.blk ≠ q.blk)
    (hg : ∀ g k, gl.lookup g = some k → k = 1 ∧ q.blk = γ g ∧ q.off = 0) (hn : ∀ j t, (name j t).den σ = t.den σ)
    (h0 : ∀ j t, j < n0 → t0 j = some t → ∀ i, i < 8 → m.cell p.blk (p.off + 8 * j + i) = .byte (byte (t.den σ).toNat i))
    (h1 : ∀ j t, j < n1 → t1 j = some t → ∀ i, i < 8 → m.cell q.blk (q.off + 8 * j + i) = .byte (byte (t.den σ).toNat i))
    (hV : ∀ x w, V.lookup x = some w → ∃ y, v[x]? = some y ∧ w.Rel (two σ v m p q γ) ⟨nv, 2, gl, name⟩ [n0, n1] y ∧
      (w = .keep → y.before m.size = true))
    (k : ∀ w v', v'.size = nv →
      (∀ y ∈ W, ∃ z, v'[y.1]? = some z ∧ y.2.Rel (two σ v m p q γ) ⟨nv, 2, gl, name⟩ [n0, n1] z ∧ (y.2 = .keep → v[y.1]? = some z)) →
      Q w v' (m.write p (bytes (Edge.words (ts.map (·.den σ)))))) : Wp P X (c.rename ρ γ) v m Q J := by
  unfold ends at h
  split at h
  case h_2 => cases h
  rename_i S e
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have ⟨f1, f2, f3, f4⟩ := Ly.ok_facts (Ly.room_ok hp)
  have ⟨g1, g2, g3, g4⟩ := Ly.ok_facts hq
  have ok : (two σ v m p q γ).Ok ⟨nv, 2, gl, name⟩ := by
    refine ⟨hv, fun j k hj hk e => ?_, fun k hk => ?_, fun k hk => ?_, fun g' k e => ?_, Nat.zero_lt_two, hn⟩
    · rcases j with _ | _ | j <;> rcases k with _ | _ | k <;> simp [two] at e hj hk ⊢ <;> omega
    · rcases k with _ | _ | k <;> simp [two] at hk ⊢ <;> omega
    · simp only [two] at hk ⊢; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, a, b⟩ := hg _ _ e; exact ⟨Nat.one_lt_two, a, b⟩
  refine sound ok P X ρ _ c _ _ _ [n0, n1] v m Q J e ?_ fun v' m' r w _ => ?_
  · refine ⟨rfl, hv, fun y w hy e => ?_, by simp [two], fun j hj => ?_, fun j i t e b hb => ?_, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩
    · obtain rfl := Tab.get_build _ _ _ _ e
      cases l : V.lookup y with
      | none =>
        have : y < v.size := by rw [hv]; exact hy
        exact ⟨v[y], by simp [this], trivial, nofun⟩
      | some w => obtain ⟨z, b, c, d⟩ := hV y w l; exact ⟨z, b, c, fun h => ⟨b, d h⟩⟩
    · rcases j with _ | _ | j
      · exact ⟨rfl, by simp [cap, two]; omega, Ly.ok_aligned (Ly.room_ok hp), fun _ => Ly.room_opened hp⟩
      · exact ⟨rfl, by simp [cap, two]; omega, Ly.ok_aligned hq, by simp⟩
      · simp at hj; omega
    · have lt := at_lt e
      have key : ∀ {n} {f : Nat → Option Term}, ((Tab.make n f).get i).getD none = some t → f i = some t := fun {n f} e => by
        cases h : (Tab.make n f).get i with
        | none => simp [h] at e
        | some z => rw [h, Tab.get_build _ _ _ _ h] at e; exact e
      rcases j with _ | _ | j
      · exact h0 i t lt.2 (key (by rwa [St.at, if_pos lt.2] at e)) b hb
      · exact h1 i t lt.2 (key (by rwa [St.at, if_pos lt.2] at e)) b hb
      · have := lt.1; simp [start] at this; omega
  · rw [r.final ok rfl h.1.1 h.1.2 (p := p) rfl rfl]
    exact k w v' r.nvars fun y hy => let ⟨z, a, b, c⟩ := r.vars y.1 _ (h.2 y hy).1 (h.2 y hy).2; ⟨z, a, b, fun h => (c h).1⟩

theorem rel_first {σ v m p q γ C n0 n1} (hC : C.given = 2) (hp : m.ok p (8 * n0) 8 = true) :
    SVal.Rel (two σ v m p q γ) C [n0, n1] (.ptr 0 0 (8 * n0) 0) (.ptr p) :=
  have ⟨_, f2, f3, f4⟩ := Ly.ok_facts hp
  ⟨p, rfl, rfl, rfl, f2, f3, by simpa [cap, hC, two] using f4, Nat.le_refl _, Nat.zero_lt_two⟩

theorem rel_second {σ v m p q γ C n0 n1} (hC : C.given = 2) (hq : m.ok q (8 * n1) 8 = true) :
    SVal.Rel (two σ v m p q γ) C [n0, n1] (.ptr 1 0 (8 * n1) 0) (.ptr q) :=
  have ⟨_, f2, f3, f4⟩ := Ly.ok_facts hq
  ⟨q, rfl, rfl, rfl, f2, f3, by simpa [cap, hC, two] using f4, Nat.le_refl _, Nat.one_lt_two⟩

end Words
end NistP.Edge
