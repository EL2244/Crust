import Proof.Sha3.Loops
import Proof.Top.Worlds
import NistP.Edge.QuietPlan
import Witness.Top.Witness
import Proof.Top.Past
/-! # From the contracts of the routines to those of absorb and squeeze -/
namespace PQ.Sha3
open NistP.Edge Spec.Keccak Dsa.C PQ.Top
variable [Perm]

/-! ## The routines -/

omit [Perm] in
theorem fills_iff {ins ins' : List Bytes} : Fills (ins.map cells) ins' ↔ ins' = ins := by
  refine ⟨fun ⟨l, h⟩ => List.ext_getElem (by simpa using l.symm) fun i h1 h2 => ?_, fun e => e ▸ ⟨by simp, fun i hi => ?_⟩⟩
  · have := h i h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h2, Option.map_some, Option.getD_some] at this
    refine List.ext_getElem (by simpa [cells] using this.1.symm) fun j j1 j2 => ?_
    rcases this.2 j j1 with e | e <;> simp [cells, j2] at e
    exact e.symm
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact ⟨by simp [cells], fun j hj => .inl (by simp [cells, hj])⟩

omit [Perm] in
theorem fits_wide {g : Sig} {m a} (h : g.Fits m a) : g.Fits m a true := by
  obtain ⟨l, x, e, ok, ap⟩ := h
  refine ⟨l, x, e, fun y hy => ?_, ap⟩
  have w {n al} (k : m.ok y.at' n al = true) : m.ok (widen true m y.at') n al = true := by
    have f := Ly.ok_facts k
    exact Ly.ok_intro f.1 (Nat.le_refl _) ⟨Nat.zero_le _, Nat.le_trans f.2.2.1 f.2.2.2, Nat.le_refl _⟩ (Ly.ok_aligned k)
  exact ⟨w (ok y hy).1, fun z => Ly.room_intro (w (ok y hy).1) (Ly.room_opened (p := y.at') ((ok y hy).2 z))⟩

omit [Perm] in
theorem lanes_words {y : List Isa.W} (h : y.length = 25) : lanes (Isa.bytesOf y 200) = y := by
  refine List.ext_getElem (by simp [lanes, h]) fun k h1 h2 => BitVec.eq_of_toNat_eq ?_
  have e := little_part (Isa.bytesOf y 200) (8 * k) 8
  rw [unle_slice, unle_raw, Lanes.bytesOf_eq, Math.Dsa.little_wordBytes, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.pow_mul] at e
  have d := Math.Dsa.digit_mod (c := 64) (x := Math.Dsa.value y) (i := k) (n := 8 * 200) (by omega)
  rw [Math.Dsa.digit_value, Math.Dsa.digit, show 64 * k = 8 * (8 * k) by omega] at d
  simp only [lanes, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat]
  rw [Lanes.bytesOf_eq, show little (List.take 8 _) = _ from e, d, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  exact Nat.mod_eq_of_lt y[k].isLt

omit [Perm] in
theorem word_at (b : List UInt8) {j : Nat} (h : 8 * j + 8 ≤ b.length) : (Top.toWords (cooked b)).getD j 0 = BitVec.ofNat 64 (wd b j) := by
  have : j < (cooked b).length / 8 := by simp; omega
  rw [wd, ← raw_cooked b, ← little_part, raw_cooked]
  simp only [Top.toWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this]; rfl

def Fit (R : Nat) (m : Mem) (p q : Ptr) (n : Nat) (s d : List UInt8) : Prop :=
  s.length = 200 ∧ d.length = R * n ∧ (1 ≤ n ∧ n ≤ 12) ∧ m.room p 200 1 = true ∧ m.Holds p s ∧ m.Holds q d ∧ p.apart 200 q (R * n) = true

theorem length_permute (a : Spec.Keccak.State) : (permute a).length = 25 := by
  rw [permute, show roundConstants = roundConstants.take 23 ++ [0x8000000080008008] by decide, List.foldl_append]
  rw [List.foldl_cons, List.foldl_nil, Perm.length]

theorem after_taken {a64 r n} {s d : List UInt8} (hr : r ≤ 25) (hs : s.length = 200) (hd : d.length = 8 * r * n) : ∀ b ≤ n,
    (Keccak.lone a64).after r n (toWords (cooked (s ++ d))) 0 b = taken (8 * r) (state s) d b
  | 0, _ => by
    rw [Keccak.Pool.after, taken, List.range_zero, List.foldl_nil, state_eq]
    exact List.map_congr_left fun k hk => by
      have := List.mem_range.1 hk
      rw [show (Keccak.lone a64).place k 0 = k from rfl, word_at _ (by simp; omega), wd, slice_left (by omega), wd]
  | b + 1, h => by
    have len : ∀ b, (taken (8 * r) (state s) d b).length = 25 := fun b => by
      cases b with
      | zero => simp [taken, state, lanes]
      | succ b => rw [taken, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, absorbBlock]; exact length_permute _
    rw [Keccak.Pool.after, after_taken hr hs hd b (by omega), taken.eq_def _ _ _ (b + 1), List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← taken, absorbBlock, ← state, state_eq (slice ..)]
    refine congrArg permute ?_
    refine List.ext_getElem (by simp [Keccak.xorIn, len]) fun k h1 h2 => ?_
    have k25 : k < 25 := by simpa [Keccak.xorIn] using h1
    simp only [Keccak.xorIn, List.getElem_map, List.getElem_range, List.getElem_zipWith, show (0 : Nat) < 2 by decide, ite_true]
    congr 1
    · simp [len, k25]
    · by_cases c : k < r
      · have := Nat.mul_le_mul_left r h
        rw [Nat.mul_succ] at this
        rw [Nat.mul_assoc] at hd
        simp only [Keccak.section_, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c, Option.map_some, Option.getD_some]
        rw [← List.getD_eq_getElem?_getD, word_at _ (by simp [Keccak.lone]; omega), wd, wd, slice_right (by simp [Keccak.lone]; omega), slice_slice (by omega)]
        congr 3; simp [Keccak.lone, Nat.mul_assoc]; omega
      · rw [wd_far (by rw [length_slice]; omega)]; simp [Keccak.section_, c]

def oneOut (a64 : Bool) (r n : Nat) (s d : List UInt8) : List UInt8 :=
  raw (Isa.bytesOf (Keccak.oneResult a64 r n (toWords [cooked s, cooked d].flatten)) 200)

theorem one_acts {X Λ f a64 st r m p q n s d} (hr : r ≤ 25) (ho : Obeys X f ((Common.one a64 r n).meaning st) ∧ Shows Λ f ((Common.one a64 r n).meaning st))
    (h : Fit (8 * r) m p q n s d) : Λ f [.ptr p, .ptr q, .int n] m = [.touch p.blk p.off 200, .touch q.blk q.off (8 * r * n)] ∧
      ∃ m', X f [.ptr p, .ptr q, .int n] m = some (.unset, m') ∧ Alike m' (m.write p (bytes (oneOut a64 r n s d))) ∧
        (oneOut a64 r n s d).length = 200 ∧ state (oneOut a64 r n s d) = taken (8 * r) (state s) d n := by
  obtain ⟨lc, ld, hn, room, hc, hd, ap⟩ := h
  have fit : (Keccak.oneSig a64 st r n).Fits m [.ptr p, .ptr q, .int n] := by
    refine ⟨rfl, [[⟨p, 200, 1, true⟩], [⟨q, 8 * r * n, 1, false⟩], []], by simp [Keccak.oneSig, Param.both, Param.input, Param.areas], ?_, ?_⟩
    · have := hd.1; rw [ld] at this
      simp [widen, room, Ly.room_ok room, this]
    · simpa using ap
  have e : (Keccak.oneSig a64 st r n).inCells m [.ptr p, .ptr q, .int n] = List.map cells [cooked s, cooked d] := by
    have h1 := hc.2; have h2 := hd.2
    rw [lc] at h1; rw [ld] at h2
    simp [Sig.inCells, Keccak.oneSig, Param.both, Param.input, spanCells, plus, cells_eq, raw_cooked, bytes, ← h1, ← h2]
  refine ⟨(ho.2 m _ [] (fits_wide fit) ⟨_, e ▸ fills_iff.2 rfl⟩ fun i _ => ?_).trans ?_, ?_⟩
  · simp [Meaning.seen, Common.meaning, onWords, Keccak.oneSig, Sig.inPublic, Param.both, Param.input]
    intro a h; have := (List.of_mem_zip h).2; simp at this
  · simp [spelled, Sig.touched, Common.meaning, onWords, Keccak.oneSig, Param.both, Param.input, Param.areas]
  obtain ⟨ins', outs, v, m', fl, x, po, oc, hv, sz, fm, fr⟩ := ho.1 m _ (fits_wide fit) ⟨_, e ▸ fills_iff.2 rfl⟩ fun _ _ => trivial
  obtain rfl := fills_iff.1 (e ▸ fl)
  obtain ⟨_, rfl, rfl⟩ := po
  obtain rfl : v = .unset := hv
  unfold oneOut
  generalize ho : Isa.bytesOf (Keccak.oneResult a64 r n (toWords [cooked s, cooked d].flatten)) 200 = o
  have lo : o.length = 200 := by simp [← ho]
  have oc : m'.read p 200 = bytes (raw o) := by rw [← cells_eq, ← ho]; exact List.head_eq_of_cons_eq oc
  have f := Ly.ok_facts (Ly.room_ok room)
  refine ⟨m', x, alike_of (fun b => (fm b).trans (Mem.shape_write ..).symm) fun b x => ?_, by simp [lo], ?_⟩
  · rw [Mem.cell_write]
    split
    · rename_i h
      have l : x - p.off < 200 := by simpa [bytes, lo] using h.2.2.1
      rw [← oc, h.1]; simp [Mem.read, l, show p.off + (x - p.off) = x by omega]
    · rename_i h
      refine (fr b x).resolve_right fun ⟨⟨_, _, _, _, _, _, p', s', k, k', w⟩, _⟩ => h ?_
      simp [Common.meaning, onWords, Keccak.oneSig, Param.both, Param.input] at k
      rcases k with ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ | ⟨⟨-, -, -, rfl, rfl, -⟩, rfl⟩ <;> simp at k'
      subst k'
      obtain ⟨rfl, w⟩ := w
      simp [bytes, lo] at w ⊢; omega
  · have : [cooked s, cooked d].flatten = cooked (s ++ d) := by simp [cooked]
    rw [state, cooked_raw, ← ho, lanes_words (by simp [Keccak.oneResult, Keccak.Pool.final]), this, ← after_taken (a64 := a64) hr lc ld n (Nat.le_refl _)]
    have find : ∀ k < 25, (Keccak.lone a64).find 1 k = some (0, k) := by cases a64 <;> decide
    have len : ((Keccak.lone a64).after r n (toWords (cooked (s ++ d))) 0 n).length = 25 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Keccak.Pool.after]; exact length_permute _
    refine List.ext_getElem (by simp [Keccak.oneResult, Keccak.Pool.final, len]) fun k h1 h2 => ?_
    have k25 : k < 25 := len ▸ h2
    simp [Keccak.oneResult, Keccak.Pool.final, find k k25, h2]

/-- The names of the two routines, the architecture and the stack use in bytes. -/
structure Pair where
  a : String
  b : String
  a64 : Bool
  stack : Nat

def Pair.Routines (N : Pair) (f : String) (μ : Meaning) : Prop :=
  ∃ n, (1 ≤ n ∧ n ≤ 12) ∧ (f = N.a ∧ μ = (Common.one N.a64 17 n).meaning N.stack ∨ f = N.b ∧ μ = (Common.one N.a64 21 n).meaning N.stack)

def Pair.Proper (N : Pair) (f : String) (x : List Val) (m : Mem) : Prop :=
  ∃ r p q n s d, (f = N.a ∧ r = 17 ∨ f = N.b ∧ r = 21) ∧ x = [.ptr p, .ptr q, .int n] ∧ Fit (8 * r) m p q n s d

open Classical in
noncomputable def Pair.held (N : Pair) (X : Outside) : Outside := fun f x m => if N.Proper f x m then (X f x m).map fun r => (r.1, keep m r.2) else none

/-- The arguments with which `keccak_one` calls its routine. -/
def more (x : List Val) : List Val := x ++ [.ptr ⟨0, 0, 136, 0⟩, .int 1]

open Classical in
noncomputable def Pair.only (N : Pair) (al : Nat) (X : Outside) : Outside := fun f x m =>
  if f = "keccak_one" then (if m.Data 0 al (bytes (List.replicate 136 0)) then N.held X N.a (more x) m else none) else N.held X f x m

def Pair.places (N : Pair) (f : String) : List Val → List Event
  | [.ptr p, .ptr q, .int n] => [.touch p.blk p.off 200, .touch q.blk q.off (8 * (if f = N.a then 17 else 21) * n)]
  | _ => []

def Pair.trace (N : Pair) (f : String) (x : List Val) : List Event :=
  if f = "keccak_one" then N.places N.a (more x) ++ [.call N.a (more x), .call f []] else N.places f x ++ [.call f x]

def Pair.name (N : Pair) (f : String) : String := if f = "fastpq_one136" then N.a else if f = "fastpq_one168" then N.b else f
def Pair.part (N : Pair) (zeros : Nat × List Init) : Program :=
  ⟨loops.funcs.map fun e => (e.1, ⟨e.2.params, e.2.vars, e.2.body.rename N.name id⟩), [zeros]⟩

section
variable {N : Pair} {X : Outside} {Λ : Leak} (h : ∀ f μ, N.Routines f μ → Obeys X f μ ∧ Shows Λ f μ) (ne : N.a ≠ N.b)
include h ne

omit ne in
theorem Pair.obeys {f r n} (c : f = N.a ∧ r = 17 ∨ f = N.b ∧ r = 21) (k : 1 ≤ n ∧ n ≤ 12) :
    Obeys X f ((Common.one N.a64 r n).meaning N.stack) ∧ Shows Λ f ((Common.one N.a64 r n).meaning N.stack) := by
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h _ _ ⟨n, k, .inl ⟨rfl, rfl⟩⟩, h _ _ ⟨n, k, .inr ⟨rfl, rfl⟩⟩]

omit ne in
theorem Pair.held_eq {f r m p q n s d} (c : f = N.a ∧ r = 17 ∨ f = N.b ∧ r = 21) (fit : Fit (8 * r) m p q n s d) :
    N.held X f [.ptr p, .ptr q, .int n] m = some (.unset, m.write p (bytes (oneOut N.a64 r n s d))) ∧
      (oneOut N.a64 r n s d).length = 200 ∧ state (oneOut N.a64 r n s d) = taken (8 * r) (state s) d n := by
  obtain ⟨-, m', x, a, k⟩ := one_acts (by omega) (N.obeys h c fit.2.2.1) fit
  exact ⟨(ite_eq_left ⟨r, p, q, n, s, d, c, rfl, fit⟩).trans (by rw [x, Option.map_some, keep_write a]), k⟩

omit ne in
theorem Pair.Proper.acts {f x m} (k : N.Proper f x m) :
    ∃ p c, x.head? = some (.ptr p) ∧ m.room p 200 1 = true ∧ c.length = 200 ∧ N.held X f x m = some (.unset, m.write p (bytes c)) := by
  obtain ⟨r, p, q, n, s, d, c, rfl, fit⟩ := k
  exact ⟨p, _, rfl, fit.2.2.2.1, (N.held_eq h c fit).2.1, (N.held_eq h c fit).1⟩

omit [Perm] h ne in
theorem Pair.proper {f x m r} (e : N.held X f x m = some r) : N.Proper f x m := by
  unfold held at e; split at e
  · assumption
  · cases e

theorem Pair.follows : Follows X Λ (N.held X) fun f x _ => N.places f x := fun f x m r m2 e al => by
  obtain ⟨j, p, q, n, s, d, c, rfl, fit⟩ := N.proper e
  rw [(N.held_eq h c fit).1] at e; cases e
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := fit
  obtain ⟨l, m', x, a, -⟩ := one_acts (by omega) (N.obeys h c a3) ⟨a1, a2, a3, al.room .. ▸ a4, al.holds a5, al.holds a6, a7⟩
  refine ⟨m', (al.write ..).trans a.symm, x, l.trans ?_⟩
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [places, ne.symm]

omit ne in
theorem Pair.tame {al g a m v m'} (e : N.only al X g a m = some (v, m')) :
    m'.size = m.size ∧ (∀ b : Nat, m[b]?.any (·.writable) = false → m'[b]? = m[b]?) ∧
      ∀ b o, m'.cell b o ≠ m.cell b o → ∃ p, .ptr p ∈ a ∧ p.blk = b ∧ p.lo ≤ o ∧ o < p.hi := by
  have key {g x} (e : N.held X g x m = some (v, m')) : ∃ p c, x.head? = some (.ptr p) ∧ m.room p 200 1 = true ∧ c.length = 200 ∧
      m' = m.write p (bytes c) ∧ x.length = 3 := by
    have k := N.proper e
    obtain ⟨p, c, mem, room, lc, y⟩ := k.acts h
    obtain ⟨_, _, _, _, _, _, -, rfl, -⟩ := k
    rw [y] at e; cases e; exact ⟨p, c, mem, room, lc, rfl, rfl⟩
  obtain ⟨p, c, mem, room, lc, rfl⟩ : ∃ p c, .ptr p ∈ a ∧ m.room p 200 1 = true ∧ c.length = 200 ∧ m' = m.write p (bytes c) := by
    unfold only at e; split at e
    · split at e
      · obtain ⟨p, c, y, k, l, e', n⟩ := key e
        obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 (show a.length = 1 by simpa [more] using n)
        cases y; exact ⟨p, c, by simp, k, l, e'⟩
      · cases e
    · obtain ⟨p, c, y, k, l, e, -⟩ := key e
      exact ⟨p, c, List.mem_of_head? y, k, l, e⟩
  have f := Ly.ok_facts (Ly.room_ok room)
  refine ⟨by simp, fun b hb => ?_, fun b o ne => ⟨p, mem, ?_⟩⟩
  · have op := Ly.room_opened room
    rw [Mem.getElem?_write]
    by_cases z : b = p.blk
    · subst z; cases y : m[p.blk]? <;> simp_all [Mem.opened]
    · cases m[b]? <;> simp [z]
  · rw [Mem.cell_write] at ne
    split at ne
    · rename_i h; simp [bytes, lc] at h; omega
    · exact absurd rfl ne

omit ne in
theorem Pair.absorbs {Q : Program} {f r} (c : f = N.a ∧ r = 17 ∨ f = N.b ∧ r = 21) (hf : Q.funcs.lookup f = none) {al}
    (nf : f ≠ "keccak_one") : Absorbs (8 * r) Q (N.only al X) f :=
  fun {m p q n s d} a b k e f' g i => by
    have fit : Fit (8 * r) m p q n s d := ⟨a, b, k, e, f', g, i⟩
    obtain ⟨x, lc, st⟩ := N.held_eq h c fit
    exact Call.outside hf ((ite_eq_right nf).trans x) ⟨_, lc, rfl, rfl, st⟩

omit ne in
theorem Pair.permutes {Q : Program} {al} (hf : Q.funcs.lookup "keccak_one" = none) : Permutes al Q (N.only al X) "keccak_one" :=
  fun {m p s} a z e f => by
    have ne := Mem.ne_of_opened (Ly.room_opened e) (Ly.data_opened z)
    have fit : Fit (8 * 17) m p ⟨0, 0, 136, 0⟩ 1 s (List.replicate 136 0) := ⟨a, by simp, by omega, e, f,
      Ly.holds_intro (n := 136) (Ly.ok_intro (Ly.data_size z) (Nat.le_of_eq (by rw [Ly.data_extent z]; simp)) ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
        (m.aligned_one _ _ (Ly.data_size z))) (by simpa using Ly.data_read z) (by simp), Ly.apart_iff.2 (.inl ne)⟩
    obtain ⟨x, lc, st⟩ := N.held_eq h (.inl ⟨rfl, rfl⟩) fit
    exact Call.outside hf ((ite_eq_left rfl).trans ((ite_eq_left z).trans x))
      ⟨_, lc, rfl, rfl, st.trans (taken_zeros s)⟩
end

/-! ## The fields -/

section
variable {P : Program} {X : Outside} {Λ : Leak} {v : Array Val} {m : Mem} {p : Ptr}

omit [Perm] in
theorem Ev.revar {f a e m' l} {w : Array Val} (h : Ev P X Λ (.call f a) #[] m e #[] m' l) : Ev P X Λ (.call f a) w m e w m' l := by
  cases h with
  | outside a b => exact .outside a b
  | inside a b c d e => exact .inside a b c d e

def through (Q : Program) (G : String → List Val → List Event) (l : List Event) : List Event :=
  l.flatMap fun e => match e with
    | .call f a => if Q.funcs.lookup f = none then G f a else [e]
    | _ => [e]

omit [Perm] in
theorem through_plain {Q G} : ∀ {l : List Event}, (∀ f a, .call f a ∉ l) → through Q G l = l
  | [], _ => rfl
  | e :: l, h => by
    have := through_plain (Q := Q) (G := G) (l := l) fun f a k => h f a (List.mem_cons_of_mem _ k)
    cases e <;> first | exact congrArg (_ :: ·) this | exact absurd (List.mem_cons_self ..) (h _ _)

omit [Perm] in
/-- From a part `Q` of the program, whose external calls are calls of the whole program with known traces. -/
theorem Ev.through {Q : Program} {X' G T e v' m' l} (hQ : ∀ f F, Q.funcs.lookup f = some F → P.funcs.lookup f = some F)
    (hX : ∀ f a m r w, X' f a m = some r → Ev P X Λ (.call f a) w m (.ok [r.1]) w r.2 (G f a))
    (h : Ev Q X' silent T v m e v' m' l) : Ev P X Λ T v m e v' m' (through Q G l) := by
  have app (a b) : Sha3.through Q G (a ++ b) = Sha3.through Q G a ++ Sha3.through Q G b := List.flatMap_append
  induction h with
  | nil => exact .nil
  | cons _ _ a b => rw [app]; exact .cons a b
  | consJump _ a => exact .consJump a
  | op h _ k a =>
    obtain ⟨l, q, n, -⟩ := adds_action _ _ _ _ _ _ _ k
    rw [app, through_plain (by simpa [show _ = l by simpa using q] using n)]; exact .op h a k
  | opJump h _ a => exact .opJump h a
  | seq _ _ a b => rw [app]; exact .seq a b
  | ite _ h _ a b => rw [app]; exact .ite a h b
  | scope _ h _ a b => rw [app]; exact .scope a h b
  | jump h _ a => exact .jump h a
  | leave _ h k a => exact .leave a h k
  | leaveNext _ h _ k a b => rw [app]; exact .leaveNext a h b k
  | again _ h _ _ a b c => rw [app, app]; exact .again a h b c
  | call _ h _ k _ a b c => rw [app, app]; exact .call a h b k c
  | callJump _ _ a b => rw [app]; exact .callJump a b
  | outside h k => simpa [Sha3.through, silent, h] using hX _ _ _ _ _ k
  | @inside _ _ _ v _ _ _ _ _ _ h a b _ c d =>
    have := Ev.inside (v := v) (hQ _ _ h) a b d c
    rw [app]; simpa [Sha3.through, h] using this

omit [Perm] in
theorem get_ev {x w} (h : v[x]? = some w) (n : w ≠ .unset) : Ev P X Λ (.code (.get x)) v m (.ok [w]) v m [] :=
  .op (e := .ok w) (l1 := []) (l2 := []) rfl .nil (by simp [action, act_run, h, n, Option.filter])

omit [Perm] in
theorem num_ev {x} : Ev P X Λ (.code (.num x)) v m (.ok [.int x]) v m [] := .op (e := .ok _) (l1 := []) (l2 := []) rfl .nil rfl

omit [Perm] in
theorem place_ev {o} (h : v[0]? = some (.ptr p)) (b : p.lo ≤ p.off + o ∧ p.off + o ≤ p.hi) :
    Ev P X Λ (.code (.step 1 u64 (.get 0) (.num o))) v m (.ok [.ptr (plus p o)]) v m [] :=
  .op (e := .ok _) (l1 := []) (l2 := []) rfl (.cons (get_ev h nofun) (.cons num_ev .nil)) (by
    simp only [action, Ty.val, u64, Bool.false_eq_true, false_and, ite_false, Int.one_mul]
    rw [ite_eq_left (by omega)]; rfl)

omit [Perm] in
theorem field_ev {o x} (h : v[0]? = some (.ptr p)) (k : m.ok (plus p o) 4 4 = true) (r : m.read (plus p o) 4 = bytes (le 4 x)) (l : x < 2 ^ 32) :
    Ev P X Λ (.code (.cast ⟨32, false, true⟩ u64 (.load 4 (.step 1 u64 (.get 0) (.num o))))) v m (.ok [.int x]) v m [.touch p.blk (p.off + o) 4] := by
  have f := Ly.ok_facts k
  simp only [plus] at f
  refine .op (e := .ok _) (v1 := v) (m1 := m) (l1 := [_]) (l2 := []) rfl (.cons (l2 := []) (.op (e := .ok (.int x)) (v1 := v) (m1 := m) (l1 := []) (l2 := [_]) rfl
    (.cons (place_ev h (by omega)) .nil) ?_) .nil) ?_
  · simp only [action, fetch, bind_run, need, act_run, k, ite_true, see, look, Option.map_some, r, decode_bytes, unle_le, must, Nat.mod_eq_of_lt (show x < 256 ^ 4 from l)]
    rfl
  · simp only [action, Ty.val, Ty.pat, u64, Bool.false_eq_true, false_and, ite_false, pure_run]
    congr 4; omega

omit [Perm] in
theorem store_ev {o c x l} (h : v[0]? = some (.ptr p)) (k : m.room (plus p o) 4 4 = true) (e : Ev P X Λ (.code c) v m (.ok [.int x]) v m l) :
    Ev P X Λ (.code (.store 4 (.step 1 u64 (.get 0) (.num o)) c)) v m (.ok [.int x]) v (m.write (plus p o) (bytes (le 4 x))) (.touch p.blk (p.off + o) 4 :: l) := by
  have f := Ly.ok_facts (Ly.room_ok k)
  simp only [plus] at f
  have := Ev.op (c := .store 4 (.step 1 u64 (.get 0) (.num o)) c) (e := .ok (.int x)) (l2 := [.touch p.blk (p.off + o) 4]) (v2 := v)
    (m2 := m.write (plus p o) (bytes (le 4 x))) rfl (.cons (place_ev h (by omega)) (.cons e .nil)) (by
      have a : (bytes (le 4 x)).all (·.before ((plus p o).blk + 1)) = true := by simp [bytes, Cell.before]
      simp only [action, put, encode_int, bind_run, must, need, act_run, Option.map_some, length_bytes, length_le, k, a, Bool.and_self,
        ite_true, see, NistP.Edge.change, pure_run]
      rfl)
  simpa [Except.map] using this

omit [Perm] in
theorem low_ev {x} (h : v[3]? = some (.int x)) (l : x < 2 ^ 32) : Ev P X Λ (.code (.cast u64 ⟨32, false, true⟩ (.get 3))) v m (.ok [.int x]) v m [] :=
  .op (e := .ok _) (l1 := []) (l2 := []) rfl (.cons (get_ev h nofun) .nil) (by
    simp only [action, Ty.val, Ty.pat, u64, Bool.false_eq_true, false_and, ite_false, pure_run]
    congr 4; omega)

omit [Perm] in
theorem state_ev (h : v[0]? = some (.ptr p)) (b : p.lo ≤ p.off ∧ p.off + 200 ≤ p.hi) :
    Ev P X Λ (.code (.narrow (.get 0) (.num 200))) v m (.ok [.ptr { p with lo := p.off, hi := p.off + 200 }]) v m [] :=
  .op (e := .ok _) (l1 := []) (l2 := []) rfl (.cons (get_ev h nofun) (.cons num_ev .nil)) (by
    simp only [action]; rw [ite_eq_left b]; rfl)
end

/-! ## The two functions -/

def counters (R o D b : Nat) : List UInt8 := le 4 R ++ le 4 o ++ le 4 D ++ le 4 b

omit [Perm] in
def Stands : Object := fun k M given i => ∃ s o, match given with
  | none => i = [cooked s, cooked (counters k.1 o k.2 0)] ∧ Takes k.1 (raw M) o s
  | some n => i = [cooked s, cooked (counters k.1 o k.2 1)] ∧ Gives k.1 (absorb k.1 (pad k.1 (BitVec.ofNat 8 k.2) M)) n o s ∧ 0 < o

theorem absorb_nil (R) : absorb R (cooked []) = zero := by simp [absorb, cooked]

theorem stands_fresh : ∀ k ∈ kinds, Stands k [] none (fresh k) := fun k hk => by
  have e := state_zero.trans (absorb_nil k.1).symm
  have f := (by decide +kernel : ∀ k ∈ kinds, fresh k = [cooked (.replicate 200 0), cooked (counters k.1 0 k.2 0)]) k hk
  have l : (List.replicate 200 (0 : UInt8)).length = 200 := List.length_replicate
  generalize List.replicate 200 (0 : UInt8) = z at e f l
  exact ⟨z, 0, f, (by decide : ∀ k ∈ kinds, 0 < k.1) k hk, [], [], z, 0, rfl, rfl, rfl, e, .nil l⟩

omit [Perm] in
theorem stands_proper : Proper Stands := by
  refine ⟨stands_fresh, fun k l given => cooked (match given with
    | none => counters k.1 (l % k.1) k.2 0
    | some n => counters k.1 ((n + k.1 - 1) % k.1 + 1) k.2 1), fun k _ M given i ⟨s, o, h⟩ => ?_⟩
  cases given with
  | none =>
    obtain ⟨rfl, lo, F, T, _, j, e, hF, rfl, -⟩ := h
    have : M.length = k.1 * j + T.length := by simpa [raw, hF] using congrArg List.length e
    simp [this, Nat.mul_add_mod, Nat.mod_eq_of_lt lo]
  | some n =>
    obtain ⟨rfl, ⟨-, lo, _, j, -, -, e⟩, pos⟩ := h
    have : n + k.1 - 1 = k.1 * j + (o - 1) := by omega
    simp [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (show o - 1 < k.1 by omega), Nat.sub_add_cancel pos]

omit [Perm] in
/-- Contracts that differ only in their conditions and share the trace function give one contract for all of them, since runs are deterministic. -/
theorem ServesWith.all {ι : Type} {P X Λ f T} {μ : Meaning} {pre : ι → List Bytes → Prop} {post : ι → List Bytes → List Bytes → Prop}
    (h : ∀ a, ServesWith P X Λ f { μ with pre := pre a, post := post a, fails := fun _ => False } T)
    (h1 : ∀ i, μ.pre i → ∃ a, pre a i) (h2 : ∀ i o, μ.pre i → (∀ a, pre a i → post a i o) → μ.post i o) : ServesWith P X Λ f μ T := by
  intro m args ins a1 a2 a3 a4 p
  obtain ⟨a, pa⟩ := h1 ins p
  obtain ⟨v, m', l, ev, t, ⟨outs, -, oc, st⟩ | ⟨-, k, -⟩, r⟩ := h a m args ins a1 a2 a3 a4 pa
  · refine ⟨v, m', l, ev, t, .inl ⟨outs, h2 ins outs p fun b pb => ?_, oc, st⟩, r⟩
    obtain ⟨v', m'', l', ev', -, ⟨outs', po, oc', -⟩ | ⟨-, k, -⟩, -⟩ := h b m args ins a1 a2 a3 a4 pb
    · obtain ⟨e, -, rfl, -⟩ := ev.det ev'
      cases e
      have inj : ∀ x y : Bytes, cells x = cells y → x = y := fun x y e =>
        List.map_injective_iff.2 (fun _ _ e => UInt8.ofBitVec.inj (Cell.byte.inj e)) e
      rwa [List.map_injective_iff.2 inj (oc.symm.trans oc')]
    · exact k.elim
  · exact k.elim

/-- What is checked of a translation unit. -/
structure Pair.In (N : Pair) (z : Nat × List Init) (t : String) (P : Program) : Prop where
  part : P.Extends (N.part z)
  has : (N.part z).Has loops N.name id
  zeros : z.2.flatMap Init.cells = bytes (.replicate 136 0)
  outside : P.funcs.lookup N.a = none ∧ P.funcs.lookup N.b = none ∧ (N.part z).funcs.lookup N.a = none ∧ (N.part z).funcs.lookup N.b = none
  ne : N.a ≠ N.b ∧ N.a ≠ "keccak_one" ∧ N.b ≠ "keccak_one"
  one : P.funcs.lookup "keccak_one" = some ⟨1, 1, text.keccak_one.body.rename N.name id⟩ ∧ (N.part z).funcs.lookup "keccak_one" = none
  absorb : P.funcs.lookup ("fastpq_sha3_absorb_" ++ t) = some text.fastpq_sha3_absorb
  squeeze : P.funcs.lookup ("fastpq_sha3_squeeze_" ++ t) = some text.fastpq_sha3_squeeze
  quiet : ∀ X, Tame X [N.a, N.b, "keccak_one"] [] → ∀ e ∈ [("absorb_at", ([] : List Nat)), ("squeeze_at", [])], Quiet (N.part z) X e.1 e.2 [N.a, N.b, "keccak_one"]

/-- A call of the loop `f` has the trace `shown`. -/
def Pair.Inner (N : Pair) (z : Nat × List Init) (P : Program) (X : Outside) (f : String) (shown : Nat → List Val → List Event) : Prop :=
  ∀ a m K w, P.Loaded m → (∀ x ∈ a, x.before m.size) → Call (N.part z) (N.only z.1 X) f a m K → ∃ v m', K v m' ∧
    Ev P (N.held X) (fun f x _ => N.places f x) (.call f a) w m (.ok [v]) w m' (shown m.size a)

def absorbTrace (t : String) (shown : Nat → List Val → List Event) (z : Nat) (a : List Val) (s : List Bytes) : List Event :=
  match a with
  | [.ptr p, .ptr q, .int n] => [.touch p.blk (p.off + 208) 4] ++ (shown z [.ptr { p with lo := p.off, hi := p.off + 200 }, .int (little (s[1]!.take 4)),
      .int (little ((s[1]!.drop 4).take 4)), .ptr q, .int n] ++ [.touch p.blk (p.off + 208) 4, .touch p.blk (p.off + 204) 4]) ++ [.call ("fastpq_sha3_absorb_" ++ t) []]
  | _ => []

def squeezeTrace (t : String) (shown : Nat → List Val → List Event) (z : Nat) (a : List Val) (s : List Bytes) : List Event :=
  match a with
  | [.ptr p, .ptr q, .int n] => [.touch p.blk (p.off + 216) 4, .touch p.blk (p.off + 208) 4] ++ (shown z [.ptr { p with lo := p.off, hi := p.off + 200 }, .int (little (s[0]!.take 4)),
      .int (little ((s[0]!.drop 4).take 4)), .int (little ((s[0]!.drop 8).take 4)), .int (little (s[0]!.drop 12)), .ptr q, .int n] ++ [.touch p.blk (p.off + 216) 4, .touch p.blk (p.off + 212) 4,
      .touch p.blk (p.off + 208) 4, .touch p.blk (p.off + 204) 4]) ++ [.call ("fastpq_sha3_squeeze_" ++ t) []]
  | _ => []

section
variable {N : Pair} {z t} {P : Program} {X : Outside} {Λ : Leak} (I : N.In z t P) (h : ∀ f μ, N.Routines f μ → Obeys X f μ ∧ Shows Λ f μ)
include I h

theorem inner {f} {shown : Nat → List Val → List Event} (q : ∀ a m v m' l, (N.part z).Loaded m → (∀ x ∈ a, x.before m.size) →
    Runs (N.part z) (N.only z.1 X) f a m v m' l → l = shown m.size (publicArgs [] a)) :
    N.Inner z P X f fun n a => through (N.part z) N.trace (shown n (publicArgs [] a)) := by
  refine fun a m K w ld be ⟨v, m', r, k⟩ => ⟨v, m', k, ?_⟩
  dsimp only
  obtain ⟨l, r⟩ := r.runs
  rw [← show l = shown m.size (publicArgs [] a) from q a m v m' l (fun g d e => ld g d (I.part.2 g d e)) be r]
  have out {g x m r w} (e : N.held X g x m = some r) : Ev P (N.held X) (fun f x _ => N.places f x) (.call g x) w m (.ok [r.1]) w r.2 (N.places g x ++ [.call g x]) ∧ r.1 = .unset ∧
      r.2.size = m.size ∧ ∃ p q n, x = [.ptr p, .ptr q, .int n] := by
    have p := N.proper e
    obtain ⟨_, _, _, _, _, y⟩ := p.acts h
    obtain ⟨_, _, _, _, _, _, c, rfl, -⟩ := p
    refine ⟨Ev.outside ?_ e, ?_, ?_, _, _, _, rfl⟩
    · rcases c with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [I.outside.1, I.outside.2.1]
    · rw [y] at e; cases e; rfl
    · rw [y] at e; cases e; simp
  refine Ev.revar (Ev.through I.part.1 (fun g x m r w e => ?_) (Ev.of_runs r))
  unfold Pair.only at e
  unfold Pair.trace
  split at e
  · rename_i k; subst k
    split at e
    · rename_i d
      obtain ⟨ev, r1, r2, p, q, n, y⟩ := out (w := x.toArray) e
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 (show x.length = 1 by simpa [more] using congrArg List.length y)
      cases y
      have body := Ev.call (v := #[.ptr p]) (m := m) (f := .fn N.a) (args := .arg _ (.arg _ (.arg _ .nil))) (.op (e := .ok _) (l2 := []) rfl .nil rfl) rfl
        (.cons (get_ev (x := 0) (w := .ptr p) rfl nofun) (.cons (.op (c := .glob 0) (e := .ok (.ptr ⟨0, 0, 136, 0⟩)) (l2 := []) rfl .nil
          (by simp only [action, bind_run, look, must, act_run, pure_run, show m[0]? = _ from d, Option.map_some]; simp)) (.cons num_ev .nil))) (by simp) ev
      have := Ev.inside (args := [.ptr p]) (v := w) (r := .unset) I.one.1 rfl (Nat.le_refl 1) body rfl
      rw [Mem.shrink_of_le _ _ (Nat.le_of_eq r2)] at this
      simpa [r1, Val.outlive, Val.before] using this
    · cases e
  · rw [ite_eq_right ‹_›]; exact (out e).1

omit [Perm] I h in
theorem field {m : Mem} {p : Ptr} {R o D b} (ok : m.room p 220 8 = true) (e : m.read (plus p 204) 16 = bytes (counters R o D b)) :
    (∀ j ∈ [204, 208, 212, 216], ∀ m' : Mem, (∀ b, form m' b = form m b) → m'.room (plus p j) 4 4 = true) ∧ m.read (plus p 204) 4 = bytes (le 4 R) ∧
      m.read (plus p 208) 4 = bytes (le 4 o) ∧ m.read (plus p 212) 4 = bytes (le 4 D) ∧ m.read (plus p 216) 4 = bytes (le 4 b) := by
  have f := Ly.ok_facts (Ly.room_ok ok)
  have rd (j : Nat) (hj : j ≤ 12) : m.read (plus p (204 + j)) 4 = slice (bytes (counters R o D b)) j 4 := by
    rw [← e, Mem.read_in m (plus p 204) (plus p (204 + j)) 4 16 rfl (by simp [plus]) (by simp [plus]; omega),
      show (plus p (204 + j)).off - (plus p 204).off = j by simp only [plus]; omega]
  refine ⟨fun j hj m' fm => ?_, rd 0 (by omega), rd 4 (by omega), rd 8 (by omega), rd 12 (by omega)⟩
  rw [(form_ok (fm _)).2]
  have : j % 4 = 0 ∧ j ≤ 216 := by revert j; decide
  exact Ly.room_intro (Ly.ok_intro f.1 (Nat.le_refl _) ⟨by omega, by omega, f.2.2.2⟩
    (m.aligned_of (Ly.ok_aligned (Ly.room_ok ok)) rfl (by decide) (show (p.off + j) % 4 = p.off % 4 by omega))) (Ly.room_opened (p := p) ok)

omit [Perm] I h in
theorem narrowed {m : Mem} {p : Ptr} {s : List UInt8} (ok : m.room p 220 8 = true) (l : s.length = 200) (e : m.read (plus p 0) 200 = bytes s) :
    m.room { p with lo := p.off, hi := p.off + 200 } 200 8 = true ∧ m.Holds { p with lo := p.off, hi := p.off + 200 } s := by
  have f := Ly.ok_facts (Ly.room_ok ok)
  have k (al) (a : m.aligned p.blk p.off al = true) : m.ok { p with lo := p.off, hi := p.off + 200 } 200 al = true :=
    Ly.ok_intro f.1 (Nat.le_refl _) ⟨Nat.le_refl _, Nat.le_refl _, by omega⟩ a
  exact ⟨Ly.room_intro (k _ (Ly.ok_aligned (Ly.room_ok ok))) (Ly.room_opened (p := p) ok), Ly.holds_intro (k _ (m.aligned_one _ _ f.1)) e l.symm⟩

omit [Perm] I h in
theorem form_write (m : Mem) (p l b) : form (m.write p l) b = form m b := Mem.shape_write m p l b

omit [Perm] I h in
theorem quarters (m : Mem) (p : Ptr) : m.read (plus p 204) 16 =
    m.read (plus p 204) 4 ++ m.read (plus p 208) 4 ++ m.read (plus p 212) 4 ++ m.read (plus p 216) 4 := by
  rw [show 16 = 4 + 4 + 4 + 4 from rfl, Mem.read_add, Mem.read_add, Mem.read_add]; rfl

omit [Perm] I h in
theorem written {m : Mem} {p q : Ptr} {l : List UInt8} {n} (e : q.blk = p.blk ∧ q.off = p.off) (k : l.length = n) (r : p.off + n ≤ m.extent p.blk) :
    (m.write p (bytes l)).read q n = bytes l := by
  rw [Ly.read_within (by simp [k]; omega) (by simp [k, r]), e.2, Nat.sub_self, slice_all rfl (by simp [k])]

omit [Perm] I h in
theorem Frame.write {g : Sig} {args} {m m' : Mem} {p : Ptr} {l : List UInt8}
    (f : m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧ ∀ b o, m'.cell b o = m.cell b o ∨ g.Writes args b o ∧ plainCell (m'.cell b o))
    (w : ∀ o, p.off ≤ o → o < p.off + l.length → g.Writes args p.blk o) :
    (m'.write p (bytes l)).size = m.size ∧ (∀ b, form (m'.write p (bytes l)) b = form m b) ∧
      ∀ b o, (m'.write p (bytes l)).cell b o = m.cell b o ∨ g.Writes args b o ∧ plainCell ((m'.write p (bytes l)).cell b o) := by
  obtain ⟨a, b, c⟩ := frame m' p l
  refine ⟨a.trans f.1, fun x => (b x).trans (f.2.1 x), fun x o => (c x o).elim (fun e => e ▸ f.2.2 x o) fun ⟨⟨e, k⟩, y⟩ => .inr ⟨e ▸ w o k.1 k.2, y⟩⟩

omit [Perm] h in
theorem Pair.In.data {m : Mem} (ld : P.Loaded m) : m.Data 0 z.1 (bytes (.replicate 136 0)) := by
  have := ld 0 z (I.part.2 0 z rfl)
  rwa [I.zeros] at this

theorem absorb_with {shown} (run : N.Inner z P X "absorb_at" shown) {g} (like : Like (absorbing Stands).sig g) :
    ServesWith P (N.held X) (fun f x _ => N.places f x) ("fastpq_sha3_absorb_" ++ t) { absorbing Stands with sig := g }
      fun n a s l => l = absorbTrace t shown n a s := by
  refine ServesWith.all (ι := (Nat × Nat) × Bytes) (pre := fun a i => a.1 ∈ kinds ∧ Stands a.1 a.2 none (i.take 2) ∧ little i[3]! = i[2]!.length)
    (post := fun a i o => Stands a.1 (a.2 ++ i[2]!) none o) ?_ (fun i ⟨⟨k, hk, M, s⟩, l⟩ => ⟨(k, M), hk, s, l⟩)
    fun i o p q k hk M s => q (k, M) ⟨hk, s, p.2⟩
  obtain ⟨a64, ps, status, stack, mx⟩ := g
  obtain ⟨rfl, lp, lk⟩ := like
  match ps, lp with
  | [x, y, w], _ =>
  obtain rfl : x = object := lk (object, x) (by simp [absorbing])
  obtain ⟨n, rfl⟩ : ∃ n, y = .input n := lk (.free, y) (by simp [absorbing])
  obtain rfl : w = .word true := lk (.word true, w) (by simp [absorbing])
  rintro ⟨⟨R, D⟩, M⟩ m args ins ld ⟨len, l, e, ok, ap⟩ - cs ⟨hk, ⟨s, o, e0, tk⟩, hl⟩
  have ⟨r1, r2⟩ : R ≤ 200 ∧ D < 128 := (by decide : ∀ x ∈ kinds, x.1 ≤ 200 ∧ x.2 < 128) _ hk
  dsimp only at r1 r2 e0 tk
  match args, len with
  | [u, v, w], _ =>
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, e1, _, ⟨_, e2, _, ⟨_, e3, _, rfl, rfl⟩, rfl⟩, rfl⟩ := e
  cases u <;> simp only [object, Param.areas, reduceCtorEq, Option.some.injEq] at e1
  cases v <;> simp only [Param.input, Param.areas, reduceCtorEq, Option.some.injEq] at e2
  cases w <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e3
  rename_i p q n' _
  obtain ⟨lt, rfl⟩ := e3
  subst e1 e2
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.flatten_nil, List.append_nil, List.forall_mem_cons, List.pairwise_cons, widen,
    Bool.false_eq_true, ite_false] at ok ap
  simp only [Sig.inCells, object, Param.input, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil, spanCells, encode_int, Option.getD_some] at cs
  match ins, show ins.length = 4 by simpa using (congrArg List.length cs).symm with
  | [i0, i1, i2, i3], _ =>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, cells_eq] at cs
  obtain ⟨c0, c1, c2, c3⟩ := cs
  cases e0
  rw [raw_cooked] at c0 c1
  have l2 : i2.length = n := by simpa [bytes] using (congrArg List.length c2).symm
  obtain rfl : n' = (raw i2).length := by
    have : little i3 = i2.length := hl
    rw [← unle_raw, ← show le 8 n' = raw i3 from List.map_injective_iff.2 (fun _ _ => Cell.byte.inj) c3, unle_le, Nat.mod_eq_of_lt lt] at this
    simpa using this
  have room : m.room p 220 8 = true := ok.1.2 (by simp)
  have f := Ly.ok_facts (Ly.room_ok room)
  have fq := Ly.ok_facts ok.2.1.1
  have ls : s.length = 200 := by simpa [bytes] using (congrArg List.length c0).symm
  obtain ⟨fr, a1, a2, a3, a4⟩ := field room c1
  obtain ⟨n1, n2⟩ := narrowed room ls c0
  have ap := Ly.apart_iff.1 (ap.1.1 (by simp))
  obtain ⟨_, _, ⟨c, o', rfl, rfl, tk'⟩, ev⟩ := run _ m _ #[.ptr p, .ptr q, .int (raw i2).length, .unset] ld (by simp [Val.before, f.1, fq.1])
    (absorb_call (ρ := N.name) I.has (N.absorbs h (r := 17) (.inl ⟨rfl, rfl⟩) I.outside.2.2.1 I.ne.2.1)
      (N.absorbs h (r := 21) (.inr ⟨rfl, rfl⟩) I.outside.2.2.2 I.ne.2.2) (N.permutes h I.one.2) r1 lt tk
      (I.data ld) n1 n2 (q := q) (Ly.holds_intro ok.2.1.1 c2 (by simp [l2])) (Ly.apart_iff.2 (by simp [l2]; omega)))
  have lc : c.length = 200 := let ⟨_, _, _, _, _, _, _, _, _, h⟩ := tk'; h.1
  have lo := tk.1
  have lo' := tk'.1
  have body := Ev.seq (v := #[.ptr p, .ptr q, .int (raw i2).length, .unset]) (m := m) (Ev.op (c := .set 3 _) (e := .ok (.int o')) (l2 := []) rfl (.cons (.call (f := .fn "absorb_at") (args := .arg _ (.arg _ (.arg _ (.arg _ (.arg _ .nil))))) (.op (e := .ok _) (l2 := []) rfl .nil rfl) rfl
      (.cons (state_ev (p := p) rfl (by omega)) (.cons (field_ev rfl (Ly.room_ok (fr 204 (by simp) m fun _ => rfl)) a1 (by omega))
        (.cons (field_ev rfl (Ly.room_ok (fr 208 (by simp) m fun _ => rfl)) a2 (by omega)) (.cons (get_ev (x := 1) (w := .ptr q) rfl nofun) (.cons (get_ev (x := 2) (w := .int _) rfl nofun) .nil)))))
      (by simp) ev) .nil) rfl)
    (store_ev (p := p) (o := 208) rfl (fr 208 (by simp) _ (form_write _ _ _)) (low_ev rfl (show o' < 2 ^ 32 by omega)))
  refine ⟨.unset, _, _, (Ev.inside (r := .unset) I.absorb rfl (by decide) body rfl), ?_, .inl ⟨[cooked c, cooked (counters R o' D 0)], ⟨c, o', rfl, ?_⟩, ?_, rfl⟩, ?_⟩
  · have : little (((cooked (counters R o D 0)).drop 4).take 4) = o := by
      rw [← unle_raw, show raw _ = le 4 o by simp [raw, cooked, counters, le, List.range_succ], unle_le]; exact Nat.mod_eq_of_lt (by omega)
    have : little ((cooked (counters R o D 0)).take 4) = R := by
      rw [← unle_raw, show raw _ = le 4 R by simp [raw, cooked, counters, le, List.range_succ], unle_le]; exact Nat.mod_eq_of_lt (by omega)
    simp [Meaning.seen, Sig.inPublic, object, Param.input, absorbing, absorbTrace, *]
  · simpa [raw] using tk'
  · rw [Mem.shrink_of_le _ _ (by simp)]
    simp only [Sig.outCells, object, Param.input, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, spanCells, absorbing, cells_eq, raw_cooked, Bool.false_eq_true, ite_false]
    rw [show 220 - 204 = 16 from rfl, quarters, show 200 - 0 = 200 from rfl]
    rw [Mem.read_write_apart _ _ (plus p 0) _ _ (by simp [plus]), written (by simp [plus]) lc (by simp only; omega),
      written (p := plus p 208) ⟨rfl, rfl⟩ (by simp) (by simp [plus]; omega)]
    simp (disch := simp [plus, lc]) only [Mem.read_write_apart, a1, a3, a4]
    simp [counters, bytes]
  · rw [Mem.shrink_of_le _ _ (by simp)]
    refine Frame.write (Frame.write ⟨rfl, fun _ => rfl, fun _ _ => .inl rfl⟩ fun o a b => ?_) fun o a b => ?_
    · exact ⟨_, _, _, _, _, _, p, (0, 200), List.mem_cons_self .., by simp, rfl, a, by simpa [lc] using b⟩
    · exact ⟨_, _, _, _, _, _, p, (204, 220), List.mem_cons_self .., by simp, rfl, by simp [plus] at a ⊢; omega, by simp [plus] at b ⊢; omega⟩

theorem squeeze_with {shown} (run : N.Inner z P X "squeeze_at" shown) {n} (hn : n < 2 ^ 64) {g} (like : Like (squeezing Stands n).sig g) :
    ServesWith P (N.held X) (fun f x _ => N.places f x) ("fastpq_sha3_squeeze_" ++ t) { squeezing Stands n with sig := g }
      fun n a s l => l = squeezeTrace t shown n a s := by
  refine ServesWith.all (ι := (Nat × Nat) × Bytes × Option Nat) (pre := fun a i => a.1 ∈ kinds ∧ Stands a.1 a.2.1 a.2.2 i)
    (post := fun a _ o => Stands a.1 a.2.1 (some (a.2.2.getD 0 + n)) (o.take 2) ∧
      o[2]! = (List.range' (a.2.2.getD 0) n).map (sponge a.1.1 (BitVec.ofNat 8 a.1.2) a.2.1)) ?_
    (fun i ⟨k, hk, M, given, s⟩ => ⟨(k, M, given), hk, s⟩) fun i o _ q k hk M given s => output_drop hk .. ▸ q (k, M, given) ⟨hk, s⟩
  have ps := like_params like (by simp [squeezing, object, Param.output, Param.free])
  obtain ⟨a64, _, status, stack, mx⟩ := g
  obtain rfl := like.1
  cases ps
  rintro ⟨⟨R, D⟩, M, given⟩ m args ins ld ⟨len, l, e, ok, ap⟩ - cs ⟨hk, s, o, pre⟩
  have ⟨r1, r2⟩ : R ≤ 200 ∧ D < 128 := (by decide : ∀ x ∈ kinds, x.1 ≤ 200 ∧ x.2 < 128) _ hk
  dsimp only at r1 r2 pre
  obtain ⟨b, rfl, hb, pre⟩ : ∃ b, ins = [cooked s, cooked (counters R o D b)] ∧ (b < 2 ∧ o ≤ R) ∧ (b = 0 ∧ given.getD 0 = 0 ∧ Takes R (raw M) o s ∨
      b ≠ 0 ∧ Gives R (absorb R (pad R (BitVec.ofNat 8 D) (cooked (raw M)))) (given.getD 0) o s ∧ 0 < o) := by
    cases given
    · exact ⟨0, pre.1, ⟨by decide, Nat.le_of_lt pre.2.1⟩, .inl ⟨rfl, rfl, pre.2⟩⟩
    · exact ⟨1, pre.1, ⟨by decide, pre.2.1.2.1⟩, .inr ⟨by decide, by rw [cooked_raw]; exact pre.2⟩⟩
  match args, len with
  | [u, v, w], _ =>
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, e1, _, ⟨_, e2, _, ⟨_, e3, _, rfl, rfl⟩, rfl⟩, rfl⟩ := e
  cases u <;> simp only [object, Param.areas, reduceCtorEq, Option.some.injEq] at e1
  cases v <;> simp only [Param.output, Param.areas, reduceCtorEq, Option.some.injEq] at e2
  cases w <;> simp only [Param.areas, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e3
  rename_i p q n' _
  obtain ⟨rfl, rfl⟩ := e3
  subst e1 e2
  simp only [List.flatten_cons, List.cons_append, List.nil_append, List.flatten_nil, List.append_nil, List.forall_mem_cons, List.pairwise_cons, widen,
    Bool.false_eq_true, ite_false] at ok ap
  simp only [Sig.inCells, object, Param.output, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, spanCells, List.cons.injEq, and_true, cells_eq, raw_cooked] at cs
  obtain ⟨c0, c1⟩ := cs
  have room : m.room p 220 8 = true := ok.1.2 (by simp)
  have rq : m.room q n' 1 = true := ok.2.1.2 (by simp)
  have f := Ly.ok_facts (Ly.room_ok room)
  have fq := Ly.ok_facts ok.2.1.1
  have ls : s.length = 200 := by simpa [bytes] using (congrArg List.length c0).symm
  obtain ⟨fr, a1, a2, a3, a4⟩ := field room c1
  obtain ⟨n1, n2⟩ := narrowed room ls c0
  have ap := Ly.apart_iff.1 (ap.1.1 (by simp))
  obtain ⟨_, _, ⟨c, o', y, rfl, rfl, gv, hy⟩, ev⟩ := run _ m _ #[.ptr p, .ptr q, .int n', .unset] ld (by simp [Val.before, f.1, fq.1])
    (squeeze_call (ρ := N.name) I.has (N.permutes h I.one.2) hk hn (by omega) pre
      (I.data ld) n1 n2 rq (Ly.apart_iff.2 (by simp only; omega)))
  have lc := gv.1.1
  have lo' := gv.1.2.1
  have ly : y.length = n' := by simpa using congrArg List.length hy
  rw [cooked_raw] at gv hy
  have at0 (j hj) := Ly.room_ok (fr j hj m fun _ => rfl)
  have body := Ev.seq (v := #[.ptr p, .ptr q, .int n', .unset]) (m := m) (Ev.op (c := .set 3 _) (e := .ok (.int o')) (l2 := []) rfl (.cons (.call (f := .fn "squeeze_at") (args := .arg _ (.arg _ (.arg _ (.arg _ (.arg _ (.arg _ (.arg _ .nil))))))) (.op (e := .ok _) (l2 := []) rfl .nil rfl) rfl
      (.cons (state_ev (p := p) rfl (by omega)) (.cons (field_ev rfl (at0 204 (by simp)) a1 (by omega)) (.cons (field_ev rfl (at0 208 (by simp)) a2 (by omega))
        (.cons (field_ev rfl (at0 212 (by simp)) a3 (by omega)) (.cons (field_ev rfl (at0 216 (by simp)) a4 (by omega))
        (.cons (get_ev (x := 1) (w := .ptr q) rfl nofun) (.cons (get_ev (x := 2) (w := .int _) rfl nofun) .nil)))))))
      (by simp) ev) .nil) rfl)
    (.seq (store_ev (p := p) (o := 208) rfl (fr 208 (by simp) _ fun _ => by rw [form_write, form_write]) (low_ev rfl (show o' < 2 ^ 32 by omega)))
      (store_ev (p := p) (o := 216) rfl (fr 216 (by simp) _ fun _ => by rw [form_write, form_write, form_write]) (num_ev (x := 1))))
  refine ⟨.unset, _, _, (Ev.inside (r := .unset) I.squeeze rfl (by decide) body rfl), ?_,
    .inl ⟨[cooked c, cooked (counters R o' D 1), cooked y], ⟨⟨c, o', rfl, gv⟩, hy⟩, ?_, rfl⟩, ?_⟩
  · have : little (((cooked (counters R o D b)).drop 4).take 4) = o := by
      rw [← unle_raw, show raw _ = le 4 o by simp [raw, cooked, counters, le, List.range_succ], unle_le]; exact Nat.mod_eq_of_lt (by omega)
    have : little ((cooked (counters R o D b)).drop 12) = b := by
      rw [← unle_raw, show raw _ = le 4 b by simp [raw, cooked, counters, le, List.range_succ], unle_le]; exact Nat.mod_eq_of_lt (by omega)
    have : little ((cooked (counters R o D b)).take 4) = R := by
      rw [← unle_raw, show raw _ = le 4 R by simp [raw, cooked, counters, le, List.range_succ], unle_le]; exact Nat.mod_eq_of_lt (by omega)
    have : little (((cooked (counters R o D b)).drop 8).take 4) = D := by
      rw [← unle_raw, show raw _ = le 4 D by simp [raw, cooked, counters, le, List.range_succ], unle_le]; exact Nat.mod_eq_of_lt (by omega)
    simp [Meaning.seen, Sig.inPublic, object, Param.output, squeezing, squeezeTrace, *]
  · rw [Mem.shrink_of_le _ _ (by simp)]
    simp only [Sig.outCells, object, Param.output, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil, spanCells, squeezing, cells_eq, raw_cooked, Bool.false_eq_true, ite_false]
    rw [show 220 - 204 = 16 from rfl, quarters, show 200 - 0 = 200 from rfl, Nat.sub_zero]
    rw [written (p := plus p 216) ⟨rfl, rfl⟩ (by simp) (by simp [plus]; omega)]
    simp (disch := simp [plus, lc]; try omega) only [Mem.read_write_apart _ (plus p 216)]
    rw [written (p := plus p 208) ⟨rfl, rfl⟩ (by simp) (by simp [plus]; omega)]
    simp (disch := simp [plus, lc]; try omega) only [Mem.read_write_apart _ (plus p 208)]
    rw [written (q := plus p 0) (by simp [plus]) lc (by simp; omega)]
    simp (disch := simp [plus, lc]; try omega) only [Mem.read_write_apart _ { p with lo := p.off, hi := p.off + 200 }]
    rw [written (q := plus q 0) (by simp [plus]) ly (by omega)]
    simp (disch := simp [plus, ly]; try omega) only [Mem.read_write_apart _ q, a1, a3]
    simp [counters, bytes]
  · rw [Mem.shrink_of_le _ _ (by simp)]
    refine Frame.write (Frame.write (Frame.write (Frame.write ⟨rfl, fun _ => rfl, fun _ _ => .inl rfl⟩ fun o a b => ?_) fun o a b => ?_) fun o a b => ?_) fun o a b => ?_
    · exact ⟨_, _, _, _, _, _, q, (0, n'), List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp, rfl, a, by simpa [ly] using b⟩
    · exact ⟨_, _, _, _, _, _, p, (0, 200), List.mem_cons_self .., by simp, rfl, a, by simpa [lc] using b⟩
    · exact ⟨_, _, _, _, _, _, p, (204, 220), List.mem_cons_self .., by simp, rfl, by simp [plus] at a ⊢; omega, by simp [plus] at b ⊢; omega⟩
    · exact ⟨_, _, _, _, _, _, p, (204, 220), List.mem_cons_self .., by simp, rfl, by simp [plus] at a ⊢; omega, by simp [plus] at b ⊢; omega⟩

end

omit [Perm]
variable {N : Pair} {z t} {P : Program} (I : N.In z t P)
include I

/-- One trace function for both functions and all worlds. -/
theorem steady_held {ι : Type} {π : ι → Perm} {X : ι → Outside} {Λ : ι → Leak}
    (h : ∀ w f μ, @Pair.Routines (π w) N f μ → Obeys (X w) f μ ∧ Shows (Λ w) f μ) :
    ∃ shown : String → Nat → List Val → List Bytes → List Event, ∀ w f μ, @api Stands (π w) t f μ → ∀ g, Like μ.sig g →
      ServesWith P (N.held (X w)) (fun f x _ => N.places f x) f { μ with sig := g } fun n a s l => l = shown f n a s := by
  have q := I.quiet (∃ w, · = N.only z.1 (X w)) (by
    rintro _ ⟨w, rfl⟩ _ _ _ _ _ _ e
    letI := π w
    have := N.tame (h w) e
    exact ⟨this.1, this.2.1, this.2.2, nofun⟩)
  obtain ⟨sa, qa⟩ := q ("absorb_at", []) (by simp)
  obtain ⟨sq, qs⟩ := q ("squeeze_at", []) (by simp)
  let inside (s : Nat → List Val → List Event) n a := through (N.part z) N.trace (s n (publicArgs [] a))
  refine ⟨fun f => if f = "fastpq_sha3_absorb_" ++ t then absorbTrace t (inside sa) else squeezeTrace t (inside sq), fun w f μ a g like => ?_⟩
  letI := π w
  obtain ⟨rfl, rfl⟩ | ⟨rfl, n, hn, rfl⟩ := a <;> dsimp only
  · rw [ite_eq_left rfl]
    exact absorb_with I (h w) (inner I (h w) fun a m v m' l x y r => (qa _ ⟨w, rfl⟩ a m v m' l x y r).1) like
  · rw [ite_eq_right fun e => by
      have := congrArg String.length e
      rw [String.length_append, String.length_append] at this
      exact absurd (Nat.add_right_cancel this) (by decide)]
    exact squeeze_with I (h w) (inner I (h w) fun a m v m' l x y r => (qs _ ⟨w, rfl⟩ a m v m' l x y r).1) hn like

theorem blind : Blind P (fun π => @Pair.Routines π N) fun _ : Perm => api Stands t :=
  let ⟨shown, k⟩ := steady_held I (π := World.π) (X := World.X) (Λ := World.Λ) (World.ok (R := fun π => @Pair.Routines π N))
  ⟨fun f _ n a s _ => shown f n a s, fun π X Λ h f μ a g like => (k ⟨π, X, Λ, h⟩ f μ a g like).follow (N.follows h I.ne.1)⟩

end PQ.Sha3
