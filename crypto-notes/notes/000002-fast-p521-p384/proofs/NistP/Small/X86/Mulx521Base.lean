import NistP.Small.X86.Sound
import NistP.Kernel.All
import NistP.Small.X86.Mulx521Code
/-! # The field mulx521 -/
namespace NistP.Small.X86
variable [Routines]
open Isa NistP.Arith NistP.Word Isa.Word Isa.Sym
variable {G : Calls} {R : P521.S}

/-- Part of the statements: class 0 has limbs within their widths, as tables do, and the others the bound of c/p521.c. -/
def classMulx521 (c : ℕ) : Class := if c = 0 then class521 0 else ⟨(List.range 9).map (58 * ·), .replicate 9 (2 ^ 58 + 2 ^ 7), none⟩
def limbsMulx521 : Format params521.p := limbFormat _ classMulx521 (inFours 9)
def alone : Calls := ⟨fun _ _ => [], fun _ _ => True⟩

/-- What a product leaves until it is finished. -/
def Pending (l : List W) (v : ZMod params521.p) : Prop :=
  ∃ x a, limbsMulx521.rep 1 (words x (List.range' 0 9)) a ∧
    (l = mulx521.beginSquare.eval alone x ∧ v = a * a ∨ ∃ b, limbsMulx521.rep 1 (words x (List.range' 9 9)) b ∧ l = mulx521.begin.eval alone x ∧ v = a * b)

/-- Part of the statements.  Class 200 occurs inside products only. -/
def formatMulx521 : Format params521.p where
  le c d := c == d || c != 200 && d != 200 && d != 0
  rep c l v := if c = 200 then Pending l v else limbsMulx521.rep c l v
  is := limbsMulx521.is
  rep_mono {c d l v} h r := by
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with rfl | ⟨⟨a, b⟩, e⟩
    · exact r
    · rw [if_neg a] at r; rw [if_neg b]
      refine limbsMulx521.rep_mono (c := c) ?_ r
      show (classMulx521 c).le (classMulx521 d)
      unfold classMulx521; rw [if_neg e]; split <;> decide +kernel

def settled (L : Lane) : Bool := L.ins.all (fun | .elem c _ => c != 200 | _ => true) && L.outs.all fun | .elem c _ _ => c != 200 | _ => true

theorem lift {D x y L} (s : settled L) (h : L.Holds limbsMulx521 D x y) : L.Holds formatMulx521 D x y := fun fx vs hv pre o ho => by
  simp only [settled, Bool.and_eq_true, List.all_eq_true] at s
  have := h fx vs (List.forall₂_of_length_eq_of_get hv.length_eq fun i a b => by
    have k := s.1 _ (List.get_mem L.ins ⟨i, a⟩)
    have e := hv.get a b
    generalize L.ins.get _ = A at k e
    cases A <;> first | exact e | exact ⟨by simpa [formatMulx521, bne_iff_ne.1 k] using e.1, e.2⟩) pre o ho
  have k := s.2 o ho
  cases o <;> first | exact this | simpa [Out.Holds, formatMulx521, bne_iff_ne.1 k] using this

theorem lifts {D x y} {l : List Lane} (s : l.all settled) (h : l.Forall (Lane.Holds limbsMulx521 D x y)) : l.Forall (Lane.Holds formatMulx521 D x y) :=
  List.forall_iff_forall_mem.2 fun L hL => lift (List.all_eq_true.1 s L hL) (List.forall_iff_forall_mem.1 h L hL)

theorem flat' (f : Fn) (h : callsBelow 0 f.body) (x) : f.eval G x = f.eval alone x := (eval_congr h nofun x).1

theorem begin_lane {D} (x) : (Lane.zeros { name := "", ins := [.elem 1 (List.range' 0 9), .elem 1 (List.range' 9 9)], outs := [.elem 200 (List.range 33) (.mul (.var 0) (.var 1))] }).Forall
    (Lane.Holds formatMulx521 D x ((List.range 33).map ((mulx521.begin.eval G x).getD · 0))) := by
  have z : limbsMulx521.rep 1 (.replicate 9 0) 0 := zero_limbs (C := P521) (fun c => by unfold classMulx521; by_cases c = 0 <;> simp [*, class521]) 1
  refine zeros (C := P521) rfl (by rintro _ _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> exact z) (Lane.plain ?_)
  rintro _ (_ | ⟨a, _ | ⟨b, ⟨⟩⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  have l : (mulx521.begin.eval G x).length = 33 := List.length_map ..
  rw [range_self l]
  exact ⟨x, _, a.1, .inr ⟨_, b.1, (words_self l).trans (flat' _ (by kernel_decide) x), rfl⟩⟩

theorem beginSquare_lane {D} (x) : Lane.Holds formatMulx521 D x ((List.range 33).map ((mulx521.beginSquare.eval G x).getD · 0))
    { name := "", ins := [.elem 1 (List.range' 0 9)], outs := [.elem 200 (List.range 33) (.mul (.var 0) (.var 0))] } := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨a, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  have l : (mulx521.beginSquare.eval G x).length = 33 := List.length_map ..
  rw [range_self l]
  exact ⟨x, _, a.1, .inl ⟨(words_self l).trans (flat' _ (by kernel_decide) x), rfl⟩⟩

theorem joinFn_eval {H : Calls} {n w k f g x} (lf : ∀ y, (H.fn f y).length = w) (lg : ∀ y, (H.fn g y).length = k) :
    (joinFn n w k f g).eval H x = H.fn g (H.fn f (words x (List.range n))) := by
  have s := (joinFn n w k f g).nodes_sat H x (by simp [joinFn, wfBody, Stmt.atoms, Stmt.width, Atom.lt]; exact fun _ _ h => decide_eq_true h)
  have i := (joinFn n w k f g).nodes_in H x
  unfold Fn.eval
  generalize Fn.nodes _ _ _ = σ at s i
  simp only [joinFn, Sat, Stmt.Sat, Stmt.width, List.map_map] at s i ⊢
  have at' {a m} {y : List W} (h : ∀ j, j < m → σ (a + j) = y.getD j 0) (l : y.length = m) : (List.range' a m).map (Atom.eval σ ∘ .n) = y :=
    List.ext_getElem (by simp [l]) fun j p q => by simpa [Atom.eval, q] using h j (l ▸ q)
  have e : (List.range n).map (Atom.eval σ ∘ .n) = words x (List.range n) := List.map_congr_left fun j hj => i j (List.mem_range.1 hj)
  rw [e] at s
  rw [at' s.1 (lf _)] at s
  exact at' s.2.1 (lg _)

/-- To finish what f has begun is g. -/
theorem finished {f g : Fn} (cf : callsBelow 0 f.body) (cg : callsBelow 0 g.body) (l : f.outs.length = 33)
    (same : sameFn (Trie.ofList [f, mulx521.finish]) 2 (joinFn f.nIn 33 9 0 1) g) {x y} (e : words y (List.range' 0 33) = f.eval alone x) : mulx521.finish.eval G y = g.eval G x := by
  let H : Calls := ⟨fun i => (if i = 0 then f else mulx521.finish).eval alone, fun _ _ => True⟩
  have cz : callsBelow 0 mulx521.finish.body := by kernel_decide
  have I : Inlines H (Trie.ofList [f, mulx521.finish]) := fun i k h z => by
    rw [Trie.get_ofList] at h
    match i, h with
    | 0, h => cases h; exact (flat' _ cf z).symm
    | 1, h => cases h; exact (flat' _ cz z).symm
    | _ + 2, h => cases h
  rw [flat' g cg, ← flat' (G := H) g cg, ← sameFn_sound I same, joinFn_eval (fun _ => (List.length_map ..).trans l) fun _ => List.length_map .., ← eval_cut, flat' _ cz]
  show _ = mulx521.finish.eval alone (f.eval alone _)
  rw [eval_cut, eval_cut, ← e, ← List.range_eq_range']; exact (eval_cut mulx521.finish y).symm

theorem finish_lane {D} (mul : ∀ x, (onElems 9 [1, 1] 1 (.mul (.var 0) (.var 1))).Holds limbsMulx521 D x ((List.range 9).map ((mulx521.mul.eval G x).getD · 0)))
    (sqr : ∀ x, (onElems 9 [1] 1 (.mul (.var 0) (.var 0))).Holds limbsMulx521 D x ((List.range 9).map ((mulx521.sqr.eval G x).getD · 0))) (y) :
    Lane.Holds formatMulx521 D y ((List.range 9).map ((mulx521.finish.eval G y).getD · 0))
      { name := "", ins := [.elem 200 (List.range' 0 33)], outs := [.elem 1 (List.range 9) (.var 0)] } := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨⟨⟨x, a, ha, ⟨e, v⟩ | ⟨b, hb, e, v⟩⟩, -⟩, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  · rw [finished (g := mulx521.sqr) (by kernel_decide) (by kernel_decide) rfl (by kernel_decide) e]
    show limbsMulx521.rep 1 _ (Prod.fst _)
    rw [List.getD_cons_zero, v]; exact sqr x nofun [(a, [a.val])] (.cons ⟨ha, rfl⟩ .nil) nofun _ (.head _)
  · rw [finished (g := mulx521.mul) (by kernel_decide) (by kernel_decide) rfl (by kernel_decide) e]
    show limbsMulx521.rep 1 _ (Prod.fst _)
    rw [List.getD_cons_zero, v]; exact mul x nofun [(a, [a.val]), (b, [b.val])] (.cons ⟨ha, rfl⟩ (.cons ⟨hb, rfl⟩ .nil)) nofun _ (.head _)

theorem sound_mulx521 {t} (h : ∀ G, Gives G ((field "mulx521").fns P521.p P521.n t) → ∀ i,
      Means (p := P521.p) formatMulx521 (ideal P521 R) (G.fn i) ((field "mulx521").width i) ((field "mulx521").baseLanes P521.p P521.n t i)) :
    Sound P521 R formatMulx521 (field "mulx521") t := fun G g j tr f r ht e =>
  Judge.test_any (C := P521) (T := (field "mulx521").scans)
    (fun _ s x k => lift (by unfold Seek.lane; split <;> rfl) (Seek.lane_holds (C := P521) (cls := classMulx521) (by decide +kernel) k x)) (h G g) j tr f r ht (by cases j <;> first | exact e | cases e)

end NistP.Small.X86
