import NistP.Cores.P384Adx.BaseTop
import NistP.Cores.P384Adx.Ladder
/-! # [k] G on P-384 in words: the recoding, and the comb from its stages -/
set_option exponentiation.threshold 400
namespace NistP.Routines.Adx384
open Isa NistP.Word Isa.Word NistP.Models.P384Adx NistP.Shell NistP.Arith NistP.Arith.Net NistP.Arith.Glue NistP.FPoly NistP.Formulas NistP.Cores NistP.Cores.P384Adx

fn_table ref from "recode.fn"

/-- A conditional move on the borrow of (low bit of word 0) - 1. -/
theorem pick {σ : Nat → W} {s b c x y r : W} (h1 : b = catEval σ [⟨.n 0, 0, 1⟩]) (h2 : c = (Op.borrow 64).eval b 1 0) (h3 : r = Op.mux.eval c x y) (hs : s = σ 0) :
    (s.toNat % 2 = 1 → r.toNat = y.toNat) ∧ (s.toNat % 2 = 0 → r.toNat = x.toNat) := by
  subst h1 h2 h3 hs
  constructor <;> intro h <;> simp [catEval, catNat, Atom.eval, h, Op.eval, W.ofBool]

theorem recodes (F : Calls) : Recodes smallForm (ref.base.eval F) := by
  refine recodes_of (a := 0xff0000000000) (b := 0xffff00ffffffffff) (by decide) (by decide) fun x => ?_
  rw [P384Adx.n_eq]
  fn_intro
  simp only [Shell.val, seg, Nat.reduceAdd, Nat.reducePow, Nat.mul_zero, Nat.add_zero]
  intro h1 h2
  obtain ⟨e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, -⟩ := hs
  have x0 := pick (b := σ 17) (c := σ 19) (x := σ 6) (y := σ 0) (r := σ 20) e17 e19 e20 rfl
  have x1 := pick (b := σ 17) (c := σ 19) (x := σ 8) (y := σ 1) (r := σ 21) e17 e19 e21 rfl
  have x2 := pick (b := σ 17) (c := σ 19) (x := σ 10) (y := σ 2) (r := σ 22) e17 e19 e22 rfl
  have x3 := pick (b := σ 17) (c := σ 19) (x := σ 12) (y := σ 3) (r := σ 23) e17 e19 e23 rfl
  have x4 := pick (b := σ 17) (c := σ 19) (x := σ 14) (y := σ 4) (r := σ 24) e17 e19 e24 rfl
  have x5 := pick (b := σ 17) (c := σ 19) (x := σ 16) (y := σ 5) (r := σ 25) e17 e19 e25 rfl
  have s0 := sbb_borrow (b := σ 0) (c := 0) (r := σ 6) (d := σ 7) (e6.trans (BitVec.sub_zero _).symm) e7
  have s1 := sbb_borrow (b := σ 1) (c := σ 7) (r := σ 8) (d := σ 9) e8 e9
  have s2 := sbb_borrow (b := σ 2) (c := σ 9) (r := σ 10) (d := σ 11) e10 e11
  have s3 := sbb_borrow (b := σ 3) (c := σ 11) (r := σ 12) (d := σ 13) e12 e13
  have s4 := sbb_borrow (b := σ 4) (c := σ 13) (r := σ 14) (d := σ 15) e14 e15
  have s5 := sbb_borrow (b := σ 5) (c := σ 15) (r := σ 16) e16 rfl
  have k0 := NistP.Cores.P384Adx.half_word (r := σ 27) e27
  have k1 := NistP.Cores.P384Adx.half_word (r := σ 28) e28
  have k2 := NistP.Cores.P384Adx.half_word (r := σ 29) e29
  have k3 := NistP.Cores.P384Adx.half_word (r := σ 30) e30
  have k4 := NistP.Cores.P384Adx.half_word (r := σ 31) e31
  have k5 := NistP.Cores.P384Adx.half_word (r := σ 32) e32
  have m := low_mask (b := σ 17) (m := σ 18) e17 e18
  have t : σ 26 = σ 18 ^^^ _ := e26
  generalize Op.eval (.borrow 64) _ (σ 5) _ = d at s5
  simp only [Atom.eval, BitVec.toNat_ofNat, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod] at s0 s1 s2 s3 s4 s5 k0 k1 k2 k3 k4 k5 m
  have hN : ((σ 6).toNat + 18446744073709551616 * ((σ 8).toNat + 18446744073709551616 * ((σ 10).toNat + 18446744073709551616 * ((σ 12).toNat + 18446744073709551616 * ((σ 14).toNat + 18446744073709551616 * ((σ 16).toNat)))))) + ((σ 0).toNat + 18446744073709551616 * ((σ 1).toNat + 18446744073709551616 * ((σ 2).toNat + 18446744073709551616 * ((σ 3).toNat + 18446744073709551616 * ((σ 4).toNat + 18446744073709551616 * ((σ 5).toNat)))))) =
      0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973 := by
    clear * - s0 s1 s2 s3 s4 s5 h2; omega
  have hK : 2 * ((σ 27).toNat + 18446744073709551616 * ((σ 28).toNat + 18446744073709551616 * ((σ 29).toNat + 18446744073709551616 * ((σ 30).toNat + 18446744073709551616 * ((σ 31).toNat + 18446744073709551616 * ((σ 32).toNat)))))) + (σ 20).toNat % 2 =
      ((σ 20).toNat + 18446744073709551616 * ((σ 21).toNat + 18446744073709551616 * ((σ 22).toNat + 18446744073709551616 * ((σ 23).toNat + 18446744073709551616 * ((σ 24).toNat + 18446744073709551616 * ((σ 25).toNat)))))) + 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306816 := by
    clear * - k0 k1 k2 k3 k4 k5; omega
  have c6 : (σ 6).toNat % 2 + (σ 0).toNat % 2 = 1 := by clear * - s0; omega
  have par : ((σ 0).toNat + 18446744073709551616 * ((σ 1).toNat + 18446744073709551616 * ((σ 2).toNat + 18446744073709551616 * ((σ 3).toNat + 18446744073709551616 * ((σ 4).toNat + 18446744073709551616 * ((σ 5).toNat)))))) % 2 = (σ 0).toNat % 2 := by clear * -; omega
  rw [par, t]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [x0.1 h, x1.1 h, x2.1 h, x3.1 h, x4.1 h, x5.1 h] at hK
    rw [m.1 h]
    exact ⟨by clear * - hK h; omega, rfl, by simp only [Atom.eval]; decide⟩
  · rw [x0.2 h, x1.2 h, x2.2 h, x3.2 h, x4.2 h, x5.2 h] at hK
    rw [m.2 h]
    exact ⟨by clear * - hK hN h c6; omega, rfl, by simp only [Atom.eval]; decide⟩

/-- The rows of table s, and their words among the results. -/
def rowsOf (s : Nat) : List Nat := (List.range 53).filter fun i => (smallForm.pos i).2 == s
def wordsOf (s : Nat) : List Nat := (rowsOf s).flatMap entryOuts

/-- The look-ups in table s, with the functions of t inlined, give its entries. -/
def tableOk (t : Sym.Trie Fn) (f : Fn) (s : Nat) : Bool :=
  match (normAt false .nil 0 (f.pick (wordsOf s)) f.nIn (idArgs f.nIn)).bind (flatten t 1) with
  | some g => rowsOk g (rowsOf s).length entryOuts (fun j => smallForm.bits ((rowsOf s).getD j 0)) (fun j => smallForm.vals ((rowsOf s).getD j 0))
      fun j => smallForm.caseFn smallTables ((rowsOf s).getD j 0)
  | none => false

theorem selects {F t f} (ht : Inlines F t) (h : ∀ s < 4, tableOk t f s = true) : smallForm.Selects smallTables F f := fun x i hi hm => by
  obtain ⟨s, hs, j, hj, e, w, l⟩ := (by decide +kernel : ∀ i < 53, ∃ s < 4, ∃ j < (rowsOf s).length, (rowsOf s).getD j 0 = i ∧
    (entryOuts j).map ((wordsOf s).getD · 0) = entryOuts i ∧ ∀ k ∈ entryOuts j, k < (wordsOf s).length) i hi
  have h := h s hs
  unfold tableOk at h
  split at h
  case h_2 => cases h
  rename_i g hg
  obtain ⟨u, hu, hg⟩ := Option.bind_eq_some_iff.1 hg
  have r := rowsOk_sound (F := F) h x j hj (by rwa [e])
  rw [e, flatten_sound ht hg, normAt_sound (Inlines.nil F) hu, show f.nIn = (f.pick (wordsOf s)).nIn from rfl, eval_idArgs, pick_eval] at r
  rw [← r, ← w, List.map_map]
  exact List.map_congr_left fun k hk => by simp [List.getD_eq_getElem?_getD, l k hk]

/-- The steps follow the program q on n inputs and the constants cs. -/
def followsWith (rs : List Routine) (steps : List FStep) (res : List Net.Lin) (q : Slp) (n : Nat) (cs : List Int) : Bool :=
  let d := defsOf params384.p (chains rs) n steps
  foundOk (fun _ => chainHints d (FPoly.vars _ 0 n) [(q, cs.map Int.cast)]) fun H =>
    (runsTo d q (FPoly.vars _ 0 n ++ cs.map Int.cast) (H.getD 0 [])).any (sameP d (res.map d.lin))

theorem followsWith_sound {rs steps res q n cs} (h : followsWith rs steps res q n cs = true) {a b : List Fp} (ha : a.length = n)
    (r : Rel (withPick (Computes rs)) steps res a b) : b = q.eval (a ++ cs.map Int.cast) := by
  obtain ⟨v, h1, h2, h3⟩ := r
  have hd := defsOf_ok p_pos (chains_computes rs) n h2
  unfold followsWith at h
  obtain ⟨_, h⟩ := foundOk_elim h
  obtain ⟨w, hw, h⟩ := (Option.any_eq_true _ _).1 h
  have e : (res.map (defsOf params384.p (chains rs) n steps).lin).map (ev v) = b := h3 ▸ Defs.lins_val p_pos hd.rep res
  rw [← e, sameP_sound p_pos hd h, runsTo_sound p_pos hd hw, List.map_append, show (FPoly.vars params384.p 0 n).map (ev v) = _ from map_vars v 0 n, h1, ha, List.map_map]
  congr 2
  · simp [List.range_eq_range']
  · exact List.map_congr_left fun c _ => (hom v (hm0 _) p_pos).int c

/-- The formula offset-column with F = Z g in place of W q. -/
def column : Slp := { offset_column.prog with lines := offset_column.prog.lines.set 8 (.mul (.var 20) (.var 17)) }

theorem lines_congr {R : Type} [CommRing R] {x y : Expr} {r : List Expr} : ∀ (p : List Expr) (l : List R), x.eval (Slp.runLines l p) = y.eval (Slp.runLines l p) →
    Slp.runLines l (p ++ x :: r) = Slp.runLines l (p ++ y :: r)
  | [], _, h => congrArg (fun v => Slp.runLines (_ ++ [v]) r) h
  | _ :: p, _, h => lines_congr p _ h

theorem column_eval {R : Type} [CommRing R] {a : List R} (h : a.length = 15) : column.eval a = offset_column.prog.eval a := by
  refine congrArg (fun env : List R => offset_column.prog.outs.map fun i => env.getD i ((0 : Int) : R))
    (lines_congr (x := .mul (.var 20) (.var 17)) (y := .mul (.var 4) (.var 19)) (r := offset_column.prog.lines.drop 9) (offset_column.prog.lines.take 8) a ?_)
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14], _ =>
    simp only [offset_column.prog, List.take, Slp.runLines, Expr.eval, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    ring

theorem coreBase {q : Parts} {F : Calls} {sel pick core : Fn} (h : q.check smallForm 5 12 pick core = true)
    (hsel : smallForm.Selects smallTables F sel) (hl : sel.outs.length = 636)
    (hr : ∀ x, F.fn q.recode x = ref.base.eval F x) (hs : ∀ x, F.fn q.select x = sel.eval F x) (hp : ∀ x, F.fn q.pick x = pick.eval F x)
    (ha : Meets P384.p q.first.2.1 q.first.2.2 (F.fn q.first.1) fun x y => y = offset_top.prog.eval (x ++ [hInt, halfInt].map Int.cast))
    (hb : Meets P384.p q.column.2.1 q.column.2.2 (F.fn q.column.1) fun x y => y = column.eval (x ++ [hInt, halfInt].map Int.cast))
    (hd : Meets P384.p q.last.2.1 q.last.2.2 (F.fn q.last.1) fun x y => y = pair_minus_sum.prog.eval (x ++ [halfInt].map Int.cast)) :
    CoreBase P384 fmt384 (core.eval F) := by
  simp only [Parts.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨rfl, hne⟩, -⟩, l⟩, -⟩, h⟩ := h
  have p := pick_meets (r := q.recode) (s := q.select) (show smallForm.Wf by unfold Form.Wf; decide) (by decide) (by decide)
    small_tables hsel hl (funext hr ▸ recodes F) hs false
  obtain ⟨cH, c2⟩ := consts smallTables false
  have := core_of (n₀ := 5) (m := 12) (first := topFn (combOf smallTables false)) hne (funext hp ▸ p)
    (ha.mono fun x y _ _ e => by rw [e, topFn, ← cH, ← c2, List.append_assoc]; rfl)
    (hb.mono fun x y n _ e => by rw [e.trans (column_eval (by simp [n, l])), Comb.column, List.take_append_drop, ← cH, ← c2]; rfl)
    (hd.mono fun x y _ _ e => by rw [e, Comb.last, ← c2]; rfl) (small_rows _ _) rfl h
  intro x hx
  obtain ⟨h0, h1⟩ := scalar_range hx
  obtain ⟨X, Y, Z, e, j⟩ := coreBase_shipped false h0 h1
  refine ⟨(this x hx).1, ?_⟩
  have e' := (this x hx).2.trans ((small_model ..).trans e)
  beta_reduce
  rw [e']
  exact j

end NistP.Routines.Adx384
