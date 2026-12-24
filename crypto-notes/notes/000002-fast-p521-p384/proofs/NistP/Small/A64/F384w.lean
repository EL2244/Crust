import NistP.Small.A64.Words384
import NistP.Small.A64.Chained
import NistP.Small.A64.Setup384w
import NistP.Small.Judge
import NistP.Small.Words.Eights
/-! # The field units of fastp_run_words384 mean their lanes -/
namespace NistP.Small.A64
variable [Routines]
open Isa NistP.Arith NistP.SmallBase.Trace Words384
set_option exponentiation.threshold 600
variable {F : Calls} {R : P384.S} {I O : Side} {f P x}

theorem same {m g} (h : Refines m I O f P g) (n : I.elems.length = 1) (e : ∀ a, g [a] = [a]) : Refines m I O f P id := fun x hx => by
  obtain ⟨a, b, c⟩ := h x hx
  obtain ⟨v, ev⟩ := List.length_eq_one_iff.1 ((Side.length_res (m := m) I x).trans n)
  exact ⟨a, b, by rw [c, ev, e]; rfl⟩

theorem whole {D y} {L : Lane} (h : L.Holds format384 D x y) (k : (L.ins.all (fun | .elem c _ => c != 9 | .data k _ => k == 0 | _ => true) && L.outs.all fun | .elem c .. => c != 9 | .data k .. => k == 0 | _ => true) = true) :
    L.Holds words384 D x y := fun fx vs hv => by
  simp only [Bool.and_eq_true, List.all_eq_true] at k
  have := h fx vs (List.forall₂_iff_zip.2 ⟨hv.length_eq, fun {a v} m => by
    have := k.1 a (List.of_mem_zip m).1
    have h := (List.forall₂_iff_zip.1 hv).2 m
    cases a <;> first | exact h | simpa only [Arg.Holds, words384, if_neg (bne_iff_ne.1 this)] using h | (cases beq_iff_eq.1 this; exact h)⟩)
  intro ds pre o ho
  have h := this pre o ho
  have := k.2 o ho
  cases o <;> first | exact h | simpa only [Out.Holds, words384, if_neg (bne_iff_ne.1 this)] using h | (cases beq_iff_eq.1 this; exact h)

/-- To the limbs of TWICE -/
theorem wide_lane (h : Refines P384.p I (signed384.side [8]) f P id) (ok : Signed.sideOk (signed384.side [8]) && linkIn I [(class384 0).group (List.range 6)]) :
    Lane.Holds (p := P384.p) words384 (ideal P384 R) x ((List.range 8).map ((f x).getD · 0)) (elems [(0, List.range 6)] 9 8 (.var 0)) := by
  simp only [Bool.and_eq_true] at ok
  refine Lane.plain ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨r, v⟩ := in_range (x := x) ok.2 (.cons ⟨hv.1.1, rfl⟩ .nil)
  have := Signed.out_rep ok.1 (h x r).2 (k := 8) (by decide) (j := 0) (by decide)
  simp only [Side.res, v, id, List.map, List.getD_cons_zero, Int.cast_natCast] at this
  exact ⟨this.1, this.2.trans hv.1.2⟩

/-- and back -/
theorem narrow_lane (h : Refines P384.p (signed384.side [8]) O f P id) (ok : Signed.sideOk (signed384.side [8]) && linkOut O 6 1 [(class384 0).group (List.range 6)]) :
    Lane.Holds (p := P384.p) words384 (ideal P384 R) x ((List.range 6).map ((f x).getD · 0)) (elems [(9, List.range 8)] 0 6 (.var 0)) := by
  simp only [Bool.and_eq_true] at ok
  refine Lane.plain ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨r, b⟩ := Signed.in_rep (S := signed384) (x := x) (vs := [_]) ok.1 (fun j hj => match j, hj with | 0, _ => hv.1) rfl
  obtain ⟨-, r', e⟩ := h x r
  obtain ⟨_, _ | ⟨t, _ | _⟩, v⟩ := out_range ok.2 r'
  erw [b, Side.res, v] at e
  simp only [List.map, id, List.cons.injEq, and_true, one_mul, Int.cast_natCast] at e
  exact ⟨t.1, (congrArg Nat.cast t.2).trans (List.singleton_inj.1 e)⟩

theorem set_words (h : Refines P384.p I O f P id) (i : linkIn I [.short (List.range' 0 9) P384.p 6]) (o : linkOut O 6 1 [(class384 0).group (List.range 6)]) :
    Lane.Holds words384 (ideal P384 R) x ((List.range 6).map ((f x).getD · 0)) ⟨"set", [.data 0 (List.range' 0 9)], [.elem 0 (List.range 6) (.cast 0)], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have hv : _ = [number (words x (List.range' 0 9))] := hv
  simp only [List.map, hv, ideal, asks] at pre
  obtain ⟨_, t, e⟩ := through1 h i o (.cons (short_holds (by decide +kernel) pre) .nil)
  refine ⟨t.1, ?_⟩
  simp only [Expr.value, List.map, hv, ideal, gives, List.getD_cons_zero, List.headD_cons]
  simp only [List.map, id, List.cons.injEq, and_true, Int.cast_one, one_mul] at e
  exact (congrArg Nat.cast t.2).trans e

theorem zeros_hold {k y} {L : Lane} (n : L.name = "") (i : L.ins = (List.range k).map fun i => .elem 0 (List.range' (6 * i) 6)) (a : L.Holds (p := P384.p) words384 (ideal P384 R) x y) :
    ∀ M ∈ L.zeros, M.Holds (p := P384.p) words384 (ideal P384 R) x y := fun M hM => by
  rcases List.mem_cons.1 hM with rfl | hM
  · exact a
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
  refine Lane.zeroed_at n j (fun c pos z => ?_) a
  obtain ⟨n, -, z⟩ := List.mem_map.1 (i ▸ List.mem_of_getElem? z)
  cases z
  rw [show (List.range' (6 * n) 6).map (fun _ => (0 : W)) = .replicate 6 0 by simp]
  exact (⟨⟨rfl, by decide +kernel, by decide +kernel⟩, Nat.cast_zero⟩ : words384.rep 0 (.replicate 6 0) 0)

/-- A lane on k elements, and those for an argument of zeros. -/
theorem on_words {g k e} (h : Refines P384.p I O f P g) (i : linkIn I ((List.range k).map fun i => (class384 0).group (List.range' (6 * i) 6))) (o : linkOut O 6 1 [(class384 0).group (List.range 6)])
    (hg : ∀ vs : List (P384.F × List ℕ), vs.length = k → g (vs.map (·.1)) = [e.value vs fun _ => []]) :
    Means (p := P384.p) words384 (ideal P384 R) f 6 (elems ((List.range k).map fun i => (0, List.range' (6 * i) 6)) 0 6 e).zeros := fun x => zeros_hold (k := k) rfl List.map_map <|
  whole (elems_lane (cls := class384) (place := inFours 6) h ((List.range k).map fun i => (0, List.range' (6 * i) 6)) [(0, List.range 6, e)]
    (by rwa [List.map_map]) o (fun vs l => hg vs (l.trans (by simp))) fun _ => by simp [ideal, gives]) (by simp [elems])

macro "steps384w " s:ident : tactic => `(tactic| (obtain ⟨_, e, t⟩ := @$s (ZMod params384.p) _ ..; exact t.trans (by simp only [e, Expr.value, sq, List.getD_cons_zero, List.getD_cons_succ, Int.cast_zero, Nat.cast_zero, Nat.cast_ofNat]; try first | rfl | ring)))

/-- STATUS: the products, sums, SET, GET and the negation mean their lanes, for any meaning of the functions that agrees with the code. -/
theorem units384w (h : Gives F setup384w.table) :
    ∀ s ∈ ["mul", "mulw", "sqr", "sqrw", "double", "plus", "minus", "neg", "set", "join", "wide", "narrow"], Means words384 (ideal P384 R) (F.fn (baseOf s)) (if s = "wide" then 8 else 6) (lanes384w s) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨funext (h (baseOf "mul") g384w.mul rfl) ▸ on_words (mul.refines F) (by decide +kernel) (by decide +kernel) fun | [_, _], _ => by steps384w mul.steps,
    funext (h (baseOf "mulw") g384w.mulw rfl) ▸ on_words (mulw.refines F) (by decide +kernel) (by decide +kernel) fun | [_, _], _ => by steps384w mulw.steps,
    funext (h (baseOf "sqr") g384w.sqr rfl) ▸ on_words (sqr.refines F) (by decide +kernel) (by decide +kernel) fun | [_], _ => by steps384w sqr.steps,
    funext (h (baseOf "sqrw") g384w.sqrw rfl) ▸ on_words (sqrw.refines F) (by decide +kernel) (by decide +kernel) fun | [_], _ => by steps384w sqrw.steps,
    funext (h (baseOf "double") g384w.double rfl) ▸ on_words (double.refines F) (by decide +kernel) (by decide +kernel) fun | [_], _ => by steps384w double.steps,
    funext (h (baseOf "plus") g384w.plus rfl) ▸ on_words (plus.refines F) (by decide +kernel) (by decide +kernel) fun | [_, _], _ => by steps384w plus.steps,
    funext (h (baseOf "minus") g384w.minus rfl) ▸ on_words (minus.refines F) (by decide +kernel) (by decide +kernel) fun | [_, _], _ => by steps384w minus.steps,
    funext (h (baseOf "neg") g384w.neg rfl) ▸ on_words (neg.refines F) (by decide +kernel) (by decide +kernel) fun | [_], _ => by steps384w neg.steps,
    means_of (h _ g384w.set rfl) fun _ => set_words (same (set.refines F) rfl fun _ => by steps384w set.steps) (by decide +kernel) (by decide +kernel),
    means_of (h _ g384w.join rfl) fun _ => whole (get_lane (C := P384) (cls := class384) (same (join.refines F) rfl fun _ => by steps384w join.steps) (by decide +kernel) (by decide +kernel)) (by decide),
    means_of (h _ g384w.wide rfl) fun _ => wide_lane (I := wide.inp) (same (sides' (wide.refines F) (by decide +kernel)) rfl fun _ => by steps384w wide.steps) (by decide +kernel),
    means_of (h _ g384w.narrow rfl) fun _ => narrow_lane (O := narrow.out) (same (sides' (narrow.refines F) (by decide +kernel)) rfl fun _ => by steps384w narrow.steps) (by decide +kernel)⟩

theorem look384w (f : Fn) (s : Seek) (x : List W) (h : s.eightOk 6 f) :
    (s.lane scans384w).Holds (p := P384.p) words384 (ideal P384 R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)) := look_eights (T := scans384w) rfl f s x h

end NistP.Small.A64
