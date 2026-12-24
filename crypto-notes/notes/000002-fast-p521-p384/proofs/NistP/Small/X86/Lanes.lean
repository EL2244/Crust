import NistP.Small.Check.X86
import NistP.Small.Judge
import NistP.Small.Words.Refs
/-! # Lanes of the bases -/
namespace NistP.Small.X86
variable [rt : Routines]
open Isa NistP.Arith Isa.Sym
set_option exponentiation.threshold 600
variable {G : Calls} {C : Curve} {R : C.S} {X : Format C.p}

abbrev Gives (G : Calls) (t : List Fn) : Prop := ∀ (i : ℕ) f, t[i]? = some f → ∀ x, G.fn i x = f.eval G x

theorem means_of {F : Field} {t i f k l} (h : Gives G (F.fns C.p C.n t)) (e : (F.fns C.p C.n t)[i]? = some f ∧ F.width i = k ∧ F.baseLanes C.p C.n t i = l)
    (m : ∀ x, l.Forall (Lane.Holds X (ideal C R) x ((List.range k).map ((f.eval G x).getD · 0)))) : Means X (ideal C R) (G.fn i) (F.width i) (F.baseLanes C.p C.n t i) :=
  fun x L hL => by rw [h i f e.1, e.2.1]; exact List.forall_iff_forall_mem.1 (m x) L (e.2.2 ▸ hL)

omit rt in
theorem same {m I O f P g} (h : Refines m I O f P g) (n : I.elems.length = 1) (e : ∀ a, g [a] = [a]) : Refines m I O f P id := fun x hx => by
  obtain ⟨a, b, c⟩ := h x hx
  obtain ⟨v, ev⟩ := List.length_eq_one_iff.1 ((Side.length_res (m := m) I x).trans n)
  exact ⟨a, b, by rw [c, ev, e]; rfl⟩

omit rt in
theorem wsum_short : ∀ (l : List W) (k s : ℕ), number l < 2 ^ (64 * k) → wsum ((List.range' s k).map (64 * ·)) l = 2 ^ (64 * s) * number l
  | [], _, _, _ => by simp [wsum, number]
  | l, 0, _, h => by simp at h; simp [wsum, h]
  | w :: l, k + 1, s, h => by
    have := wsum_short l k (s + 1) (by rw [number, mul_add, pow_add, mul_one, mul_comm (2 ^ (64 * k))] at h; exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left ..).trans_lt h))
    simp only [wsum, List.range'_succ, List.map_cons, List.zip_cons_cons, List.sum_cons, number] at this ⊢
    rw [this]; ring

omit rt in
theorem short_holds {x pos b k} (hb : b ≤ 2 ^ (64 * k)) (h : number (words x pos) < b) : (Group.short pos b k).Holds x (number (words x pos)) := by
  have e : wsum ((List.range k).map (64 * ·)) (words x pos) = number (words x pos) := by simpa [List.range_eq_range'] using wsum_short _ k 0 (h.trans_le hb)
  exact ⟨⟨(number_holds h).1.1, (number_holds h).1.2.1, fun B hB => by cases hB; exact e.symm ▸ h⟩, e⟩

omit rt in
theorem eval_cut (f : Fn) (x : List W) : f.eval G (words x (List.range f.nIn)) = f.eval G x := by
  have : (List.range f.nIn).map ((words x (List.range f.nIn)).getD · 0) = (List.range f.nIn).map (x.getD · 0) :=
    List.map_congr_left fun i hi => getD_range (List.mem_range.1 hi)
  simp only [Fn.eval, Fn.nodes, this]

omit rt in
/-- k subtractions bring a number below (k + 1)·m below m. -/
theorem then_number {f : Fn} {a b m} (hm : m < 2 ^ 576) (ha : ∀ x, G.fn a x = f.eval G x) (hb : ∀ x, G.fn b x = (reduceRef (wordsOf m)).eval G x) (l : f.outs.length = 9)
    (k : ℕ) (x : List W) (h : number (f.eval G x) < (k + 1) * m) :
    ((thenFn f.nIn a b k).eval G x).length = 9 ∧ number ((thenFn f.nIn a b k).eval G x) = number (f.eval G x) % m := by
  have lb (y) : (G.fn b y).length = 9 := hb y ▸ (reduceRef_number hm y).1
  rw [thenFn_eval (fun y => by simp [ha, Fn.eval, l]) lb, ha, eval_cut]
  have ly : (f.eval G x).length = 9 := by simp [Fn.eval, l]
  generalize f.eval G x = y at h ly
  induction k generalizing y with
  | zero => exact ⟨ly, (Nat.mod_eq_of_lt (by simpa using h)).symm⟩
  | succ k ih =>
    have e := (reduceRef_number (F := G) hm y).2
    rw [words_self ly, ← hb] at e
    have := ih (G.fn b y) (by rw [e]; split <;> [nlinarith; (rw [add_mul] at h; omega)]) (lb y)
    rw [Function.iterate_succ_apply, this.2, e]
    refine ⟨this.1, ?_⟩
    split
    · rfl
    · exact (Nat.mod_eq_sub_mod (by omega)).symm

theorem wmul_then {I O P g} {f : Fn} {a b w} {c : ℤ} (h : Refines C.n I O (f.eval G) P g) (hg : ∀ a b, g [a, b] = [a * b]) (n : f.nIn = 18) (l : f.outs.length = 9)
    (ha : ∀ x, G.fn a x = f.eval G x) (hb : ∀ x, G.fn b x = (reduceRef (wordsOf C.n)).eval G x) (hc : (c : C.S) = R) (h0 : R ≠ 0) (hk : C.n ≤ 2 ^ (64 * w)) (hn : C.n < 2 ^ 576)
    (i : linkIn I [.number (List.range' 0 9) C.n, .short (List.range' 9 9) C.n w]) (o : linkOut O 9 c [.result (List.range 9) (some (2 * C.n))]) (x) :
    Lane.Holds X (ideal C R) x ((List.range 9).map (((thenFn 18 a b 1).eval G x).getD · 0))
      { name := "mul", ins := [.const C.n, .data 0 (List.range' 0 9), .data 0 (List.range' 9 9)], outs := [.data 0 (List.range 9) 0] } := by
  have : NeZero C.n := ⟨C.n_prime.ne_zero⟩
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [C.n] := h1
  have h2 : _ = [number (words x (List.range' 0 9))] := h2
  have h3 : _ = [number (words x (List.range' 9 9))] := h3
  simp only [List.map, h1, h2, h3, ideal, asks] at pre
  obtain ⟨_, t, v⟩ := through1 h i o (.cons (number_holds pre.2.1) (.cons (short_holds hk pre.2.2) .nil))
  obtain ⟨t1, t2⟩ := result_holds t
  have len : (f.eval G x).length = 9 := by simp [Fn.eval, l]
  rw [range_self len, words_self len] at t1
  obtain ⟨e1, e2⟩ := then_number hn ha hb l 1 x (t1 ▸ t2 _ rfl)
  rw [n] at e1 e2
  simp only [List.map, hg, List.cons.injEq, and_true, hc] at v
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, h3, range_self e1, words_self e1, e2, t1]
  exact congrArg ([·]) (val_of (Nat.mod_lt _ C.n_prime.pos) (by rw [ZMod.natCast_mod, eq_div_iff h0, mul_comm]; exact v)).symm

/-- GET, from a sum below (k + 1)·p. -/
theorem get_then {f : Fn} {a b k c pos} (ha : ∀ x, G.fn a x = f.eval G x) (hb : ∀ x, G.fn b x = (reduceRef (wordsOf C.p)).eval G x) (l : f.outs.length = 9) (hp : C.p < 2 ^ 576)
    (x) (h : ∀ v, X.rep c (words x pos) v → number (f.eval G x) < (k + 1) * C.p ∧ (number (f.eval G x) : C.F) = v) :
    Lane.Holds X (ideal C R) x ((List.range 9).map (((thenFn f.nIn a b k).eval G x).getD · 0)) { name := "id", ins := [.elem c pos], outs := [.data 0 (List.range 9) 0] } := by
  have : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  obtain ⟨s1, s2⟩ := h _ hv.1
  obtain ⟨e1, e2⟩ := then_number hp ha hb l k x s1
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, hv.2, range_self e1, words_self e1, e2]
  exact congrArg ([·]) (val_of (Nat.mod_lt _ C.p_prime.pos) (by rw [ZMod.natCast_mod]; exact s2)).symm

variable {cls place}

omit rt in
theorem sum_limbs {I O P c pos B x v} {f : Fn} (h : Refines C.p I O (f.eval G) P id) (l : f.outs.length = 9) (i : linkIn I [(cls c).group pos]) (o : linkOut O 9 1 [.result (List.range 9) (some B)])
    (r : (limbFormat C.p cls place).rep c (words x pos) v) : number (f.eval G x) < B ∧ (number (f.eval G x) : C.F) = v := by
  obtain ⟨_, t, e⟩ := through1 h i o (.cons ⟨r.1, rfl⟩ .nil)
  obtain ⟨t1, t2⟩ := result_holds t
  have len : (f.eval G x).length = 9 := by simp [Fn.eval, l]
  rw [range_self len, words_self len] at t1
  simp only [List.map, id, List.cons.injEq, and_true, Int.cast_one, one_mul] at e
  exact ⟨t1 ▸ t2 _ rfl, t1 ▸ e.trans r.2⟩

theorem set_short {I O f P k w c d x} (h : Refines C.p I O f P id) (hk : C.p ≤ 2 ^ (64 * w)) (i : linkIn I [.short (List.range' 0 9) C.p w]) (o : linkOut O k 1 [(cls c).group d]) :
    Lane.Holds (limbFormat C.p cls place) (ideal C R) x ((List.range k).map ((f x).getD · 0)) { name := "set", ins := [.data 0 (List.range' 0 9)], outs := [.elem c d (.cast 0)] } := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have hv : _ = [number (words x (List.range' 0 9))] := hv
  simp only [List.map, hv, ideal, asks] at pre
  obtain ⟨_, t, e⟩ := through1 h i o (.cons (short_holds hk pre) .nil)
  refine ⟨t.1, ?_⟩
  simp only [Expr.value, List.map, hv, ideal, gives, List.getD_cons_zero, List.headD_cons]
  simp only [List.map, id, List.cons.injEq, and_true, Int.cast_one, one_mul] at e
  rw [← e, ← t.2]

/-- A lane on elements of the classes cs, which lie one after the other. -/
def onElems (L : ℕ) (cs : List ℕ) (c : ℕ) (e : Expr) : Lane :=
  ⟨"", (cs.zipIdx.map fun a => (a.1, List.range' (L * a.2) L)).map fun a => .elem a.1 a.2, [(c, List.range L, e)].map fun a => .elem a.1 a.2.1 a.2.2, []⟩

theorem on_elems {I O f P g L cs c e x} (h : Refines C.p I O f P g) (i : linkIn I ((cs.zipIdx.map fun a => (a.1, List.range' (L * a.2) L)).map fun a => (cls a.1).group a.2))
    (o : linkOut O L 1 [(cls c).group (List.range L)]) (hg : ∀ vs : List (C.F × List ℕ), vs.length = cs.length → g (vs.map (·.1)) = [e.value vs fun _ => []]) :
    Lane.Holds (limbFormat C.p cls place) (ideal C R) x ((List.range L).map ((f x).getD · 0)) (onElems L cs c e) :=
  elems_lane h _ [(c, List.range L, e)] i o (fun vs l => hg vs (by simpa using l)) fun _ => by simp [ideal, gives]

omit rt in
theorem zeros {L : Lane} {D x y} (n : L.name = "") (z : ∀ c pos, .elem c pos ∈ L.ins → X.rep c (pos.map fun _ => 0) 0) (h : L.Holds X D x y) : L.zeros.Forall (Lane.Holds X D x y) :=
  List.forall_iff_forall_mem.2 <| List.forall_mem_cons.2 ⟨h, fun _ hm => let ⟨i, _, e⟩ := List.mem_map.1 hm; e ▸ Lane.zeroed_holds n i z h⟩

theorem zeros_elems {X : Format C.p} {L cs c e x y} (z : ∀ c, X.rep c (.replicate L 0) 0) (h : (onElems L cs c e).Holds X (ideal C R) x y) :
    (onElems L cs c e).zeros.Forall (Lane.Holds X (ideal C R) x y) := zeros rfl (fun k pos hm => by
  simp only [onElems, List.map_map, List.mem_map, Function.comp, Arg.elem.injEq] at hm
  obtain ⟨_, -, -, rfl⟩ := hm
  simpa using z k) h

omit rt in
theorem zero_limbs {L} (h : ∀ c, (cls c).most.length = L ∧ ∀ b ∈ (cls c).below, 0 < b) (c) : (limbFormat C.p cls place).rep c (.replicate L 0) 0 := by
  have w : ∀ (a : List ℕ) n, wsum a (.replicate n 0) = 0 := fun a n => List.sum_eq_zero fun e he => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
    rw [List.eq_of_mem_replicate (List.of_mem_zip hz).2]; rfl
  refine ⟨⟨by simp [(h c).1], fun e he => ?_, fun b hb => w _ _ ▸ (h c).2 b hb⟩, by rw [w]; simp⟩
  rw [List.eq_of_mem_replicate (List.of_mem_zip he).1]; exact Nat.zero_le _

omit rt in
theorem add521 {D x} {y : List W} (h : y = (List.range 9).map fun i => x.getD i 0 + x.getD (9 + i) 0) {a b : ℕ} (ab : a + b ≤ 7) (ha : a ≠ 0) (hb : b ≠ 0) :
    Lane.Holds format521 D x ((List.range 9).map (y.getD · 0)) (onElems 9 [a, b] (a + b) (.add (.var 0) (.var 1))) := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨⟨⟨f, u⟩, -⟩, _ | ⟨⟨⟨g, v⟩, -⟩, ⟨⟩⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  have s : ∀ a b : W, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := fun a b h => by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  subst h
  simp only [Out.Holds, Expr.value, format521, limbFormat, List.getD_cons_zero, List.getD_cons_succ, ← u, ← v, ← Nat.cast_add]
  simp only [Class.Fits, class521, if_neg ha, if_neg hb, if_neg (show a + b ≠ 0 by omega), wsum, words, List.range, List.range.loop, List.range', List.map, List.replicate, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceMul] at f g ⊢
  rw [s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega)]
  exact ⟨⟨rfl, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, nofun⟩, nofun⟩, congrArg Nat.cast (by ring)⟩

end NistP.Small.X86
