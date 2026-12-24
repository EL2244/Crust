import NistP.Small.A64.Parts
import NistP.Small.Check.A64Whole
import NistP.Arith.Sound
/-! # Lanes of the units on numbers -/
namespace NistP.Small.A64
variable [Routines]
open Isa NistP.Arith NistP.SmallBase.Trace NistP.Small.Inv Isa.Sym
variable {F : Calls} {C : Curve} {R : C.S} {X : Format C.p}

abbrev Gives (F : Calls) (t : List Fn) : Prop := ∀ (i : ℕ) f, t[i]? = some f → ∀ x, F.fn i x = f.eval F x

theorem means_of {q} {X : Format q} {D k l} {f g : List W → List W} (e : ∀ x, f x = g x) (h : ∀ x, l.Forall (Lane.Holds X D x ((List.range k).map ((g x).getD · 0)))) : Means X D f k l :=
  fun x L hL => e x ▸ List.forall_iff_forall_mem.1 (h x) L hL

theorem cert {spec f c fin} (h : Arith.check spec [] f c fin = true) : spec.Holds (f.eval F) (f.Pre F) := check_sound F spec [] f c fin (by simp) h

theorem wsum_short : ∀ (l : List W) (k s : ℕ), number l < 2 ^ (64 * k) → wsum ((List.range' s k).map (64 * ·)) l = 2 ^ (64 * s) * number l
  | [], _, _, _ => by simp [wsum, number]
  | l, 0, _, h => by simp at h; simp [wsum, h]
  | w :: l, k + 1, s, h => by
    have := wsum_short l k (s + 1) (by rw [number, mul_add, pow_add, mul_one, mul_comm (2 ^ (64 * k))] at h; exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left ..).trans_lt h))
    simp only [wsum, List.range'_succ, List.map_cons, List.zip_cons_cons, List.sum_cons, number] at this ⊢
    rw [this]; ring

theorem short_holds {x pos b k} (hb : b ≤ 2 ^ (64 * k)) (h : number (words x pos) < b) : (Group.short pos b k).Holds x (number (words x pos)) := by
  have e : wsum ((List.range k).map (64 * ·)) (words x pos) = number (words x pos) := by simpa [List.range_eq_range'] using wsum_short _ k 0 (h.trans_le hb)
  exact ⟨⟨(number_holds h).1.1, (number_holds h).1.2.1, fun B hB => by cases hB; exact e.symm ▸ h⟩, e⟩

abbrev Reduces (m : ℕ) (f : List W → List W) : Prop := ∀ y, (f y).length = 9 ∧ (y.length = 9 → number y < 2 * m → number (f y) = number y % m)

theorem reduce_means {f m} (h : Reduces m f) (cut : ∀ x, f x = f (words x (List.range 9))) : Means X (ideal C R) f 9 (one "reduce" [.const m, .data 0 (nine 0)] 9) := by
  rintro x _ (_ | ⟨_, ⟨⟩⟩)
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [m] := h1
  have h2 : _ = [number (words x (List.range 9))] := h2
  simp only [List.map, h1, h2, ideal, asks] at pre
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, Cert.Inv.range_map_getD (h x).1,
    show words (f x) (List.range 9) = f x from Cert.Inv.range_map_getD (h x).1]
  rw [cut, (h _).2 (by simp [words]) pre]

theorem wmul_means {I O P g front a b k} {c : ℤ} (h : Refines C.n I O (Fn.eval F front) P g) (hg : ∀ a b, g [a, b] = [a * b]) (n : front.nIn = 18) (l : front.outs.length = 9)
    (ha : ∀ x, F.fn a x = front.eval F x) (red : Reduces C.n (F.fn b)) (hc : (c : C.S) = R) (h0 : R ≠ 0) (hk : C.n ≤ 2 ^ (64 * k))
    (i : linkIn I [.short (nine 0) C.n k, .short (nine 9) C.n k]) (o : linkOut O 9 c [.result (List.range 9) (some (2 * C.n))]) :
    Means X (ideal C R) (Fn.eval F ⟨18, [.app a (nodes 0 18) 9, .app b (nodes 18 9) 9], nodes 27 9⟩) 9 (one "mul" [.const C.n, .data 0 (nine 0), .data 0 (nine 9)] 9) := by
  haveI : NeZero C.n := ⟨C.n_prime.ne_zero⟩
  rintro x _ (_ | ⟨_, ⟨⟩⟩)
  have len (y) : (front.eval F y).length = 9 := by simp [Fn.eval, l]
  have e : Fn.eval F ⟨18, [.app a (nodes 0 18) 9, .app b (nodes 18 9) 9], nodes 27 9⟩ x = F.fn b (front.eval F x) := by
    rw [eval_cut, eval_cut front, n]
    obtain ⟨σ, s, e, r⟩ := opened (F := F) ⟨18, [.app a (nodes 0 18) 9, .app b (nodes 18 9) 9], nodes 27 9⟩ (words x (List.range 18)) rfl (by simp [words])
    simp only [Sat, Stmt.Sat, Stmt.width, nodes_eval] at s e r
    rw [r, e, ← ha, seg_of s.1 (ha _ ▸ len _), seg_of s.2.1 (red _).1]
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [C.n] := h1
  have h2 : _ = [number (words x (nine 0))] := h2
  have h3 : _ = [number (words x (nine 9))] := h3
  simp only [List.map, h1, h2, h3, ideal, asks] at pre
  obtain ⟨_, t, v⟩ := through1 h i o (.cons (short_holds hk pre.2.1) (.cons (short_holds hk pre.2.2) .nil))
  obtain ⟨t1, t2⟩ := result_holds t
  rw [Cert.Inv.range_map_getD (len x), show words (front.eval F x) (List.range 9) = _ from Cert.Inv.range_map_getD (len x)] at t1
  simp only [List.map, hg, List.cons.injEq, and_true, hc] at v
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, h3, e, Cert.Inv.range_map_getD (red _).1,
    show words (F.fn b (front.eval F x)) (List.range 9) = _ from Cert.Inv.range_map_getD (red _).1]
  rw [(red _).2 (len x) (t1 ▸ t2 _ rfl), t1]
  exact congrArg ([·]) (val_of (Nat.mod_lt _ C.n_prime.pos) (by rw [ZMod.natCast_mod, eq_div_iff h0, mul_comm]; exact v)).symm

theorem borrow_bit (a b c : W) : Op.eval (.borrow 64) a b c = 0 ∨ Op.eval (.borrow 64) a b c = 1 := by
  simp only [Op.eval, W.ofBool]; split <;> simp

set_option hygiene false in
/-- CHECK: borrows in the nodes b, the or of the words in node z. -/
macro "checks " f:ident : tactic => `(tactic| (
  rintro x _ (_ | ⟨_, ⟨⟩⟩)
  have s := Fn.nodes_sat F $f x (by decide)
  have i := Fn.nodes_in F $f x
  refine check_lane (f := Fn.eval F $f) (z := Fn.nodes F.fn $f x 23) rfl ?_ ?_ <;>
    simp only [Fn.eval, words, List.range', List.map, Nat.reduceAdd, ← i 0 (by decide), ← i 1 (by decide), ← i 2 (by decide), ← i 3 (by decide), ← i 4 (by decide),
      ← i 5 (by decide), ← i 6 (by decide), ← i 7 (by decide), ← i 8 (by decide), ← i 9 (by decide)] <;>
    generalize Fn.nodes F.fn $f x = σ at s ⊢ <;>
    simp only [$f:ident, Sat, Stmt.Sat, Stmt.width, evC, evN, Nat.reduceAdd, plain_ops, eqz_eq, ltu_eq, mux_eq, List.map, List.getD_cons_zero] at s ⊢
  · obtain ⟨h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, -⟩ := s
    rw [h23, h22, h21, h20, h19, h18, h17, h16]
    simp only [List.forall_mem_cons, BitVec.or_eq_zero_iff, BitVec.ofNat_eq_ofNat, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    constructor <;> (intro h; simp only [h, and_self])
  · simp only [borrows, BitVec.ofNat_eq_ofNat]
    obtain ⟨h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, -⟩ := s
    have b : σ 26 = 0 ∨ σ 26 = 1 := h26 ▸ borrow_bit ..
    rw [← h10, ← h11, ← h12, ← h13, ← h14, ← h15, ← h24, ← h25, ← h26, h30, h29, h28, h27]
    generalize σ 23 = z at *
    rcases b with b | b <;> rw [b] <;> by_cases c : z = 0#64 <;> simp [c] <;> exact BitVec.and_allOnes.symm))

macro "by_steps " s:ident : tactic => `(tactic| (intros; obtain ⟨_, e, h⟩ := $s ..; rw [h, e]; try simp [Expr.value, sq]))

macro "binary% " s:ident : term => `(fun _ _ => (let ⟨_, e, h⟩ := $s _ _; e ▸ h))

end NistP.Small.A64
