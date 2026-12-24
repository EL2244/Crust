import NistP.Small.Text.Veil
import NistP.Kernel.All
import NistP.Small.Text.Parts
import NistP.Small.Judge
import NistP.Small.Main
import NistP.SmallBase.Words.Spec
/-! # Lanes of the units of the portable machine -/
namespace NistP.Small.Text
variable [rt : Routines]
open Isa NistP.Word Isa.Word NistP.Arith NistP.Edge NistP.Edge.Sym
open NistP.SmallBase.Words (Acts ActsOn)
open NistP.SmallBase.Words.Modulus (Gives mulFn idFn)
set_option exponentiation.threshold 700
variable {F : Calls} {C : Curve} {R : C.S} {X : Format C.p} {x : List W}

abbrev r9 := List.range 9
abbrev number9 : Out := .data 0 r9 0
def fixedAt (pos : ℕ) (l : List ℕ) : List (ℕ × W) := l.zipIdx.map fun e => (pos + e.2, .ofNat 64 e.1)

omit rt in
theorem words_words (n) : words (words x (List.range n)) (List.range n) = words x (List.range n) := words_range fun _ h => List.mem_range.1 h

theorem tied {t f g fx name ins outs k} (ht : Inlines F t) (c : tie t f g fx = true)
    (h : Lane.Holds X (ideal C R) x ((List.range k).map ((g.eval F x).getD · 0)) ⟨name, ins, outs, []⟩) :
    Lane.Holds X (ideal C R) x ((List.range k).map ((f.eval F x).getD · 0)) ⟨name, ins, outs, fx⟩ := fun e => tie_sound ht c e ▸ h nofun

/-- As tieUnder, with what its searches find. -/
def Under (t : Sym.Trie Fn) (f g : Fn) (fx : List (ℕ × W)) : Prop :=
  ∃ h s body, sameFn t 40 f h = true ∧ unveils 0x5555555555555555 s h body = true ∧ tie t { h with body } g fx = true
omit rt in
theorem Under.of {t f g fx h s body} (_ : Isa.Kernel.Hint ((flatten t 40 f).getD default) h) (_ : Isa.Kernel.Hint (veiled 0x5555555555555555 h) s)
    (_ : Isa.Kernel.Hint (((unveil 0x5555555555555555 h).getD default).body) body) (a : sameFn t 40 f h = true) (b : unveils 0x5555555555555555 s h body = true)
    (c : tie t { h with body } g fx = true) : Under t f g fx := ⟨h, s, body, a, b, c⟩

theorem tiedUnder {t f g fx name ins outs k} (ht : Inlines F t) (c : Under t f g fx)
    (h : Lane.Holds X (ideal C R) x ((List.range k).map ((g.eval F x).getD · 0)) ⟨name, ins, outs, []⟩) :
    Lane.Holds X (ideal C R) x ((List.range k).map ((f.eval F x).getD · 0)) ⟨name, ins, outs, fx⟩ := by
  obtain ⟨_, _, _, a, b, c⟩ := c
  rw [sameFn_sound ht a x, ← unveils_sound b x]; exact tied ht c h

theorem check_means {f m} (l : ∀ y, (F.fn f y).length = 1) (h : ∀ ok a, a.length = 9 → F.fn f (ok :: a) = [if 0 < number a ∧ number a < m then ok else 0]) {n} (hn : 10 ≤ n) :
    Lane.Holds X (ideal C R) x ((List.range 1).map (((wide f 10 1 n).eval F x).getD · 0)) ⟨"check", [.data 0 [0], .data 0 (List.range' 1 9), .const m], [.data 0 [0] 0], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x [0])] := h1
  have h2 : _ = [number (words x (List.range' 1 9))] := h2
  have h3 : _ = [m] := h3
  rw [wide_eval hn l, show words x (List.range 10) = x.getD 0 0 :: words x (List.range' 1 9) from rfl, h _ _ (by simp [words])]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, h3, List.headD_cons]
  generalize number (words x (List.range' 1 9)) = a
  split <;> simp [words, number, *]

theorem one_means {f n name c} {v : ℕ → ℕ} (hn : 9 ≤ n) (ne : name ≠ "") (l : ∀ y, (F.fn f y).length = 1) (h : ∀ a, a.length = 9 → ((F.fn f a).getD 0 0).toNat = v (number a))
    (small : ∀ a, v a < 2 ^ 32) (front back : List ℕ) (g : ∀ a, gives C R name (front.map ([·]) ++ [a] :: back.map ([·])) = [[v a]]) :
    Lane.Holds X (ideal C R) x ((List.range 1).map (((wide f 9 1 n).eval F x).getD · 0)) ⟨name, front.map .const ++ .data 0 r9 :: back.map .const, [.data 0 [0] 0, .fields 0 [(32, 0)]], c⟩ := by
  have cs : ∀ (l : List ℕ) vs, List.Forall₂ (Arg.Holds X x) (l.map .const) vs → vs.map (·.2) = l.map ([·]) := fun l => by
    induction l with
    | nil => rintro _ ⟨⟩; rfl
    | cons a l ih => rintro _ (_ | ⟨h, t⟩); exact congrArg₂ _ h (ih _ t)
  refine Lane.named ne ?_
  intro vs hv _
  have e : vs.map (·.2) = front.map ([·]) ++ [number (words x r9)] :: back.map ([·]) := by
    have t := List.forall₂_take_append _ _ _ hv.flip
    have d := List.forall₂_drop_append _ _ _ hv.flip
    rw [← List.take_append_drop (front.map Arg.const).length vs, List.map_append, cs _ _ t.flip]
    generalize vs.drop _ = r at d
    cases d with | cons h t => exact congrArg _ (congrArg₂ _ h (cs _ _ t.flip))
  have k := h (words x r9) (by simp [words])
  rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> simp only [Out.Holds, Format.has, Fields, if_true, ideal, e, g, wide_eval hn l, List.getD_cons_zero, List.map]
  · rw [← k]; simp [words, number]
  · exact ⟨congrArg ([·]) ((Nat.mod_eq_of_lt (small _)).symm.trans (congrArg (· % 2 ^ 32) k.symm)), trivial⟩

theorem below_lane {g : Fn} (n : g.nIn = 18) (h : Subtracts (g.eval F)) :
    Lane.Holds X (ideal C R) x ((List.range 10).map ((g.eval F x).getD · 0)) ⟨"below", [.data 0 r9, .data 0 (List.range' 9 9)], [.data 0 [9] 0], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x r9)] := h1
  have h2 : _ = [number (words x (List.range' 9 9))] := h2
  obtain ⟨z, c, e, lz, r⟩ := h (words x r9) (words x (List.range' 9 9)) (by simp [words]) (by simp [words])
  rw [Inv.eval_cut, n, show words x (List.range 18) = words x r9 ++ words x (List.range' 9 9) from rfl, e]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2]
  have : words ((List.range 10).map ((z ++ [c]).getD · 0)) [9] = [c] := by simp [words, List.getElem?_append_right lz.le, lz]
  rw [this]
  rcases r with ⟨rfl, r⟩ | ⟨rfl, r, -⟩
  · rw [if_neg (by omega)]; rfl
  · rw [if_pos r]; rfl

theorem diff_lane {g : Fn} (n : g.nIn = 18) (h : Subtracts (g.eval F)) :
    Lane.Holds X (ideal C R) x ((List.range 10).map ((g.eval F x).getD · 0)) ⟨"sub", [.data 0 r9, .data 0 (List.range' 9 9)], [.data 0 r9 0], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x r9)] := h1
  have h2 : _ = [number (words x (List.range' 9 9))] := h2
  obtain ⟨z, c, e, lz, r⟩ := h (words x r9) (words x (List.range' 9 9)) (by simp [words]) (by simp [words])
  rw [Inv.eval_cut, n, show words x (List.range 18) = words x r9 ++ words x (List.range' 9 9) from rfl, e]
  show (gives C R "sub" [Prod.snd _, Prod.snd _]).getD 0 [] = [number (words _ r9)]
  rw [h1, h2]
  show [(_ + (2 ^ 576 - _)) % 2 ^ 576] = _
  have : words ((List.range 10).map ((z ++ [c]).getD · 0)) r9 = z := by
    match z, lz with | [_, _, _, _, _, _, _, _, _], _ => rfl
  rw [this]
  have lt := number_lt z
  have lt' := number_lt (words x (List.range' 9 9))
  rw [lz, show 64 * 9 = 576 from rfl] at lt
  rw [show 64 * (words x (List.range' 9 9)).length = 576 from rfl] at lt'
  generalize 2 ^ 576 = M at *
  refine congrArg ([·]) ?_
  rcases r with ⟨-, r⟩ | ⟨-, -, r⟩
  · rw [show _ + (M - _) = number z + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt lt]
  · rw [show _ + (M - _) = number z by omega, Nat.mod_eq_of_lt lt]

theorem low_lane {n} (hn : n = 8 ∨ n = 32) : Lane.Holds X (ideal C R) x ((List.range 1).map (((lowFn n).eval F x).getD · 0)) ⟨"id", [.bits 0 0 n], [.data 0 [0] 0], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h, ⟨⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h : _ = [_] := h
  rcases hn with rfl | rfl <;> simp [Out.Holds, Format.has, ideal, gives, h, words, number, lowFn, Fn.eval, Fn.nodes, Stmt.exec, Atom.eval, catEval, catNat, List.range, List.range.loop] <;> omega

theorem shift_lane {g : Fn} {k} (l : g.outs.length = 9) (h : givesAt g ((grid 9 64).map fun e => (e.1, e.2, bitOf r9 (64 * e.1 + e.2 + k))) = true) :
    Lane.Holds X (ideal C R) x (r9.map ((g.eval F x).getD · 0)) ⟨"shift", [.data 0 r9, .const k], [number9], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x r9)] := h1
  have h2 : _ = [k] := h2
  have ly : (g.eval F x).length = 9 := by simp [Fn.eval, l]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, Cert.Inv.range_map_getD ly, show words (g.eval F x) r9 = _ from Cert.Inv.range_map_getD ly]
  refine congrArg ([·]) (Nat.eq_of_testBit_eq fun i => ?_)
  rw [Nat.testBit_div_two_pow, number_val (g.eval F x), SmallBase.Bits.testBit_val]
  by_cases c : i < 576
  · rw [(givesAt_sound h x (i / 64, i % 64, _) (List.mem_map.2 ⟨_, mem_grid (by omega) (Nat.mod_lt _ (by decide)), rfl⟩)).2.2, bitOf_eval, Nat.div_add_mod]
  · have := number_lt (words x r9)
    rw [Nat.testBit_lt_two_pow (this.trans_le (Nat.pow_le_pow_right (by decide) (by simp [words]; omega))), List.getD_eq_default _ _ (by omega)]; simp

theorem table_lane {cls L k} (hk : k ≠ 0) (l : (cls 0).most.length = L) (lt : ∀ e < k, ∀ j < L, inFours L k e j < L * k) :
    Lane.Holds (limbFormat C.p cls (inFours L)) (ideal C R) x ((List.range (L * k)).map (((idFn (L * k)).eval F x).getD · 0))
      ⟨"table", (List.range k).map fun e => .elem 0 ((List.range L).map (inFours L k e)), [.data k (List.range (L * k)) 0], []⟩ := by
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  refine Lane.named (by decide) ?_
  rintro vs hv - _ (_ | ⟨_, ⟨⟩⟩)
  have len : vs.length = k := by simpa using hv.length_eq.symm
  have at' (i) (hi : i < vs.length) : Arg.Holds (limbFormat C.p cls (inFours L)) x (.elem 0 ((List.range L).map (inFours L k i))) vs[i] := by
    simpa using hv.get (i := i) (by simpa [len] using hi) hi
  have fl : (vs.map (·.2)).flatten = vs.map (·.1.val) := by
    rw [show vs.map (·.2) = vs.map fun v => [v.1.val] from List.map_congr_left fun v hv => by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact (at' i hi).2]
    clear at' hv len; induction vs <;> simp_all
  simp only [Out.Holds, Format.has, if_neg hk, ideal, gives, List.getD_cons_zero, fl, limbFormat, List.length_map, l]
  refine ⟨len.le, fun i hi => ?_⟩
  have e : words (words ((List.range (L * k)).map (((idFn (L * k)).eval F x).getD · 0)) (List.range (L * k))) ((List.range L).map (inFours L k i)) = words x ((List.range L).map (inFours L k i)) := by
    simp only [words, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have := lt i (len ▸ hi) j (List.mem_range.1 hj)
    simp [this, idFn, Fn.eval, Cert.Inv.nodesTo, Atom.eval, Fn.nodes_in F (⟨L * k, [], _⟩ : Fn) x _ this]
  rw [e]
  exact ⟨(at' i hi).1.1, by rw [(at' i hi).1.2]; simp [hi]⟩

theorem reduce_means {f m n} (hn : 9 ≤ n) (h : ∀ y, (F.fn f y).length = 9 ∧ (y.length = 9 → number y < 2 * m → number (F.fn f y) = number y % m)) :
    Lane.Holds X (ideal C R) x (r9.map (((wide f 9 9 n).eval F x).getD · 0)) ⟨"reduce", [.const m, .data 0 r9], [number9], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [m] := h1
  have h2 : _ = [number (words x r9)] := h2
  simp only [List.map, h1, h2, ideal, asks] at pre
  rw [wide_eval hn fun y => (h y).1, Cert.Inv.range_map_getD (h _).1]
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2]
  rw [show words (F.fn f _) r9 = _ from Cert.Inv.range_map_getD (h _).1, (h _).2 (by simp [words]) pre]

theorem inverse_means {f m n} (hn : 9 ≤ n) (l : ∀ y, (F.fn f y).length = 9)
    (h : ∀ x, x.length = 9 → number x < m → number (F.fn f x) = if m = C.n then (R / 2 / (number x : C.S)).val else ((number x : C.F)⁻¹).val) :
    Lane.Holds X (ideal C R) x (r9.map (((wide f 9 9 n).eval F x).getD · 0)) ⟨"inverse", [.const m, .data 0 r9], [number9], []⟩ := by
  rw [wide_eval hn l]
  exact Inv.inverse_lane (f := fun x => F.fn f (words x r9)) (fun _ => l _) (fun x => by rw [words_words])
    (fun x lx hx => by rw [show words x r9 = x from Cert.Inv.range_map_getD lx]; exact h x lx hx) x

omit rt in
theorem number_take : ∀ (w : ℕ) (l : List W), number l < 2 ^ (64 * w) → number (l.take w) = number l
  | 0, l, h => by simp [number] at *; omega
  | _, [], _ => by simp
  | w + 1, a :: l, h => by
    rw [number, mul_add, pow_add] at h
    rw [List.take_succ_cons, number, number, number_take w l (by rw [mul_one, mul_comm (2 ^ (64 * w))] at h; exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left ..).trans_lt h))]

theorem wmul_means {I O P g fr rd f w n} {c : ℤ} (h : Refines C.n I O (F.fn fr) P g) (hg : ∀ a b, g [a, b] = [a * b]) (hc : (c : C.S) = R) (h0 : R ≠ 0) (hw : w ≤ 9) (top : C.n ≤ 2 ^ (64 * w))
    (i : linkIn I [.number (List.range w) C.n, .number (List.range' 9 w) C.n]) (o : linkOut O 9 c [.result r9 (some (2 * C.n))]) (lf : ∀ y, (F.fn fr y).length = 9)
    (hr : ∀ y, (F.fn rd y).length = 9 ∧ (y.length = 9 → number y < 2 * C.n → number (F.fn rd y) = number y % C.n)) (hf : ∀ y, F.fn f y = (mulFn fr rd).eval F y) (hn : 18 ≤ n) :
    Lane.Holds X (ideal C R) x (r9.map (((wide f 18 9 n).eval F x).getD · 0)) ⟨"mul", [.const C.n, .data 0 r9, .data 0 (List.range' 9 9)], [number9], []⟩ := by
  haveI : NeZero C.n := ⟨C.n_prime.ne_zero⟩
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [C.n] := h1
  have h2 : _ = [number (words x r9)] := h2
  have h3 : _ = [number (words x (List.range' 9 9))] := h3
  simp only [List.map, h1, h2, h3, ideal, asks] at pre
  rw [wide_eval hn (fun y => by rw [hf]; simp [Fn.eval, mulFn, Cert.Inv.nodesTo]), hf,
    SmallBase.Words.Modulus.mul_eval (by simp [words]) (lf _) fun y => (hr y).1, Cert.Inv.range_map_getD (hr _).1]
  have cut (s : ℕ) (hs : s ≤ 9) (lt : number (words x (List.range' s 9)) < C.n) : number (words (words x (List.range 18)) (List.range' s w)) = number (words x (List.range' s 9)) := by
    rw [← number_take w _ (lt.trans_le top)]
    congr 1
    simp only [words, ← List.map_take, List.take_range'_of_length_ge hw]
    exact List.map_congr_left fun i hi => by have := List.mem_range'_1.1 hi; simp [show i < 18 by omega]
  have a := cut 0 (by omega) (by simpa [List.range_eq_range'] using pre.2.1)
  have b := cut 9 le_rfl pre.2.2
  simp only [← List.range_eq_range'] at a
  obtain ⟨_, t, e⟩ := through1 h i o (.cons (number_holds (a ▸ pre.2.1)) (.cons (number_holds (b ▸ pre.2.2)) .nil))
  obtain ⟨t1, t2⟩ := result_holds t
  rw [Cert.Inv.range_map_getD (lf _), show words (F.fn fr _) r9 = _ from Cert.Inv.range_map_getD (lf _)] at t1
  simp only [List.map, hg, List.cons.injEq, and_true, hc, a, b] at e
  simp only [Out.Holds, Format.has, if_true, List.map, ideal, gives, List.getD_cons_zero, h1, h2, h3]
  rw [show words (F.fn rd _) r9 = _ from Cert.Inv.range_map_getD (hr _).1, (hr _).2 (lf _) (t1 ▸ t2 _ rfl), t1]
  exact congrArg ([·]) (val_of (Nat.mod_lt _ C.n_prime.pos) (by rw [ZMod.natCast_mod, eq_div_iff h0, mul_comm]; exact e)).symm

omit rt in
theorem Refines.same {m I O f P g} (h : Refines m I O f P g) (n : I.elems.length = 1) (e : ∀ a, g [a] = [a]) : Refines m I O f P id := fun x hx => by
  obtain ⟨a, b, c⟩ := h x hx
  obtain ⟨v, ev⟩ := List.length_eq_one_iff.1 ((Side.length_res (m := m) I x).trans n)
  exact ⟨a, b, by rw [c, ev, e]; rfl⟩

theorem set384 {R} {y : List W} (h : y = words x (List.range 6)) :
    Lane.Holds (p := P384.p) format384 (ideal P384 R) x ((List.range 6).map (y.getD · 0)) ⟨"set", [.data 0 r9], [.elem 0 (List.range 6) (.cast 0)], []⟩ := by
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨hv, ⟨⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have hv : _ = [number (words x r9)] := hv
  simp only [List.map, hv, ideal, asks] at pre
  have e : number (words x (List.range 6)) = number (words x r9) := number_take 6 (words x r9) (pre.trans (by decide +kernel))
  have w := wsum_words x (List.range 6)
  simp only [Out.Holds, Expr.value, List.map, hv, ideal, gives, List.getD_cons_zero, List.headD_cons]
  rw [show words ((List.range 6).map (y.getD · 0)) (List.range 6) = words x (List.range 6) by rw [h]; exact (words_range fun _ h => List.mem_range.1 h).trans (words_words 6)]
  refine ⟨⟨by simp [words, class384], fun z hz => ?_, fun B hB => ?_⟩, congrArg Nat.cast (w.trans e)⟩
  · rw [List.eq_of_mem_replicate (List.of_mem_zip hz).2]; exact Nat.le_sub_one_of_lt z.1.isLt
  · cases hB; exact (w.trans e).trans_lt pre

omit rt in
theorem add521 {D} {y : List W} (h : y = (List.range 9).map fun i => x.getD i 0 + x.getD (9 + i) 0) {a b : ℕ} (ab : a + b ≤ 7) (ha : a ≠ 0) (hb : b ≠ 0) :
    Lane.Holds format521 D x (r9.map (y.getD · 0)) ⟨"", [.elem a r9, .elem b (List.range' 9 9)], [.elem (a + b) r9 (.add (.var 0) (.var 1))], []⟩ := by
  refine Lane.plain ?_
  rintro _ (_ | ⟨⟨⟨f, u⟩, -⟩, _ | ⟨⟨⟨g, v⟩, -⟩, ⟨⟩⟩⟩) _ (_ | ⟨_, ⟨⟩⟩)
  have s : ∀ a b : W, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := fun a b h => by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  subst h
  simp only [Out.Holds, Expr.value, format521, limbFormat, List.getD_cons_zero, List.getD_cons_succ, ← u, ← v, ← Nat.cast_add]
  simp only [Class.Fits, class521, if_neg ha, if_neg hb, if_neg (show a + b ≠ 0 by omega), wsum, words, List.range, List.range.loop, List.range', List.map, List.replicate, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.sum_cons, List.sum_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd] at f g ⊢
  rw [s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega), s _ _ (by omega)]
  exact ⟨⟨rfl, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, nofun⟩, nofun⟩, congrArg Nat.cast (by ring)⟩

end NistP.Small.Text
