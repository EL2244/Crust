import NistP.Small.Check.Judge
import NistP.Small.Plan
import NistP.Small.Words.Bridge
import NistP.SmallBase.Words.BitsSound
import NistP.SmallBase.Math.Digits
import NistP.SmallBase.Asm.Look
/-! # The judges are sound -/
namespace NistP.Small
variable [rt : Routines]
open Isa Isa.Sym NistP.Word NistP.SmallBase NistP.SmallBase.Bits
open NistP.SmallBase.Words (val)
variable {F : Calls}

omit rt in
theorem givesAt_sound {f want} (h : givesAt f want = true) (x : List W) : ∀ w ∈ want, w.1 < f.outs.length ∧ w.2.1 < 64 ∧
    ((f.eval F x).getD w.1 0).getLsbD w.2.1 = w.2.2.eval (val 64 x) := by
  simp only [givesAt, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  intro w hw
  obtain ⟨⟨hj, hi⟩, e⟩ := h.2 w hw
  refine ⟨hj, hi, ?_⟩
  have E := body_env (u := val 64 x) f.body ((List.range f.nIn).map fun k => make fun i => some (var (64 * k + i))).toArray (fun k => ?_)
    (by simpa using f.nodes_sat F x h.1)
  · rw [holds_atom E _ _ hi _ e]
    simp [Fn.eval, hj]
  · by_cases hk : k < f.nIn
    · have : Holds (val 64 x) (make fun i => some (var (64 * k + i))) (f.nodes F.fn x k) := holds_make fun i hi => by
        rw [is_some, eval_var, testBit_val, f.nodes_in F x k hk, show (64 * k + i) / 64 = k by omega, show (64 * k + i) % 64 = i by omega]
      simpa [hk] using this
    · simpa [hk] using holds_nil

omit rt in
theorem number_val : ∀ l : List W, number l = val 64 l
  | [] => rfl
  | _ :: r => by rw [number, val, number_val r]

omit rt in
theorem bitOf_eval (x : List W) (pos : List ℕ) (k : ℕ) : (bitOf pos k).eval (val 64 x) = (number (words x pos)).testBit k := by
  rw [number_val, testBit_val, bitOf]
  split
  · rename_i h
    rw [eval_var, testBit_val, show (64 * pos.getD (k / 64) 0 + k % 64) / 64 = pos.getD (k / 64) 0 by omega,
      show (64 * pos.getD (k / 64) 0 + k % 64) % 64 = k % 64 by omega]
    simp [words, h]
  · rename_i h
    rw [eval_const]; simp [words, List.getD_eq_getElem?_getD, Nat.not_lt.1 h]

omit rt in
theorem mem_grid {a b i j : ℕ} (hi : i < a) (hj : j < b) : (i, j) ∈ grid a b := by simp [grid, hi, hj]

omit rt in
theorem fields_of {width : ℕ} {r : ℕ → List ℕ} {v : ℕ → ℕ} : ∀ (count first w : ℕ), (∀ j < count, r (first + j) = [v (first + j)] ∧ ∀ i,
    (v (first + j)).testBit i = (decide (i < width) && w.testBit (width * j + i))) → Fields w (((List.range' first count).map (width, ·)).map fun f => (f.1, r f.2))
  | 0, _, _, _ => trivial
  | count + 1, first, w, h => by
    refine ⟨(h 0 (by omega)).1.trans (congrArg ([·]) (Nat.eq_of_testBit_eq fun i => ?_)), fields_of (v := v) count (first + 1) _ fun j hj => ?_⟩
    · rw [(h 0 (by omega)).2, Nat.testBit_mod_two_pow]; simp
    · have := h (j + 1) (by omega)
      rw [show first + 1 + j = first + (j + 1) by omega]
      refine ⟨this.1, fun i => ?_⟩
      rw [this.2, Nat.testBit_div_two_pow, mul_add, mul_one]; congr 2; dsimp only; omega

omit rt in
theorem givesFields_sound {q} {X : Format q} {f width n l want} (h : givesFields f width n l want = true) (x : List W) {vs} {r : ℕ → List ℕ} {v : ℕ → ℕ}
    (hv : ∀ j < n, r j = [v j] ∧ ∀ i, (v j).testBit i = (decide (i < width) && (want j i).eval (val 64 x))) :
    ∀ o ∈ packed width l, o.Holds X ((List.range f.outs.length).map ((f.eval F x).getD · 0)) vs r := by
  simp only [givesFields, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  intro o ho
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
  refine fields_of (v := v) _ _ _ fun j hj => ⟨(hv _ (by have := h.1 e he; omega)).1, fun i => ?_⟩
  rw [(hv _ (by have := h.1 e he; omega)).2]
  by_cases hi : i < width
  · have := givesAt_sound (F := F) h.2 x _ (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨_, mem_grid hj hi, rfl⟩⟩)
    rw [getD_range this.1, ← this.2.2]; rfl
  · simp [hi]

omit rt in
theorem fix_sound {f g : Fn} {i len v lo} (h : fix f i len v lo = some g) (hl : len ≤ 64) {x : List W}
    (hx : (x.getD i 0).toNat >>> lo % 2 ^ len = v) : g.eval F x = f.eval F x := by
  have fx := fixBits_val x [⟨i, lo, len⟩] (idArgs f.nIn) (by simpa using hl) fun i l e => by
    simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, rfl⟩ := e
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    simp [Word.Arg.val, catEval_whole, Atom.eval]
  rw [show catNat (x.getD · 0) ([(⟨i, lo, len⟩ : Word.Bits)].map (·.slice)) = v by simpa [catNat, Word.Bits.slice, Atom.eval] using hx] at fx
  rw [normAt_sound (Inlines.nil F) h, fx, eval_idArgs]

omit rt in
theorem testBit_bytes (b : ℕ → ℕ) (hb : ∀ i, b i < 256) : ∀ (n k : ℕ), (((List.range n).map b).foldl (256 * · + ·) 0).testBit k =
    (decide (k / 8 < n) && (b (n - 1 - k / 8)).testBit (k % 8))
  | 0, k => by simp
  | n + 1, k => by
    rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons, List.foldl_nil, show 256 = 2 ^ 8 from rfl,
      Nat.testBit_two_pow_mul_add _ (hb n)]
    split
    · rw [show k / 8 = 0 by omega, show k % 8 = k by omega]; simp
    · have := testBit_bytes b hb n (k - 8)
      rw [show 256 = 2 ^ 8 from rfl] at this
      rw [this, show (k - 8) % 8 = k % 8 by omega, show n - 1 - (k - 8) / 8 = n + 1 - 1 - k / 8 by omega]
      congr 1; simp; omega

omit rt in
theorem testBit_digitAt (x : List W) (u : List ℕ) (c lo top j i : ℕ) (h : top - lo < 15) :
    (digitAt c lo top (number (words x u)) j).testBit i = (decide (i < 15) && (digitForm u c lo top j i).eval (val 64 x)) := by
  simp only [digitAt, digitForm, apply_ite (Bits.Form.eval _), eval_not, eval_xor, bitOf_eval, eval_const]
  generalize number (words x u) = N
  generalize top - lo = t at *
  have lt := (⟨c, 0, 0, 0, 0⟩ : Shape).index_lt N j t lo
  have bit := (⟨c, 0, 0, 0, 0⟩ : Shape).index_testBit N j t lo
  generalize N.testBit (c * top + j) = s
  cases i with
  | zero => rw [Nat.testBit_zero]; cases s <;> simp [Nat.add_mod]
  | succ i =>
    rw [Nat.testBit_succ, show ∀ a b, (if s then 2 * a else 2 * b + 1) / 2 = if s then a else b from fun a b => by split <;> omega]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have far : ¬i < t → ((⟨c, 0, 0, 0, 0⟩ : Shape).index N j lo t).testBit i = false := fun h =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega)))
    cases s
    · rw [if_neg (by simp), Nat.sub_sub, Nat.add_comm 1, Nat.testBit_two_pow_sub_succ lt]
      split
      · simp [*, show i + 1 < 15 by omega]
      · simp [*]
    · rw [if_pos rfl]
      split
      · simp [*, show i + 1 < 15 by omega]
      · simp [*]

omit rt in
theorem fields_marked {m b : ℕ} {r : ℕ → List ℕ} {v : ℕ → ℕ} (hb : b < 2) (hm : r m = [b]) : ∀ (count first w : ℕ), (∀ j < count, r (first + j) = [v (first + j)] ∧ v (first + j) < 2 ^ 15) →
    Fields w (((List.range' first count).map (16, ·)).map fun f => (f.1, [v f.2 + 2 ^ 15 * b])) →
    Fields w (((List.range' first count).flatMap fun j => [(15, j), (1, m)]).map fun f => (f.1, r f.2))
  | 0, _, _, _, _ => trivial
  | count + 1, first, w, h, k => by
    have a : v first + 2 ^ 15 * b = w % 2 ^ 16 := List.singleton_inj.1 k.1
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    refine ⟨h0.1.trans (congrArg ([·]) (by dsimp only; omega)), hm.trans (congrArg ([·]) (by dsimp only; omega)), ?_⟩
    rw [Nat.div_div_eq_div_mul]
    exact fields_marked hb hm count (first + 1) _ (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) (by omega)) k.2

omit rt in
theorem sameBut_sound {kb} {f g : Fn} {k i lo len v} (e : sameBut (SEnv.setAll .nil 0 k (nodesFrom 0 k)) kb f g k i (withBits i lo len v) = true) (hf : f.nIn = k) (hg : g.nIn = k)
    (w : wfBody f.nIn f.body = true) (lt : i < k) (le : len ≤ 64) {x : List W} (hd : (x.getD i 0).toNat / 2 ^ lo % 2 ^ len = v) : f.eval F x = g.eval F x := by
  have val : Word.Arg.val x (withBits i lo len v) = x.getD i 0 := by
    have fx := fixBits_val x [⟨i, lo, len⟩] (idArgs (i + 1)) (by simpa using le) fun i l e => by
      simp only [idArgs, List.getElem?_map, Option.map_eq_some_iff] at e
      obtain ⟨a, ha, rfl⟩ := e
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 ha
      simp [Word.Arg.val, catEval_whole, Atom.eval]
    rw [show catNat (x.getD · 0) ([(⟨i, lo, len⟩ : Word.Bits)].map (·.slice)) = v by simpa [catNat, Word.Bits.slice, Atom.eval, Nat.shiftRight_eq_div_pow] using hd] at fx
    simpa [fixBits, idArgs, withBits, Word.Arg.val, catEval_whole, Atom.eval] using congrArg (·[i]?) fx
  unfold sameBut at e
  dsimp only at e
  split at e
  · cases e
  rename_i u b1 h1
  split at e
  · cases e
  rename_i y b h2
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  generalize he : Sym.Trie.set _ i _ = env at h1 h2
  obtain ⟨l1, s1⟩ := symBody_sound (kb := kb) (keepCall_ok (total F)) f.body [] k env (Bld.init k)
  obtain ⟨l2, s2⟩ := symBody_sound (kb := kb) (keepCall_ok (total F)) g.body [] k env (symBody kb keepCall f.body [] k env (Bld.init k)).2
  have l3 := (toAtoms_sound h1).1
  have l4 := (toAtoms_sound h2).1
  have hb := finish_holds (F := F) e.1.1.1 [] x
  rw [show b.base = k from l4.1.trans (l3.1.trans (l2.1.trans l1.1))] at hb
  have rel (h : Fn) (n : h.nIn = k) : SEnv.Rel (Fn.nodes F.fn ⟨k, b.body, []⟩ x) env (h.nodes F.fn x) := by
    refine he ▸ SEnv.Rel.set (SEnv.Rel.setAll _ _ _ _ (fun i v h => by simp at h) fun j v hj q => ?_) ?_
    · rw [(nodesFrom_get _ _ _ _ q).1, Nat.zero_add, h.nodes_in F x j (n ▸ hj)]; exact (Fn.nodes_in F ⟨k, b.body, []⟩ x j hj).symm
    · rw [h.nodes_in F x i (n ▸ lt), ← val]
      exact args_vals (F := F) (k := k) (body := b.body) (outs := []) (args := [withBits i lo len v]) (by simpa using e.1.1.2) x 0 _ rfl
  have h3 := hb.mono l4
  have a1 := toAtoms_vals h1 h3 (by simp) (Vals.map (s1 _ _ ((h3.mono l3).mono l2) (rel f hf) (hf ▸ f.nodes_sat (total F) x w)) f.outs)
  have a2 := toAtoms_vals h2 hb (by simp) (Vals.map (s2 _ _ (h3.mono l3) (rel g hg) (hg ▸ g.nodes_sat (total F) x (hg.symm ▸ e.1.2))) g.outs)
  exact a1.symm.trans (e.2 ▸ a2)

omit rt in
theorem Seek.ok_sound {T : Scans} {f : Fn} {s : Seek} (h : s.ok T f = true) (x : List W) {d} (hd : (x.getD s.digit 0).toNat / 2 ^ s.lo % 2 ^ s.wide = d)
    (lt : d / 2 < s.size) : words ((List.range f.outs.length).map ((f.eval F x).getD · 0)) (List.range' s.out T.limbs) =
      if s.bias.isSome ∧ d % 2 = 1 then List.zipWith (· - ·) T.bias (words x (s.entry T (d / 2))) else words x (s.entry T (d / 2)) := by
  simp only [Seek.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, ht⟩, dg⟩, pos⟩, -⟩, -⟩, hb⟩, lb⟩, h1⟩ := h
  obtain ⟨kb, -, h1⟩ := List.any_eq_true.1 h1
  split at h1
  case h_2 => cases h1
  rename_i g e
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  have s1 := sameBut_sound (F := F) (allBelow_spec h1.2 d (by omega)) h1.1.1.1 (by unfold Seek.plainFn; split <;> rfl) h1.1.2 dg h1.1.1.2 hd
  rw [show g.eval F x = _ from by cases kb; exacts [flatten_sound (Inlines.nil F) e x, flattenBytes_sound e x], pick_eval] at s1
  rw [words_range fun i hi => by simp at hi; omega, words, s1]
  have en : ∀ i ∈ s.entry T (d / 2), i < f.nIn := fun i hi => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    rw [List.getD_eq_getElem?_getD]
    cases c : s.table[T.place s.size (d / 2) j]? with
    | none => exact pos
    | some v => exact ht v (List.mem_of_getElem? c)
  have le : (s.entry T (d / 2)).length = T.limbs := by simp [Seek.entry]
  unfold Seek.plainFn
  split
  · rename_i b hc hd
    obtain rfl : b = T.bias := by simpa [hc] using hb
    replace lb : T.bias.length = T.limbs := by simpa [hc] using lb
    rw [if_pos ⟨by simp [hc], hd⟩]
    generalize s.entry T (d / 2) = E at *
    let g : ℕ → Stmt := fun k => .op .sub (.c (T.bias.getD k 0)) (.n (E.getD k 0)) (.c 0)
    have eb : ((T.bias.zip E).map fun x => Stmt.op .sub (.c x.1) (.n x.2) (.c 0)) = (List.range T.limbs).map g :=
      List.ext_getElem (by simp [lb, le]) fun k a b => by simp at a; simp [g, a.1, a.2]
    rw [eb]
    let h : Fn := ⟨f.nIn, (List.range T.limbs).map g, (List.range T.limbs).map fun k => .n (f.nIn + k)⟩
    have em (k) (hk : k < T.limbs) : E.getD k 0 < f.nIn := en _ (by simp [le, hk])
    refine List.ext_getElem (by simp [Fn.eval, words, lb, le]) fun k a b => ?_
    have hk : k < T.limbs := by simpa [Fn.eval] using a
    have := Asm.ops_sat g (fun _ => rfl) _ _ (h.nodes_sat F x (Asm.ops_wf g f.nIn _ _ le_rfl fun k hk => by
      simpa [g, Stmt.atoms, Atom.lt] using em k (List.mem_range.1 hk))) k (by simpa using hk)
    simp only [List.getElem_range, g, Stmt.Sat, Atom.eval, Op.eval] at this
    rw [h.nodes_in F x _ (em k hk)] at this
    simpa [Fn.eval, words, Atom.eval, lb, le, hk] using this
  · rename_i no
    rw [if_neg fun c => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 c.1
      exact no b hb c.2]
    simp only [Fn.eval, List.map_map, words]
    exact List.map_congr_left fun i hi => Fn.nodes_in F ⟨f.nIn, [], _⟩ x _ (en i hi)

omit rt in
section
variable {q} (vs : List (ZMod q × List ℕ)) (r : ℕ → List ℕ)
def summed (l : List (ℤ × Expr)) : ZMod q := (l.map fun x => (x.1 : ZMod q) * x.2.value vs r).sum
theorem summed_add (x) : ∀ l, summed vs r (addTerm x l) = x.1 * x.2.value vs r + summed vs r l
  | [] => by simp [addTerm, summed]
  | y :: l => by
    have := summed_add x l
    unfold addTerm; split <;> simp_all [summed] <;> ring
theorem summed_terms (c : ℤ) (a : Expr) (l) : summed vs r (a.terms c l) = c * a.value vs r + summed vs r l := by
  fun_induction Expr.terms c a l <;> simp_all [summed_add, Expr.value] <;> ring
theorem summed_sum (a : Expr) : summed vs r a.sum = a.value vs r := by
  have : ∀ l : List (ℤ × Expr), summed vs r (l.filter (·.1 ≠ 0)) = summed vs r l := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => by_cases h : x.1 = 0 <;> simp_all [summed]
  rw [Expr.sum, this, summed_terms]; simp [summed]
theorem spread_value {a b e : Expr} (h : a.spread b = some e) : e.value vs r = a.value vs r * b.value vs r := by
  unfold Expr.spread at h
  split at h <;> [skip; cases h]
  rename_i t k
  have := summed_sum vs r (.add a b)
  rw [k] at this
  split at h <;> cases h
  simp only [summed, Expr.value, List.map, List.sum_cons, List.sum_nil, Int.cast_one] at this ⊢
  linear_combination a.value vs r * this
theorem regroup_value (a : Expr) : a.regroup.value vs r = a.value vs r := by
  induction a with
  | mul a b ha hb =>
    simp only [Expr.regroup, Expr.value, ← ha, ← hb]
    cases h : a.regroup.spread b.regroup with
    | some e => exact spread_value vs r h
    | none => cases k : b.regroup.spread a.regroup with
      | some e => exact (spread_value vs r k).trans (mul_comm ..)
      | none => rfl
  | _ => simp_all [Expr.regroup, Expr.value]
end

theorem Lane.regroup_holds {q} {X : Format q} {D} {x y : List W} {L : Lane} (h : L.Holds X D x y) : L.regroup.Holds X D x y := fun fx vs hv pre o ho => by
  obtain ⟨o, m, rfl⟩ := List.mem_map.1 ho
  have := h fx vs hv pre o m
  cases o <;> first | exact this | (rw [Out.Holds, regroup_value]; exact this)

theorem Lane.zeroed_at {q} {X : Format q} {D} {x y : List W} {L : Lane} (n : L.name = "") (i : ℕ) (z : ∀ c pos, L.ins[i]? = some (.elem c pos) → X.rep c (pos.map fun _ => 0) 0)
    (h : L.Holds X D x y) : (L.zeroed i).Holds X D x y := by
  unfold Lane.zeroed
  split
  case h_2 => exact h
  rename_i c pos e
  replace z := z _ _ e
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  intro fx vs hv ds _ o ho
  have len : vs.length = L.ins.length := by simpa using hv.length_eq.symm
  have w : words x pos = pos.map fun _ => 0 := List.map_congr_left fun k hk => fx (k, 0) (List.mem_append_left _ (List.mem_map_of_mem hk))
  have := h (fun a ha => fx a (List.mem_append_right _ ha)) (vs.set i (0, [(0 : ZMod q).val])) (List.forall₂_of_length_eq_of_get (by simp [len]) fun k a b => by
    have := hv.get (i := k) (by simpa using a) (by simpa using b)
    by_cases c : i = k
    · subst c
      simp only [List.get_eq_getElem, List.getElem_set_self, e]
      exact ⟨w ▸ z, rfl⟩
    · simpa [List.getElem_set_ne c] using this) (by simp [n])
  have v (r) : ∀ a : Expr, (a.zeroed i).value vs r = a.value (vs.set i (0, [(0 : ZMod q).val])) r := fun a => by
    induction a with
    | var j =>
      simp only [Expr.zeroed]
      split
      · subst_vars; simp [Expr.value, len, lt]
      · simp [Expr.value, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
    | _ => simp_all [Expr.zeroed, Expr.value]
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
  have := this a ha
  simp only [n, if_true, ds] at this ⊢
  cases a <;> first | exact this | (simp only [Out.Holds, v]; exact this)

omit rt in
theorem Lane.zeroed_holds {q} {X : Format q} {D} {x y : List W} {L : Lane} (n : L.name = "") (i : ℕ) (z : ∀ c pos, .elem c pos ∈ L.ins → X.rep c (pos.map fun _ => 0) 0)
    (h : L.Holds X D x y) : (L.zeroed i).Holds X D x y := Lane.zeroed_at n i (fun c pos e => z c pos (List.mem_of_getElem? e)) h

/-- What is asked of the classes of a field and of its bias. -/
def Scans.Fit (T : Scans) (p : ℕ) (cls : ℕ → Class) : Prop :=
  T.limbs = (cls 0).most.length ∧ (cls 0).le (cls T.plain) ∧ ((cls 0).le (cls T.signed) ∧ (cls T.signed).below = none ∧ wsum (cls 0).at' T.bias % p = 0 ∧
    ((cls 0).most.zip T.bias).all (fun e => e.1 ≤ e.2.toNat) ∧ (T.bias.zip (cls T.signed).most).all (fun e => e.1.toNat ≤ e.2) ∨ T.bias.length ≠ T.limbs)
instance {T : Scans} {p cls} : Decidable (T.Fit p cls) := by unfold Scans.Fit; infer_instance

omit rt in
theorem wsum_sub : ∀ (a : List ℕ) (b e : List W) (m : List ℕ), b.length = e.length → e.length = m.length → (∀ z ∈ e.zip m, z.1.toNat ≤ z.2) →
    (∀ z ∈ m.zip b, z.1 ≤ z.2.toNat) → wsum a (List.zipWith (· - ·) b e) + wsum a e = wsum a b ∧
      ∀ n : List ℕ, (∀ z ∈ b.zip n, z.1.toNat ≤ z.2) → ∀ z ∈ (List.zipWith (· - ·) b e).zip n, z.1.toNat ≤ z.2
  | _, [], [], _, _, _, _, _ => by simp [wsum]
  | a, u :: b, v :: e, k :: m, l1, l2, h1, h2 => by
    have r := fun a => wsum_sub a b e m (by simpa using l1) (by simpa using l2) (fun z hz => h1 z (.tail _ hz)) fun z hz => h2 z (.tail _ hz)
    have le : v.toNat ≤ u.toNat := (h1 _ (.head _)).trans (h2 _ (.head _))
    have s : (u - v).toNat = u.toNat - v.toNat := BitVec.toNat_sub_of_le le
    constructor
    · cases a with
      | nil => simp [wsum]
      | cons t a =>
        have := (r a).1
        simp only [wsum, List.zipWith_cons_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, s] at this ⊢
        rw [← this, Nat.mul_sub]; have := Nat.mul_le_mul_left (2 ^ t) le; omega
    · rintro (_ | ⟨c, n⟩) h z hz
      · simp at hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · have := h _ (.head _); simp only [s] at *; omega
        · exact (r []).2 n (fun z hz => h z (.tail _ hz)) z hz

variable {C : Curve} {R : C.S} {cls : ℕ → Class}

theorem Seek.lane_holds {T : Scans} (fit : T.Fit C.p cls) {f : Fn} {s : Seek} (h : s.ok T f = true) (x : List W) :
    (s.lane T).Holds (limbFormat C.p cls T.place) (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)) := by
  have ok := h
  simp only [Seek.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨-, ne⟩, pl⟩, -⟩, lb⟩, -⟩ := ok
  refine Lane.named (by split <;> decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  rename_i t dg
  have h2 : dg.2 = [_] := h2
  generalize hd : (x.getD s.digit 0).toNat / 2 ^ s.lo % 2 ^ s.wide = d at h2
  have lt : d / 2 < t.2.length := by simp only [List.map, h2] at pre; split at pre <;> exact pre
  simp only [Arg.Holds, Format.has, ne.ne', if_false] at h1
  have e := Seek.ok_sound (F := F) h x hd (lt.trans_le h1.1)
  have en := h1.2 _ lt
  have ee : words (words x s.table) ((List.range (cls 0).most.length).map (T.place s.size (d / 2))) = words x (s.entry T (d / 2)) := by
    simp only [words, Seek.entry, List.map_map, ← fit.1]
    refine List.map_congr_left fun j hj => ?_
    have := of_decide_eq_true (allBelow_spec (allBelow_spec pl _ (lt.trans_le h1.1)) j (List.mem_range.1 hj))
    simp [this]
  simp only [ee] at en
  simp only [Out.Holds, e, Expr.value, List.map, h2]
  generalize words x (s.entry T (d / 2)) = E at *
  have mono {c} (l : (cls 0).le (cls c)) := (limbFormat C.p cls T.place).rep_mono (c := 0) (c' := c) l en
  cases hb : s.bias.isSome
  · simpa [ideal, gives] using mono fit.2.1
  replace lb : T.bias.length = T.limbs := by simpa [hb] using lb
  obtain ⟨f1, f2, f3, f4, f5⟩ := fit.2.2.resolve_right (not_not.2 lb)
  haveI : NeZero C.p := ⟨C.p_prime.ne_zero⟩
  simp only [if_true, true_and, ideal, gives, List.getD_cons_zero, List.headD_cons, ZMod.natCast_zmod_val]
  split
  · simp only [List.all_eq_true, decide_eq_true_eq] at f4 f5
    have l0 := en.1.1
    obtain ⟨w1, w2⟩ := wsum_sub (cls 0).at' T.bias E (cls 0).most (by rw [lb, fit.1, l0]) l0 en.1.2.1 f4
    simp only [Class.le, Bool.and_eq_true, beq_iff_eq] at f1
    refine ⟨⟨by simp [lb, fit.1, l0, f1.1.1.2], w2 _ f5, by simp [f2]⟩, ?_⟩
    have z : (wsum (cls 0).at' T.bias : ZMod C.p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero f3)
    rw [← w1, Nat.cast_add, en.2] at z
    rw [← f1.1.1.1]; linear_combination z
  · simpa using mono f1

theorem load_lane {q} {X : Format q} {f : Fn} {b : List (ℕ × ℕ)} (h1 : f.outs.length = 9) (h2 : b.length ≤ 72) (h3 : ∀ e ∈ b, e.2 ≤ 56)
    (h : givesAt f ((grid 9 64).map fun x => (x.1, x.2, byteBit b (64 * x.1 + x.2))) = true) (x : List W) :
    Lane.Holds X (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0))
      { name := "load", ins := b.map fun e => .bits e.1 e.2 8, outs := [.data 0 (List.range 9) 0] } := by
  refine Lane.named (by decide) ?_
  rintro vs hv - _ (_ | ⟨_, ⟨⟩⟩)
  let B (i : ℕ) := (x.getD (b.getD i (0, 0)).1 0).toNat / 2 ^ (b.getD i (0, 0)).2 % 2 ^ 8
  have e : (vs.map (·.2)).flatten = (List.range b.length).map B := by
    have : vs.map (·.2) = ((List.range b.length).map B).map ([·]) := by
      refine List.ext_getElem (by simpa using hv.length_eq.symm) fun i a c => ?_
      have c : i < b.length := by simpa using c
      simpa [Arg.Holds, B, c] using List.Forall₂.get hv (i := i) (by simpa using c) (by simpa using a)
    rw [this]; generalize (List.range b.length).map B = l; induction l <;> simp [*]
  simp only [Out.Holds, Format.has, if_true, ideal, gives, List.getD_cons_zero, e, h1]
  refine congrArg ([·]) (Nat.eq_of_testBit_eq fun k => ?_)
  rw [testBit_bytes B (fun _ => Nat.mod_lt _ (by decide)), number_val, testBit_val]
  by_cases hk : k < 576
  · have := (givesAt_sound (F := F) h x _ (List.mem_map.2 ⟨_, mem_grid (show k / 64 < 9 by omega) (show k % 64 < 64 by omega), rfl⟩)).2.2
    simp only [Nat.div_add_mod] at this
    rw [words, getD_range (by omega), getD_range (by omega), this, byteBit]
    split
    · rename_i c
      have le : (b.getD (b.length - 1 - k / 8) (0, 0)).2 ≤ 56 := h3 _ (by simp [show b.length - 1 - k / 8 < b.length by omega])
      simp only [B, c, decide_true, Bool.true_and, eval_var, testBit_val, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      generalize b.getD _ _ = e at *
      rw [show (64 * e.1 + (e.2 + k % 8)) / 64 = e.1 by omega, show (64 * e.1 + (e.2 + k % 8)) % 64 = k % 8 + e.2 by omega, decide_eq_true (show k % 8 < 8 by omega)]; rfl
    · simp [*, eval_const]
  · rw [decide_eq_false (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [words]; omega)]; simp

theorem digit_outs {q} {X : Format q} {f : Fn} {n outs} {mark : Option Bool} {form : ℕ → ℕ → Bits.Form} {v : ℕ → ℕ} {x : List W} {vs}
    (c : givesFields f 16 n outs (fun j i => if i = 15 then Bits.const (mark.getD false) else form j i) = true) (bit : ∀ j i, (v j).testBit i = (decide (i < 15) && (form j i).eval (val 64 x))) :
    ∀ o ∈ mark.elim (marked n outs ++ packed 16 outs) fun b => marked (n + b.toNat) outs,
      Out.Holds X ((List.range f.outs.length).map ((f.eval F x).getD · 0)) vs (fun j => (((List.range n).map fun j => [v j]) ++ [[0], [1]]).getD j []) o := by
  have lt (j) : v j < 2 ^ 15 := Nat.lt_pow_two_of_testBit _ fun i hi => by rw [bit, decide_eq_false (by omega)]; rfl
  have all := givesFields_sound (F := F) (X := X) (vs := []) (r := fun j => [v j + 2 ^ 15 * (mark.getD false).toNat]) (v := fun j => v j + 2 ^ 15 * (mark.getD false).toNat) c x fun j _ => ⟨rfl, fun i => by
    rw [add_comm, Nat.testBit_two_pow_mul_add _ (lt j)]
    split
    · rw [bit, if_neg (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]
    · split
      · subst_vars; cases mark.getD false <;> simp [eval_const]
      · rw [decide_eq_false (by omega), Nat.testBit_lt_two_pow ((Bool.toNat_lt _).trans_le (Nat.le_self_pow (show i - 15 ≠ 0 by omega) 2))]; rfl⟩
  have in' : ∀ e ∈ outs, e.2.1 + e.2.2 ≤ n := by
    have := c; simp only [givesFields, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this; exact this.1
  have at' (j) (hj : j < n) : (((List.range n).map fun j => [v j]) ++ [[0], [1]]).getD j [] = [v j] := by simp [List.getElem?_append_left, hj]
  have split (b : Bool) (hb : mark.getD false = b) (vs) : ∀ o ∈ marked (n + b.toNat) outs, Out.Holds X ((List.range f.outs.length).map ((f.eval F x).getD · 0)) vs (fun j => (((List.range n).map fun j => [v j]) ++ [[0], [1]]).getD j []) o := fun o ho => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    exact fields_marked (v := v) (m := n + b.toNat) (r := fun j => (((List.range n).map fun j => [v j]) ++ [[0], [1]]).getD j []) (Bool.toNat_lt b) (by cases b <;> simp) _ _ _
      (fun j hj => ⟨at' _ (by have := in' e he; omega), lt _⟩) (hb ▸ all _ (List.mem_map_of_mem he))
  intro o ho
  cases mark with
  | none =>
    refine (List.mem_append.1 ho).elim (split false rfl vs o) fun ho => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ho
    have := all _ (List.mem_map_of_mem he)
    simp only [Out.Holds, List.map_map] at this ⊢
    convert this using 1
    exact List.map_congr_left fun j hj => by have := in' e he; simp at hj; simpa using at' j (by omega)
  | some b => exact split b rfl _ o ho

section chain
variable {q : ℕ} {X : Format q} {D : SmallBase.Trace.Ideal} {σ : ℕ → W} {vs : List (ZMod q × List ℕ)} {r : ℕ → List ℕ}

theorem Expr.value_subst (env : List Expr) : ∀ e : Expr, (e.subst env).value vs r = e.value (env.map fun a => (a.value vs r, [(a.value vs r).val])) r
  | .var i => by
    simp only [Expr.subst, Expr.value, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases env[i]? <;> simp [Expr.value]
  | .add a b | .sub a b | .mul a b => by simp only [Expr.subst, Expr.value, value_subst env a, value_subst env b]
  | .cast _ | .num _ => rfl

theorem mem_lookup {α β} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | (k, v) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact beq_iff_eq.1 ‹_› ▸ .head _
    · exact .tail _ (mem_lookup h)

def Linked.Good (X : Format q) (σ : ℕ → W) (vs : List (ZMod q × List ℕ)) (r : ℕ → List ℕ) (k : Linked) : Prop := ∀ a e, k.lookup a = some e → X.rep a.1 (a.2.map σ) (e.value vs r)

theorem Linked.args {k : Linked} (g : k.Good X σ vs r) {a : List ℕ} : ∀ {ins : List Arg} {env}, ins.all (·.below a.length) → ins.mapM (k.arg a) = some env →
    List.Forall₂ (Arg.Holds X (a.map σ)) ins (env.map fun e => (e.value vs r, [(e.value vs r).val]))
  | [], _, _, h => by cases h; exact .nil
  | A :: l, _, b, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨e, h1, env, h2, rfl⟩ := h
    simp only [List.all_cons, Bool.and_eq_true] at b
    refine .cons ?_ (args g b.2 h2)
    cases A <;> first | cases h1 | skip
    rename_i c pos
    refine ⟨?_, rfl⟩
    have := g _ _ h1
    rw [List.map_map] at this
    rwa [show words (a.map σ) pos = pos.map (σ ∘ fun i => a.getD i 0) from List.map_congr_left fun i hi => by have := of_decide_eq_true (List.all_eq_true.1 b.1 i hi); simp [this]]

theorem Linked.through_good {width : ℕ → ℕ} {base} (hb : ∀ i, Means X D (F.fn i) (width i) (base i)) : ∀ {n parts} {k k' : Linked}, (∀ x ∈ parts, x.width = width x.base) → Sat F σ n (wrapBody parts) →
    k.Good X σ vs ((D.fn "" []).getD · []) → through base n parts k = some k' → k'.Good X σ vs ((D.fn "" []).getD · [])
  | _, [], _, _, _, _, g, h => by cases h; exact g
  | n, x :: l, k, _, w, s, g, h => by
    unfold through at h
    split at h
    case h_2 => cases h
    rename_i ins c pos e _ eb
    split at h
    case isFalse => cases h
    rename_i cond
    obtain ⟨rfl, b⟩ := cond
    refine through_good hb (fun y hy => w y (.tail _ hy)) s.2 (fun a e' hl => ?_) h
    cases h1 : ins.mapM (k.arg x.args) <;> simp only [h1, Option.elim] at hl
    · exact g a e' hl
    rw [List.lookup_cons] at hl
    split at hl
    case h_2 => exact g a e' hl
    cases hl
    obtain rfl : a = _ := beq_iff_eq.1 ‹_›
    have := hb x.base (x.args.map σ) ⟨"", ins, [.elem c (List.range x.width) e], []⟩ (by rw [eb]; exact .head _) nofun _ (Linked.args g b h1) (by simp) _ (.head _)
    simp only [Out.Holds, if_true, ← w x (.head _), ← Expr.value_subst] at this
    have s := wrap_sat [] l x n s
    rwa [show words _ (List.range x.width) = (List.range' n x.width).map σ from by
      rw [List.range'_eq_map_range, List.map_map]
      exact List.map_congr_left fun j hj => by rw [getD_range (List.mem_range.1 hj), ← s j (List.mem_range.1 hj)]; simp] at this

theorem mem_mapM {α β} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], _, h => by cases h; nofun
  | a :: l, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, h1, r, h2, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨⟨a, .head _, h1⟩, fun c hc => let ⟨d, hd, e⟩ := mem_mapM h2 c hc; ⟨d, .tail _ hd, e⟩⟩
end chain

/-- STATUS: a function that a judge accepts means its lanes, given that the functions it calls mean theirs. -/
theorem Judge.test_core {width base} {T : Scans} {X : Format C.p} (j : Judge)
    (look : ∀ l, j = .look l → ∀ f (s : Seek) x, s.ok T f → (s.lane T).Holds X (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)))
    (hb : ∀ i, Means X (ideal C R) (F.fn i) (width i) (base i))
    (t : Trie Fn) (f : Fn) (r) (ht : Inlines F t) (h : j.test width base T t f = some r) : Judged X (ideal C R) F f r := by
  cases j <;> simp only [Judge.test] at h
  case nothing => cases h; exact ⟨fun _ _ => nofun, fun _ => rfl⟩
  case wrap => exact wrapTest_sound hb ht h
  case chain parts picks lanes =>
    split at h
    case isFalse => cases h
    rename_i c
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    obtain ⟨⟨⟨w, wf⟩, le⟩, same⟩ := c
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨fun x L hL => ?_, fun _ => rfl⟩
    obtain ⟨⟨ins, outs⟩, -, h⟩ := mem_mapM hl L hL
    unfold chainLane at h
    split at h
    case isFalse => cases h
    rename_i c
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at c
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
    obtain ⟨k, h1, o, h2, rfl⟩ := h
    refine Lane.plain fun vs hv a ha => ?_
    obtain ⟨b, hb', h3⟩ := mem_mapM h2 a ha
    obtain ⟨e, h4, rfl⟩ := Option.map_eq_some_iff.1 h3
    have := Linked.through_good (vs := vs) hb w ((chainFn f.nIn parts picks).nodes_sat F x wf) (fun a e hl => by
      obtain ⟨⟨b, i⟩, hm, z⟩ := List.mem_map.1 (mem_lookup hl)
      cases z
      obtain ⟨hi, eb⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)
      have := hv.get (i := i) (by simpa using hi) (by have := hv.length_eq; simp at this; omega)
      simp only [List.get_eq_getElem, List.getElem_map, eb, Arg.Holds] at this
      rw [List.map_congr_left fun i hi => Fn.nodes_in F (chainFn f.nIn parts picks) x i (c.1 b (List.mem_of_getElem eb) i hi)]
      have l := hv.length_eq
      simpa [Expr.value, words, show i < vs.length by simp at l; omega] using this.1) h1 _ _ h4
    rw [List.map_map] at this
    show X.rep b.1 (words _ b.2) _
    rw [show words _ b.2 = _ from List.map_congr_left fun j hj => ?_]
    · exact this
    have n := c.2 b hb' j hj
    have e := congrArg (·.getD j 0) (alike_sound (without_inlines ht) same x)
    simp only [pick_eval, getD_range n] at e
    rw [getD_range (by omega), e]
    simp [Fn.eval, chainFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem n, Atom.eval]
  case most parts =>
    split at h
    case isFalse => cases h
    rename_i le
    obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨fun x L hL fx vs hv pre o ho => ?_, fun _ => rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hL
    have := (wrapTest_sound hb ht e).1 x L h1 fx vs hv pre o ho
    have m := Out.holds_move (y := (List.range f.outs.length).map ((f.eval F x).getD · 0)) (k := 0) (List.all_eq_true.1 h2 o ho) (fun j hj => by
      rw [Nat.zero_add, getD_range (by omega), getD_range (by simpa [Fn.pick] using hj), pick_eval, getD_range hj]) this
    cases o <;> simpa [Out.move] using m
  all_goals (split at h <;> cases h; rename_i c; refine ⟨fun x L hL => ?_, fun _ => rfl⟩)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at c
    cases List.mem_singleton.1 hL
    exact load_lane c.1.1.1 c.1.1.2 c.1.2 c.2 x
  · rename_i ok a n outs
    simp only [Bool.and_eq_true, Option.any_eq_true] at c
    obtain ⟨⟨-, g0, e0, c0⟩, g1, e1, c1⟩ := c
    cases List.mem_singleton.1 hL
    refine Lane.named (by decide) ?_
    rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) pre
    have h1 : _ = [number (words x [ok])] := h1
    have h2 : _ = [number (words x a)] := h2
    have h3 : _ = [n] := h3
    simp only [words, List.map, number, mul_zero, add_zero] at h1
    simp only [List.map, h1, h2, h3, ideal, asks, gives, List.headD_cons] at pre ⊢
    have len {g : Fn} (e : g.eval F x = f.eval F x) : f.outs.length = g.outs.length := by simpa [Fn.eval] using (congrArg List.length e).symm
    rcases pre with z | z
    · have e := fix_sound (F := F) e0 le_rfl (x := x) (by rw [z]; rfl)
      rw [len e, ← e]
      exact givesFields_sound (v := fun _ => 0) c0 x fun j hj => ⟨by rw [z]; simp [hj], fun i => by simp [eval_const]⟩
    · have e := fix_sound (F := F) e1 le_rfl (x := x) (by rw [z]; rfl)
      rw [len e, ← e]
      refine givesFields_sound (v := fun j => number (words x a) / 256 ^ (n - 1 - j) % 256) c1 x fun j hj => ⟨by rw [z]; simp [hj, ones], fun i => ?_⟩
      rw [bitOf_eval, show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
  · rename_i u n lo top outs mark
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    cases List.mem_singleton.1 hL
    refine Lane.named (by decide) ?_
    rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ⟨⟩⟩⟩⟩⟩) -
    have h1 : _ = [n] := h1
    have h2 : _ = [lo] := h2
    have h3 : _ = [top] := h3
    have h4 : _ = [number (words x u)] := h4
    simp only [List.map, h1, h2, h3, h4, ideal, gives]
    exact digit_outs c.2 fun j i => testBit_digitAt x u n lo top j i c.1
  · rename_i u n outs
    cases List.mem_singleton.1 hL
    refine Lane.named (by decide) ?_
    rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) -
    have h1 : _ = [n] := h1
    have h2 : _ = [number (words x u)] := h2
    simp only [List.map, h1, h2, ideal, gives]
    exact digit_outs (mark := none) c fun j i => testBit_digitAt x u 1 (6 * j) (6 * j + 5) 0 i (by omega)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hL
    exact look _ rfl _ _ x (List.all_eq_true.1 c s hs)
  · rename_i d lo a neg k wide
    simp only [Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at c
    obtain ⟨⟨⟨⟨⟨wd, lt⟩, w⟩, has⟩, g0, e0, c0⟩, g1, e1, c1⟩ := c
    cases List.mem_singleton.1 hL
    refine Lane.named (by decide) ?_
    rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) - _ (_ | ⟨_, ⟨⟩⟩)
    rename_i dg v
    have h1 : dg.2 = [_] := h1
    have bit : (x.getD d 0).toNat >>> lo % 2 ^ 1 = (x.getD d 0).toNat / 2 ^ lo % 2 ^ wide % 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 wd.ne'), pow_one]
    simp only [Out.Holds, Expr.value, List.map, h1, ideal, gives, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons]
    have out {y : List W} (e : f.eval F x = y) (l : y.length = a.length) : words ((List.range f.outs.length).map ((f.eval F x).getD · 0)) (List.range a.length) = y := by
      have : f.outs.length = a.length := by simpa [Fn.eval, l] using congrArg List.length e
      rw [words_range fun i hi => this ▸ List.mem_range.1 hi, e, words, ← l]
      exact List.ext_getElem (by simp) fun i a b => by simp [b]
    split
    · rename_i odd
      have e := (fix_sound (F := F) e1 (by decide) (bit.trans odd)).symm.trans (sameFn_sound ht c1 x)
      have s := wrap_sat [] [] ⟨neg, a, a.length⟩ _ ((wrapFn f.nIn [⟨neg, a, a.length⟩]).nodes_sat F x (wrap_wf _ _ _ le_rfl fun z hz => by cases List.mem_singleton.1 hz; exact lt))
      have ar : a.map ((wrapFn f.nIn [⟨neg, a, a.length⟩]).nodes F.fn x) = words x a := List.map_congr_left fun i hi => Fn.nodes_in F _ x i (lt i hi)
      have wa : words (words x a) (List.range a.length) = words x a := List.ext_getElem (by simp [words]) fun i a b => by simp [words] at b ⊢; simp [b]
      have := hb neg (words x a) _ has nofun [v] (.cons ⟨wa.symm ▸ h2.1, h2.2⟩ .nil) (by simp) _ (.head _)
      rw [out e (by simp [Fn.eval, wrapFn])]
      simp only [Out.Holds, Expr.value, w, words_range fun i hi => List.mem_range.1 hi] at this
      rw [Nat.cast_pred C.p_prime.pos, ZMod.natCast_self]
      convert this using 1
      · simp only [Fn.eval, wrapFn, words, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact List.map_congr_left fun j hj => by
          have := s j (List.mem_range.1 hj)
          rw [ar] at this
          simpa [Atom.eval, wrapFn, words] using this
      · simp
    · have e := (fix_sound (F := F) e0 (by decide) (bit.trans (by omega))).symm.trans (sameFn_sound (Inlines.nil F) c0 x)
      rw [out (y := words x a) (e.trans (by
        simp only [Fn.eval, List.map_map, words]
        exact List.map_congr_left fun i hi => Fn.nodes_in F ⟨f.nIn, [], _⟩ x _ (lt i hi))) (by simp [words])]
      simpa using h2.1

theorem Judge.test_any {width base} {T : Scans} {X : Format C.p}
    (look : ∀ f (s : Seek) x, s.ok T f → (s.lane T).Holds X (ideal C R) x ((List.range f.outs.length).map ((f.eval F x).getD · 0)))
    (hb : ∀ i, Means X (ideal C R) (F.fn i) (width i) (base i))
    (j : Judge) (t : Trie Fn) (f : Fn) (r) (ht : Inlines F t) (h : j.test width base T t f = some r) : Judged X (ideal C R) F f r :=
  test_core j (fun _ _ => look) hb t f r ht h

theorem Judge.test_sound {width base} {T : Scans} (fit : T.Fit C.p cls) (hb : ∀ i, Means (limbFormat C.p cls T.place) (ideal C R) (F.fn i) (width i) (base i))
    (j : Judge) (t : Trie Fn) (f : Fn) (r) (ht : Inlines F t) (h : j.test width base T t f = some r) : Judged (limbFormat C.p cls T.place) (ideal C R) F f r :=
  test_any (fun _ _ x h => Seek.lane_holds fit h x) hb j t f r ht h

end NistP.Small
