import NistP.GoSmall.Words.VectorSpec
import NistP.GoSmall.Words.PlanesSound
import NistP.GoSmall.Check.VectorPlanes
import NistP.GoSmall.Check.VectorPairs
import NistP.GoSmall.Check.VectorTrios
/-! # From word functions to the elements of the fields for vector code -/
namespace NistP.GoSmall.Words
open Isa Isa.Sym NistP.Word NistP.Arith NistP.Edge.Sym NistP.GoSmall.Trace
set_option exponentiation.threshold 600

theorem calls_eval {F : Calls} {σ} : ∀ (l : List (ℕ × ℕ)) s a, Sat F σ s (calls s a l).1 → (∀ e ∈ l, ∀ y, (F.fn e.1 y).length = e.2) →
    (calls s a l).2.map (·.eval σ) = l.foldl (fun y e => F.fn e.1 y) (a.map (·.eval σ))
  | [], _, _, _, _ => rfl
  | (f, k) :: r, s, a, h, n => by
    refine (calls_eval r (s + k) _ h.2 fun e he => n e (.tail _ he)).trans (congrArg (List.foldl _ · r) ?_)
    have : _ = k := n _ (.head _) (a.map (·.eval σ))
    exact List.ext_getElem (by simpa using this.symm) fun j h1 h2 => by
      have e := h.1 j (this ▸ h2)
      simp only [List.getElem_map, List.getElem_range', one_mul, evalN]
      rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

theorem pipe_eval (F : Calls) {n o k l} (w : wfBody n (pipe n o k l).body = true) (le : o + k ≤ n) (h : ∀ e ∈ l, ∀ y, (F.fn e.1 y).length = e.2) {a x b : List W} (ha : a.length = o) (hx : x.length = k) :
    (pipe n o k l).eval F (a ++ x ++ b) = l.foldl (fun y e => F.fn e.1 y) x := by
  rw [Fn.eval]
  refine (calls_eval l _ _ ((pipe n o k l).nodes_sat F _ w) h).trans (congrArg (List.foldl _ · l) (List.ext_getElem (by simp [hx]) fun j h1 h2 => ?_))
  simp only [List.getElem_map, List.getElem_range', Atom.eval, one_mul]
  rw [Fn.nodes_in _ _ _ _ (show _ < n by omega)]
  simp [← ha, List.getElem?_append_left, List.getElem?_append_right, h2]

theorem later_eval (F : Calls) {f : Fn} {a : List W} {o} (la : a.length = o) (x : List W) (wf : f.wf = true) (w : wfBody (later f o).nIn (later f o).body = true) (l : x.length = f.nIn) :
    (later f o).eval F (a ++ x) = f.eval F x := by
  subst la
  have s := (later f a.length).nodes_sat F (a ++ x) w
  have i := (later f a.length).nodes_in F (a ++ x)
  rw [Fn.eval]
  generalize (later f a.length).nodes F.fn (a ++ x) = σ at *
  simp only [later, List.map_map, Function.comp_def, move_eval] at *
  refine (f.eval_of_sat wf (sat_move (ρ := (a.length + ·)) (n := f.nIn) (fun j hj => by omega) _ _ le_rfl s)).symm.trans (congrArg _ ?_)
  exact List.ext_getElem (by simp [l]) fun j h1 h2 => by simp [i (a.length + j) (by omega), List.getElem?_append_right, h2]

theorem Vector.Holds.length {V : Vector} {p c x v} (h : V.Holds p c x v) : x.length = V.planes := h.1

/-- The function for the second half negates. -/
def Turns (V : Vector) (p : ℕ) (f : List W → List W) : Prop := ∀ a v (s : Bool), V.Holds p V.stored a v → V.Holds p 16 (f (a ++ [if s then -1 else 0])) ((1 - 2 * s.toNat) * v)

theorem enters {P T jobs} (c : check P T jobs = true) {j : Job} (hj : j ∈ jobs) {V : Vector} {p g f id neg n k i} (e1 : fnAt T j.sum.id = some g) (e2 : j.sum.fault = some i) (e3 : fnAt T i = some f)
    (e4 : fnAt T id = some neg) (ok : entersOk g f id neg V.planes n k = true) (pl : ∀ len i y, V.place 0 len i y = (List.range V.planes).map ((2 * i + y) * V.planes + ·)) (st : 0 < V.planes)
    (t : ∀ F, Turns V p (neg.eval F)) : ActsOn P j.sum (Named V.planes n k) (Enters V p n (2 * V.planes * k)) := by
  simp only [entersOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := ok
  refine ActsOn.of c hj fun F hF x hx => ⟨fun g e => ?_, ?_⟩
  · cases e2.symm.trans e
    rw [hF _ _ e3]
    exact noFault_sound c5 F fun j hj => by obtain rfl : j = 0 := (by omega); have := hx.2; rw [Nat.add_zero]; omega
  rintro a u d rfl la lu y hy v h
  have last : (u ++ [d]).getD (2 * V.planes * k) 0 = d := by simp [← lu]
  have lt : d.toNat / 2 < k := by have := hx.2; rw [← la, ← lu, ← List.length_append] at this; simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] using this
  have e := pickFn_eval (id := id) (l := V.planes) c1 F (x := u ++ [d]) ⟨by simp [lu], by rw [last]; omega⟩ fun y => by rw [hF _ _ e4, Fn.eval, List.length_map, c4]
  dsimp only at e
  replace c6 : (pickFn id V.planes k).wf = true := by
    have bw : ∀ l, bodyWidth l = widths l := fun l => by induction l <;> simp_all [bodyWidth, widths]
    rw [Fn.wf, bw, Bool.and_eq_true]; exact c6
  rw [← later_eval F la _ c6 c7 (by simp [lu, pickFn]), ← sameFn_sound (inlines_set (Inlines.nil F) (hF _ _ e4)) c8, last, ← List.append_assoc] at e
  rw [hF _ _ e1]
  have lr : (g.eval F (a ++ u ++ [d])).length = 2 * n := by rw [Fn.eval, List.length_map, c3]
  rw [show Fn.eval F _ (a ++ u ++ [d]) = (g.eval F (a ++ u ++ [d])).take V.planes ++ ((g.eval F (a ++ u ++ [d])).drop n).take V.planes by
    rw [Fn.eval, Fn.eval, List.map_append, List.map_take, List.map_take, List.map_drop]; rfl] at e
  generalize g.eval F (a ++ u ++ [d]) = r at *
  have le : 2 * V.planes * (d.toNat / 2) + 2 * V.planes ≤ u.length := by rw [lu, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ lt
  have en (y) (hy : y ≤ 1) : V.entry u 0 (d.toNat / 2) y = (((u ++ [d]).drop (2 * V.planes * (d.toNat / 2))).drop (y * V.planes)).take V.planes := by
    have : y * V.planes ≤ V.planes := by nlinarith
    rw [Vector.entry, if_neg (by simp), pl, List.drop_drop, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    refine List.ext_getElem (by simp; omega) fun j h1 _ => ?_
    have : (2 * (d.toNat / 2) + y) * V.planes + j = 2 * V.planes * (d.toNat / 2) + y * V.planes + j := by ring
    simp only [List.length_map, List.length_range] at h1
    simp [this, List.getElem?_eq_getElem (show 2 * V.planes * (d.toNat / 2) + y * V.planes + j < u.length by omega)]
  obtain ⟨e0, e1⟩ := List.append_inj e (by simp [lr]; omega)
  rw [en y hy] at h
  obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
  · simpa [e0] using h
  · have := t F _ _ (decide (d.toNat % 2 = 1)) h
    rw [one_mul, ← hF _ _ e4] at this
    simp only [one_mul, ↓reduceIte, true_and, e1]
    convert this using 1
    · simp
    · split <;> simp [*]; ring

theorem dec_in {lo : ℤ} {w : W} (a : -2 ^ 63 ≤ lo) (b : lo ≤ w.toInt) (c : lo < 0) : dec lo w = w.toInt := by
  have := w.isLt; rw [BitVec.toInt_eq_toNat_cond] at *; unfold dec; split at b <;> simp only [*, ↓reduceIte] <;> omega
theorem dec_le {lo hi : ℤ} {w : W} (a : -2 ^ 63 ≤ lo) (b : hi < 2 ^ 63) (c : lo < 0) : dec lo w ≤ hi ↔ lo ≤ w.toInt ∧ w.toInt ≤ hi := by
  have := w.isLt; rw [BitVec.toInt_eq_toNat_cond]; unfold dec; split <;> omega

theorem listOf {α} : ∀ (n) {l : List α}, l.length = n + 1 → ∃ a r, l = a :: r ∧ r.length = n
  | _, a :: r, h => ⟨a, r, rfl, by simpa using h⟩
/-- Writes a list out. -/
macro "spell " h:ident : tactic => `(tactic| ((repeat (replace $h:ident := listOf _ $h:ident; obtain ⟨_, _, e, $h:ident⟩ := $h:ident; subst e)); replace $h:ident := List.length_eq_zero_iff.1 $h:ident; subst $h:ident))

/-- Unfolds the vectors on lists that are written out. -/
macro "limbs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [Vector.Holds, Vector.read, planes, Planes.most, pairs, Pairs.range, Pairs.most, trios384, trios521, Trios.vector, Trios.range384, Trios.range521,
  List.replicate, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, List.forall₂_cons, List.forall₂_nil_left_iff, Bool.false_eq_true, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceMul, Nat.reduceAdd,
  List.take, List.drop, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, and_true, true_and, Below, val, Nat.cast_one, one_mul] $[$loc]?)

/-- As `by_stage`, with the value as a variable that a hypothesis names. -/
macro "by_limbs " s:ident R:term:max f:(ident)? : tactic => do
  let n (x : Lean.Name) := Lean.mkIdent (s.getId ++ x)
  let f := Lean.mkIdent (`code ++ (f.getD s).getId)
  `(tactic| (
    try limbs at *
    try casesm* _ ∧ _
    subst_vars
    generalize hx : (_ :: _ : List W) = x
    have h := $(n `refines) ‹Calls› x (by subst hx; sides $(n `inp) $(n `out); (try simp (disch := omega) only [dec_le]); all_goals (have := primes; omega))
    obtain ⟨-, h1, h2⟩ := h
    have e : (Fn.eval ‹Calls› $f x).length = List.length (Fn.outs $f) := List.length_map ..
    subst hx
    generalize Fn.eval _ $f _ = r at *
    change _ = Nat.succ _ at e
    spell e
    sides $(n `inp) $(n `out) at h1 h2
    try simp (disch := omega) only [dec_le] at h1
    try casesm* _ ∧ _
    try simp (disch := omega) only [dec_in] at h2
    have s := @$(n `steps) $R _
    simp only [exists_eq_left] at s
    rw [s] at h2
    try limbs
    refine ⟨by have := primes; omega, ?_⟩
    simp only [List.cons.injEq, and_true] at h2
    all_goals push_cast at h2 ⊢
    all_goals first | linear_combination h2 | linear_combination 2 * h2))

/-- A half with its sign; two halves in a word; both negated under a mask. -/
def sx (w : W) (o : ℕ) : W := Op.eval .sar (.ofNat 64 ((0 : W).toNat >>> 0 % 2 ^ 32 + 2 ^ 32 * (w.toNat >>> o % 2 ^ 32 + 2 ^ 32 * 0))) 32 0
def pk (a b : W) : W := Op.eval .or a (.ofNat 64 ((0 : W).toNat >>> 0 % 2 ^ 32 + 2 ^ 32 * (b.toNat >>> 0 % 2 ^ 32 + 2 ^ 32 * 0))) 0
def ng (w s : W) : W := .ofNat 64 ((Op.eval .sub (Op.eval .xor w s 0) s 0).toNat >>> 0 % 2 ^ 32 +
  2 ^ 32 * ((Op.eval .sub (.ofNat 64 ((Op.eval .xor w s 0).toNat >>> 32 % 2 ^ 32 + 2 ^ 32 * 0)) s 0).toNat >>> 0 % 2 ^ 32 + 2 ^ 32 * 0))

theorem low_int (w : W) : (w.setWidth 32).toInt = ((w.toNat % 2 ^ 32 + 2 ^ 31 : ℕ) % 2 ^ 32 : ℤ) - 2 ^ 31 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]; split <;> omega
theorem sx_int (w o) : (sx w o).toInt = ((w >>> o).setWidth 32).toInt := by
  rw [low_int, sx, Op.eval, BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, show min (32 : W).toNat 63 = 32 from rfl, Int.shiftRight_eq_div_pow, show (0 : W).toNat >>> 0 = 0 from rfl]
  generalize w.toNat >>> o = k
  split <;> omega
theorem sx_hi (w : W) : ((w >>> 32).setWidth 32).toInt = (sx w 32).toInt := (sx_int ..).symm
theorem sx_lo (w : W) : (w.setWidth 32).toInt = (sx w 0).toInt := by rw [sx_int]; rfl
theorem pk_nat {a b : W} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) : (pk a b).toNat = 2 ^ 32 * b.toNat + a.toNat := by
  rw [pk, Op.eval, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.two_pow_add_eq_or_of_lt (by omega), Nat.or_comm, show (0 : W).toNat >>> 0 = 0 from rfl, Nat.shiftRight_zero]
  congr 1; omega
theorem pk_hi {a b : W} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) : ((pk a b >>> 32).setWidth 32).toInt = b.toNat := by
  rw [low_int, BitVec.toNat_ushiftRight, pk_nat ha hb, Nat.shiftRight_eq_div_pow]; omega
theorem pk_lo {a b : W} (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) : ((pk a b).setWidth 32).toInt = a.toNat := by rw [low_int, pk_nat ha hb]; omega
theorem ng_zero (w : W) : ng w 0 = w := BitVec.eq_of_toNat_eq (by
  have := w.isLt
  simp only [ng, Op.eval, BitVec.xor_zero, BitVec.sub_zero, BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega)
theorem ng_nat (w : W) : (ng w (-1)).toNat = (2 ^ 32 - w.toNat % 2 ^ 32) % 2 ^ 32 + 2 ^ 32 * ((2 ^ 32 - w.toNat / 2 ^ 32) % 2 ^ 32) := by
  have := w.isLt
  simp only [ng, Op.eval, show (-1 : W) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
theorem ng_hi {w : W} (h : -2 ^ 31 < ((w >>> 32).setWidth 32).toInt) : ((ng w (-1) >>> 32).setWidth 32).toInt = -((w >>> 32).setWidth 32).toInt := by
  have := w.isLt
  simp only [low_int, BitVec.toNat_ushiftRight, ng_nat, Nat.shiftRight_eq_div_pow] at h ⊢; omega
theorem ng_lo {w : W} (h : -2 ^ 31 < (w.setWidth 32).toInt) : ((ng w (-1)).setWidth 32).toInt = -(w.setWidth 32).toInt := by simp only [low_int, ng_nat] at h ⊢; omega

instance : Inhabited Calls := ⟨⟨fun _ _ => [], fun _ _ => True⟩⟩

theorem halfOf_sound {F σ t a b s o} (h : ∀ x s, Sym.Trie.get t x = some s → Stmt.Sat F σ x s) (hb : b < 2) (c : halfOf t a b s o = true) :
    (((a.eval σ >>> (32 * b)) &&& 0xffffffff : W)).toNat = (σ s).toNat >>> o % 2 ^ 32 := by
  unfold halfOf at c
  split at c; swap; · cases c
  split at c; swap; · cases c
  rename_i m u v e
  simp only [Bool.and_eq_true, beq_iff_eq] at c
  have := h _ _ e
  simp only [Stmt.Sat, catEval, catNat, c.1.1, c.1.2] at this
  rw [evalN, this, BitVec.toNat_and, show (0xffffffff : W).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · obtain rfl : u = _ := c.2
    simp only [evalN, Nat.shiftRight_eq_div_pow]; omega
  · obtain rfl : v = _ := c.2
    simp only [evalN, Nat.shiftRight_eq_div_pow]; omega

theorem weaves_sound {V : Vector} {g x y order} (wv : V.woven = true) (c : weaves g V.planes (List.length order) (V.place 1 (2 * V.planes * order.length))
    (fun i z => (inPlanes V.planes V.stride V.first ((if z = 1 then y else x) + order.getD i 0) 0).cells) = true) (F : Calls) (w : List W) : Weaves V x y order w (g.eval F w) := by
  simp only [weaves, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq, Option.any_eq_true] at c
  have l : (g.eval F w).length = 2 * V.planes * order.length := by rw [Fn.eval, List.length_map, c.1.2]
  refine ⟨l, fun i hi z hz => ?_⟩
  obtain ⟨⟨⟨lp, ls⟩, lt⟩, k⟩ := c.2 i hi z (by simp; omega)
  have s := stmtTrie_sat _ _ .nil (g.nodes_sat F w c.1.1) fun _ _ h => by simp at h
  have out (m a) (e : (Trie.ofList g.outs).get m = some a) : (g.eval F w).getD m 0 = a.eval (g.nodes F.fn w) := by
    rw [Trie.get_ofList] at e; simp [Fn.eval, e]
  rw [Vector.entry, if_pos ⟨wv, rfl⟩, l]
  generalize V.place 1 _ i z = p at *
  generalize (inPlanes ..).cells = q at *
  refine List.ext_getElem (by simp [lp, ls]; omega) fun j h1 h2 => ?_
  have hj : j < V.planes := by simpa [ls] using h2
  obtain ⟨⟨a, ea, ca⟩, b, eb, cb⟩ := k (p[j], p[V.planes + j], q[j]) (List.mem_iff_getElem.2 ⟨j, by simp [lp, ls]; omega, by simp⟩)
  have ha := halfOf_sound s (Nat.mod_lt i two_pos) ca
  have hb := halfOf_sound s (Nat.mod_lt i two_pos) cb
  simp only [List.getElem_zipWith, List.getElem_take, List.getElem_drop, List.getElem_map, out _ _ ea, out _ _ eb]
  rw [g.nodes_in F w _ (lt _ (List.getElem_mem _))] at ha hb
  generalize w.getD q[j] 0 = u at *
  have := u.isLt
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ha, hb, Nat.shiftLeft_eq, Nat.or_comm, Nat.mod_eq_of_lt (a := _ * _) (by omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  simp only [Nat.shiftRight_eq_div_pow]; omega

open Lean Meta in
/-- The two sides are the same for the kernel. -/
elab "kernel_rfl" : tactic => do
  let g ← Elab.Tactic.getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "an equation is expected"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) (← g.getType))

end NistP.GoSmall.Words
