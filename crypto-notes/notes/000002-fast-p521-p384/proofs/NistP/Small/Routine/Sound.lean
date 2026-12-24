import NistP.Small.Routine.Glue
import NistP.Small.X86.Settled
import NistP.Small.Words.Refs
import NistP.Small.Served.Joined
/-! # The handlers are units -/
namespace NistP.Small.X86.Routine
open Classical Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.SmallBase Expect
open NistP.SmallBase.Trace (Ideal real RTree)
set_option exponentiation.threshold 700
set_option maxRecDepth 4000

/-- The instruction gives numbers below 2p that are coordinates of the multiple. -/
def Gives [Routines] (r : Routine) (C : Curve) : Prop := ∀ (k : ℕ) (pt : ℕ → ℕ) (P : C.Point), 0 < k → k < C.n →
  (if r.point then (∀ i < 3, pt i < C.p) ∧ Coords.Of .jac P fun i => pt i else P = C.G) → (r.pub → pt 2 = 1) →
  ∃ (t : ℕ → ℕ) (u : ℕ → C.F), (∀ j < 3, (Routines.fn r.label ([ones] :: [k] :: if r.point then [[pt 0], [pt 1], [pt 2]] else [])).getD j [] = [t j] ∧ t j < 2 * C.p ∧ (t j : C.F) = u j) ∧
    r.form.Of ((k : C.S) • P) u

variable {C : Curve} {R : C.S} {X : Format C.p} {L : Limbs C} {l : Parts} {r : Routine} {f : List W → List W} {env : Env} {p : Program}

def values' (r : Routine) (l : Parts) (f : List W → List W) (a : List (List ℕ)) : List (List ℕ) :=
  (List.range 3).map fun j => [number (around r l f (.ofNat 64 ((a.getD 0 []).headD 0) :: wordsOf ((a.getD 1 []).headD 0)) (fun i => wordsOf ((a.getD (2 + i) []).headD 0)) j)]

theorem getD_range' {g : ℕ → List ℕ} {k j : ℕ} (h : j < k) : ((List.range k).map g).getD j [] = g j := by simp [h]
theorem wordsOf_number {l : List W} (h : l.length = 9) : wordsOf (number l) = l := by
  obtain ⟨a, b, c, d, e, f, g, k, i, rfl⟩ := nine h
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := e.isLt; have := f.isLt; have := g.isLt; have := k.isLt; have := i.isLt
  simp only [wordsOf, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map, List.cons_append, number, List.cons.injEq, and_true, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
  omega
theorem around_congr {k pt pt' j} (h : r.point → ∀ i < 3, pt i = pt' i) : around r l f k pt j = around r l f k pt' j := by
  unfold around; split
  · rw [h ‹_› 0 (by decide), h ‹_› 1 (by decide), h ‹_› 2 (by decide)]
  · rfl

theorem gives_of [Routines] (c : Converts L l) (w : r.w = L.w) (sm : C.p < 2 ^ 576) (hf : r.Multiplies L f) (e : Routines.fn r.label = values' r l f) : r.Gives C := fun k pt P k0 k1 hP one => by
  have n {m : ℕ} (h : m < C.p) : number (wordsOf m) = m := number_wordsOf (h.trans sm)
  have dn := n (k1.trans C.n_lt_p)
  obtain ⟨a, u, b, d⟩ := around_ok c w hf (k := wordsOf k) (pt := fun i => wordsOf (pt i)) rfl (fun _ => rfl) (dn.symm ▸ k0) (dn.symm ▸ k1) (P := P) (by
    split <;> rename_i z <;> simp only [z, if_true, Bool.false_eq_true, if_false] at hP
    · exact ⟨fun i hi => (n (hP.1 i hi)).symm ▸ hP.1 i hi, by simpa only [Coords.Of, n (hP.1 0 (by decide)), n (hP.1 1 (by decide)), n (hP.1 2 (by decide))] using hP.2⟩
    · exact hP) fun q => by rw [one q]; decide
  refine ⟨_, u, fun j hj => ⟨?_, a j hj, b j hj⟩, dn ▸ d⟩
  rw [e, values', getD_range' hj]
  refine congrArg (fun x => [number x]) (around_congr fun z i hi => ?_)
  simp only [z, if_true]
  interval_cases i <;> rfl

theorem fn_label [Routines] : (ideal C R).fn r.label = Routines.fn r.label := by unfold label; split_ifs <;> rfl

theorem lane_means [Routines] (c : Converts L l) (w : r.w = L.w ∧ r.w ≤ 9) (wf : wfBody r.fn.nIn r.fn.body) (e : Routines.fn r.label = values' r l f) :
    Means X (ideal C R) (r.fn.eval (calls l f)) 27 [r.lane] := by
  rintro x _ (_ | ⟨_, ⟨⟩⟩)
  refine Lane.named (by unfold label; split_ifs <;> decide) fun vs hv _ o ho => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
  replace hj := List.mem_range.1 hj
  have n (i) : (words x (List.range' i 9)).length = 9 := by simp [words]
  show _ = [number _]
  rw [words_range (by simp only [List.mem_range'_1]; omega), fn_eval c w wf x hj, fn_label, e]
  beta_reduce
  rw [values', getD_range' hj]
  obtain _ | ⟨a, _ | ⟨b, hv⟩⟩ := hv
  replace a : _ = [number (words x [0])] := a
  replace b : _ = [number (words x (List.range' 1 9))] := b
  simp only [List.map_cons, a, b, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, wordsOf_number (n _)]
  rw [show words x (List.range' 0 10) = x.getD 0 0 :: words x (List.range' 1 9) from rfl, show BitVec.ofNat 64 (number (words x [0])) = x.getD 0 0 by simp [words, number]]
  refine congrArg (fun x => [number x]) (around_congr fun z i hi => ?_)
  simp only [z, if_true, List.map] at hv
  obtain _ | ⟨c, _ | ⟨d, _ | ⟨g, ⟨⟩⟩⟩⟩ := hv
  replace c : _ = [number (words x (List.range' 11 9))] := c
  replace d : _ = [number (words x (List.range' 20 9))] := d
  replace g : _ = [number (words x (List.range' 29 9))] := g
  interval_cases i <;> simp [c, d, g, wordsOf_number (n _)]

theorem handler_ready [Routines] (hl : Loaded env p) (c : Converts L l) (w : r.w = L.w ∧ r.w ≤ 9) (wf : wfBody r.fn.nIn r.fn.body) (e : Routines.fn r.label = values' r l f)
    (hc : ∀ F : Calls, F.fn 0 = f → (r.use p).Valid env p F) {F x} (h : r.handlerOk p F l x) : (r.ready x.2).Ok X (ideal C R) env p := by
  obtain ⟨_, ⟨_, g⟩, s, k⟩ := Inv.along_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨⟨q, a⟩, n⟩, k⟩ := k
  refine ⟨r.fn.eval (calls l f), q ▸ (check_sound (F := calls l f) hl s (by simpa using hc _ rfl)).mono (fun x _ s hs => ?_) fun x _ => ?_, lane_means c w wf e⟩
  · cases s <;> first | trivial | simpa using List.all_eq_true.1 a _ hs
  · rw [sameFn_sound (inlines c f) k]
    exact congrArg (r.fn.outs.map <| Atom.eval ·) (nodes_take (calls l f) r.fn x)

theorem wide_ready [Routines] (hl : Loaded env p) (c : Converts L l) (w : r.w = L.w ∧ r.w ≤ 9) (wf : wfBody r.fn.nIn r.fn.body) (e : Routines.fn r.label = values' r l f)
    (hc : ∀ F : Calls, F.fn 0 = f → (r.use p).Valid env p F) {F x} (h : r.wideOk p F l x) : (r.wideReady x).Ok X (ideal C R) env p := by
  obtain ⟨_, ⟨_, g⟩, s, k⟩ := Inv.along_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨q, a⟩, n⟩, -⟩, k⟩ := k
  refine ⟨g.eval (calls l f), (show _ = (r.wideReady x).c from q) ▸ (check_sound (F := calls l f) hl s (by simpa using hc _ rfl)).mono (fun x _ s hs => ?_) fun x _ => ?_, fun y M hM fx vs hv pre o ho => ?_⟩
  · cases s <;> first | trivial | simpa using List.all_eq_true.1 a _ hs
  · exact congrArg (g.outs.map <| Atom.eval ·) ((show _ = (r.wideReady _).nArg from n) ▸ nodes_take (calls l f) g x)
  have := lane_means (X := X) (R := R) c w wf e y M hM fx vs hv pre o ho
  obtain rfl := List.mem_singleton.1 hM
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
  replace hj := List.mem_range.1 hj
  have m : ∀ i ∈ List.range' (9 * j) 9, i < 27 := by simp only [List.mem_range'_1]; omega
  replace this : _ = [number _] := this
  show _ = [number _]
  rw [words_range m, ← sameFn_sound (inlines c f) k, pick_eval, words_range m] at this
  rw [words_range (k := (r.wideReady x).nOut) fun i hi => (m i hi).trans_le (Nat.le_add_right ..)]
  exact this

theorem bound_ready [Routines] (hl : Loaded env p) {l : List (ℕ × Contract)} (h : l.all (boundOk p)) : ∀ z ∈ l.map (boundReady ·.2), z.Ok X (ideal C R) env p := List.forall_mem_map.2 fun y m => by
  obtain ⟨_, ⟨_, g⟩, s, k⟩ := Inv.along_some (List.all_eq_true.1 h y m)
  simp only [Bool.and_eq_true, beq_iff_eq] at k
  obtain ⟨⟨⟨q, a⟩, n⟩, k⟩ := k
  let G : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  refine ⟨boundRef.eval G, q ▸ (check_sound (F := G) hl s nofun).mono (fun x _ s hs => ?_) fun x _ => ?_, ?_⟩
  · cases s <;> first | trivial | simpa using List.all_eq_true.1 a _ hs
  · rw [sameFn_sound (Inlines.nil _) k]
    exact congrArg (boundRef.outs.map <| Atom.eval ·) (nodes_take G boundRef x)
  rintro x _ (_ | ⟨_, ⟨⟩⟩)
  have := check_lane (C := C) (R := R) (X := X) (f := boundRef.eval G) (x := x) (m := words x (List.range' 10 9)) (by simp [words])
    (z := (x.getD 7 0 ||| (x.getD 5 0 ||| (x.getD 3 0 ||| (x.getD 1 0 ||| x.getD 9 0)))) ||| (x.getD 8 0 ||| (x.getD 6 0 ||| (x.getD 2 0 ||| x.getD 4 0))))
    (by simp only [words, List.range', List.map, List.forall_mem_cons, show (0 : W) = 0#64 from rfl, BitVec.or_eq_zero_iff]; simp only [List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨fun ⟨⟨g, e, c, a, i⟩, h, f, b, d⟩ => ⟨a, b, c, d, e, f, g, h, i⟩, fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨⟨g, e, c, a, i⟩, h, f, b, d⟩⟩) (by
      have s := boundRef.nodes_sat G x rfl
      have i := boundRef.nodes_in G x
      unfold Fn.eval
      generalize Fn.nodes _ _ _ = σ at s i
      simp only [boundRef, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, Sat, Stmt.Sat, Stmt.width, Atom.eval,
        List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false] at s i ⊢
      simp only [words, List.range', List.map, borrows, s, Nat.reduceAdd, ← i 0 (by omega), ← i 1 (by omega), ← i 2 (by omega), ← i 3 (by omega), ← i 4 (by omega), ← i 5 (by omega),
        ← i 6 (by omega), ← i 7 (by omega), ← i 8 (by omega), ← i 9 (by omega), ← i 10 (by omega), ← i 11 (by omega), ← i 12 (by omega), ← i 13 (by omega), ← i 14 (by omega), ← i 15 (by omega), ← i 16 (by omega), ← i 17 (by omega), ← i 18 (by omega)]
      rfl)
  rintro fx _ (_ | ⟨a, _ | ⟨b, _ | ⟨c, ⟨⟩⟩⟩⟩)
  exact this fx _ (.cons a (.cons b (.cons c .nil)))

/-- The instruction means what the handler makes of the routine. -/
def Stands [Routines] (r : Routine) (L : Limbs C) (l : Parts) (env : Env) (p : Program) : Prop :=
  ∃ f, r.Multiplies L f ∧ (∀ F : Calls, F.fn 0 = f → (r.use p).Valid env p F) ∧ Routines.fn r.label = values' r l f

theorem standing {rs : List Routine} (h : ∀ r ∈ rs, r.Provided L env p) (k : ∀ r ∈ rs, rs.find? (·.label == r.label) = some r) : ∃ _ : Routines, ∀ r ∈ rs, r.Stands L l env p := by
  choose! f hf using h
  exact ⟨⟨fun n => ((rs.find? (·.label == n)).map fun r => values' r l (f r)).getD fun _ => []⟩, fun r m => ⟨_, (hf r m).1, (hf r m).2, by simp only [Routines.fn, k r m]; rfl⟩⟩

section
variable [Routines] (s : r.Stands L l env p)
include s
theorem Stands.gives (c : Converts L l) (k : r.w = L.w ∧ C.p < 2 ^ 576) : r.Gives C := let ⟨_, a, _, e⟩ := s; gives_of c k.1 k.2 a e
theorem Stands.ready (hl : Loaded env p) (c : Converts L l) (k : (r.w = L.w ∧ r.w ≤ 9) ∧ wfBody r.fn.nIn r.fn.body) {F} {x : List (ℕ × Contract)} (h : x.all (r.handlerOk p F l)) :
    ∀ z ∈ x.map (r.ready ·.2), z.Ok X (ideal C R) env p := let ⟨_, _, b, e⟩ := s; List.forall_mem_map.2 fun z hz => handler_ready hl c k.1 k.2 e b (List.all_eq_true.1 h z hz)
theorem Stands.wide (hl : Loaded env p) (c : Converts L l) (k : (r.w = L.w ∧ r.w ≤ 9) ∧ wfBody r.fn.nIn r.fn.body) {F x} (h : List.all x (r.wideOk p F l)) :
    ∀ z ∈ x.map r.wideReady, z.Ok X (ideal C R) env p := let ⟨_, _, b, e⟩ := s; List.forall_mem_map.2 fun z hz => wide_ready hl c k.1 k.2 e b (List.all_eq_true.1 h z hz)
end

theorem Gives.whole [Routines] (g : r.Gives C) {w : Whole} (e : w.point = r.point ∧ (w.jac = true ↔ r.form = .jac)) (q : r.pub = false := by decide) : w.Gives C := fun k pt P k0 k1 hP => by
  rw [e.1] at hP
  obtain ⟨t, u, a, b⟩ := g k pt P k0 k1 hP (by simp [q])
  refine ⟨t, u, by rwa [show w.label = r.label by simp [Whole.label, label, e.1, q], e.1], ?_⟩
  cases h : r.form <;> rw [h] at b e <;> obtain ⟨x, y, c, z, d⟩ := b
  · exact ⟨x, y, c, z, by rw [if_pos (e.2.2 rfl)]; exact d⟩
  · exact ⟨x, y, c, z, by rw [if_neg fun q => nomatch e.2.1 q]; exact d⟩

theorem opens [Routines] {b t : Routine} (gb : b.Gives C) (gt : t.Gives C) (k : (b.pub ∧ b.point = false ∧ b.form = .jac) ∧ t.pub ∧ t.point ∧ t.form = .jac) : Opens C := fun u u0 u1 => by
  refine ⟨?_, fun x y Q x1 y1 h => ?_⟩
  · obtain ⟨t, v, a, c⟩ := gb u (fun _ => 1) C.G u0 u1 (by simp [k.1.2.1]) fun _ => rfl
    simp only [label, k.1, if_true, Bool.false_eq_true, if_false] at a c
    exact ⟨t, fun j hj => ⟨(a j hj).1, (a j hj).2.1⟩, by rw [(a 0 (by decide)).2.2, (a 1 (by decide)).2.2, (a 2 (by decide)).2.2]; exact c⟩
  · obtain ⟨t, v, a, c⟩ := gt u (fun | 0 => x | 1 => y | _ => 1) Q u0 u1 (by
      rw [if_pos k.2.2.1]; exact ⟨fun i hi => by interval_cases i; exacts [x1, y1, C.p_prime.one_lt], x, y, h, by simp⟩) fun _ => rfl
    simp only [label, k.2, if_true] at a c
    exact ⟨t, fun j hj => ⟨(a j hj).1, (a j hj).2.1⟩, by rw [(a 0 (by decide)).2.2, (a 1 (by decide)).2.2, (a 2 (by decide)).2.2]; exact c⟩

end NistP.Small.X86.Routine
