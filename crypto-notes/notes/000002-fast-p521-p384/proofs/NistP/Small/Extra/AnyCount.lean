import NistP.Small.Extra.Asserted
import NistP.Small.Extra.Text
import NistP.Small.Check.ExtraMultiples
import NistP.Small.Across.Replace
/-! # multiples and verify_multiples refuse all counts but 2, 3 and 6 -/
namespace NistP.Small.Extra
open Isa (W Fn Calls)
open Isa.Sym NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Across

/-- The call with the count in the low 32 bits of word 70 of the input; the work area is shown behind the output. -/
def countForm (D : Dump) (a : ℕ) : Form :=
  let G := if a = 10 then form D 10 2 "own" "point" else multiplesForm D 2 32
  let call := if a = 10 then "fastp_multiples(&c, &e, &w, own, point, (int)in[70])" else "fastp_verify_multiples(&c, &e, &w, points, (int)in[70], digest, 32u, signature)"
  { G with text := s!"{call};\n  copy(out + {cellsOf G.bytes}, w.opaque, {workWords})", runs := [9] }

/-- Unless the count is 2, 3 or 6, the status is 1, and output and work area are as they were. -/
def RefusesCounts (P : Program) (G : Form) : Prop :=
  SmallBase.Words.ActsOn P (G.entry true) (fun x => (x.getD 70 0).toNat % 2 ^ 32 ∉ [2, 3, 6]) fun x y => y = (List.range' G.outAt (cellsOf G.bytes + workWords)).map (x.getD · 0) ++ [1]

/-- if (!c || count < 2 || 6 % count) return 1, with c in variable x and the count in j -/
def countTest (x j : ℕ) : Code :=
  .ite (.ite (.ite (.ite (.get x) (.num 0) (.num 1)) (.num 1) (.bin .lt i32 (.get j) (.num 2))) (.num 1) (.bin .mod i32 (.num 6) (.get j))) (.ret (.num 1)) .unset
/-- The same, stuck for 2, 3 and 6 -/
def otherCount (x j : ℕ) : Code :=
  let not' (k : ℕ) (c : Code) := Code.ite (.bin .xor u64 (.get j) (.num k)) c .stop
  .seq (.get x) (.ite (.bin .lt u64 (.get j) (.num (2 ^ 32))) (not' 2 (not' 3 (not' 6 (.ret (.num 1))))) .stop)
def cutShort : Code → Code
  | c@(.seq a (.seq t@(.ite (.ite (.ite (.ite (.get x) ..) ..) _ (.bin _ _ _ (.get j))) ..) _)) => if t = countTest x j then .seq a (otherCount x j) else c
  | c => c
def cutting (P : Program) : Program := { P with funcs := P.funcs.map fun f => (f.1, { f.2 with body := cutShort f.2.body }) }

section
variable {c : String → List Val → M Val} {n : ℕ} {v : Array Val} {m : Mem}
/-- An expression without effects gives z. -/
def Yields' (c : String → List Val → M Val) (n : ℕ) (v : Array Val) (m : Mem) (e : Code) (z : Val) : Prop := ∀ s, ∃ s', eval c n e ⟨v, m, s⟩ = some (.ok z, ⟨v, m, s'⟩)
theorem Yields'.num {k} : Yields' c n v m (.num k) (.int k) := fun s => ⟨s, rfl⟩
theorem Yields'.get {x z} (h : v[x]?.filter (· != .unset) = some z) : Yields' c n v m (.get x) z := fun s => ⟨s, by simp [eval, act_run, h]⟩
theorem Yields'.bin {o t a b x y r} (h : Yields' c n v m a (.int x)) (k : Yields' c n v m b (.int y)) (e : o.eval t x y = some r) : Yields' c n v m (.bin o t a b) (.int r) := fun s => by
  obtain ⟨s1, e1⟩ := h s
  obtain ⟨s2, e2⟩ := k s1
  exact ⟨_, by simp only [eval, bind_run, e1, e2, Edge.must, act_run, Val.nat, e, see, Option.map, pure_run]; rfl⟩
theorem Yields'.turn {a x y z b} (h : Yields' c n v m a z) (e : z.truth = some b) (s) : ∃ s', eval c n (.ite a x y) ⟨v, m, s⟩ = eval c n (if b then x else y) ⟨v, m, s'⟩ := by
  obtain ⟨s1, e1⟩ := h s
  cases b <;> exact ⟨_, by simp only [eval, bind_run, e1, Edge.must, act_run, e, see, Option.map]; rfl⟩
theorem Yields'.ite {a x y z b w} (h : Yields' c n v m a z) (e : z.truth = some b) (k : Yields' c n v m (if b then x else y) w) : Yields' c n v m (.ite a x y) w := fun s =>
  let ⟨s1, e1⟩ := h.turn e s; e1 ▸ k s1
end

theorem other_like {c d n x j rest} : Like (eval c n (otherCount x j)) (eval d n (.seq (countTest x j) rest)) := by
  intro v m s r v' m' s' h t
  rw [otherCount, eval, bind_run] at h
  rcases ex : v[x]?.filter (· != .unset) with _ | a; · simp [eval, act_run, ex] at h
  obtain ⟨s0, e0⟩ := Yields'.get (c := c) (n := n) (m := m) ex s
  rw [e0] at h; dsimp only at h
  obtain ⟨k, ej⟩ : ∃ k, v[j]?.filter (· != .unset) = some (.int k) := by
    rcases ej : v[j]?.filter (· != .unset) with _ | b; · simp [eval, bind_run, act_run, ej] at h
    cases b <;> first | exact ⟨_, ej⟩ | exact ⟨_, rfl⟩ | simp [eval, bind_run, act_run, Edge.must, ej, Val.nat] at h
  have gj {c} : Yields' c n v m (.get j) (.int k) := .get ej
  obtain ⟨s1, e1⟩ := (gj.bin .num (o := .lt) (t := u64) (y := 2 ^ 32) rfl).turn rfl s0
  rw [e1] at h
  split at h; swap; · cases h
  rename_i lt
  replace lt : k < 2 ^ 32 := by simp [u64, Ty.val] at lt; omega
  have off {i y s r} (h : eval c n (.ite (.bin .xor u64 (.get j) (.num i)) y .stop) ⟨v, m, s⟩ = some r) : k ≠ i ∧ ∃ s, eval c n y ⟨v, m, s⟩ = some r := by
    obtain ⟨s1, e1⟩ := (gj.bin .num (o := .xor) (t := u64) (y := i) rfl).turn rfl s
    rw [e1] at h
    split at h; swap; · cases h
    exact ⟨by rintro rfl; simp at *, _, h⟩
  obtain ⟨n2, _, h⟩ := off h
  obtain ⟨n3, _, h⟩ := off h
  obtain ⟨n6, _, h⟩ := off h
  cases h
  obtain ⟨b, eb⟩ : ∃ b, a.truth = some b := by cases a <;> first | exact ⟨_, rfl⟩ | simpa using (Option.filter_eq_some_iff.1 ex).2
  have low : Yields' d n v m (.ite (.ite (.get x) (.num 0) (.num 1)) (.num 1) (.bin .lt i32 (.get j) (.num 2))) (.int (if b then (decide (i32.val k < 2)).toNat else 1)) :=
    .ite (z := .int (if b then 0 else 1)) (b := !b) (.ite (.get ex) eb (by cases b <;> exact .num)) (by cases b <;> rfl) (by cases b; exacts [.num, gj.bin .num rfl])
  obtain ⟨z, z0, all⟩ : ∃ z, z ≠ 0 ∧ Yields' d n v m (.ite (.ite (.ite (.get x) (.num 0) (.num 1)) (.num 1) (.bin .lt i32 (.get j) (.num 2))) (.num 1) (.bin .mod i32 (.num 6) (.get j))) (.int z) := by
    by_cases q : b ∧ ¬ i32.val k < 2
    · have k2 : 2 ≤ k ∧ i32.val k = k := by have := q.2; simp only [i32, Ty.val] at this ⊢; split at this <;> split <;> simp_all <;> omega
      refine ⟨6 % k, fun e => ?_, .ite (b := false) low (by simp [q.1, q.2, Val.truth]) (Yields'.num.bin gj ?_)⟩
      · have := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero e)
        obtain ⟨k2, -⟩ := k2
        interval_cases k <;> simp_all
      · have s6 : i32.val 6 = 6 := by decide
        have d6 : 6 / k ≤ 6 := Nat.div_le_self ..
        have m6 : 6 % k ≤ 6 := Nat.mod_le ..
        rw [Op.eval, ite_eq_right (by omega), k2.2, s6, show (6 : ℤ).tdiv k = (6 / k : ℕ) from rfl, show (6 : ℤ).tmod k = (6 % k : ℕ) from rfl]
        generalize 6 / k = u, 6 % k = w at *
        interval_cases u <;> interval_cases w <;> rfl
    · exact ⟨1, by decide, .ite (b := true) low (by cases b <;> simp_all [Val.truth]) .num⟩
  obtain ⟨t1, e⟩ := all.turn (b := true) (x := .ret (.num 1)) (y := .unset) (by simp [Val.truth, z0]) t
  exact ⟨t1, by rw [eval, bind_run, countTest, e]; rfl⟩

theorem cut_like {P : Program} {Y} : ∀ n f a, Like (run (cutting P) Y n f a) (run P Y n f a)
  | 0, _, _ => Like.stuck'
  | n + 1, f, a => by
    have hc := cut_like (P := P) (Y := Y) n
    have e : (cutting P).funcs.lookup f = (P.funcs.lookup f).map fun F => { F with body := cutShort F.body } := by
      unfold cutting; induction P.funcs with
      | nil => rfl
      | cons g l ih => obtain ⟨k, G⟩ := g; simp only [List.map_cons, List.lookup_cons]; cases f == k; exacts [ih, rfl]
    simp only [run, e]
    cases P.funcs.lookup f with
    | none => exact Like.bind' (Like.see' _ _) fun _ => Like.act' fun _ m _ => by cases Y f a m <;> rfl
    | some F =>
      refine Like.bind' (Like.see' _ _) fun _ => Like.bind' (Like.need' _) fun _ => Like.bind' (Like.act' fun _ _ _ => rfl) fun _ =>
        Like.closing' (Like.tryCatch' (Like.bind' ?_ fun _ => Like.pure' _) fun j => by cases j; exacts [Like.stuck', Like.stuck', Like.pure' _])
      dsimp only
      generalize F.body = b
      unfold cutShort
      split
      · split
        · rename_i e; rw [e, eval, eval]; exact Like.bind' (Like.eval' hc _) fun _ => other_like
        · exact Like.eval' hc _
      · exact Like.eval' hc _

theorem cut_call {P : Program} {Y f a m K} (h : Edge.Call (cutting P) Y f a m K) : Edge.Call P Y f a m K := by
  obtain ⟨r, m', ran, k⟩ := h
  obtain ⟨n, l, e⟩ := ran_bounded.1 ran
  obtain ⟨t, e⟩ := cut_like n f a _ _ _ _ _ _ _ (e n le_rfl #[] []) []
  obtain ⟨-, _, ⟨⟩, ran⟩ := ran_of_run e
  exact ⟨r, m', ran, k⟩

/-- The three tests are on the low half of input 70, and the results are the inputs from first on and 1. -/
def counting (first k : ℕ) (ws : List Way) (_ : Unit) : Bool := ws.any fun w => w.π == [true, true, true] && Nat.blt 70 w.base && Nat.ble (first + k) w.base &&
  sameNodes (w.outs.drop 3) ((List.range' first k).map .n ++ [.c 1]) && w.rev.any fun q => q.2.same (.cat [⟨.n 70, 0, 32⟩]) &&
    ((w.outs.take 3).zip [2, 3, 6]).all fun x => w.rev.any fun e => x.1.same (.n e.1) && e.2.same (.op .xor (.n q.1) (.c x.2) (.c 0))

theorem refuses_counts {P P'} {G : Form} (e : cutting P = P') (c : Walks P' rules [] (G.entry true) (counting G.outAt (cellsOf G.bytes + workWords))) : RefusesCounts P G := by
  subst e
  obtain ⟨ws, _, w, c⟩ := c
  simp only [counting, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, sameNodes_iff, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at c
  obtain ⟨v, hv, ⟨⟨⟨e, b⟩, b'⟩, o⟩, q, hq, low, t⟩ := c
  intro Y m args x ld I pw other
  replace other : (x.getD 70 0).toNat % 2 ^ 32 ∉ [2, 3, 6] := other
  let F : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
  have g := (w v hv).good (F := F) (Y := Y) (fun _ _ => trivial) rules_ok (by simp)
  have S := g.sats x
  have inp (i) (hi : i < v.base) : v.at F x i = x.getD i 0 := Fn.nodes_in F v.fn x _ hi
  have lq : (v.at F x q.1).toNat = (x.getD 70 0).toNat % 2 ^ 32 := by
    have := S q hq
    rw [Stmt.eq_of_same low] at this
    have lt := (x.getD 70 0).isLt
    simp only [Isa.Stmt.Sat, Isa.catEval, Isa.catNat, Isa.Atom.eval, inp 70 b] at this
    rw [this]; simp; omega
  refine cut_call ((g.follows m args x ld I (by exact pw) fun z hz => ?_).mono fun _ m' ⟨a1, a2, y, ey, k⟩ => ⟨a1, a2, y, ey.symm.trans ?_, k⟩)
  · rw [e] at hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, Fn.eval, List.length_map, List.length_cons, List.length_nil, lt_min_iff] at hi
    obtain ⟨s, hs, e1, e2⟩ := t (v.outs[i]'hi.1, [2, 3, 6][i]'hi.2) (List.mem_iff_getElem.2 ⟨i, by have : i < v.outs.length := hi.1; have := hi.2; simp only [List.length_zip, List.length_take, List.length_cons, List.length_nil]; omega, by simp; rfl⟩)
    have := S s hs
    rw [Stmt.eq_of_same e2] at this
    have r : ([true, true, true][i]'hi.2) = true := by obtain ⟨-, h3⟩ := hi; interval_cases i <;> rfl
    simp only [List.getElem_zip, Fn.eval, List.getElem_map, r, iff_true]
    rw [show v.fn.outs[i]'hi.1 = .n s.1 from same_eq e1]
    show v.at F x s.1 ≠ 0
    rw [this]
    intro z
    have z : v.at F x q.1 = _ := BitVec.xor_eq_zero_iff.1 z
    refine other ?_
    rw [← lq, z]
    obtain ⟨-, h3⟩ := hi
    interval_cases i <;> simp [Isa.Atom.eval]
  · rw [e, Fn.eval, ← List.map_drop, show v.fn.outs.drop [true, true, true].length = _ from o, List.map_append, List.map_map]
    exact congrArg (· ++ _) (List.map_congr_left fun i hi => inp i (by have := List.mem_range'_1.1 hi; omega))

end NistP.Small.Extra
