import LedgerRules.AssignmentsLedger
import LedgerRules.TwoLaneClaim
/-! The node under the back end with a top (one branch, from genesis): statements from the state => LedT, with the native calls of the lifts. No oracle. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
variable {I : Inst} {P : Par} {Hs : Hist} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Hs.S W4)}
variable (I P Hs Ln) in
/-- each block passes the native rules, and the statement of each stamp, on the parent state, has c -/
inductive NodeTop (c : StmTop W4 → Prop) : List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → Prop
  | nil : NodeTop c [] (genesis I.o P Hs)
  | cons {ch s l b ms s'} : NodeTop c ch s → applyL I.o P Hs Ln (s, l) b ms = .ok s' → (∀ k ∈ b, c (stmTop I.o P s k)) → NodeTop c ((b, ms) :: ch) s'.1
theorem NodeTop.mono {c d} (i : ∀ q, c q → d q) (h : NodeTop I P Hs Ln c ch s) : NodeTop I P Hs Ln d ch s := by
  induction h with
  | nil => exact .nil
  | cons _ a k ih => exact .cons ih a fun _ m => i _ (k _ m)
variable (I P Hs Ln) in
/-- byte strings accepted in turn by checkTop; A = all pairs that Ck was asked -/
inductive AccTop (L : Lim) (Ck : StmTop W4 × LedgerRules.Bytes → Bool) : List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → List (StmTop W4 × LedgerRules.Bytes) → Prop
  | nil : AccTop L Ck [] (genesis I.o P Hs) []
  | cons {ch s A l hd x b s'} : AccTop L Ck ch s A → checkTop I.o P Hs L Ln Ck (s, l) hd x = .ok (s', b) → AccTop L Ck (b :: ch) s'.1 (askedTop I.o P s b.1 x ++ A)
theorem checkTop_ok {o L Ln Ck s hd x r} : checkTop o P Hs L Ln Ck s hd x = .ok r ↔ checkBlock P o Hs L Ln (fun _ _ => true) s hd x = .ok r ∧ ∀ q ∈ askedTop o P s.1 r.2.1 x, Ck q = true := by
  unfold checkTop; cases checkBlock P o Hs L Ln (fun _ _ => true) s hd x with
  | error => simp [Except.bind]
  | ok y => simp only [Except.bind, Except.ok.injEq, ← all_eq_true]; exact ⟨fun h => by split at h <;> cases h; exact ⟨rfl, ‹_›⟩, by rintro ⟨rfl, h⟩; exact if_pos h⟩
theorem AccTop.imp {L Ck Ck' A} (i : ∀ q, Ck q = true → Ck' q = true) (h : AccTop I P Hs Ln L Ck ch s A) : AccTop I P Hs Ln L Ck' ch s A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih (checkTop_ok.2 ((checkTop_ok.1 a).imp_right fun k q m => i q (k q m)))
theorem AccTop.node {L Ck A} (h : AccTop I P Hs Ln L Ck ch s A) : (∀ q ∈ A, Ck q = true) ∧ NodeTop I P Hs Ln (· ∈ A.map (·.1)) ch s := by
  induction h with
  | nil => exact ⟨nofun, .nil⟩
  | cons _ a ih =>
    obtain ⟨a, k⟩ := checkTop_ok.1 a
    have a := check_evs ((checkBlock_ok ..).1 a).1
    refine ⟨forall_mem_append.2 ⟨k, ih.1⟩, .cons (ih.2.mono fun _ m => map_subset _ (subset_append_right ..) m) a.1 fun k m => ?_⟩
    obtain ⟨e, m, -⟩ := a.2 k m
    exact mem_map.2 ⟨_, mem_append_left _ (mem_map_of_mem m), rfl⟩
theorem NodeTop.toO {c} (h : NodeTop I P Hs Ln c ch s) : NodeO I.o P Hs (fun _ => (P, Hs)) Ln ch s := by
  induction h with
  | nil => exact .nil
  | cons _ a _ ih => exact .cons ih a
variable (I) in
/-- each cell has evidence for its S item, and for its V item at the stamp's anchor or at an anchor of the table -/
def HasTop (e : Bool → Leaf.Dg → Prop) (q : StmTop W4) : Prop := ∀ c ∈ q.cells, e false (encW c.2.2) ∧ (e true (encW c.2.1) ∨ ∃ a ∈ q.table, e true (encW (I.o.H DomainTagNumber.it [c.1, a])))
theorem HasTop.mono {a b q} (i : ∀ j y, a j y → b j y) (h : HasTop I a q) : HasTop I b q := fun c m => (h c m).imp (i _ _) (.imp (i _ _) fun ⟨x, y, z⟩ => ⟨x, y, i _ _ z⟩)
variable (I P) in
/-- native calls: for each body and each live anchor (at most 2 E + 1: ancs_len), the lift to the body's anchor and the V items of its cells -/
def lift1 (A : Arch W4 X) (b : Blk W4) : List (Call W4) := b.flatten.flatMap fun y => (y.2 :: A.st.ancs).flatMap fun a => liftC I.o (A.lift I.o P a.1 y.2.1).toList ++
  (range y.1.As.length).map fun k => (DomainTagNumber.it, [(y.1.vpub I.o P y.2.2 k).D (val I.o), a.2])
variable (I P Hs) in
/-- for each block, from the archive of the chain below it -/
def liftB : List (Blk W4 × List (Mt W4)) → List (Call W4)
  | [] => []
  | l :: r => lift1 I P (archS I.o P Hs (fun _ => (P, Hs)) (r.map (mb I.o))) l.1 ++ liftB r
theorem liftB_tg : ∀ ch, Tg (liftB I P Hs ch)
  | [] => Tg_nil
  | _ :: r => Tg_app.2 ⟨by unfold lift1 liftC LedgerRules.ChainCircuits.ancC climbCalls tag; tg, liftB_tg r⟩
theorem len_calls {W} {nd : W → W → W} : ∀ (p : List (Bool × W)) x, (LedgerRules.AppendTrees.calls nd x p).length = p.length
  | [], _ => rfl
  | _ :: p, _ => congrArg (· + 1) (len_calls p _)
theorem pool {α β} {Q : α → List β → Prop} {C : List β} {n} : ∀ l : List α, (∀ x ∈ l, ∃ B ⊆ C, B.length ≤ n ∧ ∀ D, B ⊆ D → Q x D) → ∃ B ⊆ C, B.length ≤ n * l.length ∧ ∀ D, B ⊆ D → ∀ x ∈ l, Q x D
  | [], _ => ⟨[], nil_subset _, Nat.le_refl _, fun _ _ => nofun⟩
  | x :: l, k => have ⟨B, a, b, c⟩ := k x (.head _); have ⟨B', a', b', c'⟩ := pool l fun z u => k z (.tail _ u)
    ⟨B ++ B', append_subset.2 ⟨a, a'⟩, by rw [length_append, length_cons, Nat.mul_succ]; omega, fun D d => have d := append_subset.1 d; forall_mem_cons.2 ⟨c D d.1, c' D d.2⟩⟩
/-- cells of a chain -/
def cellsN (ch : List (Blk W4 × List (Mt W4))) : Nat := (ch.map fun l => (l.1.flatten.map (·.1.As.length)).sum).sum
theorem NodeTop.led (hP : P.Ok) (N : Slot I.o P Hs) {e} (h : NodeTop I P Hs Ln (HasTop I e) ch s) :
    ∃ B ⊆ liftB I P Hs ch, B.length ≤ (P.lgE + 4) * cellsN ch ∧ ∀ D, B ⊆ D → LedT I P Hs Ln ch s D e := by
  induction h with
  | nil => exact ⟨[], Subset.refl _, Nat.le_refl _, fun _ _ => ⟨.nil, nofun⟩⟩
  | @cons ch s l b ms s' _ a k ih =>
    obtain ⟨B, b1, b2, b3⟩ := ih
    have n0 := (b3 _ (Subset.refl _)).1; have n1 : NodeO I.o P Hs (fun _ => (P, Hs)) Ln ((b, ms) :: ch) s'.1 := .cons n0 a
    have ok := const_ok hP N.toSound
    have sp : Spec I.o P Hs _ (archS I.o P Hs (fun _ => (P, Hs)) _).ancs s := (NodeO.split (F := .const box N hP) n0).1.spec ok P Hs
    have kn : ∀ y ∈ b.flatten, ∃ an, (archS I.o P Hs (fun _ => (P, Hs)) (ch.map (mb I.o))).ancs[y.2.1]? = some an ∧ an.word I.o P = y.2.2 := by
      have c := (NodeO.split (F := .const box N hP) n1).1
      generalize s'.1 = z at c; cases c with | cons c u => exact fun y m => (c.body ok u y m).known
    have st : (archS I.o P Hs (fun _ => (P, Hs)) (ch.map (mb I.o))).st = s := (NodeO.split (F := .const box N hP) n0).1.arch.1
    rw [liftB]; generalize archS I.o P Hs (fun _ => (P, Hs)) (ch.map (mb I.o)) = A at sp kn st
    obtain ⟨B', c1, c2, c3⟩ := pool (n := P.lgE + 4) (Q := fun (z : _ × Nat) D => Lifted I.o P D (fun z => e true (encW z.1) ∧ e false (encW z.2)) z.1.1 z.1.2.2 z.2)
      (C := lift1 I P A b) (b.flatten.flatMap fun y => (range y.1.As.length).map (y, ·)) (by
        simp only [forall_mem_flatMap, forall_mem_map]
        intro y m j mj
        obtain ⟨q, mq, my⟩ := mem_flatten.1 m; obtain ⟨an, e1, e2⟩ := kn y m
        obtain ⟨es, ev⟩ := k q mq _ (mem_flatMap.2 ⟨y, my, mem_map_of_mem mj⟩)
        have sub : ∀ {a}, a ∈ y.2 :: s.ancs → ∀ z ∈ liftC I.o (A.lift I.o P a.1 y.2.1).toList ++ [(DomainTagNumber.it, [(y.1.vpub I.o P y.2.2 j).D (val I.o), a.2])], z ∈ lift1 I P A b := fun u z v =>
          mem_flatMap.2 ⟨y, m, mem_flatMap.2 ⟨_, st ▸ u, (mem_append.1 v).elim (mem_append_left _) fun v => mem_append_right _ (mem_map.2 ⟨_, mj, (mem_singleton.1 v).symm⟩)⟩⟩
        have same : e true (encW (itemV (val I.o) (y.1.vpub I.o P y.2.2 j))) → _ := fun ev => Exists.intro (p := fun B => B ⊆ lift1 I P A b ∧ B.length ≤ P.lgE + 4 ∧ ∀ D, B ⊆ D →
            Lifted I.o P D (fun z => e true (encW z.1) ∧ e false (encW z.2)) y.1 y.2.2 j) [_]
          ⟨fun z v => sub (.head _) z (mem_append_right _ v), by simp, fun D d => ⟨_, [], rfl, nil_subset _, d (.head _), ev, es⟩⟩
        obtain ev | ⟨_, t0, ev⟩ := ev; exact same ev
        obtain ⟨⟨i, a1⟩, t, rfl⟩ := mem_map.1 (mem_reverse.1 t0)
        obtain ⟨t1, u⟩ := mem_filter.1 (mem_of_mem_take t); obtain ⟨⟨a0, f1, e0⟩, -⟩ := sp.known.1 t1; dsimp only at f1 e0 ev; subst e0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at u
        have l1 : i ≤ y.2.1 := u.1.1.trans (min?_getD_le_of_mem (mem_map_of_mem my))
        have l2 : P.x y.2.1 ≤ P.x i + 1 := le_trans (Nat.div_le_div_right (by have := le_max?_getD_of_mem (k := 0) (mem_map_of_mem (f := (·.2.1)) my); omega)) u.1.2
        obtain rfl | l1 := l1.eq_or_lt
        · cases f1.symm.trans e1; exact same (by rw [itemV]; exact e2 ▸ ev)
        obtain ⟨w, g⟩ := Option.isSome_iff_exists.1 (lift_some sp.anc l1 (sp.anc.le e1) l2)
        obtain ⟨_, _, g0, g1, -, -, v⟩ := lift_valid hP sp.anc g
        cases f1.symm.trans g0; cases e1.symm.trans g1
        have v : unlift I.o P y.2.2 [w] = some (a0.word I.o P) := e2 ▸ v []
        refine ⟨_, sub (.tail _ t1), ?_, fun D d => ⟨_, [w], v, by rw [g] at d; exact (append_subset.1 d).1, (append_subset.1 d).2 (.head _), ev, es⟩⟩
        rw [unlift] at v; split at v; swap; cases v
        simp_all [liftC, climbCalls, tag, len_calls])
    refine ⟨B' ++ B, append_subset.2 ⟨fun _ v => mem_append_left _ (c1 v), fun _ v => mem_append_right _ (b1 v)⟩, ?_, fun D d => ⟨n1, forall_mem_cons.2
      ⟨fun y m j l => c3 D (append_subset.1 d).1 (y, j) (mem_flatMap.2 ⟨y, m, mem_map_of_mem (mem_range.2 l)⟩), (b3 D (append_subset.1 d).2).2⟩⟩⟩
    simp only [length_flatMap, length_map, length_range] at c2
    simp only [cellsN, length_append, map_cons, sum_cons, Nat.mul_add] at b2 ⊢; omega
#print axioms AccTop.node
#print axioms NodeTop.led
end CompiledCircuits
