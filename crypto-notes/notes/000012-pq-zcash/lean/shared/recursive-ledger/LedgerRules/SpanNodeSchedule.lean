import LedgerRules.NodeChains
import LedgerRules.UpgradeSchedule
/-! The node under a back end and a schedule of rules: statements from the state => every fact of the chain has a witness under the rules of its height. No oracle. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
variable {I : Inst} {P : Par} {Hs : Hist} {ch : List (Blk W4 × List (Mt W4))}
variable (I P Hs) in
/-- blocks (header, lane bytes, pool bytes) accepted in turn by nodeTop under the rules, limits and stamp check of their height; A = all (height, pair) that Ck was asked -/
inductive AccS (sch : Sched) (L : ℕ → Lim) (Lb : LaneB W4) (Ck : ℕ → Ask → Bool) : List LedgerRules.Bytes → List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) × Lb.S → List (ℕ × Ask) → Prop
  | nil : AccS sch L Lb Ck [] [] (genesis I.o P Hs, Lb.init) []
  | cons {ls ch s A hd lb x b s'} : AccS sch L Lb Ck ls ch s A → nodeTop I.o (P.re (sch s.1.n).1) (Hs.re (sch s.1.n).2) (L s.1.n) Lb (Ck s.1.n) s hd lb x = .ok (s', b) →
      AccS sch L Lb Ck (lb :: ls) (b :: ch) s' ((askedTop I.o (P.re (sch s.1.n).1) s.1 b.1 x).map (s.1.n, ·) ++ A)
variable {F : Fam I.o P Hs} {s : St W4 (Hs.S W4)}
variable (F) in
inductive NodeS (c : ℕ → StmTop W4 → Prop) : List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → Prop
  | nil : NodeS c [] (genesis I.o P Hs)
  | cons {ch s b ms s'} : NodeS c ch s → applyL I.o (P.re (F.sch s.n).1) (Hs.re (F.sch s.n).2) lane_ (s, ()) b ms = .ok s' → (∀ k ∈ b, c s.n (stmTop I.o (F.at' s.n) s k)) → NodeS c ((b, ms) :: ch) s'.1
theorem NodeS.mono {c d} (i : ∀ t q, c t q → d t q) (h : NodeS F c ch s) : NodeS F d ch s := by
  induction h with
  | nil => exact .nil
  | cons _ a k ih => exact .cons ih a fun _ m => i _ _ (k _ m)
theorem NodeS.toO {c} (h : NodeS F c ch s) : NodeO I.o P Hs F.sch lane_ ch s := by
  induction h with
  | nil => exact .nil
  | cons _ a _ ih => exact .cons ih a
theorem NodeS.n {c} (h : NodeS F c ch s) : s.n = ch.length := by simpa using h.toO.split.1.n F.sch_ok
theorem AccS.node {L Lb Ck ls s A} (h : AccS I P Hs F.sch L Lb Ck ls ch s A) :
    (∀ q ∈ A, Ck q.1 q.2 = true ∧ q.1 < ch.length) ∧ NodeS F (fun t y => ∃ e, (t, y, e) ∈ A) ch s.1 ∧ LaneRun I.o P Lb ls ch s.2 := by
  induction h with
  | nil => exact ⟨nofun, .nil, .nil⟩
  | cons _ a ih =>
    obtain ⟨a, -, l⟩ := (withLane_ok ..).1 a; obtain ⟨a, k⟩ := checkTop_ok.1 a
    have a := check_evs ((checkBlock_ok ..).1 a).1; have n := ih.2.1.n
    refine ⟨forall_mem_append.2 ⟨forall_mem_map.2 fun q m => ⟨k q m, n ▸ Nat.lt_succ_self _⟩, fun q m => (ih.1 q m).imp_right Nat.lt_succ_of_lt⟩,
      .cons (ih.2.1.mono fun _ _ ⟨e, m⟩ => ⟨e, mem_append_right _ m⟩) a.1 fun k m => ?_, .cons ih.2.2 (n ▸ l)⟩
    obtain ⟨e, m, -⟩ := a.2 k m
    exact ⟨e, mem_append_left _ (mem_map_of_mem (mem_map_of_mem m))⟩
variable (F) in
/-- native calls of the lifts, for each block from the archive of the chain below it -/
def liftS : List (Blk W4 × List (Mt W4)) → List (Call W4)
  | [] => []
  | l :: r => lift1 I (F.at' r.length) (archS I.o P Hs F.sch (r.map (mb I.o))) l.1 ++ liftS r
theorem liftS_tg : ∀ ch, Tg (liftS F ch)
  | [] => Tg_nil
  | _ :: r => Tg_app.2 ⟨by unfold lift1 liftC LedgerRules.ChainCircuits.ancC climbCalls tag; tg, liftS_tg r⟩
/-- one block: evidence at an anchor of the table is evidence at the body's anchor, through one lift of the archive -/
theorem lift_blk {X vs} (hP : P.Ok) {A : Arch W4 (Hs.S W4)} {b : Blk W4} {e} (sp : Spec I.o P Hs vs A.ancs A.st) (kn : ∀ y ∈ b.flatten, ∃ an, A.ancs[y.2.1]? = some an ∧ an.word I.o P = y.2.2)
    {s : St W4 X} (st : s.ancs = A.st.ancs) (k : ∀ q ∈ b, HasTop I e (stmTop I.o P s q)) : ∃ B ⊆ lift1 I P A b, B.length ≤ (P.lgE + 4) * (b.flatten.map (·.1.As.length)).sum ∧
      ∀ D, B ⊆ D → ∀ y ∈ b.flatten, ∀ j < y.1.As.length, Lifted I.o P D (fun z => e true (encW z.1) ∧ e false (encW z.2)) y.1 y.2.2 j := by
    obtain ⟨B', c1, c2, c3⟩ := pool (n := P.lgE + 4) (Q := fun (z : _ × Nat) D => Lifted I.o P D (fun z => e true (encW z.1) ∧ e false (encW z.2)) z.1.1 z.1.2.2 z.2)
      (C := lift1 I P A b) (b.flatten.flatMap fun y => (range y.1.As.length).map (y, ·)) (by
        simp only [forall_mem_flatMap, forall_mem_map]
        intro y m j mj
        obtain ⟨q, mq, my⟩ := mem_flatten.1 m; obtain ⟨an, e1, e2⟩ := kn y m
        obtain ⟨es, ev⟩ := k q mq _ (mem_flatMap.2 ⟨y, my, mem_map_of_mem mj⟩)
        have sub : ∀ {a}, a ∈ y.2 :: A.st.ancs → ∀ z ∈ liftC I.o (A.lift I.o P a.1 y.2.1).toList ++ [(DomainTagNumber.it, [(y.1.vpub I.o P y.2.2 j).D (val I.o), a.2])], z ∈ lift1 I P A b := fun u z v =>
          mem_flatMap.2 ⟨y, m, mem_flatMap.2 ⟨_, u, (mem_append.1 v).elim (mem_append_left _) fun v => mem_append_right _ (mem_map.2 ⟨_, mj, (mem_singleton.1 v).symm⟩)⟩⟩
        have same : e true (encW (itemV (val I.o) (y.1.vpub I.o P y.2.2 j))) → _ := fun ev => Exists.intro (p := fun B => B ⊆ lift1 I P A b ∧ B.length ≤ P.lgE + 4 ∧ ∀ D, B ⊆ D →
            Lifted I.o P D (fun z => e true (encW z.1) ∧ e false (encW z.2)) y.1 y.2.2 j) [_]
          ⟨fun z v => sub (.head _) z (mem_append_right _ v), by simp, fun D d => ⟨_, [], rfl, nil_subset _, d (.head _), ev, es⟩⟩
        obtain ev | ⟨_, t0, ev⟩ := ev; exact same ev
        obtain ⟨⟨i, a1⟩, t, rfl⟩ := mem_map.1 (mem_reverse.1 t0)
        obtain ⟨t1, u⟩ := mem_filter.1 (mem_of_mem_take t); rw [st] at t1; obtain ⟨⟨a0, f1, e0⟩, -⟩ := sp.known.1 t1; dsimp only at f1 e0 ev; subst e0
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
    refine ⟨B', c1, ?_, fun D d y m j l => c3 D d (y, j) (mem_flatMap.2 ⟨y, m, mem_map_of_mem (mem_range.2 l)⟩)⟩
    simpa only [length_flatMap, length_map, length_range] using c2
theorem NodeS.led {e : ℕ → Bool → Leaf.Dg → Prop} (h : NodeS F (fun t => HasTop I (e t)) ch s) : ∃ B ⊆ liftS F ch, B.length ≤ (P.lgE + 4) * cellsN ch ∧ ∀ D, B ⊆ D → ∀ l r, l :: r <:+ ch →
    ∀ y ∈ l.1.flatten, ∀ j < y.1.As.length, Lifted I.o (F.at' r.length) D (fun z => e r.length true (encW z.1) ∧ e r.length false (encW z.2)) y.1 y.2.2 j := by
  induction h with
  | nil => exact ⟨[], Subset.refl _, Nat.le_refl _, fun _ _ _ _ u => nomatch eq_nil_of_suffix_nil u⟩
  | @cons ch s b ms s' h a k ih =>
    obtain ⟨B, b1, b2, b3⟩ := ih
    have c0 := h.toO.split.1; have st := c0.arch.1; have n := h.n
    have kn : ∀ y ∈ b.flatten, ∃ an, (archS I.o P Hs F.sch (ch.map (mb I.o))).ancs[y.2.1]? = some an ∧ an.word I.o (F.at' ch.length) = y.2.2 := by
      have c := (NodeO.cons h.toO a).split.1
      obtain ⟨z, c⟩ : ∃ z, ChainS I.o P Hs F.sch (mb I.o (b, ms) :: ch.map (mb I.o)) z := ⟨_, c⟩
      cases c with | cons c u => exact fun y m => (c.body F.sch_ok u y m).known
    obtain ⟨B', c1, c2, c3⟩ := lift_blk (Hs := Hs.re Hs) (A := archS I.o P Hs F.sch (ch.map (mb I.o))) (s := s) (F.ok ch.length) (st ▸ c0.spec F.sch_ok (F.p ch.length) Hs) kn (by rw [st]) (n ▸ k)
    refine ⟨B' ++ B, append_subset.2 ⟨fun _ v => mem_append_left _ (c1 v), fun _ v => mem_append_right _ (b1 v)⟩, ?_, fun D d l r u => ?_⟩
    · replace c2 : _ ≤ (P.lgE + 4) * _ := c2
      simp only [cellsN, length_append, map_cons, sum_cons, Nat.mul_add] at b2 ⊢; omega
    · obtain u | u := suffix_cons_iff.1 u
      · cases u; exact c3 D (append_subset.1 d).1
      · exact b3 D (append_subset.1 d).2 l r u
/-- lift_tab, with the history's calls apart -/
theorem lift_two {o : LedgerRules.Ops W4} {Au Sg D D2} {N : SC o P Hs} (c : Cx o P D) {e : W4 → Prop} (t : ∀ z, e z → ∃ y : Fact W4 × Wit W4, y.1.item o = z ∧ True1 o P Hs Au Sg y ∧ (∀ i l, y.1 ≠ .d i l) ∧ laneC N.core y ⊆ D ∧ slotC N y ⊆ D2)
    {b : Body W4} {an} (h : ∀ k < b.As.length, Lifted o P D (fun y => e y.1 ∧ e y.2) b an k)
    {f} (mf : f ∈ b.facts o P an) (cf : factC o f ⊆ D) : ∃ w, True1 o P Hs Au Sg (f, w) ∧ witC N.core (f, w) ⊆ D ∧ slotC N (f, w) ⊆ D2 := by
  have mf0 := mf
  obtain ⟨k, mk, mf⟩ := mem_flatMap.1 mf
  obtain ⟨a, ls, u, lc, ic, ev, es⟩ := h k (mem_range.1 mk)
  simp only [c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at mf
  rcases mf with rfl | rfl
  · obtain ⟨⟨g, w⟩, q, t1, t2, t3, t4⟩ := t _ ev
    obtain rfl : g = .v (b.vpub o P a k) := lane_cover (b := b) (a := a) c (fun _ z => t3 (mem_append_left _ z))
      (cons_subset.2 ⟨cf (.head _), cons_subset.2 ⟨ic, nil_subset _⟩⟩) q t2 (mem_flatMap.2 ⟨k, mk, by simp [c.ok.on]⟩)
    cases w with
    | v l0 w =>
      refine ⟨.v (ls ++ l0) w, ⟨?_, nofun⟩, fun z m => ?_, t4⟩
      · have := t1.1; simp only [R] at this ⊢; rw [show (b.vpub o P an k).anc = an from rfl, unlift_app u]; exact this
      · simp only [witC, liftC, flatMap_append, mem_append] at m
        rcases m with (m | m) | m
        exacts [lc m, t3 (mem_append_right _ (mem_append_left _ m)), t3 (mem_append_right _ (mem_append_right _ m))]
    | _ => cases t1.1
  · obtain ⟨⟨g, w⟩, q, t1, t2, t3, t4⟩ := t _ es
    obtain rfl := lane_cover c (fun _ z => t3 (mem_append_left _ z)) cf q t2 mf0
    exact ⟨w, t1, fun _ z => t3 (mem_append_right _ z), t4⟩
theorem NodeS.cover {X : List (Ub W4)} {a} (h : NodeS F (fun t => HasTop I fun _ y => Ans I.o X (fun _ => {}) t (decW y)) ch s) : ∃ B ⊆ liftS F ch, B.length ≤ (P.lgE + 4) * cellsN ch ∧
    ∀ C C2 Sg, B ⊆ C → stmtC (o := I.o) F.at' (fun _ => {}) ch ⊆ C → NC I.o.H (zero I.o) (C ++ X.flatMap (cl1 a F)) →
      (∀ t v, .inl (t, .inr v) ∈ X → True1 I.o (F.at' t) (upH Hs (F.h t)) (F.Au t) Sg v) → Cover2 F Sg ch (C ++ X.flatMap (cl1 a F)) (C2 ++ X.flatMap (cl2 F)) := by
  obtain ⟨B, b1, b2, b3⟩ := h.led
  refine ⟨B, b1, b2, fun C C2 Sg x z nc tr l r e y my g mg => lift_two (e := Ans I.o X (fun _ => {}) r.length) ⟨nc, I.num, F.ok _⟩ ?_
    (b3 _ (fun _ q => mem_append_left _ (x q)) l r e y my) mg fun _ q => mem_append_left _ (z (stmtC_sub e (mem_append_left _ ?_)))⟩
  · rintro z ⟨_ | v, m, k⟩; cases k.1
    exact ⟨v, k.2.1, tr _ _ m, k.2.2, fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_left _ q⟩), fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, m, q⟩)⟩
  · have ⟨p, mp, mq⟩ := mem_flatten.1 my; exact mem_flatMap.2 ⟨_, .head _, mem_flatMap.2 ⟨p, mp, mem_flatMap.2 ⟨g, mem_flatMap.2 ⟨y, mq, mg⟩, q⟩⟩⟩
theorem HasTop.ops {I' : Inst} (z : I.o = I'.o) {e q} (h : HasTop I e q) : HasTop I' e q := by unfold HasTop at h ⊢; rwa [← z]
#print axioms AccS.node
#print axioms NodeS.led
end CompiledCircuits
