import WordProgramProof.NodeBackEnd
import WordProgramProof.WitnessLedger
import WordProgramProof.ChainLink
import WordProgramProof.RowRelation
import LedgerRules.TowerNode
import LedgerRules.ByteEndStatements
/-! THE FLOOR of the row profile: the node, with objects in clear behind each listed word (typed by lane) => the end statement. No oracle. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List
open TowerProofs.SlotPrograms (Ev Face label lane pubR)
variable {I : Inst} {P : Par} {Hs : Hist} {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {sw : SPub W4 UInt64 → W4}
section
variable {s : St W4 (Hs.S W4)}
variable (I P Hs Ln sw) in
inductive NodeE (c : StmTop W4 → Prop) : List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → Prop
  | nil : NodeE c [] (genesis I.o P Hs)
  | cons {ch s l b ms s'} : NodeE c ch s → applyL I.o P Hs Ln (s, l) b ms = .ok s' → (∀ k ∈ b, c (stmE I.o P sw s k)) → NodeE c ((b, ms) :: ch) s'.1
theorem NodeE.mono {c d} (i : ∀ q, c q → d q) (h : NodeE I P Hs Ln sw c ch s) : NodeE I P Hs Ln sw d ch s := by
  induction h with
  | nil => exact .nil
  | cons _ a k ih => exact .cons ih a fun _ m => i _ (k _ m)
variable (I P Hs Ln sw) in
/-- byte strings accepted in turn by nodeE; A = all pairs that Ck was asked -/
inductive AccE (L : Lim) (Ck : StmTop W4 × LedgerRules.Bytes → Bool) : List (Blk W4 × List (Mt W4)) → St W4 (Hs.S W4) → List (StmTop W4 × LedgerRules.Bytes) → Prop
  | nil : AccE L Ck [] (genesis I.o P Hs) []
  | cons {ch s A l hd x b s'} : AccE L Ck ch s A → nodeE I.o P sw Hs L Ln Ck (s, l) hd x = .ok (s', b) → AccE L Ck (b :: ch) s'.1 (askedE I.o P sw s b.1 x ++ A)
theorem nodeE_ok {o L Ln Ck s hd x r} : nodeE o P sw Hs L Ln Ck s hd x = .ok r ↔ checkBlock P o Hs L Ln (fun _ _ => true) s hd x = .ok r ∧ ∀ q ∈ askedE o P sw s.1 r.2.1 x, Ck q = true := by
  unfold nodeE; cases checkBlock P o Hs L Ln (fun _ _ => true) s hd x with
  | error => simp [Except.bind]
  | ok y => simp only [Except.bind, Except.ok.injEq, ← all_eq_true]; exact ⟨fun h => by split at h <;> cases h; exact ⟨rfl, ‹_›⟩, by rintro ⟨rfl, h⟩; exact if_pos h⟩
theorem AccE.imp {L Ck Ck' A} (i : ∀ q, Ck q = true → Ck' q = true) (h : AccE I P Hs Ln sw L Ck ch s A) : AccE I P Hs Ln sw L Ck' ch s A := by
  induction h with
  | nil => exact .nil
  | cons _ a ih => exact .cons ih (nodeE_ok.2 ((nodeE_ok.1 a).imp_right fun k q m => i q (k q m)))
theorem AccE.node {L Ck A} (h : AccE I P Hs Ln sw L Ck ch s A) : (∀ q ∈ A, Ck q = true) ∧ NodeE I P Hs Ln sw (· ∈ A.map (·.1)) ch s := by
  induction h with
  | nil => exact ⟨nofun, .nil⟩
  | cons _ a ih =>
    obtain ⟨a, k⟩ := nodeE_ok.1 a
    have a := check_evs ((checkBlock_ok ..).1 a).1
    refine ⟨forall_mem_append.2 ⟨k, ih.1⟩, .cons (ih.2.mono fun _ m => map_subset _ (subset_append_right ..) m) a.1 fun k m => ?_⟩
    obtain ⟨e, m, -⟩ := a.2 k m
    exact mem_map.2 ⟨_, mem_append_left _ (mem_map_of_mem m), rfl⟩
/-- V's half is the recursive design's node; S's half is read cell by cell -/
theorem NodeE.split {e} (h : NodeE I P Hs Ln sw (HasTop I e) ch s) : NodeTop I P Hs Ln (HasTop I fun b y => b = true → e true y) ch s ∧
    ∀ l ∈ ch, ∀ y ∈ l.1.flatten, ∀ k < y.1.As.length, e false (encW (sw (y.1.spub I.o P k))) := by
  induction h with
  | nil => exact ⟨.nil, nofun⟩
  | cons _ a k ih =>
    refine ⟨.cons ih.1 a fun q m z u => ?_, forall_mem_cons.2 ⟨fun y m j l => ?_, ih.2⟩⟩
    · obtain ⟨y, my, u⟩ := mem_flatMap.1 u; obtain ⟨j, mj, rfl⟩ := mem_map.1 u
      exact ⟨nofun, (k q m _ (mem_flatMap.2 ⟨y, my, mem_map_of_mem mj⟩)).2.imp (fun x _ => x) fun ⟨a, b, c⟩ => ⟨a, b, fun _ => c⟩⟩
    · obtain ⟨q, mq, my⟩ := mem_flatten.1 m
      exact (k q mq _ (mem_flatMap.2 ⟨y, my, mem_map_of_mem (mem_range.2 l)⟩)).1
end
/-- height, body, number of each cell -/
def cellsL : List (Blk W4 × List (Mt W4)) → List (Nat × (Body W4 × Nat × W4) × Nat)
  | [] => []
  | l :: r => (l.1.flatten.flatMap fun y => (range y.1.As.length).map (r.length, y, ·)) ++ cellsL r
theorem cellsL_len : ∀ ch, (cellsL ch).length = cellsN ch
  | [] => rfl
  | _ :: r => by simp only [cellsL, length_append, cellsL_len r, cellsN, length_flatMap, length_map, length_range, map_cons, sum_cons]
theorem cellsL_mem {z} : ∀ {ch}, z ∈ cellsL ch ↔ ∃ l r, l :: r <:+ ch ∧ z.1 = r.length ∧ z.2.1 ∈ l.1.flatten ∧ z.2.2 < z.2.1.1.As.length
  | [] => ⟨nofun, fun ⟨_, _, e, _⟩ => nomatch eq_nil_of_suffix_nil e⟩
  | l :: r => by
    rw [cellsL, mem_append, cellsL_mem]
    refine ⟨(·.elim (fun m => ?_) fun ⟨a, b, c, d⟩ => ⟨a, b, c.trans (suffix_cons ..), d⟩), fun ⟨a, b, c, d⟩ => (suffix_cons_iff.1 c).imp (fun e => ?_) fun c => ⟨a, b, c, d⟩⟩
    · obtain ⟨y, u, m⟩ := mem_flatMap.1 m; obtain ⟨j, v, rfl⟩ := mem_map.1 m; exact ⟨l, r, suffix_rfl, rfl, u, mem_range.1 v⟩
    · cases e; exact mem_flatMap.2 ⟨_, d.2.1, mem_map.2 ⟨_, mem_range.2 d.2.2, Prod.ext d.1.symm rfl⟩⟩
namespace Cfg
theorem readsL {net chid pk Kp} : LedgerRules.Safe.Reads (opsQuadK net chid pk Kp) net chid Kp (lanes pk) fun a => WfQuad a.1 a.2 := have r := LedgerRules.Safe.readsQuad net chid pk Kp
  ⟨r.num, r.b3, fun a w => lanes_eq w ▸ r.g a w, fun a b x y e => r.inj a b x y (by rwa [lanes_eq x, lanes_eq y] at e)⟩
/-- decoded objects, each behind a word of lane 0 (V) or 1 (S) -/
abbrev Obj := (ℕ × Leaf.Dg) × (Asg ⊕ Ev)
variable (c : Cfg) (L : Lay) (o : ℕ)
/-- the unit of cell x: L read by its layout, (ask, al) from the input words o.. of each row -/
def euOf (x : SPub W4 UInt64) (e : Ev) : EU := ⟨x, c.inL L e.w, fun n => decW (e.c n), decW e.tx, fun n => ((lane (e.x n) 0 o, lane (e.x n) 0 (o + 8)), lane (e.x n) 32 o)⟩
variable {c} (n : c.ts = 1) (h : c.ok = true) (uv : Asg → Fact W4 × Wit W4) (W : List Obj)
abbrev IE : Inst := c.instQ n c.chid QuadByteHash.p12
abbrev ME : Fam (IE n).o c.P c.Hs := .const c.Au (slot (fitInst n h _ _) h) (c.ok_P h)
variable [δ : DialE]
abbrev sE : SPub W4 UInt64 → W4 := sOf c.nt c.chid (IE n).o
variable (ch) in
/-- the unit stands at a cell z of the chain and is read off an object of W; an S unit is about z, and read off the object behind z's word -/
def From (x : UE) : Prop := ∃ z ∈ cellsL ch, z.1 = x.1 ∧ x.2.elim (fun v => ∃ y w, ((0, y), .inl w) ∈ W ∧ v = uv w) fun u => u.x = z.2.1.1.spub (IE n).o c.P z.2.2 ∧ ∃ e, ((1, encW (sE n u.x)), .inr e) ∈ W ∧ u = c.euOf L o u.x e
variable (ch) in
/-- two true units a cell, read off W, give EndE for all honest holdings; B = native calls of the lifts; Fresh is a hypothesis -/
def EndN : Prop := ∃ B ⊆ liftB (IE n) c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∃ X : List UE, X.length ≤ 2 * cellsN ch ∧ (∀ x ∈ X, From ch L o n uv W x ∧ TrueE c.nt c.chid c.r c.d (ME n h) x) ∧
  ∀ B' (hon : Hon W4) as, B ⊆ B' → Tg B' → (NC (IE n).o.H (zero (IE n).o) B' → Fresh ch) → hon.Ok c.d (ME n h) → EndE c.nt c.chid c.r c.d (ME n h) QuadByteHash.p12 (lanes c.chid) X B' ch hon as
variable {L o n uv W}
/-- the join's predicate gives a true unit -/
theorem eu_ok {c0 ex p a id} {R : TowerProofs.SlotPrograms.Prog} (k : c.checkE c0 ex p L a = true) (kr : R.check o (tagCv c.nt c.chid 201) = true) {x e}
    (f : Face c.r ((tagBlock c.nt c.chid δ.n TowerProofs.SlotPrograms.Ts).flatMap fun x => (encW x).l) (OnTab (table (parse ex) 8192) (parse ex).NB id) (fun _ u v y => R.Holds y (pubR u v)) (encW (sE n x)) e) : (c.euOf L o x e).Ok c.nt c.chid (IE n).o c.P c.r c.d :=
  have t := link_sound (fitInst n (partsE k).1 c.chid QuadByteHash.p12) k f.2.1
  ⟨t.1, t.2.1, t.2.2, fun j l => rowRel.1 (TowerProofs.SlotPrograms.Prog.check_sound kr (f.2.2 j l)), (congrArg decW f.1).trans (by rw [append_assoc]; rfl)⟩
/-- units for all cells, for any evidence e and any property Q of S units -/
theorem floor0 {s e} {Q : EU → Prop} (y : NodeE (IE n) c.P c.Hs Ln (sE n) (HasTop (IE n) e) ch s) (kv : ∀ y, e true (encW y) → ∃ z v, ((0, z), .inl v) ∈ W ∧ VOk (IE n) c.P c.Hs c.Au y (uv v))
    (ks : ∀ x, e false (encW (sE n x)) → ∃ v, ((1, encW (sE n x)), .inr v) ∈ W ∧ Q (c.euOf L o x v)) : ∃ B ⊆ liftB (IE n) c.P c.Hs ch, B.length ≤ (c.lgE + 4) * cellsN ch ∧ ∃ X : List UE, X.length ≤ 2 * cellsN ch ∧
    (∀ x ∈ X, From ch L o n uv W x ∧ x.2.elim (fun y => TrueE c.nt c.chid c.r c.d (ME n h) (x.1, .inl y)) Q) ∧ (∀ a ∈ clear2 (ME n h) ch, WfQuad a.1 a.2) ∧ (∀ x ∈ X, ∀ a ∈ ce2 (ME n h) x, WfQuad a.1 a.2) ∧
    NodeO (IE n).o c.P c.Hs (ME n h).sch Ln ch s ∧ ∀ B', B ⊆ B' → BuiltE (ME n h) X B' ch := by
  obtain ⟨y, z⟩ := y.split; obtain ⟨B, b1, b2, b3⟩ := y.led (c.ok_P h) (slot (fitInst n h _ _) h); obtain ⟨nd, b3⟩ := b3 B (Subset.refl _)
  obtain ⟨X, x1, x2, x3⟩ := pick (Q := fun z (x : UE) => (From ch L o n uv W x ∧ x.2.elim (fun y => TrueE c.nt c.chid c.r c.d (ME n h) (x.1, .inl y)) Q) ∧
      Lifted (IE n).o c.P B (fun w => ∃ v, x = (z.1, .inl v) ∧ v.1.item (IE n).o = w.1) z.2.1.1 z.2.1.2.2 z.2.2) (cellsL ch) fun z m => by
    obtain ⟨l, r, e, -, u, v⟩ := cellsL_mem.1 m
    obtain ⟨a, ls, p1, p2, p3, p4, -⟩ := b3 l (e.subset (.head _)) _ u _ v
    obtain ⟨_, w, q, x, t, t1, t2, t3⟩ := kv _ (p4 rfl)
    exact ⟨(z.1, .inl (uv w)), ⟨⟨z, m, rfl, _, w, q, rfl⟩, by rw [t1]; exact ⟨⟨_, rfl⟩, by cases t <;> exact Option.isSome_of_eq_some t3⟩⟩, a, ls, p1, p2, p3, _, rfl, by rw [t1]; exact t2⟩
  obtain ⟨Y, y1, y2, y3⟩ := pick (Q := fun z (x : UE) => (From ch L o n uv W x ∧ x.2.elim (fun y => TrueE c.nt c.chid c.r c.d (ME n h) (x.1, .inl y)) Q) ∧
      ∃ u, x = (z.1, .inr u) ∧ u.x = z.2.1.1.spub (IE n).o c.P z.2.2) (cellsL ch) fun x m => by
    obtain ⟨l, r, e, -, u, v⟩ := cellsL_mem.1 m
    obtain ⟨w, q, t⟩ := ks _ (z l (e.subset (.head _)) _ u _ v)
    exact ⟨(x.1, .inr (c.euOf L o _ w)), ⟨⟨x, m, rfl, rfl, w, q, rfl⟩, t⟩, _, rfl, rfl⟩
  have tr : ∀ x ∈ X ++ Y, _ := forall_mem_append.2 ⟨fun x m => (x2 x m).elim fun _ => And.left, fun x m => (y2 x m).elim fun _ => And.left⟩
  rw [cellsL_len] at x1 y1
  refine ⟨B, b1, b2, X ++ Y, by rw [length_append]; omega, tr, ?_, ?_, nd, fun B' sb l r e y my k lt => ?_⟩
  rotate_left 2
  · have m := (cellsL_mem (z := (r.length, y, k))).2 ⟨l, r, e, rfl, my, lt⟩
    obtain ⟨_, p, -, u, rfl, q⟩ := y3 _ m; obtain ⟨_, p', -, a, ls, p1, p2, p3, v, rfl, p4⟩ := x3 _ m
    exact ⟨⟨u, mem_append_right _ p, q⟩, a, ls, p1, Subset.trans p2 sb, sb p3, v, mem_append_left _ p', p4⟩
  all_goals have g := h; simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at g; replace g := g.1.2.2.1.1.2.2 n
  · intro a m; obtain ⟨_, -, m⟩ := mem_flatMap.1 (mem_eraseDups.1 m)
    change a ∈ (slot (fitInst n h c.chid QuadByteHash.p12) h).fileC _ at m
    rw [show (slot (fitInst n h c.chid QuadByteHash.p12) h).fileC = _ from (hist_eq (fitInst n h _ _) h).2.2] at m; simp only [g.1, ite_false] at m
    have p := (NodeO.split (F := .const box (slot (fitInst n h c.chid QuadByteHash.p12) h) (c.ok_P h)) nd).1.spec (Fam.sch_ok _) c.P c.Hs
    refine calls_wf _ _ _ QuadByteHash.p12 (cv := true) (d := 0) (hr := .z) (ports := []) (rs := []) (c.ok_P h) ?_ rfl a (mem_append_left _ m)
    refine Nat.div_le_of_le_mul (le_trans ?_ ((Nat.pow_le_pow_right (by omega) g.2).trans_eq (Nat.pow_add ..)))
    have a : _ < 2 ^ c.P.dH := p.n ▸ p.room; exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans a.le)
  · rintro ⟨t, ⟨f, w⟩ | _⟩ m; swap; exact nofun
    obtain ⟨⟨_, ⟨⟩⟩, r⟩ := (tr _ m).2
    refine slot_dom (F := fitInst n h c.chid QuadByteHash.p12) (h := h) (dom := fun a => WfQuad a.1 a.2) (fun _ _ _ r => ?_) _ (by cases w <;> exact r)
    rw [if_neg g.1]; rw [show c.Hs = _ from if_neg g.1] at r
    obtain ⟨_, -, r⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 r).choose_spec
    simp only [Option.ite_none_right_eq_some, V, hQuad, chkQuad, ok_app, Bool.and_eq_true] at r
    exact fun a m => calls_wf _ _ _ QuadByteHash.p12 (two := false) (files := fun _ => []) (c.ok_P h) (Nat.zero_le _) r.1.2.2.2 a m
#print axioms AccE.node
theorem floorN {s e} (rl : c.r ≤ 12) (y : NodeE (IE n) c.P c.Hs Ln (sE n) (HasTop (IE n) e) ch s) (kv : ∀ y, e true (encW y) → ∃ z v, ((0, z), .inl v) ∈ W ∧ VOk (IE n) c.P c.Hs c.Au y (uv v))
    (ks : ∀ x, e false (encW (sE n x)) → ∃ v, ((1, encW (sE n x)), .inr v) ∈ W ∧ (c.euOf L o x v).Ok c.nt c.chid (IE n).o c.P c.r c.d) : EndN ch L o n h uv W :=
  have ⟨B, b1, b2, X, x1, tr, d1, d2, no, bt⟩ := floor0 h y kv ks
  have tr : ∀ x ∈ X, From ch L o n uv W x ∧ TrueE c.nt c.chid c.r c.d (ME n h) x := fun | (_, .inl _), m | (_, .inr _), m => tr _ m
  ⟨B, b1, b2, X, x1, tr, fun B' _ _ sb tg fr ho => main_E (c.ok_P h) readsL rl (fun _ => slot_tg ..) tg d1 d2 no (fun x m => (tr x m).2) (bt B' sb) fr ho⟩
theorem floorE {s} (rl : c.r ≤ 12) (y : NodeE (IE n) c.P c.Hs Ln (sE n) (HasTop (IE n) fun b y => ∃ w, ((if b then 0 else 1, y), w) ∈ W) ch s)
    (kv : ∀ y w, ((0, encW y), w) ∈ W → ∃ v, w = .inl v ∧ VOk (IE n) c.P c.Hs c.Au y (uv v))
    (ks : ∀ x w, ((1, encW (sE n x)), w) ∈ W → ∃ e, w = .inr e ∧ (c.euOf L o x e).Ok c.nt c.chid (IE n).o c.P c.r c.d) : EndN ch L o n h uv W :=
  floorN h rl y (fun _ ⟨_, q⟩ => have ⟨v, e, t⟩ := kv _ _ q; ⟨_, v, e ▸ q, t⟩) fun _ ⟨_, q⟩ => have ⟨v, e, t⟩ := ks _ _ q; ⟨v, e ▸ q, t⟩
#print axioms eu_ok
#print axioms floorE
end Cfg
end CompiledCircuits
