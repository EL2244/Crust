import LedgerRules.LaneFresh
import LedgerRules.Press
/-! The node with the lane's duties. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {R : ChainCircuits.Reads W} {Sg : Nat → W → Prop} {val iss : Nat → Nat} {c : List (LBlk W)}
variable (o R Sg) in
/-- section x of a screen against section x' read in block y for the head (m, vbal): one digest, and x' is paid, filed and signed;
    the mixed cases are preimages of 0 -/
def Tied (y : LBlk W) (m : W) (vbal : Int) : Option R.Sec → Option R.Sec → Prop
  | none, none => vbal = 0
  | some a, some b => R.dig a = R.dig b ∧ (b, m, vbal) ∈ R.secs y ∧ R.out b + worth (R.mints m vbal b) ≤ R.vin b + vbal ∧
      R.mints m vbal b ⊆ y.2.2 ∧ ∀ i ∈ R.ids b, Sg i m
  | some a, none | none, some a => R.dig a = zero o
/-- Where vbal goes: a press opened x for this head, the lane read x' for the mined body. -/
theorem lane_shown (p : Paid o R Sg val iss c) {y} (my : y ∈ c) {h : Hd W} {x x' s fee} (e : R.surplus o P h x = some s)
    (m : ((⟨h.m o P, h.lane, h.coin, toInt h.vbal, fee⟩ : LHead W), x') ∈ y.2.1.zip (R.read y.1).1) : Tied o R Sg y (h.m o P) (toInt h.vbal) x x' := by
  have t := all_eq_true.1 (Bool.and_eq_true_iff.1 (p.tie y my)).2 _ m
  cases x <;> cases x' <;>
    simp only [ChainCircuits.Reads.surplus, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at t e
  · exact t.2
  · exact t.1.symm.trans e.1.1.1
  · exact e.1.1.1.symm.trans t.1.1
  · next a b =>
    have u : (b, h.m o P, toInt h.vbal) ∈ R.secs y := mem_append_left _ (mem_filterMap.2 ⟨_, m, rfl⟩)
    exact ⟨e.1.1.1.symm.trans t.1, u, of_decide_eq_true (all_eq_true.1 (p.fund y my) _ u), fun _ g => p.owed y my ▸ mem_flatMap.2 ⟨_, u, g⟩, p.sig y my _ u⟩
theorem body_tied {x s ls b} {ch : List (Blk W × List (Mt W))} (n : ls.length = ch.length) (p : Paid o R Sg val iss (lblks o P ls ch))
    (mb : b ∈ bodies (ch.map (·.1))) (u : R.surplus o P b.toHd x = some s) : ∃ y ∈ lblks o P ls ch, ∃ x',
    (⟨b.m o P, b.lane, b.coin, toInt b.vbal, b.fee.toNat⟩, x') ∈ y.2.1.zip (R.read y.1).1 ∧ Tied o R Sg y (b.m o P) (toInt b.vbal) x x' := by
  simp only [bodies, mem_flatMap, mem_reverse, mem_map] at mb
  obtain ⟨_, ⟨l, ml, rfl⟩, z, mz, rfl⟩ := mb
  rw [← map_snd_zip (l₂ := ch) (Nat.le_of_eq n.symm)] at ml
  obtain ⟨⟨lb, l⟩, m, rfl⟩ := mem_map.1 ml
  have my : (lb, l.1.heads o P, l.2) ∈ lblks o P ls ch := by rw [lblks, ← map_uncurry_zip_eq_zipWith]; exact mem_map_of_mem m
  have t := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (p.tie _ my)).1).1
  obtain ⟨⟨_, x'⟩, g, ⟨⟩⟩ := mem_map.1 (map_fst_zip (Nat.le_of_eq t.symm) ▸ mem_map_of_mem mz :
    (⟨z.1.m o P, z.1.lane, z.1.coin, toInt z.1.vbal, z.1.fee.toNat⟩ : LHead W) ∈ ((l.1.heads o P).zip (R.read lb).1).map Prod.fst)
  exact ⟨_, my, x', g, lane_shown p my u g⟩
/-- the same from the press: it held the change or signed the lane, on the head of a mined body b -/
theorem press_paid {Q d sd chk k en ln q x r ls b} {ch : List (Blk W × List (Mt W))} (on : ∀ k, P.off k = false) (n : ls.length = ch.length)
    (p : Paid o R Sg val iss (lblks o P ls ch)) (e : pressN o (upP P Q) d sd R chk k en ln q x = some r) (f : q.fee.isSome || ln.isSome)
    (mb : b ∈ bodies (ch.map (·.1))) (hd : q.hd = b.toHd) : ∃ s, r.2 = some (x, s) ∧ R.surplus o P q.hd x = some s ∧ ∃ y ∈ lblks o P ls ch, ∃ x',
    (⟨b.m o P, b.lane, b.coin, toInt b.vbal, b.fee.toNat⟩, x') ∈ y.2.1.zip (R.read y.1).1 ∧
    Tied o R Sg y (b.m o P) (toInt b.vbal) x x' := by
  obtain ⟨s, u, v⟩ := (pressN_inv _ (upP P Q) _ _ _ on e).2.1 f
  exact ⟨s, v, u, body_tied n p mb (hd ▸ u :)⟩
/-- The press is a run in the sense of Hon.Ok, under avk, and signs one pair only -/
theorem press_run {Q d sd chk k en ln q x r} (on : ∀ k, P.off k = false) (e : pressN o (upP P Q) d sd R chk k en ln q x = some r) :
    (∃ Au ck s out, ChainCircuits.sign o (upP P Q) Au ck s q = some out ∧ Au.au o s = k.avk o d sd) ∧ ∀ y ∈ r.1.2.2, q.tau = none ∧ y = (k.key, q.msg o P) := by
  have e := (pressN_inv _ (upP P Q) _ _ _ on e).1
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, _, _, _, _, _, ⟨_, s0⟩, e, g⟩ := e
  refine ⟨⟨_, _, _, _, e, rfl⟩, fun y m => ?_⟩
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (g ▸ m :)
  cases (Option.ite_none_right_eq_some.1 e).2
  cases t : q.tau <;> simp only [t] at mz
  · cases mem_singleton.1 mz; exact ⟨rfl, rfl⟩
  · cases mz
/-- Total supply. The lane's unspent outputs + the pool's counter never pass the issuance. -/
theorem held_total {ls made} {ch : List (Blk W × List (Mt W))} (n : ls.length = ch.length) (p : Paid o R Sg val iss (lblks o P ls ch))
    (h : ChainCircuits.Reads.Held R made val (lblks o P ls ch)) : let c := lblks o P ls ch
    ((((c.flatMap (fun y => (R.secs y).flatMap made)).filter (·.1 ∉ c.flatMap R.ins)).map (·.2)).sum : Nat) + counter ch ≤
      (((range ch.length).map iss).sum : Nat) := by
  have t := paid_total n p
  have u := p.once.1
  generalize lblks o P ls ch = c at h t u
  have k : ∀ y ∈ c, (∀ i ∈ R.ins y, (i, val i) ∈ c.flatMap (fun y => (R.secs y).flatMap made)) ∧ ∀ x ∈ R.secs y, ((made x).map (·.2)).sum = R.out x.1 :=
    fun y m => by
      obtain ⟨a, r, rfl⟩ := append_of_mem m
      exact (h.2 y r (suffix_append ..)).imp_left fun g i q => by rw [flatMap_append]; exact mem_append_right _ (g i q)
  have a := sum_le_of (subperm_of_subset (l₁ := (c.flatMap R.ins).map (fun i => (i, val i)) ++
      (c.flatMap (fun y => (R.secs y).flatMap made)).filter (·.1 ∉ c.flatMap R.ins))
    (nodup_append.2 ⟨.of_map Prod.fst (by simpa [Function.comp_def] using u), (Nodup.of_map _ h.1).filter _, fun _ a _ b e => by
      obtain ⟨i, q, rfl⟩ := mem_map.1 a; subst e; exact of_decide_eq_true (mem_filter.1 b).2 q⟩)
    (append_subset.2 ⟨fun _ a => by obtain ⟨i, q, rfl⟩ := mem_map.1 a; obtain ⟨y, m, q⟩ := mem_flatMap.1 q; exact (k y m).1 i q, filter_sublist.subset⟩))
  have b : laneValue R val c + (((c.flatMap R.ins).map val).sum : Nat) = (((c.flatMap fun y => (R.secs y).flatMap made).map (·.2)).sum : Nat) := by
    replace k := fun y m => (k y m).2
    clear a h t u
    induction c with
    | nil => rfl
    | cons y c ih =>
      have ih := ih fun z m => k z (.tail _ m)
      have : (((R.secs y).flatMap made).map (·.2)).sum = ((R.secs y).map (R.out ·.1)).sum := by
        replace k := k y (.head _)
        clear ih
        generalize R.secs y = l at k; induction l <;> simp_all
      simp only [laneValue, map_cons, sum_cons, flatMap_cons, map_append, sum_append, this] at ih ⊢; omega
  simp only [map_append, sum_append, map_map, Function.comp_def] at a ⊢
  have : (map (fun x => val x) (c.flatMap R.ins)).sum = (map val (c.flatMap R.ins)).sum := rfl
  omega
end
/-- the toy's digest binds, off collisions among listed calls -/
theorem digToy {o : Ops W4} {D a b} (nc : NC o.H (zero o) D) (x : (DomainTagNumber.ln, .z :: toWords (secC.enc a)) ∈ D) (y : (DomainTagNumber.ln, .z :: toWords (secC.enc b)) ∈ D)
    (ka : secC.ok a ∧ (secC.enc a).length < 2 ^ 256) (kb : secC.ok b ∧ (secC.enc b).length < 2 ^ 256) :
    (readsGap o).dig a ≠ zero o ∧ ((readsGap o).dig a = (readsGap o).dig b → a = b) :=
  ⟨nc.ne x, fun e => wordsB_inj secC ka.1 kb.1 ka.2 kb.2 (cons.inj (nc.args x y e).2).2⟩
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {Ver : W4 × W4 → Prop} {X : List (Ub W4)} (tr : AllTrue (famQ net chid pk Kp a k) Ver X)
  {Lb : LaneB W4} {ch : List (Blk W4 × List (Mt W4))} {s : St W4 (Win W4 × Ch W4) × Lb.S} {B : List (Call W4)} (hB : Tg B)
  {hon : Hon W4} (ho : hon.Ok a (famQ net chid pk Kp a k))
include tr hB ho
/-- The end, with the lane's duties (Paid under the reading R; lane1_paid for the toy lane): no event on words, the duties, total supply. -/
theorem whole_paid {L Check xs} {R : ChainCircuits.Reads W4} {Sg val iss} (h : AcceptedN (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L Lb Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls a F J); let lv := lblks o P (xs.map (·.2.1)) ch
    (NC o.H (zero o) B → Lb.Run lv s.2 → Paid o R Sg val iss lv) →
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Knows o F.at' L Check (xs.map (·.2.2)) ch (Ans o X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch ∧ Paid o R Sg val iss lv ∧ 0 ≤ counter ch ∧
        laneValue R val lv + counter ch ≤ (((range ch.length).map iss).sum : Nat))) := by
  intro o F J C lv f g
  have r := h.split.2.run
  have p := fun nc : NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) =>
    f (nc.mono fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_right _ q)))) r.1
  exact (nodeQuad k tr (Tg_app.2 ⟨Tg_app.2 ⟨stmtC_tg _ _ _, hB⟩, Hon.tg (scQuad k) _ _⟩) h.split.1.toNode fun nc => ⟨(paid_fresh r.2 (p nc)).1,
    h.split.1.cover ⟨nc, opsQuad_num _ _ _ _, k.base.1⟩ (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_append_left _ q))))
      ((g nc).imp fun _ _ ⟨e, m, i⟩ => hasQuad k tr nc m (by cases e <;> exact i))⟩).imp (·.imp fun w => have nc := w.elim fun _ w => w.1.nc
    ⟨Hon.safe ho (Hon.words ho (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (Nat.lt_add_of_pos_right (by decide)) w),
      p nc, (paid_fresh r.2 (p nc)).2, paid_total r.2 (p nc)⟩)
/-- the toy lane: the lane is asked only for its ideal tests sg, val -/
theorem whole_toy {L Check xs} {R : ChainCircuits.Reads W4} {sg val iss hw s} (h : AcceptedN (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch L
    (lane1 (opsQuadK net chid pk Kp) P R sg val iss hw) Check xs ch s) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2
    let C := clear1 F ch ++ (stmtC (o := o) F.at' L ch ++ B ++ hon.calls a F J); let lv := lblks o P (xs.map (·.2.1)) ch
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Knows o F.at' L Check (xs.map (·.2.2)) ch (Ans o X L)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 a F)
      (hon.Safe o P ((v 0).h P) a Ver J ch ∧ Paid o R (sg · · = true) val iss lv ∧ 0 ≤ counter ch ∧
        laneValue R val lv + counter ch ≤ (((range ch.length).map iss).sum : Nat))) :=
  whole_paid k tr hB ho h fun _ r => (lane1_paid _ P R k.base.1.on r).1
end LedgerRules.Safe
#print axioms LedgerRules.Safe.whole_paid
#print axioms LedgerRules.Safe.whole_toy
#print axioms LedgerRules.Safe.press_paid
#print axioms LedgerRules.Safe.held_total
