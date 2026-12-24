import LedgerRules.ClosedInstance
import LedgerRules.SafeTrace
import LedgerRules.SafeEndStatement
import LedgerRules.StateSize
import LedgerRules.SpreadEvidence
import LedgerRules.VirtualSlotNatural
/-! Clauses of the ledger theorems, each joined into one statement: authority with the group of the spend, the pruned rule with 4-ary epoch trees,
    lifts, the end of a version's life, and the finder's lists of the closed instance. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam PrunedWindows
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
section
variable {F : Fam o P Hs} {Sg : W × W → Prop} {D : List (Call W)} {z : WB W} {a : AP W} {K : PK W} {d : Nat} {alg : U}
/-- Fam.authority, with the range holding the group k of the spend -/
theorem Fam.authority_group (c : Cx o P D) (h : F.B Sg D z) {k} (lt : k < z.c) (m : a ∈ z.cell o (F.at' z.t) k) (s : a.p.sp = true)
    (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) :
    ∃ lo hi : U, (lo ≤ .ofNat k ∧ .ofNat k < hi) ∧ Sg (K.au, msgOf (val o) P (z.b.m o P) lo hi) ∧
      ∀ au q ks, Dev o P D au q ks → q.tau = none → q.msg o P = msgOf (val o) P (z.b.m o P) lo hi →
        au = K.au ∧ q.hd = z.b.toHd ∧ k ∈ rng q ∧ a.note o P ∈ q.acts true ∧ Shown o (F.at' z.t) z q := by
  have c' := cx (F := F) c z.t
  refine ⟨_, _, (h.s k lt).1.rng, c'.owner h lt m s kc pk ▸ (h.s k lt).2.2, fun au q ks v t e => ?_⟩
  have v := c'.dev c v
  obtain ⟨hd, g⟩ := c'.press_range h v lt t e
  exact ⟨c'.press_owner h v hd g m s kc pk, hd, g, (c'.shown h v hd).spend g m s, c'.shown h v hd⟩
/-- with a policy p of the account written out: max(1, t) seats have a signature that verifies on that message -/
theorem Fam.authority_seats {Ver} {p : Quo W} (c : Cx o P D) (h : F.B (SgQ o d alg Ver D) D z) {k} (lt : k < z.c) (m : a ∈ z.cell o (F.at' z.t) k)
    (s : a.p.sp = true) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) (pc : polQ o d alg p ⊆ D) (au : p.au o d alg = K.au) :
    ∃ lo hi : U, (lo ≤ .ofNat k ∧ .ofNat k < hi) ∧ (Met p fun y => Ver (y, msgOf (val o) P (z.b.m o P) lo hi)) ∧
      ∀ au q ks, Dev o P D au q ks → q.tau = none → q.msg o P = msgOf (val o) P (z.b.m o P) lo hi →
        au = K.au ∧ q.hd = z.b.toHd ∧ k ∈ rng q ∧ a.note o P ∈ q.acts true ∧ Shown o (F.at' z.t) z q :=
  let ⟨lo, hi, r, g, e⟩ := Fam.authority_group c h lt m s kc pk; ⟨lo, hi, r, g p pc au, e⟩
/-- the same when every group's S is the spread statement -/
theorem Fam.authority_spread {Ver r} {p : Quo W} (c : Cx o P D) (rl : r < 2 ^ 32) (h : F.B Sg D z)
    (sp : ∀ k < z.c, SpOk o (F.at' z.t) (upH Hs (F.h z.t)) D r d alg Ver (z.b.spub o (F.at' z.t) k) (z.sw k)) {k} (lt : k < z.c) (m : a ∈ z.cell o (F.at' z.t) k)
    (s : a.p.sp = true) (kc : keyC o K ⊆ D) (pk : (a.note o P).pk = K.pk o P) (pc : polQ o d alg p ⊆ D) (au : p.au o d alg = K.au) :
    ∃ lo hi : U, (lo ≤ .ofNat k ∧ .ofNat k < hi) ∧ (Met p fun y => Ver (y, msgOf (val o) P (z.b.m o P) lo hi)) ∧
      ∀ au q ks, Dev o P D au q ks → q.tau = none → q.msg o P = msgOf (val o) P (z.b.m o P) lo hi →
        au = K.au ∧ q.hd = z.b.toHd ∧ k ∈ rng q ∧ a.note o P ∈ q.acts true ∧ Shown o (F.at' z.t) z q :=
  Fam.authority_seats c (BOk.spread (Fam.cx c z.t) rl h sp) lt m s kc pk pc au
/-- Hon.safe on a witnessed chain on which every group's S is the spread statement -/
theorem Hon.safe_spread {Ver r D2 J ch Z} {h : Hon W} (c : Cx o P D) (rl : r < 2 ^ 32) (nc : NC o.H (zero o) D2) (e : Z.map (·.b) = bodies (ch.map (·.1)))
    (w : (F.split D2 nc).Ok Sg D (leavesM (ch.map (mb o))) (viewsM o P (ch.map (mb o))) Z (mkM o P ch))
    (sp : ∀ z ∈ Z, ∀ k < z.c, SpOk o (F.at' z.t) (upH Hs (F.h z.t)) D r d 1 Ver (z.b.spub o (F.at' z.t) k) (z.sw k))
    (ok : h.Ok d F) (k : h.calls d F J ⊆ D) (hJ : P.x ch.length < J) : h.Safe o P Hs d Ver J ch :=
  Hon.safe ok (Hon.words ok k hJ ⟨nc, c, Z, e, { w with body := fun z m => (w.body z m).imp_left fun b => BOk.spread (Fam.cx c z.t) rl b (sp z m) }, w.ledger c⟩)
end
section
variable {cv : Bool} {d m K : Nat} {vs : List (View W)} {as : List (Anc W)}
/-- The unpruned rule: room, one anchor a stamp, the tests on each body, and no dated word in the set of its date, over the whole chain. -/
def Unpruned (o : Ops W) (P : Par) (Hs : Hist) (vs : List (View W)) (as : List (Anc W)) (b : Blk W) (ms : List W) : Prop :=
  (vs.length + 1 < 2 ^ P.dH ∧ (b.leaves ++ ms).length ≤ P.room ∧ (!P.one || b.all Pack.one) = true) ∧
  (∀ y ∈ b.flatten, BodyOk o P Hs as vs.length y) ∧ (∀ g ∈ (b.view o P ms).pairs, ∀ x ∈ dated g, x.2 ∉ setOf P false vs x.1) ∧
  (b.view o P ms).pairs.Pairwise fun u v => ∀ x ∈ dated v, ChainCircuits.pick P false vs.length x.1 u ≠ some x.2
/-- With the 4-ary epoch trees, the pruned validator accepts exactly what the unpruned rule accepts. -/
theorem quad_accepts (hP : P.Ok) (law : ChainCircuits.Sound o P (hQuad P false cv d m K)) {s} (h : Spec o P (hQuad P false cv d m K) vs as s) {b ms} :
    (∃ s', apply o P (hQuad P false cv d m K) s b ms = .ok s') ↔ Unpruned o P (hQuad P false cv d m K) vs as b ms := by
  obtain ⟨w, r, e, _⟩ := runQuad_hist (two := false) o hP nofun h.run
  have i := PrunedWindows.run_inv o false hP r
  have key : ∀ (a : vs.length + 1 < 2 ^ P.dH ∧ (b.leaves ++ ms).length ≤ P.room ∧ (!P.one || b.all Pack.one) = true)
      (k : ∀ y ∈ b.flatten, BodyOk o P (hQuad P false cv d m K) as vs.length y), ∀ g ∈ (b.view o P ms).pairs, P.fit false vs.length g :=
    fun a k => (fits_of hP h.anc a.1 a.2.1 k).2.2
  have es : s.hs = (w.strip, s.hs.2) := Prod.ext e rfl
  constructor
  · rintro ⟨s', a⟩
    obtain ⟨a, k, hs, st, _⟩ := (h.apply_iff hP law).1 a
    rw [es] at st
    obtain ⟨w', q, _⟩ := (stepQd o hP (key a k) w _).1 _ st
    rw [i.st] at q
    exact ⟨a, k, ((step_winOf o false hP (allFit_snoc false i.fit (key a k)) (key a k)).1 q).2⟩
  · rintro ⟨a, k, u⟩
    have q := (step_winOf o false hP (allFit_snoc false i.fit (key a k)) (key a k)).2 ⟨rfl, u⟩
    rw [← i.st] at q
    obtain ⟨hs, st⟩ := (stepQd (cv := cv) (d := d) (m := m) (K := K) o hP (key a k) w s.hs.2).2 _ q
    exact ⟨_, (h.apply_iff hP law).2 ⟨a, k, hs, es ▸ st, rfl⟩⟩
/-- Its sets and links are functions of the chain, and it holds at most (2E - 1) n words and 2E anchors. -/
theorem quad_state (hP : P.Ok) (law : ChainCircuits.Sound o P (hQuad P false cv d m K)) {s} (h : Spec o P (hQuad P false cv d m K) vs as s) :
    s.hs.1 = (winOf o P false vs).strip ∧ s.hs.2.Is o P false vs ∧ s.ancs.length ≤ 2 * P.E ∧
    ∀ n, (∀ v ∈ vs, v.pairs.length ≤ n) → words s.hs.1 ≤ (2 * P.E - 1) * n := by
  obtain ⟨w, r, e, c⟩ := runQuad_hist (two := false) o hP nofun h.run
  have i := PrunedWindows.run_inv o false hP r
  exact ⟨i.st ▸ e, c, Nat.le_trans (Nat.le_add_right ..) (h.ancs_len law).2, fun n k => by rw [e]; have := words_state_bound o hP i k; exact this⟩
/-- From public data, anyone builds a lift that passes, from any earlier anchor of the same epoch or the one before. -/
theorem lift_made {X} (hP : P.Ok) {a : Arch W X} (h : Ancs o P Hs vs a.ancs) {n0 n} (l : n0 < n) (ln : n ≤ vs.length) (x : P.x n ≤ P.x n0 + 1) :
    ∃ w a0 an, a.lift o P n0 n = some w ∧ a.ancs[n0]? = some a0 ∧ a.ancs[n]? = some an ∧ unlift o P (an.word o P) [w] = some (a0.word o P) :=
  let ⟨w, e⟩ := Option.isSome_iff_exists.1 (lift_some h l ln x); let ⟨a0, an, p, q, _, _, u⟩ := lift_valid hP h e
  ⟨w, a0, an, e, p, q, u []⟩
/-- A version of epoch e is refused from height (e + 2) E on. -/
theorem version_ends (hP : P.Ok) (law : ChainCircuits.Sound o P Hs) {s s' b ms} (h : Spec o P Hs vs as s) (a : apply o P Hs s b ms = .ok s') :
    ∀ y ∈ b.flatten, vs.length < (y.1.x.toNat + 2) * P.E := fun y m => by
  have := ((h.apply_inv hP law a).1 y m).age; have := law.exp.2 y.1.x.toNat; omega
end
section
variable (net : UInt64) (chid pk : W4) (Kp : List U → W4) (a : Nat) {v : Nat → Dial} (k : DialOk P v)
local notation "oK" => opsQuadK net chid pk Kp
local notation "FF" => famQ net chid pk Kp a k
/-- The closed instance, after any schedule: the next block is accepted exactly under the unpruned rule, and the state is this function of the chain. -/
theorem chain_accepts {ch s} (c : ChainS oK P ((v 0).h P) (FF).sch ch s) : let Q := (FF).at' ch.length; let H := (v ch.length).h Q
    let vs := viewsM oK P ch; let as := (archS oK P ((v 0).h P) (FF).sch ch).ancs
    (∀ b, (∃ s', applyS oK P ((v 0).h P) (FF).sch s b = .ok s') ↔ Unpruned oK Q H vs as b.1 b.2) ∧
    s.hs.1 = (winOf oK Q false vs).strip ∧ s.hs.2.Is oK Q false vs ∧ s.ancs.length ≤ 2 * P.E ∧
    ∀ n, (∀ x ∈ vs, x.pairs.length ≤ n) → words s.hs.1 ≤ (2 * P.E - 1) * n := by
  intro Q H vs as
  have n := c.n (FF).sch_ok
  have h : Spec oK Q H vs as s := c.spec (FF).sch_ok (v ch.length).par H
  have law := hQuad_sound (two := false) oK (k.each ch.length).1 nofun (v ch.length).d (v ch.length).m (v ch.length).R (opsQuad_ord net chid pk Kp) (opsQuad_num net chid pk Kp)
    (opsQuad_split net chid pk Kp (k.each ch.length).1)
  exact ⟨fun b => by unfold applyS; rw [n]; exact quad_accepts (k.each _).1 law h, quad_state (k.each _).1 law h⟩
open CallTrace in
/-- The closed instance: what the finder lists for a true witness, its signature rows included, is evaluated by the relation. -/
theorem closed_log {t y} (r : (R oK ((FF).at' t) (upH ((v 0).h P) ((FF).h t)) ((FF).Au t) y.1 y.2).isSome) :
    witC ((FF).N t).sc y ++ authC a oK y ⊆ logR oK ((FF).at' t) (upH ((v 0).h P) ((FF).h t)) ((FF).Au t) y := by
  have ok := (FF).ok t
  have l := hQuad_hlog (two := false) (cv := true) (hl := nofun) (d := (v t).d) (m := (v t).m) (K := (v t).R) (ho := opsQuad_ord net chid pk Kp) (hn := opsQuad_num net chid pk Kp)
    (sp := opsQuad_split net chid pk Kp (k.each t).1) (k.each t).1
  have hl : HLog ((FF).N t).toSound := ⟨l.nf, l.chk, fun _ _ => nil_subset _, fun _ _ _ => nil_subset _⟩
  refine append_subset.2 ⟨?_, ?_⟩
  · cases u : (v t).u with
    | none =>
      have e : ((FF).at' t).vt = .empty := by show (v t).par.vt = _; rw [Dial.par, u]; rfl
      refine Subset.trans (fun c m => ?_) (witC_log ok.on (hl.plain (e ▸ rfl)) (e ▸ empty_nat) r)
      obtain ⟨_ | _ | _, _ | _ | _⟩ := y <;> try exact m
      simpa [witC, callsV, Pos.isV, e, Virt.empty, val, Slot.plain, Slot.sc] using m
    | some x =>
      have e : ((FF).at' t).vt = virtLock x.1 x.2 := by show (v t).par.vt = _; rw [Dial.par, u]; rfl
      exact witC_log ok.on (hl.u e) (e ▸ virtLock_nat ..) r
  · obtain ⟨_ | _ | _, _ | _ | _⟩ := y <;> first | exact rowsQ_log ok.on r | exact nil_subset _ | cases r
end
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Fam.authority_seats
#print axioms LedgerRules.Safe.quad_accepts
#print axioms LedgerRules.Safe.quad_state
#print axioms LedgerRules.Safe.lift_made
#print axioms LedgerRules.Safe.version_ends
#print axioms LedgerRules.Safe.Fam.authority_spread
#print axioms LedgerRules.Safe.Hon.safe_spread
#print axioms LedgerRules.Safe.chain_accepts
#print axioms LedgerRules.Safe.closed_log
