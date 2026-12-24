import AuthorizationDebts.AcceptedObjectItemsAuthority
/-! Under the node theorem (node_break, Words): the safety part of the main statement, down to a forged hash row or the tuple of HonC.Tup, and the supply part. The units are computed from the derivations. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits LedgerRules.Safe List Fam
open LedgerRules.RecursiveRows.RecursiveSoundness (T2 core_t2)
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U}
@[simp] theorem T2_cons {a : Safe.Call W} {l} : T2 (a :: l) ↔ (a.1 < 64 ∨ 128 ≤ a.1 ∧ a.1 < 2000) ∧ T2 l := forall_mem_cons
@[simp] theorem T2_app {l m : Cs W} : T2 (l ++ m) ↔ T2 l ∧ T2 m := forall_mem_append
@[simp] theorem T2_nil : T2 ([] : Cs W) := nofun
@[simp] theorem T2_flat {l : List β} {f : β → Cs W} : T2 (l.flatMap f) ↔ ∀ x ∈ l, T2 (f x) := forall_mem_flatMap
@[simp] theorem T2_map {l : List β} {f : β → Safe.Call W} : T2 (l.map f) ↔ ∀ x ∈ l, (f x).1 < 64 ∨ 128 ≤ (f x).1 ∧ (f x).1 < 2000 := forall_mem_map
theorem run_t2 {σ β : Type} {f : σ → β → σ × Bool × Cs W} (h : ∀ s y, T2 (f s y).2.2) : ∀ l s, T2 (run f l s).2.2
  | [], _ => nofun | _ :: l, _ => T2_app.2 ⟨h _ _, run_t2 h l _⟩
theorem st_t2 (s : St W) : T2 (s.calls o P d alg) := T2_app.2 ⟨by
  have u := fun x l => T2.of (ups_tc (o := o) (x := x) (l := l)); have t := fun n l j => T2.of (tree_tc (o := o) (p := false) (q := false) (n := n) (l := l) (j := j))
  cases s <;> simp +decide only [St.own, Lj.calls, Rl.calls, Pw.calls, Kd.calls, Rl.inn, Rl.out, Lj.lf, Lj.ok', lfC, Gw.out, okC, cons_append, T2_cons, T2_app, T2_nil, T2_flat, T2_map, u, t, core_t2, true_and, and_true, implies_true]
  · exact run_t2 (fun _ _ => by simp +decide [owe, Ln.sndC, Ln.tu, Ln.tv, Ln.dr]) _ _
  · exact T2.of chain_tc
  · exact ⟨⟨run_t2 (fun _ _ => by simp +decide [mach]) _ _, run_t2 (fun _ _ => by simp +decide [pace]) _ _⟩, by split; exact nofun; exact u _ _⟩
  · exact ⟨T2.of chain_tc, fun _ _ => T2.of chain_tc⟩, T2.of (Tc_flat.2 fun s _ => step_tc s)⟩
theorem own_t2 {e : Ev W} {c p} : T2 (e.own o P c p) := by
  have := T2.of (st_tc (o := o) (P := P) (c := c) (ls := e.ls) (a := e.a) (p := p))
  simp only [stC, Ev.own, Ev.els, els, cons_append, T2_cons, T2_app, T2_flat, forall_mem_map] at this ⊢
  exact ⟨this.1, this.2.1, fun y m => by cases e.row y.1 <;> simp +decide [wordC, this.2.2 y m]⟩
/-- honest notes with keys and policy; device runs ((height, member pk), au, request); replies (ak, (salt, txid), message) -/
structure HonC (W : Type) where
  notes : List (HN W × Pol W)
  runs : List ((Nat × W) × W × SReq W)
  prs : List (W × (W × W) × W)
variable (o) in
def HonC.h (h : HonC W) : Hon W := ⟨h.notes.map fun x => (x.1, x.2.quo o), h.runs⟩
variable (o P) in
/-- a reply under ak follows a run, on that message, of each listed member with that ak (one pk an ak) -/
def HonC.Logs (h : HonC W) : Prop := ∀ p ∈ h.prs, ∀ x ∈ h.notes, ∀ m ∈ x.2.ms.filter x.2.op, m.2.1 = some p.1 → ∃ r ∈ h.runs, r.1.2 = m.1 ∧ r.2.2.tau = none ∧ r.2.2.msg o P = p.2.2
variable (o P d) in
def HonC.more (h : HonC W) : Cs W := h.notes.flatMap (·.2.calls o d 1) ++ (h.prs.flatMap (fun p => [(1053, [p.2.1.1, p.2.2]), (1057, [o.H 1053 [p.2.1.1, p.2.2], p.2.1.2])]) ++
  h.runs.map fun r => (DomainTagNumber.msg, [r.2.2.hd.m o P, u (val o) P .i_msg_rng ((val o).n2 (.ofNat r.2.2.lo) (.ofNat r.2.2.hi))]))
theorem HonC.t2 (h : HonC W) : T2 (h.more o P d) := T2_app.2 ⟨T2_flat.2 fun x _ => T2_app.2 ⟨fun a m => ((show Tg (polQ o d 1 (x.2.quo o)) by unfold polQ; tg) a m).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩,
  T2_map.2 fun m _ => by unfold Mem.sndC; split <;> simp +decide⟩, by simp +decide⟩
variable (o) (h : HonC W) (X : Box W) (Q : W → W → Prop)
/-- the tuple for member m, as far as N: L on its ak and R (or Ver) on one kd, at an f that no reply in N has -/
def HonC.Tup (N : W × (W × W) × W → Prop) (m : Mem W) : Prop := ∃ ak kd f, m.2.1 = some ak ∧ X.lrel ak kd ∧ Q f kd ∧ ∀ p ∈ h.prs, N p → o.H 1057 [o.H 1053 [p.2.1.1, p.2.2], p.2.1.2] ≠ f
variable (d) in
def HonC.Sg (y : W × W) : Prop := ∀ x ∈ h.notes, (x.2.quo o).au o d = y.1 → x.2.Met fun m => X.sg m.1 y.2 ∨ h.Tup o X Q (·.2.2 ≠ y.2) m
variable (P Hs d) in
/-- No event on words (supply among them); and under each shown nullifier max(1, t) places, on one message g of the txid, each ran on it (agreeing, listing the note),
    or never ran on g and has a hash row on g (forged), or the tuple of HonC.Tup (no reply under its ak has f). -/
def HonC.Safe (J : Nat) (ch : List (Blk W × List (Mt W))) : Prop :=
  Words o P Hs (h.Sg o d X Q) J ch (h.notes.map (·.1)) (h.runs.map (·.2)) ∧
  ∀ x ∈ h.notes, x.1.2.cm o ∈ leafs o ch → ∀ b ∈ LedgerRules.Safe.bodies (ch.map (·.1)), ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → ∃ lo hi : U, let g := msgOf (val o) P (b.m o P) lo hi
    x.2.Met fun m => (∃ r ∈ h.runs, r.1.2 = m.1 ∧ r.2.1 = x.1.1.au ∧ r.2.2.msg o P = g ∧ Agree o P b r.2.2 ∧ x.1.2 ∈ r.2.2.acts true) ∨
      (∀ r ∈ h.runs, r.1.2 = m.1 → r.2.2.tau = none → r.2.2.msg o P ≠ g) ∧ (X.sg m.1 g ∨ h.Tup o X Q (m.2.1 = some ·.1) m)
variable {o h X Q} {F : Fam o P Hs}
theorem Pol.Met.imp {p : Pol W} {Q Q'} (h : p.Met Q) (g : ∀ m ∈ p.ms.filter p.op, Q m → Q' m) : p.Met Q' := let ⟨s, a, b, c, e⟩ := h; ⟨s, a, b, c, fun i m => (e i m).imp fun _ x => ⟨x.1, fun k => g _ (mem_filter.2 ⟨mem_of_getElem? x.1, k⟩) (x.2 k)⟩⟩
theorem Auth.sg {D y} (nc : NC o.H (zero o) D) (s : h.more o P d ⊆ D) (a : Auth o d 1 X D Q y) : h.Sg o d X Q y := fun x m e =>
  (a x.2 (fun _ z => s (mem_append_left _ (mem_flatMap.2 ⟨x, m, z⟩))) e).imp fun _ _ => have s := append_subset.1 (append_subset.1 s).2
    .imp_right fun ⟨ak, kd, _, _, p, q, r, t⟩ => ⟨ak, kd, _, p, q, t, fun z n u v => have i := fun c (j : c ∈ _) => s.1 (mem_flatMap.2 ⟨z, n, j⟩)
      u (cons.inj (cons.inj (nc.args (i _ (.head _)) (r (.head _)) (cons.inj (nc.args (i _ (.tail _ (.head _))) (r (.tail _ (.head _))) v).2).1).2).2).1⟩
theorem HonC.words {D D2 J ch S} (ok : (h.h o).Ok d F) (k : (h.h o).calls d F J ⊆ D) (hJ : P.x ch.length < J) (w : WitClean F.boxed S ch D D2) : Words o P Hs S J ch (h.notes.map (·.1)) (h.runs.map (·.2)) :=
  have c : Safe.Cx o P D := w.elim fun _ w => w.1
  w.words (forall_mem_map.2 fun x m => ⟨(forall_mem_map.1 ok.1 x m).1, fun _ q => k (mem_append_left _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, mem_append_left _ q⟩))⟩)
    (forall_mem_map.2 fun r m => by
      obtain ⟨_, _, _, _, s, e⟩ := ok.2 r m
      have := c.ran (N := F.N r.1.1) (Fam.cx c r.1.1) s fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨r, m, e ▸ q⟩))
      rwa [e] at this) hJ
theorem HonC.safe {J ch} (ok : (h.h o).Ok d F) (lg : h.Logs o P) (v : Words o P Hs (h.Sg o d X Q) J ch (h.notes.map (·.1)) (h.runs.map (·.2))) : h.Safe o P Hs d X Q J ch := by
  have g := forall_mem_map.1 ok.1
  refine ⟨v, fun x m l b mb u mu e => ?_⟩
  obtain ⟨lo, hi, s, r⟩ := v.theft _ (mem_map_of_mem m) l b mb u mu e
  refine ⟨lo, hi, (s x m (g x m).2).imp fun y k z => Classical.or_iff_not_imp_left.2 fun n => ?_⟩
  have n : ∀ q ∈ h.runs, q.1.2 = y.1 → q.2.2.tau = none → q.2.2.msg o P ≠ _ := fun q i j t e => have := r _ (mem_map_of_mem i) t e; n ⟨q, i, j, this.1, e, this.2⟩
  exact ⟨n, z.imp_right fun ⟨_, _, _, p1, p2, p3, p4⟩ => ⟨_, _, _, p1, p2, p3, fun p i j => p4 p i fun e => let ⟨q, a, b, c, f⟩ := lg p i x m y k j; n q a b c (f.trans e)⟩⟩
/-- the units of the stamps: V leaves, S boxes, lifts -/
def unitsC (L : List (Nat × Pack W × Ev W)) : List (Ub W) := L.flatMap fun q => units q.1 (q.2.2.l.flatMap (·.base))
theorem all_true {L : List (Nat × Pack W × Ev W)} (k : ∀ q ∈ L, valid o (F.at' q.1) (upH Hs (F.h q.1)) d alg X q.2.2.l) : AllTrue F.boxed (fun _ => True) (unitsC L) := fun t e m => by
  obtain ⟨q, i, m⟩ := mem_flatMap.1 m
  obtain ⟨s, j, m⟩ := mem_flatMap.1 ((mem_append.1 m).resolve_left (by simp))
  have r := leaf_b (k q i) s j
  cases s <;> cases m <;> try contradiction
  all_goals obtain ⟨l, r⟩ := Option.isSome_iff_exists.1 r; exact forall_mem_singleton.2 ⟨l, r, fun _ _ => trivial⟩
end
variable {net chid pk Kp P a} {v : Nat → Dial} (k : DialOk P v) {X : Box W4} {vr : W4 → W4 → Prop}
  {Ln : Lane W4} {ch : List (Blk W4 × List (Mt W4))} {s : ChainCircuits.St W4 (Win W4 × Ch W4)} {B : Cs W4} (hB : Tg B) {hon : HonC W4} (ho : (hon.h (opsQuadK net chid pk Kp)).Ok a (famQ net chid pk Kp a k))
  (h : NodeO (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp a k).sch Ln ch s) {c : Nat} {L : List (Nat × Pack W4 × Ev W4)} (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ L)
include hB ho h cv
theorem whole_base {S} : let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ (hon.h o).calls a F J); let Y := unitsC L
    (NC o.H (zero o) (C ++ Y.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ L, let Q := F.at' q.1; let H := upH ((v 0).h P) (F.h q.1); let us := q.2.2.l.flatMap (·.base); valid o Q H a 1 X q.2.2.l ∧ OrBad o.H (zero o) (q.2.2.own o Q c q.2.1 ++ hon.more o P a) q.2.2.l (·.calls o Q a 1)
      (∀ f ∈ q.2.1.facts o Q, match f with | .s y => ∃ w, .s y w ∈ us ∧ (R o Q H box (.s y) (.s w)).isSome ∧ S (w.au, w.msg (val o) Q y) | f => Held o Q H box us f)) →
    (∃ q ∈ L, OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (q.2.2.own o (F.at' q.1) c q.2.1 ++ hon.more o P a) q.2.2.l (·.calls o (F.at' q.1) a 1) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) Y (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C Y (cl1 a F)
      (Words o P ((v 0).h P) S J ch (hon.notes.map (·.1)) (hon.runs.map (·.2)))) := by
  intro o F J C Y f g
  have tr := all_true (F := F) fun q m => (g q m).1
  refine Classical.or_iff_not_imp_left.2 fun n => (node_break (F := F.boxed) (cl := cl1 a F) (cl2 := cl2 F) k.base.1 (readsQuad ..) (Tg_app.2 ⟨hB, Hon.tg (scQuad k) _ _⟩) (fun x _ => tgCl k x) (filesQuad k h) (fun x m c q => ?_) h
    fun nc => ⟨f nc, fun l r e y m z q => ?_⟩).imp (·.imp (HonC.words ho (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega)))
  · obtain ⟨t, hr, e, ps, rs, ok, q⟩ := cl2_ok _ tr m q
    exact rows_wf (P := upP P (v t).par) (d := (v t).d) (m := (v t).m) (hr := hr) (x := e) (ps := ps) (rs := rs) (k.each t).1 ok c q
  obtain ⟨p, u, m⟩ := mem_flatten.1 m; obtain ⟨e, u⟩ := cv l r e p u
  have w := ((g _ u).2.enc _ (fun a d => opsQuad_other _ _ _ _ (by omega) a.2)
    (fun _ _ x y e => have := input_inj (by omega) (by omega) (congrArg (·.flatMap w4.enc) e); Prod.ext this.2.2.2.1 this.2.2.2.2) (T2_app.2 ⟨own_t2, hon.t2⟩) fun s _ => st_t2 s).resolve_right (fun b => n ⟨_, u, .inr b⟩) z (mem_flatMap.2 ⟨y, m, q⟩)
  have i : units r.length (e.l.flatMap (·.base)) ⊆ Y := fun _ j => mem_flatMap.2 ⟨_, u, j⟩
  cases z with
  | v x =>
    obtain ⟨w, p, s⟩ := Backed.cover (a := a) (F := F.boxed) (Sg := fun _ => True) (C := C) (C2 := clear2 F ch) (fun e y m j => let ⟨_, r, _⟩ := tr _ e m y j; ⟨Option.isSome_of_eq_some r, fun _ _ _ _ => trivial⟩)
      (Held.backed (F := F.boxed) i (fact_vs q) w)
    exact ⟨w, ⟨p.1, nofun⟩, s⟩
  | s x =>
    obtain ⟨w, j, p, t⟩ := w
    exact ⟨.s w, ⟨p, by rintro _ _ ⟨⟩ ⟨⟩; exact t⟩, fun _ z => mem_append_right _ (mem_flatMap.2 ⟨.inl (_, .inr (.s x, .s w)),
      i (mem_append_right _ (mem_flatMap.2 ⟨_, j, .head _⟩)), mem_append_left _ ((tab_sub (P := F.at' r.length) (.head _)).1 z)⟩), nil_subset _⟩
  | d => exact (fact_vs q _ _ rfl).elim
/-- Main theorem, safety part. L lists the chain's stamps, each with Ev.Ok and no step at b = 1 (blocks: vr = False). Then HonC.Safe holds, unless listed calls contain a collision or a preimage of 0:
    of BLAKE3, among a stamp's calls, the honest calls and two steps, or on the node theorem's lists; or of Kp. -/
theorem whole_debts (lg : hon.Logs (opsQuadK net chid pk Kp) P) (ha : a < 64) (hf : X.fr = false) :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ (hon.h o).calls a F J); let Y := unitsC L
    (NC o.H (zero o) (C ++ Y.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ L, q.2.2.Ok o (F.at' q.1) (upH ((v 0).h P) (F.h q.1)) a 1 X vr c q.2.1 ∧ stps o (F.at' q.1) q.2.2.l = []) →
    (∃ q ∈ L, OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (q.2.2.own o (F.at' q.1) c q.2.1 ++ hon.more o P a) q.2.2.l (·.calls o (F.at' q.1) a 1) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) Y (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C Y (cl1 a F)
      (hon.Safe o P ((v 0).h P) a X (fun t k => X.rr t k ∨ vr t k) J ch)) := fun f g =>
  (whole_base k hB ho h cv f fun q m => ⟨(g q m).1.1, (Ev.sound ((famQ net chid pk Kp a k).ok _) (opsQuad_num _ _ _ _) (g q m).1 ha hf (g q m).2).imp fun w z n => by
    have u := w.2 z n
    cases z with
    | s => exact u.imp fun _ t => ⟨t.1, t.2.1, t.2.2.sg w.1 fun _ z => mem_append_left _ (mem_append_right _ z)⟩
    | _ => exact u⟩).imp_right (·.imp (·.imp (HonC.safe ho lg)))
/-- Main theorem, supply part: every hash row, link and row passes, plain children are not opened, Ver is not run; all clauses of Words stand but the signature in 'theft'. -/
theorem whole_debts_supply {tf} : let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ (hon.h o).calls a F J); let Y := unitsC L
    (NC o.H (zero o) (C ++ Y.flatMap (cl1 a F)) → Fresh ch) →
    (∀ q ∈ L, q.2.2.Ok o (F.at' q.1) (upH ((v 0).h P) (F.h q.1)) a 1 ⟨fun _ _ => true, fun _ _ => true, fun _ _ => true, tf, true⟩ (fun _ _ => True) c q.2.1 ∧ stps o (F.at' q.1) q.2.2.l = []) →
    (∃ q ∈ L, OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) (q.2.2.own o (F.at' q.1) c q.2.1 ++ hon.more o P a) q.2.2.l (·.calls o (F.at' q.1) a 1) False) ∨
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) Y (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C Y (cl1 a F)
      (Words o P ((v 0).h P) (fun _ => True) J ch (hon.notes.map (·.1)) (hon.runs.map (·.2)))) := fun f g =>
  whole_base k hB ho h cv f fun q m => ⟨(g q m).1.1, (Ev.supply ((famQ net chid pk Kp a k).ok _) (opsQuad_num _ _ _ _) (g q m).1 (fun _ _ _ => rfl) (g q m).2).imp fun w z n => by
    have u := w z n
    cases z with
    | s => exact u.imp fun _ t => ⟨t.1, t.2, trivial⟩
    | _ => exact u⟩
end LedgerRules.RecursiveRows.WideDebts
#print axioms LedgerRules.RecursiveRows.WideDebts.whole_debts
#print axioms LedgerRules.RecursiveRows.WideDebts.whole_debts_supply
