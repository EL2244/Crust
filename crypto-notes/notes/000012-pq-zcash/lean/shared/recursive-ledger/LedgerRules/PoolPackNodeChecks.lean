import LedgerRules.PartialPoolView
/-! On honest runs the node's checks never fire: from designPS to the node, pool packs shown. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestNode
open LedgerRules.ChainCircuits TwoOrders TwoOrders.WireForms List
open LedgerRules.Criterion.UnseenMerges.RefuseUnsorted (uncut srt dor dor_iff)
open LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestTransfer (pasM hon)
variable {P : Par} {two em : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt : Term → Term → Bool}
variable (P two R lt) in
abbrev cP := WireForms.DroppedParts.pf (symOps lt) (cG P two R lt) (fS P two R lt)
variable (P two R lt) in
abbrev f0 : WireForms.Alt (cP P two R lt) := ⟨(cP P two R lt).docPack, (cP P two R lt).docBlk, (cP P two R lt).mkBlk, (cP P two R lt).agg⟩
variable (P two em R lt) in
abbrev fN : WireForms.BlockCheck.AltR (cP P two R lt) := { f0 P two R lt with
  chk := srt lt P em, junk := (RefuseUnsorted.junk :: ·), un := (RefuseUnsorted.fV P two em R lt).un, door := fun k => dor lt P em k.1, bad := noFact (symOps lt) P }
local notation "cA" => WireForms.alt (cP P two R lt) (f0 P two R lt)
local notation "cN" => WireForms.BlockCheck.rj (cP P two R lt) (fN P two em R lt)
local notation "EE" => symEnv accts roles lt
local notation "dn" => WireForms.BlockCheck.reM (F := f0 P two R lt) (fN P two em R lt)
variable (em) in
abbrev dw (w : World cA) : World cN := WireForms.BlockCheck.put (fN P two em R lt) w (w.K, w.view)
variable (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (t : StrictTotal lt)
include hP hv hl t
theorem go {w : World cA} {m} (o : WireForms.BlockCheck.okM (fN P two em R lt) EE w m) : WireForms.BlockCheck.Goal (fN P two em R lt) EE w (w.K, w.view) m :=
  have j := RefuseUnsorted.jk (two := two) (em := em) (R := R) (accts := accts) (roles := roles) (lt := lt) hP; have b := (owes (accts := accts) (roles := roles) (R := R) hP hv hl t).wd.blk
  WireForms.BlockCheck.w_step (F' := fN P two em R lt) ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩ rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => ⟨fun _ => True, fun _ _ => rfl, fun _ _ => trivial, fun s _ => by cases s; exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩; exact ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩)
    ⟨j.un, j.no, fun K x => (b K _).trans ((j.can K x).trans (b K x).symm), fun _ _ _ _ _ _ _ _ _ z q => by
      obtain ⟨y, q1, rfl⟩ := Option.map_eq_some_iff.1 q; exact j.pv _ _ _ _ _ _ _ _ _ y q1, fun _ _ _ => rfl⟩ o
theorem ok_of {ms : List (Move cA)} {w : World cA} {m} (r : run EE (World.start cA) ms.reverse = some w) (g : ∀ y ∈ m :: ms, pasM y)
    (dr : ∀ k, some k ∈ w.packs → dor lt P em k.pack.1 = true) (k : Cut.CutL em (m :: ms)) : WireForms.BlockCheck.okM (fN P two em R lt) EE w m := by
  cases m with
  | forge | offer => exact (g _ (.head _)).elim
  | agg _ _ op =>
    intro _ _ ks y u mk ne e1
    replace k : em = true → op = .cut → (y.1.1 : Pack Term) ≠ [] := fun q c n => by
      subst c; exact Cut.cut_ne (co := fun _ => .nil) (⟨fun a j p => by obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 p; obtain ⟨_, q', rfl⟩ := Option.map_eq_some_iff.1 q; exact Cut.provK (d := ()) a j q', fun e => by
      obtain ⟨_, q, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨_, q', rfl⟩ := Option.map_eq_some_iff.1 q; exact (map_map ▸ Cut.aggK q' (mergeSort_perm ..) :)⟩ : Cut.Law cA Cut.markK) r (k q) u e1 (congrArg (map Prod.fst) n)
    obtain ⟨_, e0, rfl⟩ := Option.map_eq_some_iff.1 e1; obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    refine (dor_iff t).2 ⟨ksrt_sort t _, fun q n0 => ?_⟩
    have n : z.1 = [] := ((sortOn_perm ..).symm.trans (.of_eq n0) : z.1 ~ []).eq_nil
    clear n0
    have d := fun y u => ((dor_iff t).1 (dr y (mk y u))).2 q
    clear e0 e1
    match op, ks, ne, k, d, e with
    | .cut, _, _, k, _, _ => exact k q rfl (by rw [n]; exact mergeSort_nil)
    | .merge, [], ne, _, _, _ => exact ne rfl rfl
    | .merge, y :: _, _, _, d, e => cases (ite_some e).2; exact d y (.head _) (append_eq_nil_iff.1 n).1
    | .lift _, [y], _, _, d, e =>
      obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, _, e⟩ := Option.bind_eq_some_iff.1 e; cases e
      exact d y (.head _) (map_eq_nil_iff.1 n)
  | mine tip vs =>
    intro ks ch tab held z u st e
    have mz : z.1 ∈ (addBlock EE w tip ((f0 P two R lt).mkBlk ch (ks.map (·.pack))) tab held vs true).nodes := by rw [TwoOrders.addBlock_eq, e]; exact mem_append_right _ (.head _)
    obtain ⟨_, r', X, rfl, _⟩ := (HonestTransfer.runs hP hv hl t (.mine tip vs :: ms) g).left (RefuseUnsorted.snoc r st)
    have n := (Safe.leds (N := .plain (hGap_sound _ two hP R (Safe.ord_of t) (numInj_sym lt) hl) (by rw [hv]; rfl)) ⟨nc_sym lt _, numInj_sym lt, hP⟩ (Subset.refl _)
      (run_inv r') _ (mem_map_of_mem (f := WireForms.DroppedParts.reN (o := symOps lt) (F := fS P two R lt) (fG P two R lt)) mz)).tN
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := extend_inv e
    erw [map_map, map_append, map_map] at n; replace n := (nodup_append.1 n).2.1
    refine RefuseUnsorted.pass_of t (bsrt_sort t _) (fun k m => ?_) (by erw [map_map] at n; exact n)
    obtain ⟨_, m1, rfl⟩ := mem_map.1 (mem_mergeSort.1 m); obtain ⟨y, my, rfl⟩ := mem_map.1 m1; exact let ⟨_, _, e⟩ := LedgerRules.mapM_mem u y my; dr y (pack?_mem e)
  | _ => trivial
theorem runs : ∀ ms : List (Move cA), (∀ m ∈ ms, pasM m) → Cut.CutL em ms → OR (fun w w' => w' = dw em w) (run EE (World.start cA) ms.reverse) (run EE (World.start cN) (ms.map dn).reverse)
  | [], _, _ => .some rfl
  | m :: ms, o, ct => by
    rw [map_cons, TwoOrders.run_snoc, TwoOrders.run_snoc]
    refine (runs ms (fun m q => o m (.tail _ q)) ct.tail).bind fun w _ r r' e => ?_
    subst e
    refine (go hP hv hl t (ok_of hP hv hl t r o (fun k q => WireForms.BlockCheck.doors (F' := fN P two em R lt) (RefuseUnsorted.nb (two := two) (R := R)) (run_inv r') (mem_map_of_mem (f := Option.map _) q))
      ct)).imp fun _ _ s s' ⟨u, e, d, d', a, b, g, z⟩ => ?_
    obtain ⟨_, _, _, ⟨q, _⟩, _⟩ := step_said s
    rw [show WireForms.BlockCheck.isJ (fN P two em R lt) m = false by have := o m (.head _); cases m <;> first | rfl | exact this.elim] at g
    obtain rfl : d' = d := by generalize Move.input _ = i at g; cases g <;> rfl
    subst a b; injection q with _ q; rw [← z, ← q]; rfl
omit hP hv hl t
abbrev NP (P two R em accts roles) := Play (node P (hGap P two R) em none) accts roles
/-- an offer passes the door -/
def Dr (lt : Term → Term → Bool) (P : Par) (em : Bool) (i : Doc Term) (b : Bool) : Prop :=
  (∀ r, i ≠ .cons (.n 4) r) ∧ b = true ∨ ∃ k x s, i = .tup 4 [.cons (pS lt P k) x, s] ∧ b = dor lt P em k
structure Pair (u : SP P two R accts roles) (p : NP P two R em accts roles) : Prop where
  lt : p.lt = u.lt
  ev : p.x = u.x ∧ p.act = u.act ∧ ∀ mde, fair mde p.w = fair mde u.w
  inp : p.ms.map Move.input = u.ms.map Move.input
  view : p.w.view = u.w.view
  adm : ∀ m, m.formed (symEnv accts roles p.lt) p.w = true → ∃ n b, n.input = m.input ∧ Dr u.lt P em m.input b ∧ n.formed (symEnv accts roles u.lt) u.w = true ∧
    (step (symEnv accts roles p.lt) p.w m).isSome = ((step (symEnv accts roles u.lt) u.w n).isSome && b)
variable (P two em R) in
def Sim : Prop := ∀ accts roles, (∀ p : NP P two R em accts roles, hon p.x = true → uncut em p.x = true → ∃ u, Pair u p) ∧
  ∀ u : SP P two R accts roles, hon u.x = true → uncut em u.x = true → ∃ p : NP P two R em accts roles, Pair u p
def up : Move cN → Move cA
  | .plan a b d e f => .plan a b d e f | .part a b => .part a b | .join a b d e => .join a b d e | .press a b => .press a b
  | .pressX a b => .pressX a b | .prove a b d e f g => .prove a b d e f g | .job a b d e f => .job a b d e f
  | .send a b => .send a b | .agg a b d e => .agg a b d e | .ask a b d e f g => .ask a b d e f g | .serve a b d => .serve a b d
  | .answer a b d e f => .answer a b d e f | .mine a b => .mine a b | .forge a b d => .forge a b d | .offer a b => .offer a b
  | .deliver a b d => .deliver a b d | .credit a b d e => .credit a b d e | .reveal x => .reveal x | .nop => .nop
theorem up_in (m : Move cN) : (up m).input = m.input := by
  have s : ∀ st, docSteps (c := cA) st = docSteps (c := cN) st := fun _ => by krfl
  cases m <;> first | rfl | simp only [up, Move.input, s]
theorem sim (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) : Sim P two em R := fun accts roles => by
  have pair : ∀ {lt} (t : StrictTotal lt) (ms : List (Move (WireForms.alt _ (f0 P two R lt)))) (w : World (WireForms.alt _ (f0 P two R lt))) r r', (∀ m ∈ ms, pasM m) →
      Pair (accts := accts) (roles := roles) ⟨lt, t, ms, w, r⟩ ⟨lt, t, ms.map (WireForms.BlockCheck.reM (fN P two em R lt)), dw em w, r'⟩ := fun {lt} t ms w r r' g =>
    ⟨rfl, ⟨rfl, Prod.ext rfl (map_map.trans (map_congr_left fun m _ => by cases m <;> rfl)), WireForms.BlockCheck.fair_put (w := w)⟩,
      map_map.trans (map_congr_left fun m u => by have := g m u; cases m <;> first | rfl | exact this.elim), rfl,
      fun (m : Move (WireForms.BlockCheck.rj _ (fN P two em R lt))) f => by
        change m.formed (symEnv accts roles lt) (dw em w) = true at f
        obtain ⟨b, d, a⟩ : ∃ b, Dr lt P em m.input b ∧ (step (symEnv accts roles lt) (dw em w) m).isSome = ((step (symEnv accts roles lt) w (up m)).isSome && b) := by
          have G : ∀ m, WireForms.BlockCheck.reM _ (up m) = m → WireForms.BlockCheck.okM (fN P two em R lt) (symEnv accts roles lt) w (up m) →
              (step (symEnv accts roles lt) (dw em w) m).isSome = (step (symEnv accts roles lt) w (up m)).isSome := fun m e o => by
            have := (go hP hv hl t o).isSome; rwa [e] at this
          cases m
          case offer k st =>
            refine ⟨_, .inr ⟨_, _, _, rfl, rfl⟩, ?_⟩
            cases e : dor lt P em k.1
            · rw [Bool.and_false]; refine Bool.of_not_eq_true fun h => ?_
              obtain ⟨_, s⟩ := Option.isSome_iff_exists.1 h
              exact nomatch e.symm.trans (WireForms.BlockCheck.door_offer (F' := fN P two em R lt) (RefuseUnsorted.nb (two := two) (R := R)) (run_inv r') s)
            · exact (go hP hv hl t (m := .offer k st) e).isSome.trans (Bool.and_true _).symm
          all_goals refine ⟨true, .inl ⟨?_, rfl⟩, Eq.trans ?_ (Bool.and_true _).symm⟩
          any_goals (first | (intro _ h; cases h; done) | (refine G _ ?_ ?_; rfl; exact trivial) | (apply WireForms.BlockCheck.w_adm) | apply WireForms.BlockCheck.w_admA)
          · exact fun r e => nomatch tag_plan.symm.trans (congrArg tagD e)
          · next hos _ => cases hos <;> exact nofun
          · exact OR.isSome (R := fun _ _ => True) (OR.guard .rfl fun _ => by
              erw [WireForms.BlockCheck.put_run (F' := fN P two em R lt) (w := w) (X := (w.K, w.view)) (k' := some w.K) (k := some w.K) rfl]; exact OR.same fun _ _ => .some trivial)
        refine ⟨up m, b, up_in m, d, ?_, a⟩
        change (up m).formed (symEnv accts roles lt) w = true
        cases m <;> first | exact (Bool.and_eq_true_iff.1 (a.symm.trans f)).1 | exact f | (simp only [up, Move.formed, WireForms.BlockCheck.put_len] at f ⊢; exact f)⟩
  have pk : ∀ lt a, HonestTransfer.NoC (pkOf (cG P two R lt) (symEnv accts roles lt) a) := fun lt a =>
    have c := no_closed (lt := lt) (N := fun _ _ => True)
    have ks : let k := pak (symOps lt) box (.seed a.1) a.2; HonestTransfer.NoC k.au ∧ HonestTransfer.NoC k.bl ∧ HonestTransfer.NoC k.nk := by simp [pak, pakV, key, box, symOps, HonestTransfer.NoC, No, Term.ofList]
    c.h2 (c.u (c.h2 ks.1 ks.2.1)) (c.h1 ks.2.2)
  refine ⟨fun ⟨lt, t, ms, w, r⟩ o c => ?_, fun ⟨lt, t, ms, w, r⟩ o c => ?_⟩ <;> (have r0 := r; rw [← reverse_reverse ms] at r0) <;>
    have g := HonestTransfer.hon_moves (by exact pk lt) _ r0 (HonestTransfer.hon_all o) <;> have ct := RefuseUnsorted.cut_moves _ r0 c
  · have e : (ms.map up).map (WireForms.BlockCheck.reM (fN P two em R lt)) = ms := map_map.trans ((map_congr_left fun m u => by
      have := g m (mem_reverse.2 u); cases m <;> first | rfl | exact this.elim).trans (map_id' _))
    replace g : ∀ m ∈ ms.map up, pasM m := forall_mem_map.2 fun y u => by have := g y (mem_reverse.2 u); cases y <;> exact this
    replace ct : Cut.CutL em (ms.map up).reverse := by erw [← map_reverse]; exact ct.map fun m => by cases m <;> rfl
    have := runs (accts := accts) (roles := roles) hP hv hl t (ms.map up).reverse (fun m q => g m (mem_reverse.1 q)) ct
    clear r0; generalize ms.map up = ns at e g ct this; subst e
    rw [← map_reverse, reverse_reverse] at this; erw [r] at this
    generalize z : run _ _ ns = a at this
    cases this with | some q => subst q; exact ⟨_, pair t ns _ z r g⟩
  · obtain ⟨_, r', rfl⟩ := (runs hP hv hl t ms.reverse g ct).left r0
    erw [← map_reverse, reverse_reverse] at r'
    exact ⟨_, pair t ms w r r' fun m u => g m (mem_reverse.2 u)⟩
variable {u v : SP P two R accts roles} {p q : NP P two R em accts roles}
theorem Pair.good (a : Pair u p) {mde B} : p.good mde B = u.good mde B := by
  rw [Play.good, Play.good, a.ev.1, a.ev.2.2, taped, taped, List.reverse_inj.1 a.ev.1, named_same a.inp]
theorem Pair.seen (a : Pair u p) (i x) : p.seen i x = u.seen i x := by simp only [Play.seen, a.inp, a.view, a.lt]
theorem oeq_tr (a : Pair u p) (b : Pair v q) {i x y} : OEq p.lt q.lt (p.seen i x) (q.seen i y) ↔ OEq u.lt v.lt (u.seen i x) (v.seen i y) := by
  rw [a.seen, b.seen, a.lt, b.lt]
variable (sim : Sim P two em R) {mde} {B : List Ev → Bool} {L : Leak} (hn : ∀ {D} {p : Play D accts roles}, p.good mde B = true → hon p.x = true)
include sim hn
theorem priv_S (h : PrivAt (designPS P two R none) mde B L accts roles) : PrivAt (node P (hGap P two R) em none) mde (fun x => B x && uncut em x) L accts roles := by
  intro p q g g' l
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p (hn g) o; obtain ⟨v, b⟩ := (sim accts roles).1 q (hn g') o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨A, Bc⟩ := h u v g g' l
  refine ⟨fun e => ?_, fun m0 m1 wf f0 f1 e => ?_⟩
  · obtain ⟨r, x1, x2, x3, x4⟩ := A ((oeq_tr a b).1 e)
    have o2 := (RefuseUnsorted.one_act (x1.trans b.ev.2.1.symm)).trans o'
    obtain ⟨r', d⟩ := (sim accts roles).2 r (hn x2) o2
    exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), good_and.2 ⟨d.good ▸ x2, d.ev.1 ▸ o2⟩, by rw [a.ev.1, d.ev.1]; exact x3, (oeq_tr a d).2 x4⟩
  · obtain ⟨n0, x0, t0, d0, y0, z0⟩ := a.adm m0 f0; obtain ⟨n1, x1, t1, d1, y1, z1⟩ := b.adm m1 f1
    replace e := (oeq_tr a b).1 e
    rw [z0, z1, Bc n0 n1 (t0 ▸ t1 ▸ wf) y0 y1 (t0 ▸ t1 ▸ e)]; refine congrArg _ ?_
    obtain ⟨_, z, od⟩ := oeq_iff.1 e
    have .cons i _ := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
    replace i := i.last; generalize Z _ _ = S at od i
    rcases d0 with ⟨c, rfl⟩ | ⟨_, _, _, c, rfl⟩ <;> rcases d1 with ⟨c', rfl⟩ | ⟨_, _, _, c', rfl⟩
    · rfl
    · rw [c'] at i; generalize m0.input = s at c i; cases i with | cons j => cases j; exact absurd rfl (c _)
    · rw [c] at i; generalize m1.input = s at c' i; cases i with | cons j => cases j; exact absurd rfl (c' _)
    · rw [c, c'] at i; have j := (pr_cons.1 (pr_cons.1 (pr_cons.1 i).2).1).1
      exact Bool.eq_iff_iff.2 ⟨RefuseUnsorted.dor_lr od u.ord v.ord (pr_pS.1 j), RefuseUnsorted.dor_lr (RefuseUnsorted.flp od) v.ord u.ord (pr_pS.1 j.c2flip)⟩
theorem count_S (h : CountAt (designPS P two R none) mde B L accts roles) : CountAt (node P (hGap P two R) em none) mde (fun x => B x && uncut em x) L accts roles := by
  intro p q g g' l e
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p (hn g) o; obtain ⟨v, b⟩ := (sim accts roles).1 q (hn g') o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  obtain ⟨f, f1, f2⟩ := h u v g g' l ((oeq_tr a b).1 e)
  have k : ∀ d, Fr mde (fun x => B x && uncut em x) L p p d → Fr mde B L u u d := fun d ⟨r', x1, x2, x3, x4, x5⟩ => by
    obtain ⟨x2, o1⟩ := good_and.1 x2
    obtain ⟨r, c⟩ := (sim accts roles).1 r' (hn x2) o1
    exact ⟨r, c.ev.2.1.symm.trans (x1.trans a.ev.2.1), c.good ▸ x2, by rw [← a.ev.1, ← c.ev.1]; exact x3, (oeq_tr a c).1 x4, (c.seen ..).symm.trans x5⟩
  refine ⟨f, fun d x => ?_, fun d d' x y => f2 d d' (k d x) (k d' y)⟩
  obtain ⟨w, y1, y2, y3, y4, y5⟩ := f1 _ (k d x)
  have o2 := (RefuseUnsorted.one_act (y1.trans b.ev.2.1.symm)).trans o'
  obtain ⟨w', c⟩ := (sim accts roles).2 w (hn y2) o2
  exact ⟨w', c.ev.2.1.trans (y1.trans b.ev.2.1.symm), good_and.2 ⟨c.good ▸ y2, c.ev.1 ▸ o2⟩, by rw [b.ev.1, c.ev.1]; exact y3, (oeq_tr a c).2 y4, (c.seen ..).trans y5⟩
theorem whole_S (h : WholeAt (designPS P two R none) mde B L accts roles) : WholeAt (node P (hGap P two R) em none) mde (fun x => B x && uncut em x) L accts roles := by
  intro p q g g' l n i i'
  obtain ⟨g, o⟩ := good_and.1 g; obtain ⟨g', o'⟩ := good_and.1 g'
  obtain ⟨u, a⟩ := (sim accts roles).1 p (hn g) o; obtain ⟨v, b⟩ := (sim accts roles).1 q (hn g') o'
  rw [a.good] at g; rw [b.good] at g'; rw [a.ev.1, b.ev.1] at l
  have nl : ∀ {u : SP P two R accts roles} {p : NP P two R em accts roles}, Pair u p → (∀ m ∈ p.ms, m.input = .nil) → ∀ m ∈ u.ms, m.input = .nil := fun a i =>
    forall_mem_map.1 (a.inp ▸ (forall_mem_map (P := (· = Doc.nil))).2 i)
  have ln : ∀ {u : SP P two R accts roles} {p : NP P two R em accts roles}, Pair u p → p.ms.length = u.ms.length := fun a => by simpa using congrArg length a.inp
  obtain ⟨r, x1, x2, x3⟩ := h u v g g' l ((ln a).symm.trans (n.trans (ln b))) (nl a i) (nl b i')
  obtain ⟨r', d⟩ := (sim accts roles).2 r (x2 ▸ hn g') ((RefuseUnsorted.one_act (x1.trans b.ev.2.1.symm)).trans o')
  exact ⟨r', d.ev.2.1.trans (x1.trans b.ev.2.1.symm), d.ev.1.trans (x2.trans b.ev.1.symm), (oeq_tr a d).2 x3⟩
end LedgerRules.Criterion.UnseenMerges.PoolPartsShown.HonestNode
