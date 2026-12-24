import LedgerRules.StandardDeviceExample
import LedgerRules.SeedRecoveryJoin
import LedgerRules.DeviceEnrolment
import LedgerRules.LiveStandard
/-! The premises of seed_back at the standard dials, for any hash and family: a stranger pays account 0 of a seed, a scan finds the note, the device signs a sweep,
    and the validator accepts it as bytes. The KEM is the stand-in of StandardDeviceExample, and the lane accepts everything. -/
namespace LedgerRules.Safe.Demo.Standard
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.DevicePress List Fam
set_option linter.unusedSectionVars false
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par}
def padV (e : Rows W) (w : VWit W U Bool × SWit W U Bool) : VWit W U Bool × SWit W U Bool := ({ w.1 with hist := w.1.hist ++ e }, w.2)
theorem mapM_map {α β} {f g : α → Option β} {h : β → β} (k : ∀ a b, f a = some b → g a = some (h b)) : ∀ {l r}, mapM f l = some r → mapM g l = some (r.map h)
  | [], _, e => by cases e; rfl
  | a :: l, _, e => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e ⊢
    obtain ⟨b, u, r, v, rfl⟩ := e
    exact ⟨_, k a b u, _, mapM_map k v, rfl⟩
theorem wits_pad {p : Plan W} {nk an find hist hist' sig ws e} (k : ∀ ps r, hist ps = some r → hist' ps = some (r ++ e)) (h : p.wits o P nk an find hist sig = some ws) :
    p.wits o P nk an find hist' sig = some (ws.map (padV e)) := mapM_map (fun ⟨⟨c, hx, lk, pv⟩, i⟩ b u => by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at u ⊢
  obtain ⟨pos, a, rows, r, rfl⟩ := u
  exact ⟨pos, a, _, k _ _ r, rfl⟩) h
theorem build_pad {cv d m j files n ps r} (h : buildQuad o P false cv d m 0 files n ps = some r) : buildQuad o P false cv d m j files n ps = some (r ++ .replicate j (idleQuad o d m)) := by
  obtain ⟨rs, a, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l, h⟩ := Option.ite_none_right_eq_some.1 h
  cases eq_nil_of_length_eq_zero (Nat.le_zero.1 l); cases h
  simp [buildQuad, a]
end
theorem mem_getD {α β} {x : Option (α × List β)} {u} (h : u ∈ (x.map (·.2)).getD []) : ∃ y, x = some y ∧ u ∈ y.2 := by cases x; cases h; exact ⟨_, rfl, h⟩
def LbT : LaneB W4 := ⟨Unit, Unit, (), fun _ _ _ _ _ => .ok (), id, fun _ u => u, fun _ => .z⟩
variable (o : Ops W4) {Hs Hs0 : Hist} (F : Fam o Pst Hs) (F0 : Fam o Pst Hs0) (j : Nat) (sd : W4)
abbrev vrS := ChainCircuits.key o (sub o sd 0 [o.num (0 : Nat)]) 4 0
abbrev QS : Quo W4 := ⟨1, [KL o (sub o sd 0 [o.num (0 : Nat)])], o.H DomainTagNumber.hv [vrS o sd]⟩
abbrev auS := (QS o sd).au o 4
/-- A stranger deposits 100 at fee 3 and pays 60 to an address of the account; an empty block follows. -/
def fable : Option Acc :=
  let own (t : Nat) (l : List (Stp W4)) := l.filterMap fun | .own f w => some (t, f, w) | _ => none
  let a := Y.adr o Pst (auS o sd) (vrS o sd) (Y.s.issue o (Y.s.key o (vrS o sd) 0 0) (o.num 5))
  (Vs.build o Pst (F.Au 0) Y low (fun _ => true) (o.num 21) (o.num 22) 0 ⟨[], [(a, 60, [o.num 7, o.num 8])], -100, 10, 30, { coin := 2 }, .z, o.num 77⟩).bind fun p =>
  (ChainCircuits.prove o (F.at' 0) (upH Hs (F.h 0)) (now F []) (fun _ => .z) p.1 ((F.Au 0).sign o p.1.tmp p.1.tmp) 3 0).bind fun r =>
  r.1.head?.bind fun y => (DefaultFormat.found o Pst tabS.tab [[r.1]] [] (auS o sd) (vrS o sd)).head?.map fun g =>
  ⟨[([], [], []), ([], [r.1], [])], own 0 r.2, [], o.H DomainTagNumber.key [p.1.tmp], y, y, g.nt, [], []⟩
variable (s : Acc) (i : Nat)
abbrev fnd := DefaultFormat.found o Pst tabS.tab (s.ch.map (·.1)) [] (auS o sd) (vrS o sd)
abbrev askS : PS.Ask W4 := ⟨[((0, i), s.n)], [], 0, 2, 58, { till := 64 }, zero o, o.num 78⟩
abbrev liveS := (now F s.ch).live o Pst Hs
abbrev ksS (a : Acct) := pakV o (auS o sd) (vrS o sd) a.2
abbrev nkS (a : Nat) := (pakV o (auS o sd) (vrS o sd) a).nk
abbrev xS := (s.ch.length - 1) / Pst.E
structure Swp where
  (p : Plan W4) (ys : List (ChainCircuits.Payee W4)) (q : Req (Note W4) W4) (an : Anc W4) (ws : List (VWit W4 U Bool × SWit W4 U Bool))
/-- the sweep, and its witnesses with no history rows -/
def swp : Option Swp := let n := s.ch.length; let Q := F.at' n; let a := now F s.ch
  (Y.req o Q (auS o sd) (vrS o sd) (xS s) (askS o s i)).bind fun q => (DefaultFormat.build o Q (F.Au n) Y low (liveS o F s) (auS o sd) (vrS o sd) (xS s) (askS o s i) []).bind fun p =>
  a.ancs[n]?.bind fun an => (p.1.wits o Q (nkS o sd) an (a.find o Q n) ((F0.h n).build o (a.views.take n)) ((QS o sd).rows o 16 4 [0])).map fun ws => ⟨p.1, p.2, q.2.2.2, an, ws⟩
variable (z : Swp)
abbrev bodyS := z.p.body o (F.at' s.ch.length) (upH Hs (F.h s.ch.length)) (Pst.x z.an.n) 1 z.ws
abbrev tabW := ChainCircuits.tabOf o (F.at' s.ch.length) (bodyS o F s z) (z.an.word o (F.at' s.ch.length)) z.ws
def BS : List (Call W4) := let n := s.ch.length; let Q := F.at' n; let N := (F.N n).sc.core; let ck := buildCk o Q (liveS o F s) (ksS o sd) (xS s) (o.num 78) (zero o) z.q
  meanC o Q Y z.ys (auS o sd) (vrS o sd) 58 z.p.q ++ ancsC o Pst (now F s.ch).ancs ++
  (hdC o z.p.q.hd ++ ChainCircuits.planC o Q N.nfC z.p (z.p.items (nkS o sd)) (z.p.slot o) (.ofNat (Pst.x n)) 1 ++ saltC o ck z.q.outs.length ++
    z.q.ins.flatMap (fun y => heldC N (ksS o sd y.1) y.2 (Pst.x (now F s.ch).views.length)) ++ (tabW o F s z).flatMap (witC N))
abbrev DS := clear1 F s.ch ++ BS o F sd s z ++ (UQ s).flatMap (cl1 4 F)
abbrev blkS : List (Pack W4 × Bytes) := [([(bodyS o F s z, z.an.n, z.an.word o (F.at' s.ch.length))], [7])]
def noAdvice : Advice W4 := ⟨fun _ => none, fun _ => none, fun _ => false⟩
def PreS : Prop := (runL o F s.ch).isSome = true ∧ (OneUse (s.ch.map (·.1)) ∧ ((mints s.ch).map (·.1)).Nodup) ∧
  sufAll (fun l r => l.1.flatten.all fun y => (y.1.facts o (F.at' r.length) y.2.2).all fun f => s.X.any fun u => u.1 == r.length && u.2.1 == f) s.ch = true ∧
  s.ch.length = 2 ∧ s.n.v = 60 ∧ (∀ g ∈ fnd o sd s, g.j = i) ∧ s.n ∈ tabS.credit o Hs Pst (s.ch.map (·.1)) [] (now F s.ch) (auS o sd) (vrS o sd) ∧
  (proveOn o (F.at' s.ch.length) (upH Hs (F.h s.ch.length)) noAdvice (now F s.ch) (nkS o sd) z.p ((QS o sd).rows o 16 4 [0]) 1 s.ch.length).isNone = true ∧
  (bodyS o F s z).leaves.length ≤ 16 ∧ Lim.fits {} (printBlk (F.at' s.ch.length) (blkS o F s z) []).length (blkS o F s z) = true
set_option synthInstance.maxSize 1000 in
instance : Decidable (PreS o F sd s i z) := by unfold PreS OneUse; infer_instance
def listsS (s0 : Acc) : List (List (Call W4)) := [DS o F sd (pad o j s0) z, EP o F F0 j (s := s0) ++ (tabW o F (pad o j s0) z).flatMap (slotC (F0.N 2).sc)]
def runS {α} (f : Acc → Nat → Swp → α) : Option α := (fable o F0 sd).bind fun s => (fnd o sd s).head?.bind fun g => (swp o F F0 sd (pad o j s) g.j).map (f s g.j)
def okS1 : Bool := runS o F F0 j sd (fun s i z => PreS o F sd (pad o j s) i z && TrQ o F0 s) == some true
def okS2 (t : BT W4) : Bool := runS o F F0 j sd (fun s _ z => (listsS o F F0 j sd z s).all (clean o o.H t) && (t.get (oneQuad (val o)).toNat).isNone) == some true
def tabSeed : BT W4 := (runS o F F0 j sd fun s _ z => Demo.tabOf o.H (listsS o F F0 j sd z s).flatten).getD .nil
theorem tab_pad {P Hs b anc e} {ws : List (VWit W4 U Bool × SWit W4 U Bool)} {x fee} {p : Plan W4} : p.body o P Hs x fee (ws.map (padV e)) = p.body o P Hs x fee ws ∧
    ∀ y ∈ ChainCircuits.tabOf o P b anc (ws.map (padV e)), ∃ u ∈ ChainCircuits.tabOf o P b anc ws, y.1 = u.1 ∧ (y.2 = u.2 ∧ (∃ w, u.2 = .s w) ∨ ∃ w, u.2 = .v [] w ∧ y.2 = .v [] { w with hist := w.hist ++ e }) := by
  refine ⟨by simp [Plan.body, padV, flatMap_map], fun y m => ?_⟩
  obtain ⟨k, w, mw, m⟩ := (mem_tabOf o P).1 m
  rw [getElem?_map] at mw; obtain ⟨u, mu, rfl⟩ := Option.map_eq_some_iff.1 mw
  obtain rfl | rfl := m
  · exact ⟨_, (mem_tabOf o P).2 ⟨k, u, mu, .inl rfl⟩, rfl, .inr ⟨_, rfl, rfl⟩⟩
  · exact ⟨_, (mem_tabOf o P).2 ⟨k, u, mu, .inr rfl⟩, rfl, .inl ⟨rfl, _, rfl⟩⟩
open SingleDevice TransparentLane in
/-- The premises of seed_back hold on a witnessed chain with clean lists; the device reissues the card and signs the sweep (premises of enr_of and rel_of),
    the plan lives, and the validator accepts its version as header and bytes. -/
def Swept (nt : Prim) (seed K : Nat) : Prop := let F := FS K; let sd := acctSeed nt seed; let KL' := fun _ : Nat => KL oQ
  ∃ (ch : List (Blk W4 × List (Mt W4))) (st : St W4 (Win W4 × Ch W4)) (m : Note W4) (B : Branch W4) (Sg D D2 : _),
    RowAt 1 .z .z QuadByteHash.p12 4 (okS K) ch tabS B Y ∧ ChainS oQ Pst ((dialS K 0).h Pst) F.sch (ch.map (mb oQ)) st ∧ WitClean F Sg ch D D2 ∧
    (0, m) ∈ tabS.wallet oQ ((dialS K 0).h Pst) KL' sd Pst (ch.map (·.1)) [] (now F ch) ∧ m.v = 60 ∧ ∀ c occ, ∃ cd en p ys M g sg,
      give nt oQ tabS KL' c occ seed .new (.see 8 [oQ.num (0 : Nat)]) 1 (.one 0) = some (.card (cd, en)) ∧
      SingleDevice.release nt oQ tabS KL' c occ seed (.pay M none g) 1 (.press cd en ys p.q none) = some (.sigs [sg] []) ∧ p.q.acts true = [m] ∧
      Lives 1 .z .z QuadByteHash.p12 4 (okS K) ch {} LbT (fun _ _ => true) (st, ()) (nkS oQ sd) p ((QS oQ sd).rows oQ 16 4 [0]) 1 ch.length ∧
      ∃ (y : ChainCircuits.Ent W4) (hd x s' : _), y.1.toHd = p.q.hd ∧
        checkNode (F.at' ch.length) oQ (upH ((dialS K 0).h Pst) (F.h ch.length)) {} LbT (fun _ _ => true) (st, ()) hd [] x = .ok (s', [[y]], [])
theorem lawQ : Lawful oQ tabS := lawS fun n l => by
  show (W4.ofNat ((n : Int) % 2 ^ 256).toNat).toNat = n
  have e : ((n : Int) % 2 ^ 256).toNat = n := by omega
  exact e.symm ▸ W4.toNat_ofNat l
theorem or_none {α} {a b c : Option α} (h : a.or b = c) (n : a.isNone = true) : b = c := by cases a; exact h; cases n
theorem wallet_zero {bs a n} (h : n ∈ tabS.credit o Hs Pst bs [] a (auS o sd) (vrS o sd)) : (0, n) ∈ tabS.wallet o Hs (fun _ => KL o) sd Pst bs [] a := by
  let k := KL o (sub o sd 0 [o.num (0 : Nat)])
  let c : Card W4 := ⟨true, o.num (0 : Nat), 1, 1, 0, root o DomainTagNumber.kn 4 [o.H DomainTagNumber.kl [k.1, k.2]], zero o, k.1, .z⟩
  have e : DefaultFormat.enrol o Pst tabS.tab (KL o) 4 sd (fun _ => .z) 0 = some (c, c.tag o 4 sd) := rfl
  refine DefaultFormat.wallet_has (A := tabS.tab) (fun _ => rfl) e (Nat.le_refl _) (.head _) ?_
  rw [show c.avk o 4 sd = auS o sd from rfl, show c.view o sd = vrS o sd from rfl]; exact h
attribute [local irreducible] opsQuadK in
theorem swept {nt seed j t} (a : okS1 oQ (FS j) (FS 0) j (TransparentLane.acctSeed nt seed) = true) (b : okS2 oQ (FS j) (FS 0) j (TransparentLane.acctSeed nt seed) t = true) : Swept nt seed j := by
  unfold Swept; intro F sd KL'
  simp only [okS1, okS2, beq_iff_eq, runS] at a b
  obtain ⟨s0, e1, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨g, e2, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨z, e3, a⟩ := Option.map_eq_some_iff.1 a
  rw [e1, Option.bind_some, e2, Option.bind_some, e3, Option.map_some, Option.some.injEq] at b
  simp only [Bool.and_eq_true, decide_eq_true_eq, listsS, all_cons, all_nil, and_true] at a b
  obtain ⟨⟨r, fr, cv, ln, mv, gj, cr, pn, lv, fit⟩, q⟩ := a
  obtain ⟨⟨n1, n2⟩, one⟩ := b
  have tr := tr_pad (j := j) q
  have sp := slot_pad (j := j) q
  have nc := clean_nc n1; have n2 := clean_nc n2
  have one : ∀ a ∈ DS oQ F sd (pad oQ j s0) z, oQ.H a.1 a.2 ≠ oneQuad (val oQ) := fun a m e => by
    have := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (all_eq_true.1 n1 a m)).2
    rw [e, Option.isNone_iff_eq_none.1 one] at this; cases this
  simp only [EP] at n2
  generalize pad oQ j s0 = s at *
  obtain ⟨st, r⟩ := Option.isSome_iff_exists.1 r
  have nd := runL_ok r
  simp only [swp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e3
  obtain ⟨⟨c0, j0, ys0, q0⟩, rq, ⟨p, ys⟩, bd, an, ea, ws, ew, rfl⟩ := e3
  have pv {k u} (h : prove oQ (F.at' s.ch.length) (upH ((dialS j 0).h Pst) (F.h s.ch.length)) (now F s.ch) (nkS oQ sd) p ((QS oQ sd).rows oQ 16 4 [0]) 1 s.ch.length = some (k, u)) :
      k = (blkS oQ F s ⟨p, ys, q0, an, ws⟩).flatMap (·.1) ∧ ∀ f w, .own f w ∈ u → ∃ y ∈ tabW oQ F s ⟨p, ys, q0, an, ws⟩, f = y.1 ∧
        (w = y.2 ∧ (∃ w, y.2 = .s w) ∨ ∃ v, y.2 = .v [] v ∧ w = .v [] { v with hist := v.hist ++ .replicate j (idleQuad oQ 13 8) }) := by
    obtain ⟨an', ws', ea', ew', -, rfl, rfl⟩ := ChainCircuits.prove_inv _ _ _ h
    cases ea.symm.trans ea'
    cases (wits_pad (fun _ _ => build_pad (j := j)) ew).symm.trans ew'
    refine ⟨congrArg (fun b => [(b, _)]) (tab_pad (b := bodyS oQ F s ⟨p, ys, q0, an, ws⟩) (anc := .z) oQ).1, fun f w m => ?_⟩
    obtain ⟨y, my, e⟩ := mem_map.1 m; cases e
    rw [(tab_pad (b := bodyS oQ F s ⟨p, ys, q0, an, ws⟩) (anc := .z) oQ).1] at my
    exact (tab_pad (x := 0) (fee := 0) (p := p) (Hs := (dialS j 0).h Pst) oQ).2 y my
  let E := versS (F.N s.ch.length).sc (nkS oQ sd) p (now F s.ch) ((QS oQ sd).rows oQ 16 4 [0]) 1 s.ch.length
  let X : List (Ub W4 ⊕ Unit) := (UQ s).map .inl ++ [.inr ()]
  have vE : E ⊆ rowCQuad oQ 13 (idleQuad oQ 13 8) ++ (tabW oQ F s ⟨p, ys, q0, an, ws⟩).flatMap (slotC ((FS 0).N 2).sc) := fun c m => by
    obtain ⟨u, mu, m⟩ := mem_flatMap.1 m
    obtain ⟨⟨k, l⟩, h, mu⟩ := mem_getD mu
    cases u with
    | via => cases m
    | own f w =>
      obtain ⟨⟨f', w'⟩, my, rfl, ⟨rfl, _, rfl⟩ | ⟨v, rfl, rfl⟩⟩ := (pv h).2 f w mu
      · cases f <;> cases m
      · cases f <;> try cases m
        obtain ⟨row, mr, m⟩ := mem_flatMap.1 m
        rw [drop_append] at mr
        refine (mem_append.1 mr).elim (fun mr => mem_append_right _ (mem_flatMap.2 ⟨_, my, mem_flatMap.2 ⟨row, mr, m⟩⟩)) fun mr => mem_append_left _ ?_
        exact eq_of_mem_replicate (mem_of_mem_drop mr) ▸ m
  have e2 : NC oQ.H (zero oQ) (clear2 F s.ch ++ X.flatMap (Sum.elim (cl2 F) fun _ => E)) := n2.mono (append_subset.2 ⟨fun _ m => mem_append_left _ (mem_append_left _ m), fun _ m => by
    simp only [X, flatMap_append, flatMap_map, Sum.elim_inl, flatMap_singleton, Sum.elim_inr] at m
    exact (mem_append.1 m).elim (fun m => mem_append_left _ (mem_append_right _ (sp m))) fun m => (mem_append.1 (vE m)).elim
      (fun m => mem_append_left _ (mem_append_right _ (mem_append_right _ m))) (mem_append_right _)⟩)
  have eD : X.flatMap (Sum.elim (cl1 4 F) fun _ => []) = (UQ s).flatMap (cl1 4 F) := by simp [X, flatMap_map]
  have c : Cx oQ Pst (DS oQ F sd s ⟨p, ys, q0, an, ws⟩) := ⟨nc, opsQuad_num _ _ _ _, stdFour_ok⟩
  have w := ((node_end_two_lists (Sg := SgQ oQ 4 1 (Ver s) (DS oQ F sd s ⟨p, ys, q0, an, ws⟩)) (X := X) stdFour_ok (opsQuad_num _ _ _ _) (BS oQ F sd s ⟨p, ys, q0, an, ws⟩)
    (Sum.elim (cl1 4 F) fun _ => []) (Sum.elim (cl2 F) fun _ => E) nd fun _ => ⟨fr, fun l r e y my f mf => by
      obtain ⟨⟨i, g, w⟩, mu, k⟩ := any_eq_true.1 (all_eq_true.1 (all_eq_true.1 (sufAll_ok cv e) y my) f mf)
      simp only [Bool.and_eq_true, beq_iff_eq] at k; obtain ⟨rfl, rfl⟩ := k
      have u : cl1 4 F (.inl (r.length, .inr (g, w))) ⊆ DS oQ F sd s ⟨p, ys, q0, an, ws⟩ := fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem mu, q⟩)
      obtain ⟨l, e, v⟩ := (Option.any_eq_true ..).1 (tr _ mu).1
      rw [eD]
      refine ⟨w, ⟨Option.isSome_of_eq_some e, fun a b p q => ?_⟩, (append_subset.1 (append_subset.1 u).1).2,
        fun _ q => mem_append_right _ (mem_flatMap.2 ⟨_, mem_append_left _ (mem_map_of_mem (mem_map_of_mem mu)), q⟩)⟩
      cases p; cases q
      exact (true_quorum (cx c _) (r := 16) (by decide) e (fun y m => of_decide_eq_true (all_eq_true.1 v y m))
        fun _ q => (append_subset.1 u).2 (mem_flatMap.2 ⟨_, .head _, q⟩)).2 _ _ rfl rfl⟩).of_nc e2).of_nc (eD ▸ nc)
  rw [eD] at w
  have la := lawQ
  have tb : tabS.at? 1 = some tabS.rows[0] := by simp only [Table.at?, la.ok]; rfl
  have ra : RowAt 1 .z .z QuadByteHash.p12 4 (okS j) s.ch tabS tabS.rows[0] Y :=
    ⟨⟨tb, rfl, rfl, rfl, rfl⟩, ⟨.head _, fun _ m _ => mem_singleton.1 m, la.of (.head _), ⟨fun _ _ _ _ => by simp [psB, kemT], fun _ => by simp [psB, kemT, ekT]⟩, by decide⟩,
      ⟨(dials4_live 1 .z .z QuadByteHash.p12 (fun _ => j) 16 0).1, by show 4 ≤ 8; decide, rfl, ⟨by show 2 ≤ 4; decide, by show 4 ≤ 4095; decide⟩, by show 2 < _; decide, by decide, by decide⟩,
      fun _ _ => (dials4_live 1 .z .z QuadByteHash.p12 (fun _ => j) 16 0).2.2 0, by rw [ln]; decide⟩
  have wl : (0, s.n) ∈ tabS.wallet oQ ((dialS j 0).h Pst) KL' sd Pst (s.ch.map (·.1)) [] (now F s.ch) :=
    wallet_zero oQ sd cr
  refine ⟨s.ch, st.1, s.n, _, _, _, _, ra, nd.split.1, w, wl, mv, fun cf occ => ?_⟩
  obtain ⟨⟨cd, en, _, g1, ho, -⟩, g', mg, -, sw, sx⟩ := seed_back (nt := nt) (c := cf) (occ := occ) (Lb := LbT) (st := (st.1, ())) (okS j) ra nd.split.1 wl (cap := 2) (chg := 58) (tl := 64) low (oQ.num 78)
    ⟨.inl (by decide), .inr (by rw [ln]; decide), by decide⟩ (by rw [mv]; decide) (by rw [ln]; exact Nat.le_trans (Nat.sub_le ..) (Nat.zero_le _))
  rw [gj g' mg] at sw sx
  obtain ⟨p', ys', q', _, _, rq', bd', gv, -⟩ := sw
  obtain ⟨e4, e5⟩ := Prod.mk.inj (Option.some.inj (bd.symm.trans bd')); subst p' ys'
  obtain ⟨e6, e7⟩ := Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Option.some.inj (rq.symm.trans rq'))).2).2; subst ys0 q'
  have sB : BS oQ F sd s ⟨p, ys, q0, an, ws⟩ ⊆ DS oQ F sd s ⟨p, ys, q0, an, ws⟩ := fun _ m => mem_append_left _ (mem_append_right _ m)
  simp only [BS, append_subset] at sB
  obtain ⟨⟨s1, s2⟩, ⟨⟨⟨s3, s4⟩, s5⟩, s6⟩, s7⟩ := sB
  have gv := gv (nc.mono s1) seed 0 _ cd en ho
  have lf := (sx p ys q0 _ _ rq bd).2 1 (by decide) [0] nofun (by simp) (Nat.le_refl 1) (by decide) (pairwise_singleton ..) _ _ _ w one
    (append_subset.2 ⟨s2, append_subset.2 ⟨append_subset.2 ⟨append_subset.2 ⟨append_subset.2 ⟨s3, s4⟩, s5⟩, s6⟩, fun c m => by
      obtain ⟨u, mu, m⟩ := mem_flatMap.1 m
      obtain ⟨⟨k, l⟩, h, mu⟩ := mem_getD mu
      cases u with
      | via => cases m
      | own f w =>
        obtain ⟨⟨f', w'⟩, my, rfl, ⟨rfl, _, rfl⟩ | ⟨v, rfl, rfl⟩⟩ := (pv h).2 f w mu
        · exact s7 (mem_flatMap.2 ⟨_, my, m⟩)
        · cases f
          · exact s7 (mem_flatMap.2 ⟨_, my, m⟩)
          all_goals cases m⟩⟩)
    (fun _ m => mem_append_right _ (mem_flatMap.2 ⟨.inr (), mem_append_right _ (.head _), m⟩)) {} fun _ _ => true
  obtain ⟨y0, dv, rl⟩ := Option.bind_eq_some_iff.1 gv
  obtain ⟨act, ac, rl⟩ := Option.bind_eq_some_iff.1 rl
  obtain ⟨M, rfl⟩ : ∃ M, act = .pay M none (names oQ 0 [s.n]).head? := by
    simp only [SingleDevice.Who.act] at ac; split at ac; swap; cases ac
    cases (Option.ite_none_right_eq_some.1 ac).2; exact ⟨_, rfl⟩
  have pi : p.q.acts true = [s.n] := by
    obtain ⟨r', ak, b⟩ := Option.bind_eq_some_iff.1 bd
    obtain rfl : r' = askS oQ s g.j := let ⟨_, _, _, e⟩ := DefaultFormat.ask_spec (F.ok _).on ak; e
    obtain ⟨_, _, q, _, _, a, Bt, _⟩ := Vs.build_built (rg := False) (F.ok _) b (fun y u => by
      cases mem_singleton.1 u
      simp only [Table.credit, DefaultFormat.credit, mem_eraseDups, mem_map, mem_filter] at cr
      obtain ⟨g2, ⟨m2, acc⟩, e⟩ := cr
      rw [← gj g2 m2, ← e]; exact (in_ok (okS j) (Lb := LbT) (st := (st.1, ())) nd.split.1 acc (by rw [ln]; exact Nat.le_trans (Nat.sub_le ..) (Nat.zero_le _))).1.1) nofun
    exact perm_singleton.1 (by have : p.q.acts true ~ q.ins.map (·.2) := (Bt.disp (F.ok _)).1; rw [(Vs.req_inv a).1] at this; exact this)
  refine ⟨cd, en, p, ys, M, _, _, g1, rl, pi, lf, ?_⟩
  obtain ⟨y, hd, -, -, pc, go⟩ := lf
  obtain ⟨u, pc, -⟩ := pc noAdvice
  obtain rfl := (cons.inj (pv (or_none pc pn)).1).1
  exact let ⟨_, r⟩ := go [] [] () [7] rfl nofun (Nat.le_trans lv (by show 16 ≤ 65536; decide)) rfl (by decide) fit; ⟨_, _, _, _, hd, r⟩
end LedgerRules.Safe.Demo.Standard
