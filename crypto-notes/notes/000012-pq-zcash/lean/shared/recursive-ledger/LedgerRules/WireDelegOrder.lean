import LedgerRules.DelegGameWireOrder
import LedgerRules.LikeCoreGames
/-! The recursive design in wire order: what honest code writes stays in closed sets; game deleg. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (Ext coreX extS)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode}
variable (o P Hs low) in
abbrev cS : Core W := coreX (extS o P Hs low (arch o P Hs))
variable {w : World (cS o P Hs low)} {Gh : Ghost (cS o P Hs low)}
theorem dq_bag {l : List (Doc W)} : DQ Q (.bag l) ↔ ∀ d ∈ l, DQ Q d := dq_list
theorem packS_K {k : Pack W} (h : DQ Q (dPackS o P k)) : DQ Q (dPack k) :=
  dq_bag.2 (forall_mem_map.2 fun y m => (dq_cons.1 (dq_bag.1 h _ (mem_map_of_mem m))).2)
theorem packK_S (c : Closed o Q) {k : Pack W} (h : DQ Q (dPack k)) : DQ Q (dPackS o P k) :=
  dq_bag.2 (forall_mem_map.2 fun y m => dq_cons.2 ⟨dq_w.2 (c.m (dq_body.1 (dq_pack.1 h y m).1).1), dq_bag.1 h _ (mem_map_of_mem m)⟩)
theorem blkS_K {b : Blk W} (h : DQ Q ((cS o P Hs low).docBlk b)) : DQ Q (dl dPack b) :=
  dq_dl.2 fun _ m => packS_K (dq_bag.1 h _ (mem_map_of_mem m))
theorem dutyS (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) : Duty (cS o P Hs low) E Q :=
  have d : Duty (core o P Hs low) E Q := k.duty pl vp hP law
  have ch : ∀ {l}, ClChain (c := cS o P Hs low) Q l → ClChain (c := core o P Hs low) Q l := fun h b m => blkS_K (h b m)
  have pk : ∀ {l}, ClPacks (c := cS o P Hs low) Q l → ClPacks (c := core o P Hs low) Q l := fun h b m => packS_K (h b m)
  { knows := d.knows, coin := d.coin, memo := d.memo, nseed := d.nseed, pk := d.pk, pak := d.pak, host := d.host, disk0 := d.disk0
    part p dk l q co z a b := d.part p dk l q co z a (ch b)
    join := d.join, close := d.close, sreq := d.sreq, sign := d.sign, made := d.made
    prove p dk l x ss hs f dp t z a b c e g u := let ⟨r1, r2, r3⟩ := d.prove p dk l x ss hs f dp t z a (ch b) c e (pk g) u
      ⟨packK_S k.good r1, fun s m => by have := r2 s m; cases s <;> exact this, r3⟩
    post := d.post
    claims x h := d.claims x (packS_K h)
    job p l x ss f dp a := d.job p l x ss f dp (ch a)
    agg l op ks t z a b e0 := by
      obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
      exact packK_S k.good (dq_pack.2 fun u m => dq_pack.1 (d.agg l op ks t _ (ch a) (pk b) (congrArg (Option.map _) e)) u
        (mem_sortOn.2 ((mergeSort_perm _ _).subset m)))
    mkBlk _ _ _ h := dq_bag.2 (forall_mem_map.2 fun y m => h y ((mergeSort_perm _ _).subset m))
    ask p dk l y po x t z a b := d.ask p dk l y po x t z a (ch b)
    serve _ _ _ _ _ _ e := nomatch e
    absorb _ _ _ _ _ _ _ := dq_nil
    accept _ _ _ _ _ _ _ _ _ := dq_nil }
theorem run_wf (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) {ms}
    (r : LedgerRules.run E (World.start (cS o P Hs low)) ms = some w) : Clean Q w := run_clean (dutyS k pl vp hP law) r fun p _ => k.atom.1 p
theorem plan_key (i : Inv E w Gh) {r x} (h : w.plan? r = some x) {j} (k : Plan.Key x.plan j) : ∃ y ∈ x.req.ins, y.1.2 = j := by
  obtain ⟨b, mb, _, ok⟩ := i.plan r x h
  obtain ⟨n, _, _, _, _, pt⟩ := (i.born b mb).made
  rw [ok.same.2.2.1]
  refine part_key (low := low) (dk := ()) pt ?_ k
  cases c : x.closed
  · exact .inl (by rw [← ok.opn c])
  · exact let ⟨_, _, _, e, _⟩ := ok.join c; .inr ⟨_, _, e⟩
section
variable (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) (i : Inv E w Gh) (cl : Clean Q w)
include k pl vp hP law i cl
/-- V is proved from the job and the chain, before or after the press; S from the plan alone -/
theorem delegable {t : Nat} {n} (hn : w.nodes[t]? = some n) (early) : undelegable E w early false n = false := by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  refine fun _ => ⟨can_dq.2 (jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s ms <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ q)
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
    · exact .inl ⟨trivial, can_dq.2 (((wits_mem hw v mv).2.2.2 (k.cl _) vp (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ q))).1 nofun)⟩
theorem no_deleg : win mde E w .deleg = false := win_false fun _ _ hn => delegable k pl vp hP law i cl hn false
end
end LedgerRules.ChainCircuits.Variants
