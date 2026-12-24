import HostLayer.ResultsTable
import LedgerRules.FirstEpochKernelForm
/-! Each game can be lost. The channel wallet's model of the table (tabC, which meets 28 games) with one fault, at the standard settings;
    for each fault a run that wins the games named. The kernel plays the runs. -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace LedgerRules.HostCore.Faults
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.BuiltSettings
abbrev P : Par := .stdFour
abbrev Hs : Hist := HB SettingsGames.stdSetting
abbrev Rel (W : Type) := Fact W → Wit W → Option (List (W × W))
section
variable {W : Type} [DecidableEq W] (o : Ops W) (r : Rel W)
def proveBy (a : Arch W (Hs.S W)) (nk : Nat → W) (p : Plan W) (fee n : Nat) : Option (Pack W × List (Stp W)) :=
  a.ancs[n]?.bind fun an => Fast.proveF o P Hs r an (a.find o P n) (Hs.build o (a.views.take n)) (a.live o P Hs) nk p fee
def jobBy (ks : Acct → PK W) (ch : List (Blk W)) (p : Plan W) (fee d : Nat) : Doc W := dl (fun | .own (.v x) (.v _ w) => dJob o x w | _ => .nil)
  (((proveBy o r (arch o P Hs ch) (fun j => (ks (0, j)).nk) p fee (ch.length - d)).map (·.2)).getD [])
def proveOn {N nid hit} (priv : Bool) (k : Acct → PK W) (d : Dk o P Hs (N := N) nid hit) (ch : List (Blk W)) (p : Plan W) (fee dp : Nat) :
    Option (Pack W × List (Stp W) × Dk o P Hs nid hit) := let d := d.sync k ch
  ((proveBy o r d.ar (fun j => (k (0, j)).nk) p fee (d.v.chain.length - dp)).map fun x => (x.1, x.2, ())).map fun x =>
    (((d.kept.map (·.2)).find? (· = x.1)).getD x.1, x.2.1, if priv then { d with kept := (p, x.1) :: d.kept } else d)
/-- tabC with r in the place of its relation -/
@[reducible] def model : Core W :=
  { tabC W o with
    R := r, job := fun ks ch p _ fee d => (jobBy o r ks ch p fee d, []), prove := fun k d ch p _ _ fee dp _ => proveOn o r false k d ch p fee dp }
theorem model_eq : model o (R o P Hs box) = tabC W o := rfl
/-- the same with plan files on the disk -/
@[reducible] def filed : Core W :=
  { @objB P Hs endOrd true W _ o with
    R := r, job := fun ks ch p _ fee d => (jobBy o r ks ch p fee d, []), prove := fun k d ch p _ _ fee dp _ => proveOn o r true k d ch p fee dp }
theorem filed_eq : filed o (R o P Hs box) = @objB P Hs endOrd true W _ o := rfl

inductive Fault
  | noLink | noWindow | noScan | noSignature | noS | memoFree | pairFree | tipOnly | wrongPayee | fatState | listInOrder | hostSigns
  | diskCoins | picky | deaf | lateProver | feeAtCap | emptyJob | fullJob | planFiles
  deriving DecidableEq
def bare (b : Body W) : Body W := { b with memo := [] }
def broken : Fault → Core W
  /- the validator and the relation -/
  | .noLink => { model o r with   -- the running total need not close
      R := fun (f : Fact W) (w : Wit W) => match f, w with | .v x, .v l w => r (.v { x with Ap := w.prev.cell (val o) P }) (.v l w) | f, w => r f w }
  | .noWindow => { model o r with   -- spent words are forgotten
      apply := fun (s : ChainCircuits.St W (Hs.S W)) b => (model o r).apply { s with hs := ({ s.hs.1 with s0 := [], s1 := [], s2 := [] }, s.hs.2) } b }
  | .noSignature => { model o r with R := fun f w => (r f w).map fun _ => [] }
  | .noS => { model o r with   -- no statement of authority is demanded
      apply := fun s b => ((model o r).apply s b).map fun x => (x.1, x.2.1.filter fun (f : Fact W) => match f with | .s _ => false | _ => true, x.2.2) }
  | .memoFree => { model o r with   -- txid and statements leave the memo out
      apply := fun s (b : Blk W) => (model o r).apply s (b.map (·.map fun y => (bare y.1, y.2)))
      head := fun t => { (model o r).head t with txid := (bare t).m o P } }
  | .pairFree => { model o r with   -- the first word of a pair is not checked
      R := fun (f : Fact W) (w : Wit W) => match f, w with
               | .v x, .v l w => r (.v { x with g := (x.g.zip w.pos).map fun q => (q.1.1, if q.1.1 then q.2.g0 (val o) P Hs w.rho w.e else q.1.2.1, q.1.2.2) }) (.v l w)
               | f, w => r f w }
  | .tipOnly => { model o r with   -- only the newest anchor is accepted
      apply := fun (s : ChainCircuits.St W (Hs.S W)) (b : Blk W) => if b.all (·.all (·.2.1 == s.n)) then (model o r).apply s b else none }
  | .fatState => { model o r with docSt := fun s => .cons ((model o r).docSt s) (.ws (.replicate 200 (zero o))) }
  /- keys, device and host -/
  | .hostSigns => { model o r with sk := fun sd j => o.H DomainTagNumber.key [(pak o box sd j).hk] }
  | .noScan => { model o r with accept := fun (k : Acct → PK W) d _ _ (x : Acct × Note W) => (x.2.pk == (k x.1).pk o P, d) }   -- the chain is not read
  | .deaf => { model o r with accept := fun k d ch b (x : Acct × Note W) => if x.2.v == 30 then (false, d) else (model o r).accept k d ch b x }
  | .wrongPayee => { model o r with part := fun k d ch q => (model o r).part k d ch { q with outs := q.outs.map fun y => (q.chg, y.2) } }
  | .picky => { model o r with part := fun k d ch q co => if q.outs.any (·.2.1 == 58) then none else (model o r).part k d ch q co }
  | .diskCoins => { model o r with part := fun k d ch q co => (model o r).part k d ch q fun i => o.H 200 (co i :: ((model o r).docDisk d).words) }
  | .lateProver => { model o r with prove := fun k d ch p s h f dp co => if ch.length > 1 then none else (model o r).prove k d ch p s h f dp co }
  | .feeAtCap => { model o r with prove := fun k d ch (p : Plan W) s h f dp co => if f == 0 && p.dr.cap != 0 then none else (model o r).prove k d ch p s h f dp co }
  | .listInOrder => { model o r with docAsk := fun (q : Lst W) => .list [.n q.lo, .n q.hi, .bag (q.lists.map dTags)] }   -- the real list first
  | .emptyJob => { model o r with job := fun _ _ _ _ _ _ => (.nil, []) }
  | .fullJob => { model o r with job := fun (k : Acct → PK W) ch p s f d => (.cons (.w (k (0, 0)).hk) ((model o r).job k ch p s f d).1, []) }
  | .planFiles => filed o r
end
def Broken (k : Fault) : Design := fun _ _ o => broken o (R o P Hs box) k
def Fault.loses : Fault → List Game
  | .noLink => [.balance, .supply] | .noWindow => [.oneSpend, .once] | .noScan => [.phantom, .supply, .twin] | .noSignature => [.authority]
  | .noS => [.authority, .graft] | .memoFree => [.nm] | .pairFree => [.burn, .roadblock] | .tipOnly => [.survive] | .wrongPayee => [.faithful]
  | .fatState => [.prune] | .listInOrder => [.canon] | .hostSigns => [.key] | .diskCoins => [.stateless] | .picky => [.pay] | .deaf => [.receive]
  | .lateProver => [.spend, .reprove, .refork] | .feeAtCap => [.bump] | .emptyJob | .fullJob => [.deleg] | .planFiles => [.refee]

/-! The runs. -/
def accts : List Acct := [(0, 0), (1, 0)]
abbrev env := symEnv accts [.pool]
/-- the coalition may write any word -/
abbrev anyWord : Env Term := { env with knows := fun _ _ => true }
section
variable {c : Core Term}
/-- party 0 deposits a coin: 60 to itself, 30 to party 1 -/
def deposit : List (Move c) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (0, 0), 60, 0), (.acct (1, 0), 30, 0)], pub := -92, cap := 2, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 1 0 []]
def funded : List (Move c) := deposit ++ [.mine 0 [0], .credit (0, 0) (.out 0 0) 0 1]
/-- it pays 58 of the 60 to party 1 -/
def request : List (Move c) := funded ++
  [.plan 0 0 1 { ins := [((0, 0), .out 0 0)], outs := [(.acct (1, 0), 58, 0)], pub := 0, cap := 2, chg := .acct (0, 0), memo := 1 } 0, .join 1 [] []]
def proved : List (Move c) := request ++ [.press 1 [], .prove 1 0 1 1 0 []]
/-- moves, then what the coalition makes of the world they lead to -/
def andThen (ms : List (Move c)) (f : World c → Option (List (Move c))) : List (Move c) := ms ++ ((run env (World.start c) ms).bind f).getD []
/-- a second deposit, by party 1 -/
def second : List (Move c) :=
  [.plan 1 0 0 { ins := [], outs := [(.acct (1, 0), 9, 0)], pub := -9, cap := 0, chg := .acct (1, 0), memo := 1, ext := { coin := 3 } } 0, .join 1 [] [], .press 1 [], .prove 1 0 0 0 0 []]
/-- the coalition plans and proves q above block t with the keys ks -/
def hostile (w : World c) (t : Nat) (ks : c.PK) (q : Req c.Note Term) : Option (c.Plan × c.Pack × Steps c) := do
  let n ← w.nodes[t]?
  let p ← c.join (← c.part (fun _ => ks) c.disk0 n.chain q fun i => .adv (9 + i)).1 [] (.range (q.ins.length + q.outs.length))
  let x ← c.prove (fun _ => ks) c.disk0 n.chain p [] [] 0 0 fun i => .adv (99 + i)
  pure (p, x.1, x.2.1)
end
abbrev o := symOps
def own : PK Term := pak o box (.adv 0) 0
def key (p : Nat) : PK Term := pak o box (.seed p) 0
/-- the statements of the body b at the anchor a, on the witnesses of st changed by f -/
def restate (b : Body Term) (a : Term) (f : VWit Term U Bool → VWit Term U Bool) (st : List (Stp Term)) : List (Stp Term) := st.map fun
  | .own (.v _) (.v l w) => .own (.v (b.vpub o P a 0)) (.v l (f w)) | .own (.s _) w => .own (.s (b.spub o P 0)) w | s => s
def note (v : U) : Note Term := ⟨(key 0).pk o P, .adv 1, .adv 2, v⟩
def play (r : Rel Term) : (k : Fault) → List (Move (broken o r k))
  | .noLink => andThen [.reveal (.pk (0, 0))] fun w => do   -- a deposit of 12 that declares 5
      let (p, k, st) ← hostile w 0 own ⟨[], [((key 0).pk o P, 12, .adv 1)], -12, 0, own.pk o P, [], { coin := 2 }⟩
      let y ← List.head? (show Pack Term from k); let b : Body Term := { y.1 with vbal := ofInt (-5) }
      pure [.forge 0 [[(b, y.2)]] (restate b y.2.2 (fun w => { w with prev.s := w.prev.s + 7 }) st), .deliver (0, 0) (← (Plan.outs p).head?) 1, .credit (0, 0) (.got 0) 0 1]
  | .noWindow => proved ++ [.mine 1 [1], .mine 2 [1]]
  | .noScan => [.reveal (.pk (0, 0)), .deliver (0, 0) (note 5) 0, .deliver (0, 0) (note 6) 0, .credit (0, 0) (.got 0) 0 0, .credit (0, 0) (.got 1) 0 0]
  | .noSignature => andThen (funded ++ [.reveal (.host (0, 0)), .reveal (.note (.out 0 0))]) fun w => do   -- a host spends without the device
      let (_, k, st) ← hostile w 1 (key 0) ⟨[((0, 0), ← noteAt w (.out 0 0))], [], 60, 0, own.pk o P, [], {}⟩
      pure [.forge 1 [k] st]
  | .noS => andThen (proved ++ [.send 1 [.pool]]) fun w => do   -- a stranger mines the payment under another txid
      pure [.forge 1 [List.map (fun (y : Body Term × Nat × Term) => ({ y.1 with memo := [.adv 1] }, y.2)) (← w.pack? 1).pack] []]
  | .memoFree => andThen (proved ++ [.send 1 [.pool]]) fun w => do
      pure [.forge 1 [List.map (fun (y : Body Term × Nat × Term) => ({ y.1 with memo := [.adv 1] }, y.2)) (← w.pack? 1).pack] []]
  | .pairFree => andThen (proved ++ [.send 1 [.pool]]) fun w => do   -- a stranger posts the nullifier that it saw
      let nf := (← (← List.head? (show Pack Term from (← w.pack? 1).pack)).1.pairs.head?).1
      let (_, k, st) ← hostile w 1 own ⟨[], [(own.pk o P, 5, .adv 1)], -5, 0, own.pk o P, [], { coin := 2 }⟩
      let y ← List.head? (show Pack Term from k); let b : Body Term := { y.1 with pairs := y.1.pairs.map fun g => (nf, g.2) }
      pure [.forge 1 [[(b, y.2)]] (restate b y.2.2 id st)]
  | .tipOnly => deposit ++ [.mine 0 []]
  | .wrongPayee => deposit.take 2
  | .fatState => []
  | .listInOrder => funded ++ [.ask (0, 0) (.out 0 0) 0 1 { lo := 0, hi := 1, decoys := 1, birth := true } []]
  | .hostSigns => [.reveal (.host (0, 0))]
  | .diskCoins => funded
  | .picky => request
  | .deaf => deposit ++ [.mine 0 [0]]
  | .lateProver => proved ++ [.mine 1 []]
  | .feeAtCap => deposit.take 3
  | .emptyJob => deposit ++ second ++ [.mine 0 [0], .mine 1 [1]]
  | .fullJob => deposit.take 3
  | .planFiles => andThen (deposit ++ [.send 0 [.pool], .reveal (.disk 0 2)]) fun w => do   -- the thief proves value at another fee
      let (k, st, _) ← (filed o r).prove (fun _ => key 0) (filed o r).disk0 [] (← w.plan? 0).plan [] [] 2 0 fun _ => .adv 0
      pure [.forge 0 [k] (List.filter (fun (s : Stp Term) => match s with | .own (.v _) _ => true | _ => false) st)]
def light (r : Rel Term) (k : Fault) : (broken o r k).Wit → Doc Term := by cases k <;> exact Fast.light
/-- winJ, newest block first -/
def won {c : Core Term} (m : Mode) (E : Env Term) (w : World c) (g : Game) : Bool :=
  (g.classI || g == .key || if g.ever then fair0 m w else fair m w) && w.nodes.zipIdx.reverse.any fun (n, t) => winAtJ c.pays E w t n g
def wins (E : Env Term) (r : Rel Term) (k : Fault) (gs : List Game) : Bool := (Fast.runQ (light r k) E (World.start (broken o r k)) (play r k)).any fun w =>
  gs.all fun g => [Mode.fresh, .any].all (won · E w g)
abbrev quick : Rel Term := Fast.Rs o P Hs
theorem played {E k gs g} (h : wins E quick k gs = true) (m : g ∈ gs) (mde) : ∃ ms w, run E (World.start (Broken k Term o)) ms = some w ∧ winJ mde (Broken k Term o).pays E w g = true := by
  obtain ⟨law, -⟩ := duties_blt (SortingForm.Sw.quadOk SettingsGames.stdSetting true 16384) Fast.ord
  rw [quick, Fast.Rs_eq o P Hs law, wins, Fast.runQ_eq _ _ (by cases k <;> exact Fast.light_ok)] at h
  obtain ⟨w, r, h⟩ := (Option.any_eq_true ..).1 h
  have := List.all_eq_true.1 (List.all_eq_true.1 h g m) mde (by cases mde <;> decide)
  rw [won, List.any_reverse] at this
  exact ⟨_, w, r, this⟩
theorem run_noLink : wins env quick .noLink Fault.noLink.loses = true := by decide +kernel
theorem run_noWindow : wins env quick .noWindow Fault.noWindow.loses = true := by decide +kernel
theorem run_noScan : wins env quick .noScan Fault.noScan.loses = true := by decide +kernel
theorem run_noSignature : wins env quick .noSignature Fault.noSignature.loses = true := by decide +kernel
theorem run_noS : wins env quick .noS Fault.noS.loses = true := by decide +kernel
theorem run_memoFree : wins env quick .memoFree Fault.memoFree.loses = true := by decide +kernel
theorem run_pairFree : wins env quick .pairFree Fault.pairFree.loses = true := by decide +kernel
theorem run_tipOnly : wins env quick .tipOnly Fault.tipOnly.loses = true := by decide +kernel
theorem run_wrongPayee : wins env quick .wrongPayee Fault.wrongPayee.loses = true := by decide +kernel
theorem run_fatState : wins env quick .fatState Fault.fatState.loses = true := by decide +kernel
theorem run_listInOrder : wins env quick .listInOrder Fault.listInOrder.loses = true := by decide +kernel
theorem run_hostSigns : wins env quick .hostSigns Fault.hostSigns.loses = true := by decide +kernel
theorem run_diskCoins : wins env quick .diskCoins Fault.diskCoins.loses = true := by decide +kernel
theorem run_picky : wins env quick .picky Fault.picky.loses = true := by decide +kernel
theorem run_deaf : wins env quick .deaf Fault.deaf.loses = true := by decide +kernel
theorem run_lateProver : wins env quick .lateProver Fault.lateProver.loses = true := by decide +kernel
theorem run_feeAtCap : wins env quick .feeAtCap Fault.feeAtCap.loses = true := by decide +kernel
theorem run_emptyJob : wins env quick .emptyJob Fault.emptyJob.loses = true := by decide +kernel
theorem run_fullJob : wins env quick .fullJob Fault.fullJob.loses = true := by decide +kernel
theorem run_planFiles : wins env quick .planFiles Fault.planFiles.loses = true := by decide +kernel
/-- Each fault loses the games listed for it, in both modes. -/
theorem lost (k : Fault) (g) (h : g ∈ k.loses) (mde) : ¬ Meets (Broken k) mde g := fun m => by
  have : wins env quick k k.loses = true := by
    cases k <;> first | exact run_noLink | exact run_noWindow | exact run_noScan | exact run_noSignature | exact run_noS | exact run_memoFree | exact run_pairFree | exact run_tipOnly | exact run_wrongPayee | exact run_fatState | exact run_listInOrder | exact run_hostSigns | exact run_diskCoins | exact run_picky | exact run_deaf | exact run_lateProver | exact run_feeAtCap | exact run_emptyJob | exact run_fullJob | exact run_planFiles
  obtain ⟨ms, w, r, z⟩ := played this h mde
  cases z.symm.trans (m _ _ _ ms w Fast.ord r)
/-- Every game is lost by a fault, or by a model of the table. -/
theorem every_game (g : Game) (mde) : (∃ k, ¬ Meets (Broken k) mde g) ∨ ¬ Meets tabA mde g := by
  by_cases h : g ∈ [Game.agg, .sync, .syncList, .order, .delegAll]
  · exact .inr (by have := table.1 mde g; rwa [if_pos h] at this)
  · have : ∃ k ∈ [Fault.noLink, Fault.noWindow, Fault.noScan, Fault.noSignature, Fault.noS, Fault.memoFree, Fault.pairFree, Fault.tipOnly, Fault.wrongPayee, Fault.fatState, Fault.listInOrder, Fault.hostSigns, Fault.diskCoins, Fault.picky, Fault.deaf, Fault.lateProver, Fault.feeAtCap, Fault.emptyJob, Fault.fullJob, Fault.planFiles], g ∈ k.loses := by
      revert h; cases g <;> decide
    exact let ⟨k, _, m⟩ := this; .inl ⟨k, lost k g m mde⟩

/-! The nine games for any hash. On free terms no list of calls has a break, so there the games allow no win at all. -/
theorem ofList_inj : ∀ {a b : List Term}, Term.ofList a = .ofList b → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by injection h with x y; rw [x, ofList_inj y]
theorem no_break {lt z cs} : ¬ Break (symOps lt) z cs := by
  rintro (⟨⟨_, _⟩, _, ⟨_, _⟩, _, n, e⟩ | ⟨⟨_, _⟩, _, _, _, e⟩)
  · injection e with x y; exact n ⟨x, ofList_inj y⟩
  · cases e
def classI : List Fault := [.noLink, .noWindow, .noScan, .noSignature, .memoFree, .wrongPayee, .fatState, .listInOrder]
theorem any_noLink : wins anyWord quick .noLink (Fault.noLink.loses.filter (·.classI)) = true := by decide +kernel
theorem any_noWindow : wins anyWord quick .noWindow (Fault.noWindow.loses.filter (·.classI)) = true := by decide +kernel
theorem any_noScan : wins anyWord quick .noScan (Fault.noScan.loses.filter (·.classI)) = true := by decide +kernel
theorem any_noSignature : wins anyWord quick .noSignature (Fault.noSignature.loses.filter (·.classI)) = true := by decide +kernel
theorem any_memoFree : wins anyWord quick .memoFree (Fault.memoFree.loses.filter (·.classI)) = true := by decide +kernel
theorem any_wrongPayee : wins anyWord quick .wrongPayee (Fault.wrongPayee.loses.filter (·.classI)) = true := by decide +kernel
theorem any_fatState : wins anyWord quick .fatState (Fault.fatState.loses.filter (·.classI)) = true := by decide +kernel
theorem any_listInOrder : wins anyWord quick .listInOrder (Fault.listInOrder.loses.filter (·.classI)) = true := by decide +kernel
theorem run_any : classI.all (fun k => wins anyWord quick k (k.loses.filter (·.classI))) = true := by
  simp only [classI, List.all_cons, List.all_nil, any_noLink, any_noWindow, any_noScan, any_noSignature, any_memoFree, any_wrongPayee, any_fatState, any_listInOrder, Bool.and_self]
/-- Each of the nine is lost by a fault, whatever calls are listed. -/
theorem every_classI (g : Game) (h : g.classI = true) : ∃ k, ∀ mde lo hi z calls, 0 < hi → ¬ MeetsAll (Broken k) mde g lo hi z calls := by
  obtain ⟨k, a, m⟩ : ∃ k ∈ classI, g ∈ k.loses.filter (·.classI) := by revert h; cases g <;> decide
  refine ⟨k, fun mde lo hi z calls p all => ?_⟩
  obtain ⟨ms, w, r, v⟩ := played (List.all_eq_true.1 run_any k a) m mde
  refine no_break (all Term o anyWord (fun _ _ => rfl) rfl rfl Fast.ord (fun _ _ _ _ e => by injection e) ?_ (fun _ _ _ _ _ e => by injection e) (fun _ _ _ _ _ _ e => by injection e) ms w r v)
  intro a m; simp only [anyWord, env, symEnv, accts, List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> exact p
end LedgerRules.HostCore.Faults
#print axioms LedgerRules.HostCore.Faults.lost
#print axioms LedgerRules.HostCore.Faults.every_game
#print axioms LedgerRules.HostCore.Faults.every_classI
