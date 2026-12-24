import LedgerRules.GameRunExample
import LedgerRules.NodeGames
/-! Non-vacuity of the node's liveness theorems: fair runs with clean calls in which the games' premises are met, all but the floors (Flo fails at toy dials) (live_twoWord; live_oneWord is in LaggingIndexExample); on weak
    hashes spend and burn are won and the finder fires (live_lost); past the capacity a note cannot be spent (age_probe). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option Elab.async false
def PW : Par := { C := 1, lgE := 2, L := 1, lag := 1, dI := 2, room := 4, dH := 5, MAX := 1000, maxN := 1 }
def PI : Par := { C := 2, lgE := 1, L := 1, dI := 3, room := 8, dH := 4, MAX := 1000, maxN := 3 }
theorem PW_ok : PW.Ok := by constructor <;> first | exact fun _ => rfl | decide
theorem PI_ok : PI.Ok := by constructor <;> first | exact fun _ => rfl | decide
variable {c : Core Nat}
/-- a deposit, mined in block 1 and credited; then n empty blocks -/
def fund (n : Nat) : List (Move c) :=
  [.plan 0 0 0 { ins := [], outs := [(.acct (0, 1), 60, 0)], pub := -60, cap := 0, chg := .acct (0, 0), ext := { coin := 1 } } 0,
   .join 0 [] [], .press 0 [], .prove 0 0 0 0 0 [], .mine 0 [0], .credit (0, 1) (.out 0 0) 0 1] ++ (range n).map fun i => .mine (i + 1) []
/-- a payment (a withdrawal where a bundle holds one action) pressed and proved at height n + 1, not mined; one more block;
    a stranger lifts it -/
def wait (n : Nat) : List (Move c) := let v := if c.maxActs = 1 then 0 else 59; fund n ++
  [.plan 0 0 (n + 1) { ins := [((0, 1), .out 0 0)], outs := [(.acct (1, 1), v, 0)].take v, pub := 59 - v, cap := 1, chg := .acct (0, 0) } 0,
   .join 1 [] [], .press 1 [], .prove 1 0 (n + 1) 1 0 [], .mine (n + 1) [], .agg 0 (n + 2) (.lift 0) [1]]
/-- At the tip t: index 3, a note credited in epoch 0 is held and can be swept; version and aggregate are alive, due and
    accepted; the plan is proved again and mined at both fees. Below: the output was in the payee's box. -/
def busy (E : Env Nat) (t : Nat) (w : World c) : Bool := fair .fresh w && (w.nodes[t]?).any fun n => tagEpoch c n == 3 &&
  ((held w n).any fun y => y.2.2 == 1 && sweep E w y.1 y.2.1 t 0 && (inboxAt w 0 n).contains (y.1, y.2.1)) &&
  ([1, 2].all fun v => (tryMine E w t [v]).isSome && (w.pack? v).any fun k => k.hon && (k.anchor :: k.was).all fun i =>
    n.path.contains i && (w.nodes[i]?).any fun a => n.chain.length + c.early < (tagEpoch c a + 2) * c.E) &&
  (w.plan? 1).any fun r => r.alone && r.txid.isSome && due E w r n && [0, 1].all fun f =>
    ((step E w (.prove 1 0 t f 0 [])).bind fun w' => tryMine E w' t [w.packs.length]).isSome
def four : List Game := [.spend, .receive, .survive, .bump]
abbrev XN (P : Par) (two : Bool) (R : Nat) (o : Ops Nat) := Nd.kind P (hGap P two R) true none Nat o
abbrev LN (P : Par) (two : Bool) (R : Nat) (o : Ops Nat) : Variants.Lv (XN P two R o) := Variants.lvV.prof none
def callsN (P : Par) (two : Bool) (R : Nat) (g : Game) (o : Ops Nat) (E : Env Nat) (ms : List (Move (X.coreX (XN P two R o)))) : List (Call Nat) :=
  match run E (World.start _) ms with
  | some w => Variants.liveC E w (ghost E ms) (LN P two R o) (hGapsc o P two R) g
  | none => []
example (P two R o) : X.coreX (XN P two R o) = node P (hGap P two R) true none Nat o := rfl
def allL (P : Par) (two : Bool) (R n : Nat) : List (Call Nat) := four.flatMap fun g => callsN P two R g kG.o EK (wait n)
section
variable (P : Par) (two : Bool) (R n : Nat) (t : BT Nat)
def Lived : Prop := ∃ w, run EK (World.start (X.coreX (XN P two R kG.o))) (wait n) = some w ∧
  busy EK (n + 2) w = true ∧ Variants.Tmp EK w (LN P two R kG.o) ∧ NC kG.o.H (kG.o.num 0) (allL P two R n)
/-- the checks, in pieces that the kernel takes one at a time: the run and its common calls; the games' calls at nodes a .. a + k - 1 -/
def okStart : Bool := (run EK (World.start (X.coreX (XN P two R kG.o))) (wait n)).any fun w : World (X.coreX (XN P two R kG.o)) => busy EK (n + 2) w &&
  (w.planL.all fun x => EK.accts.all fun a => !x.1.req.ins.isEmpty || vkOf (X.coreX (XN P two R kG.o)) EK a != Plan.au x.1.plan) &&
  t.ok kG (X.runB (X := XN P two R kG.o) (hGapsc kG.o P two R) EK w (ghost EK (wait n)) ++ (wits w).flatMap ((XN P two R kG.o).wit (hGapsc kG.o P two R)))
def okAt (a k : Nat) : Bool := (run EK (World.start (X.coreX (XN P two R kG.o))) (wait n)).all fun w => w.nodes.length == n + 3 &&
  ((w.nodes.drop a).take k).all fun y => four.all fun g => t.ok kG (Variants.gameC EK w (ghost EK (wait n)) (LN P two R kG.o) (hGapsc kG.o P two R) y g)
variable {P two R n t}
theorem okAt_add {a k l} (h : okAt P two R n t a k = true) (g : okAt P two R n t (a + k) l = true) : okAt P two R n t a (k + l) = true := by
  simp only [okAt, Option.all_eq_true, Bool.and_eq_true, take_add, all_append, drop_drop] at *
  exact fun w e => ⟨(h w e).1, (h w e).2, (g w e).2⟩
theorem lived
    (r : okStart P two R n t = true) (k : okAt P two R n t 0 (n + 3) = true) : Lived P two R n := by
  obtain ⟨w, r, s⟩ := (Option.any_eq_true ..).1 r
  simp only [Bool.and_eq_true] at s
  have k := Bool.and_eq_true_iff.1 ((Option.all_eq_true ..).1 k w r)
  rw [← beq_iff_eq.1 k.1, drop_zero, take_length] at k
  have nc : NC kG.o.H (kG.o.num 0) (allL P two R n) := BT.nc (t := t) (all_eq_true.2 fun y m => by
    obtain ⟨g, mg, m⟩ := mem_flatMap.1 m
    simp only [callsN, r] at m
    exact (mem_append.1 m).elim (all_eq_true.1 s.2 y) fun m => let ⟨u, mu, m⟩ := mem_flatMap.1 m
      all_eq_true.1 (all_eq_true.1 (all_eq_true.1 k.2 u mu) g mg) y m)
  have tm : Variants.Tmp EK w (LN P two R kG.o) := fun i x h a m => ⟨fun q => bne_iff_ne.1 ((Bool.or_eq_true_iff.1
    (all_eq_true.1 (all_eq_true.1 s.1.2 (x, i) (mem_planL.2 h)) a m)).resolve_left (by rw [q]; nofun)), nofun⟩
  exact ⟨w, r, s.1.1, tm, nc⟩
end
def lI : BT Nat := eval% BT.of kG (allL PI true 6 6)
theorem i1 : okAt PI true 6 6 lI 0 6 = true := by decide +kernel
theorem i2 : okAt PI true 6 6 lI 6 3 = true := by decide +kernel
theorem live_twoWord : Lived PI true 6 6 := lived (by decide +kernel) (okAt_add i1 i2)
/-- after the funding, the coalition (seed 9) deposits 5 to itself and withdraws it, in two blocks of its own -/
def raid (H : Nat → List Nat → Nat) : List (Move (X.coreX (XN P0 true 4 (kitN H).o))) := fund 0 ++ Option.getD (do
  let k := kitN H; let Hs := hGap P0 true 4
  let n ← (← run (EH H 1) (World.start (X.coreX (XN P0 true 4 k.o))) (fund 0)).nodes[1]?
  let (p, _) ← Scn.plan k {} 9 (pay k [] [((key k 9 1).pk k.o P0, 5)] (-5) 0 77 4)
  let r ← ChainCircuits.prove k.o P0 Hs (arch k.o P0 Hs n.chain) (nks k 9) p [] 0 1
  let (q, _) ← Scn.plan k {} 9 (pay k [(1, ← p.dr.outs[0]?)] [] 5 0 77 0)
  let s ← ChainCircuits.prove k.o P0 Hs (arch k.o P0 Hs ([r.1] :: n.chain)) (nks k 9) q [] 0 2
  pure [.forge 1 [r.1] r.2, .forge 2 [s.1] s.2]) []
/-- g is won, and the finder fires on the run's list -/
def LostL (H : Nat → List Nat → Nat) (g : Game) : Prop := (∃ w, run (EH H 1) (World.start _) (raid H) = some w ∧ win .any (EH H 1) w g = true) ∧
  find H 0 (callsN P0 true 4 g (kitN H).o (EH H 1) (raid H)) ≠ none
theorem lostL {H g} (m : (find H 0 (callsN P0 true 4 g (kitN H).o (EH H 1) (raid H))).isSome = true)
    (r : (run (EH H 1) (World.start _) (raid H)).any (win .any (EH H 1) · g) = true) : LostL H g :=
  let ⟨w, r, s⟩ := (Option.any_eq_true ..).1 r; ⟨⟨w, r, s⟩, Option.isSome_iff_ne_none.1 m⟩
/-- mk reads nothing: a stranger burns; nf does not read the index: no note is ever spent; with mix the raid runs and wins nothing -/
theorem live_lost : LostL (weak DomainTagNumber.mk 0) .burn ∧ LostL (weak DomainTagNumber.nf 1) .spend ∧
    (run EK (World.start _) (raid mix)).any (fun w => w.nodes.length == 4 && !win .any EK w .burn && !win .any EK w .spend) = true :=
  ⟨lostL (by decide +kernel) (by decide +kernel), lostL (by decide +kernel) (by decide +kernel), by decide +kernel⟩
/-- index of node t, capacity, and whether the note of epoch 0 can be swept there -/
def probe (two : Bool) (t : Nat) : Option (Nat × Nat × Bool) := do
  let P := { PI with C := 1 }
  let w ← run EK (World.start (X.coreX (XN P two 1 kG.o))) (fund (t - 1))
  let y ← (held w (← w.nodes[t]?)).head?
  pure (P.x t, (hGap P two 1).cap, sweep EK w y.1 y.2.1 t 0)
theorem age_probe : [probe false 4, probe false 5, probe true 8, probe true 9] =
    [some (1, 1, true), some (2, 1, false), some (3, 3, true), some (4, 3, false)] := by decide +kernel
-- calls listed, by game
#eval four.map fun g => ((callsN PW false 5 g kG.o EK (wait 12)).length, (callsN PI true 6 g kG.o EK (wait 6)).length)
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.live_twoWord
#print axioms LedgerRules.Safe.Demo.live_lost
#print axioms LedgerRules.Safe.Demo.age_probe
