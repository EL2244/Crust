import LedgerRules.EitherOrderShift
import LedgerRules.PackProfiles
import LedgerRules.WireOrder
import LedgerRules.VictimSearch
/-! Profile W, the tower profile and the merging profile in the games: honest alphabet, and for W a hostile host with every range and head bit. -/
open LedgerRules LedgerRules.ChainCircuits
variable (d : Dial) (E : Env FT)
abbrev cW : Core FT := coreW oF d.P d.H (fun _ => 0) (archM d) true
def lws (p : Plan FT) (f : Form) : List (Step (FactW FT) (WitW FT) (OpW FT)) := let l := f.ws.zip p.q.cells
  (l.zip (l.getLast?.toList ++ l)).zipIdx.flatMap fun (((w, c), (v, b)), k) => [true, false].flatMap fun hd => [w.2.au, kX.au].map fun au =>
    .own (.k (.s (f.b.spub oF d.P k))) (.l ⟨au, c.z, w.2.rest, b.z, v.2.rest, c.blinds, b.blinds, w.2.lo, w.2.hi, hd⟩ (adv 1))
def put (w : World (cW d)) (t : Nat) (s : String) (pre : List (Move (cW d))) (p : Plan FT) (f : Form) : List (Macro (cW d)) :=
  (run E w pre).toList.map fun w1 =>
    let st := ((f.steps d).map stepW ++ lws d p f).filter fun x => (runSteps E w1 (some w1.K) w1.KS w1.KF [x]).isSome
    let ns := (notesTo (pkOf (cW d) E (0, 0)) [f.b]).filter (·.v != 0); let id := w1.nodes.length
    (s, pre ++ .forge t [[(f.b, f.n, f.anc)]] st :: ns.zipIdx.flatMap fun (m, i) => [.deliver (0, 0) m id, .credit (0, 0) (.got (w1.got.length + i)) 0 id])
def genW (S : Scn) (w : World (cW d)) : List (Macro (cW d)) := honestMoves E S (kX.pk oF d.P) w ++ (w.nodes.getLast?.toList.flatMap fun n =>
  let kV : PK FT := keys (cW d) E 0 (0, 0); let len := n.chain.length; let Vk := kV.pk oF d.P
  let vic : List (Note FT) := ((w.names.filterMap (·.note)).filter fun m : Note FT => m.pk == Vk && m.v != 0).take 2
  [1, 2, 3].flatMap fun z => (hplan d kV 0 vic [(Vk, 3)] 1 0 (adv 5) z).toList.flatMap fun p => (forms d (archM d n.chain) (fun _ => kV.nk) p 1 len).flatMap fun f =>
    let c := p.q.cells.length; let rs := (List.range c).flatMap fun lo => (List.range (c - lo)).map fun i => (lo, lo + i + 1)
    (rs.map ([·]) ++ rs.flatMap fun r => (rs.filter (·.1 > r.1)).map ([r, ·])).flatMap fun l => [true, false].flatMap fun fit =>
      let (qs, g) := ranged d p l fit f
      [qs, qs.take 1, []].flatMap fun qs => put d E w (w.nodes.length - 1) s!"press {qs.length} of {l} fit{fit}" (qs.map (.pressX 0)) p g)
def startW (S : Scn) : Option (World (cW d)) := do
  let w ← run E (World.start (cW d)) (opening S ++ [.reveal (.host (0, 0))])
  let p ← hplan d kX 0 [] [(pkOf (cW d) E (0, 0), 2), (pkOf (cW d) E (0, 0), 3)] 0 2 (adv 5) 0
  let f ← (forms d (archM d []) (fun _ => kX.nk) p 0 0).head?
  run E w (← (put d E w 0 "" [] p (ranged d p [(0, p.q.cells.length)] false f).2).head?).2
def ordMain (k : Nat) : IO Unit := do
  let r : Refs := (← IO.mkRef [], ← IO.mkRef {}, false); let E := env r
  let S : Scn := { name := "W", depth := 2, host := true, job := true, rich := true, merge := true }
  for off in [none, some Ck.sOpen, some .sLo, some .sHi, some (.slot 40), some .sSig, some .i_al_rng] do for C in [1, 2] do
    let d := Case.dial ⟨S, C, 1, 0, 0, 1, false, false, []⟩ r false off
    IO.println s!"W C={C} off {repr off}: {((startW d E S).map fun w => (dfs E Game.all (genW d E S) (if off.isNone then k else 1) w [] {}).show).getD "no start"}"
  for cap in [0, 1, 2, 3, 4, 5] do      -- tower profile, merging profile at 3 and at 2, W riding, W with a kept word, wire order
    let d := Case.dial ⟨S, 2, 1, 0, 0, 1, false, false, []⟩ r false none
    let c := if cap = 5 then designS d.P false 8 FT oF else if cap < 3 then prof oF d.c ([none, some 3, some 2].getD cap none) else designWf d.P false 8 true (cap - 2) FT oF
    let sh (i : Nat) : List (Move c) := [.plan 1 0 0 { ins := [], outs := [(.acct (0, 0), 2, 0)], pub := -2, cap := 0, chg := .acct (1, 0), ext := { coin := 512 * i + 3 } } 0,
      .join i [] [], .press i [], .prove i 0 0 0 0 [], .send i [.pool]]
    IO.println s!"profile {cap}: {((run E (World.start c) (sh 0 ++ sh 1 ++ [.mine 0 []])).map fun w => (dfs E Game.all (honestMoves E S (adv 5)) (k + 1) w [] {}).show).getD "no start"}"
