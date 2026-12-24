import Refine.Yedoma.Statement.Laws
import Refine.Yedoma.Proof.Basics
/-! # An engine of nets

A program is its own net, a run is what its caller sees, and all points and replies are zeros. It refuses only what comes out of turn. -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Result Rust yedoma Classical Function
open _root_.seed_engine.program (Wire View Dot)
open Refine.SeedEngine (Valid degreeOf)

/-- A net, and the last round of a Verdict. -/
structure Prog where (net : Net) (more : ℕ)
def sideOf (v : View) : Side Wire := ⟨v.wire, v.start.val, v.row.val, v.step.val⟩
def sizesOf (d : Dot) : Sizes := ⟨d.outer.val, d.rows.val, d.cols.val, d.inner.val⟩
/-- The names that the next call gives. -/
def fresh (n : Net) (i : ℕ) : Usize := word (64 * n.calls + i)
namespace Prog
variable (p : Prog)
def tick : Result Prog := ok ⟨p.net.tick, p.more⟩
def node (r : ℕ) (x : Node) : Result (Usize × Prog) :=
  ok (fresh p.net 0, ⟨{ (p.net.sends r).tick with node := update p.net.node (fresh p.net 0) (some x) }, p.more⟩)
def shown (m : Net) (x : Shown) : Prog := ⟨{ m.tick with
  shown := update m.shown (fresh p.net 0) (some x)
  forced := if m.sealing ∧ x.reply then (fresh p.net 0, x.ready) :: m.forced else m.forced }, p.more⟩
def tie (l : List Wire) : Result (Usize × Prog) := ok (fresh p.net 0, ⟨p.net.links (fresh p.net 0) (l, []), p.more⟩)
def rounds : ℕ := max p.net.last p.more
/-- A plan, unless it has too many rounds. -/
def plan (n : Net) : Outcome (Net × ℕ) := if p.rounds < (if n.run then 256 else 2 ^ 32) then .Ok (n, p.rounds) else .Err .Order
def readyOf (u : Usize) : ℕ := (p.net.shown u).elim 0 (·.ready)
def countOf (u : Usize) : ℕ := (p.net.shown u).elim 0 (·.count)
end Prog
def dotNode (n : Net) (a b : Side Wire) (z : Sizes) (k : ℕ) : Node :=
  ⟨n.ring a.wire, z.rows * z.cols * z.outer, k, .kept, .dot a b z none, 0#u32, false⟩
def zeros64 (n : ℕ) : Result (Slice U64) := ok (slice (.replicate n 0#u64))
def zeros32 (n : ℕ) : Result (Slice U32) := ok (slice (.replicate n 0#u32))
def shownCount (n : Net) (u : Usize) : ℕ := (n.shown u).elim 0 (·.count)
/-- The holder j may take part in the program of n. -/
def Member (n : Net) (j : ℕ) : Prop := j < n.terms.n.val ∧ n.parties.preparers.val.testBit j
def knownCount (x : Seen) (w : Wire) : ℕ := (x.net.node w).elim 0 fun y => if x.Knows y then y.count else 0

@[reducible] def engine : Engine where
  Program := Prog
  Plan := Net × ℕ
  Run := Seen
  Relay := Net × ℕ × ℕ
  program_run t U _ folds := ok ⟨.empty t ⟨U, 0#u32, U, U, folds⟩ true, 0⟩
  program_named p _ _ := p.tick
  program_tag p _ := p.tick
  program_early p left d c r := ok ((fresh p.net 0, fresh p.net 0), p.shown
    { p.net.sends r.val with early := update p.net.early (fresh p.net 0) (some (sideOf d.left, sideOf d.right, sizesOf d, r.val)) }
    ⟨.Short, d.cols.val, r.val, true, .early (sideOf left) (sideOf d.left) (sideOf d.right) (sizesOf d) c⟩)
  program_late p e r := (p.net.early e).elim (p.tie []) fun x =>
    let k := max (p.net.ready [x.1.wire, x.2.1.wire]) (max r.val x.2.2.2) + 1
    p.node k (dotNode p.net x.1 x.2.1 x.2.2.1 k)
  program_check p r := let v := max p.net.last r.val + 1
    ok (fresh p.net 0, ⟨{ p.net with calls := p.net.calls + 17, check := update p.net.check (fresh p.net 0) (some v), refused := p.net.refused ∨ v ≤ r.val }, max p.more v⟩)
  program_verdict p c := ok (word ((p.net.check c).getD 0))
  program_grow p := ok (p.plan p.net.tick, ⟨p.net.tick, p.more⟩)
  program_new t s := ok ⟨.empty t s false, 0⟩
  program_turn_to p _ := p.tick
  program_follow p := p.tick
  program_pack p _ := p.tick
  program_guard p U b := ok ⟨{ p.net.tick with guards := some (U, b), sealing := false, forced := [] }, p.more⟩
  program_seal p b := ok ⟨{ p.net.tick with sealing := b }, p.more⟩
  program_ready p w := ok (word ((p.net.node w).elim 0 (·.ready)))
  program_ready_public p u := ok (word (p.readyOf u))
  program_count p w := ok (word (p.net.count w))
  program_output p w := ok ⟨{ p.net.tick with node := update p.net.node w ((p.net.node w).map ({ · with output := true })) }, p.more⟩
  program_source p family ring c := p.node 0 ⟨ring, c.val, 0, .drawn, .free, p.net.knows family, false⟩
  program_given p ring c r _ := p.node 0 ⟨ring, c.val, r.val, .given, .free, 0#u32, false⟩
  program_of_set p U c r := p.node 0 ⟨.Bit, c.val, r.val, .ofSet, .free, p.net.knows (.One U), false⟩
  program_given_public p c r := ok (fresh p.net 0, p.shown p.net ⟨.Bit, c.val, r.val, false, .free⟩)
  program_xor p a b := p.node 0 ⟨.Bit, p.net.count a, p.net.ready [a, b], .formed, .sum [a, b], 0#u32, false⟩
  program_not p a := p.node 0 ⟨.Bit, p.net.count a, p.net.ready [a], .formed, .not a, 0#u32, false⟩
  program_and p a u := p.node 0 ⟨.Bit, p.countOf u, max (p.net.ready [a]) (p.readyOf u), .formed, .and a u, 0#u32, false⟩
  program_concat p l := p.node 0 ⟨.Bit, ((runs l.val).map (·.2.2)).sum, p.net.ready ((runs l.val).map (·.1)), .formed, .concat (runs l.val),
    0#u32, false⟩
  program_zeros p c := p.node 0 ⟨.Bit, c.val, 0, .formed, .zero, 0#u32, false⟩
  program_picks p c r := ok (fresh p.net 0, p.shown p.net ⟨.Residue, c.val, r.val, false, .free⟩)
  program_pick p l u := p.node 0 ⟨.Bit, p.countOf u, max (p.net.ready l.val) (p.readyOf u), .formed, .pick l.val u, 0#u32, false⟩
  program_input p j ring c r := p.node r.val ⟨ring, c.val, r.val, .input, .free, word32 (2 ^ j.val), false⟩
  program_keep p f _ _ := p.node (p.net.kept f.products.val f.linear).ready (p.net.kept f.products.val f.linear)
  program_open p f _ r := let y := p.net.kept f.products.val f.linear
    ok (fresh p.net 0, p.shown (p.net.sends (max y.ready (r.val + 1))) ⟨y.ring, y.count, max y.ready (r.val + 1), true, y.rule⟩)
  program_keep_in p f _ _ slots := let y := p.net.kept f.products.val f.linear
    let ws := (List.range (1 + card slots)).map (fresh p.net)
    ok (vec ws, ⟨{ (p.net.sends y.ready).tick with node := fun w => if w ∈ ws then some y else p.net.node w }, p.more⟩)
  program_open_parts p l _ r := let k := max (p.net.ready l.val) r.val + 1
    ok (fresh p.net 0, p.shown (p.net.sends k) ⟨p.net.ring l.val.head!, p.net.count l.val.head!, k, true, .sum l.val⟩)
  program_keep_dot p d _ r := let k := max (p.net.ready [d.left.wire, d.right.wire]) r.val + 1
    p.node k (dotNode p.net (sideOf d.left) (sideOf d.right) (sizesOf d) k)
  program_open_dot p d c _ r := let k := max (p.net.ready ([d.left.wire, d.right.wire] ++ c.toList)) r.val + 1
    ok (fresh p.net 0, p.shown (p.net.sends k)
      ⟨p.net.ring d.left.wire, d.rows.val * d.cols.val * d.outer.val, k, true, .dot (sideOf d.left) (sideOf d.right) (sizesOf d) c⟩)
  program_sum p _ c r := ok ((fresh p.net 0, fresh p.net 0), p.shown
    { p.net.sends r.val with sum := update p.net.sum (fresh p.net 0) (some (c.val, r.val)) } ⟨.Residue, c.val, r.val, true, .free⟩)
  program_tie p w := p.tie [w]
  program_tie_parts p l := p.tie l.val
  program_numbers p j l f := match f with
    | .Direct t _ => (p.net.tie t).elim p.tick fun x => ok ⟨p.net.links t (x.1, x.2 ++ [(j.val, l.val.map (·.1))]), p.more⟩
    | _ => p.tick
  program_finish p := ok (p.plan p.net)
  plan_terms P := ok P.1.terms
  plan_parties P := ok P.1.parties
  plan_count P w := ok (word (P.1.count w))
  relay_new P _ := ok (P.1, P.2, 0)
  relay_open P _ := ok (P.1, P.2, 1)
  relay_grow c P := ok (.Ok (), (P.1, P.2, c.2.2))
  relay_round c m := ok (if c.2.2 ≤ c.2.1 + 1 ∧ (c.1.run → c.2.2 ≤ c.2.1) then
    (.Ok (vec (m.val.map fun _ => .new U8)), (c.1, c.2.1, c.2.2 + 1)) else (.Err .Order, c))
  relay_ended c := ok (decide (c.2.2 = c.2.1 + 2))
  relay_digest _ := ok (Array.repeat 64#usize 0#u8)
  relay_public_bits c u := zeros64 ((shownCount c.1 u + 63) / 64)
  relay_public_residues c u := zeros32 (shownCount c.1 u)
  run_open k _ _ P := ok (if Member P.1 k.me.val ∧ P.1.guards.isSome = k.«seal».isSome then .Ok ⟨P.1, P.2, k.me.val, .ready, 0⟩ else .Err .Order)
  run_grow x _ P := ok (if x.stage = .ready ∧ x.done ≤ P.2 ∧ Member P.1 x.me then (.Ok (), { x with net := P.1, rounds := P.2 })
    else (.Err .Order, x))
  run_start k s q _ P := ok (if (Member P.1 k.me.val ∧ P.1.guards.isSome = k.«seal».isSome) ∧ SeedEngine.Admits q k s ∧ q.preparers = P.1.parties.preparers ∧
      q.outsiders = P.1.parties.outsiders then .Ok (⟨P.1, P.2, k.me.val, .joined, 0⟩, .new U8) else .Err .Order)
  run_rid _ := ok (Array.repeat 64#usize 0#u8)
  run_plan x := ok (x.net, x.rounds)
  run_done x := ok (word x.done)
  run_take x _ _ := ok (if x.stage = .joined then (.Ok (), { x with stage := .ready })
    else if x.stage = .sent then (.Ok (), { x with stage := .ready, done := x.done + 1 }) else (.Err .Order, x))
  run_send x _ := ok (if x.stage = .ready ∧ (x.net.run → x.done < x.rounds) then
    (.Ok (.new U8), { x with stage := if x.done = x.rounds then .verdict else .sent }) else (.Err .Order, x))
  run_waits_for_verdict x := ok (decide (x.stage = .verdict))
  run_finish x _ := ok (if x.stage = .verdict then (.Ok (Array.repeat 64#usize 0#u8), { x with stage := .passed }) else (.Err .Order, x))
  run_bits x w := zeros64 (degreeOf x.net.terms * ((x.net.count w + 63) / 64))
  run_residues x w := zeros32 (x.net.count w)
  run_known_bits x w := zeros64 ((knownCount x w + 63) / 64)
  run_known_residues x w := zeros32 (knownCount x w)
  run_public_bits x u := zeros64 ((shownCount x.net u + 63) / 64)
  run_public_residues x u := zeros32 (shownCount x.net u)
  run_give_bits x _ _ := ok x
  run_give_residues x _ _ := ok x
  run_give_public x _ _ := ok x
  run_give_picks x _ _ := ok x
  run_enter_bits x _ _ := ok x
  run_hand_residues x _ _ := ok x

/-- No name from 64 times the number of calls on is taken, and nothing is refused. -/
def Unused (n : Net) : Prop := ∀ w : Usize, 64 * n.calls ≤ w.val →
  n.node w = none ∧ n.shown w = none ∧ n.sum w = none ∧ n.early w = none ∧ n.check w = none ∧ n.tie w = none ∧ ¬ n.refused
/-- k is zero or the round of a Verdict. -/
def Met (n : Net) (k : ℕ) : Prop := k = 0 ∨ ∃ c, n.check c = some k
def Bound (n : Net) (R : ℕ) : Prop := Valid n.terms ∧ n.last ≤ R ∧ R < 2 ^ 32 ∧ (n.run → R < 256)
def sight : @Sight engine := @Sight.mk engine
  (fun p n z => p.net = n ∧ Valid n.terms ∧ 64 * n.calls ≤ z ∧ Unused n ∧ (n.run = false → p.more = 0) ∧ Met n p.more)
  (fun P n R => P = (n, R) ∧ Bound n R)
  (fun r x => r = x ∧ Bound x.net x.rounds ∧ Member x.net x.me ∧ x.done ≤ x.rounds ∧ (x.stage = .sent → x.done < x.rounds) ∧
    (x.stage = .verdict ∨ x.stage = .passed → x.done = x.rounds))
  (fun c n R k => c = (n, R, k))

end Refine.Yedoma.Witness
