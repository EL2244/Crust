import Refine.SeedEngineFirm.Statement.Plans
import Refine.SeedEngineFirm.Statement.Probe
import Refine.SeedEngine.Statement.Build
import Refine.SeedEngine.Statement.InRange
/-! # Mirrors

Descriptions in sections 4 and 7 of specs/exact-robust.md. A holder forms its points of wires from its seeds, with all public terms read as zero, and a
shadow forms these public terms from the replies. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Build (word vec)
open seed_engine.firm.mirror (Mirror)

/-! ## The plan of a mirror -/
/-- At a holder constants and replies drop out, and factors are read from the copies of the public vectors, from number a on. -/
def bentOp (n : Node) (a : ℕ) : Op := match n.op with
  | .Not u | .Flip u _ => .Concat (vec [(u, 0#usize, n.count)])
  | .Sum l _ => .Sum l false
  | .And u p => .And u (word (p.val + a))
  | op => op
/-- A mirror knows no values but those of sets at a holder, whose plan has a given copy of each public vector. -/
def bent (P : Plan) (shadow : Bool) : Plan :=
  if shadow then { P with nodes := vec (P.nodes.val.map fun n => { n with known := 0#u32 }) }
  else { P with nodes := vec (P.nodes.val.map fun n =>
                  { n with op := bentOp n P.publics.val.length, known := if ∃ U, n.op = .OfSet U then n.known else 0#u32 })
                publics := vec (P.publics.val ++ P.publics.val.map fun u => { u with given := true }) }
/-- The wires that a place keeps, with their masks, and the last place and mask of a wire. -/
def keptBy (s : Step) : List (ℕ × ℕ) := (s.out.bind fun o => s.mask.map fun a => (o.val, a.val)).toList ++ s.also.val.map fun a => (a.2.val, a.1.val)
def keptAs (P : Plan) (w : ℕ) : Option (ℕ × ℕ) :=
  (((List.range P.steps.val.length).flatMap fun p => (keptBy (step P p)).map (p, ·)).filter (·.2.1 = w)).getLast?.map fun a => (a.1, a.2.2)
/-- The plan of the run, the kind of mirror and its memory. -/
structure Glass where
  plan : Plan
  shadow : Bool
  mem : Mem
def Glass.bent (g : Glass) : Plan := SeedEngineFirm.bent g.plan g.shadow
structure IsMirror (M : Mirror) (g : Glass) : Prop where
  plan : M.plan = g.bent ∧ M.shadow = g.shadow
  kept : M.shown.val.map (·.map fun a => (a.1.val, a.2.val)) = (List.range g.plan.nodes.val.length).map (keptAs g.plan)
  store : Stands g.bent M.store g.mem
def noVecs : ℕ → Vec := fun _ => .none
/-- A holder starts with zeros for all replies, and a shadow with the replies. -/
def Glass.holder (P : Plan) : Glass := ⟨P, false, ⟨noVecs, noVecs, fun p =>
  if p < P.publics.val.length ∧ (shown P p).given = false then .zero (shown P p).ring (shown P p).count.val else .none, noVecs, []⟩⟩
def Glass.onReplies (P : Plan) (u : ℕ → Vec) : Glass := ⟨P, true, ⟨noVecs, noVecs, u, noVecs, []⟩⟩
def Glass.setPoint (g : Glass) (w : ℕ) (v : Vec) : Glass := { g with mem.points := Function.update g.mem.points w v }
def Glass.setValue (g : Glass) (w : ℕ) (v : Vec) : Glass := { g with mem.values := Function.update g.mem.values w v }
def Glass.setPublic (g : Glass) (p : ℕ) (v : Vec) : Glass := { g with mem.publics := Function.update g.mem.publics p v }

/-! ## Forming wires -/
/-- The wires that w is formed from. -/
def Glass.reads (g : Glass) (w : ℕ) : List ℕ := (keptAs g.plan w).elim (operands (node g.bent w).op) fun a => [a.2]
/-- The wires that are missing among the wanted ones and all that they read. -/
inductive Needs (g : Glass) (wanted : List ℕ) : ℕ → Prop
  | wanted {w} : w ∈ wanted → ¬ (g.mem.points w).There → Needs g wanted w
  | read {v w} : Needs g wanted v → w ∈ g.reads v → ¬ (g.mem.points w).There → Needs g wanted w
def IsDrawn (P : Plan) (w : ℕ) : Prop := ∃ r a, (node P w).op = .Drawn r a
/-- The stream of a drawn wire has one of so many names. -/
def HasName (P : Plan) (names w : ℕ) : Prop := ∀ r a, (node P w).op = .Drawn r a → (region P r.val).«name».1.val < names
/-- Zeros in the bits in which the points of w are held. -/
def zeroAt (P : Plan) (w : ℕ) : Vec := match (node P w).ring with
  | .Z _ => .two (heldBits P w) (List.replicate (node P w).count.val 0)
  | ring => .zero ring (node P w).count.val
/-- Holder j forms wire w, unless something is missing. A kept wire is its mask, plus the reply in a shadow. -/
def Glass.formOne (g : Glass) (j w : ℕ) : Option Glass :=
  let op := (node g.bent w).op
  match keptAs g.plan w with
  | some a => let reply := Check.shownAt g.plan g.mem a.1
    if g.shadow then (if reply.There then some (g.setPoint w ((g.mem.points a.2).add reply)) else none) else some (g.setPoint w (g.mem.points a.2))
  | none => if g.shadow ∧ (IsDrawn g.plan w ∨ ∃ U, op = .OfSet U) then some (g.setPoint w (zeroAt g.plan w))
    else if IsDrawn g.plan w then some g
    else if Local op ∧ Formable g.bent g.mem w j then some { g with mem := formed g.bent g.mem w j } else none
/-- All that a holder draws under these names. -/
def drawnBy (aes : Cipher) (P : Plan) (keys : Option keys.Keys) (names : List Bytes) : Mem :=
  keys.elim ⟨noVecs, noVecs, noVecs, noVecs, []⟩ fun k => allDrawn aes P k names
/-- A holder draws the needed drawn wires. Then all needed wires are formed in turn, up to the first that cannot be. A shadow takes no keys. -/
def Glass.form (aes : Cipher) (g : Glass) (keys : Option keys.Keys) (names : List Bytes) (wanted : List ℕ) : Bool × Glass :=
  let y := drawnBy aes g.plan keys names
  let Set (w : ℕ) := g.shadow = false ∧ Needs g wanted w ∧ IsDrawn g.plan w
  let start : Glass := { g with mem.points := fun w => if Set w then y.points w else g.mem.points w
                                mem.values := fun w => if Set w then y.values w else g.mem.values w }
  if keys.isNone = g.shadow ∧ (g.shadow = false → ∀ w, Needs g wanted w → HasName g.plan names.length w) then
    (List.range g.plan.nodes.val.length).foldl (init := (true, start)) fun s w =>
      if s.1 = true ∧ Needs g wanted w then (s.2.formOne (keys.elim 0 (·.me.val)) w).elim (false, s.2) (true, ·) else s
  else (false, g)
/-- The rules on a plan that mirrors read. A kept wire lies after its mask, and not modulo 2^n. -/
structure Mirrored (P : Plan) : Prop where
  framed : Framed P
  draws : Drawable P ∧ ∀ w r a, w < P.nodes.val.length → (node P w).op = .Drawn r a → Probed (region P r.val)
  served : (∀ n ∈ P.nodes.val, Served n.ring) ∧ (∀ u ∈ P.publics.val, Served u.ring) ∧ 2 * P.publics.val.length < cap
  kept : ∀ w, ∀ a ∈ keptAs P w, a.2 < w ∧ (node P w).op = .Shown ∧ ∀ n, (node P w).ring ≠ .Z n
/-- The keys, if any, are on the terms of the plan. -/
def Serves (P : Plan) (keys : Option keys.Keys) : Prop := ∀ k ∈ keys, Seeded k ∧ k.terms = P.terms

/-! ## Single lanes and runs -/
/-- The mask under which a wire is kept, or the wire, and the wire of which one is the low bit, or the wire. -/
def maskOr (P : Plan) (w : ℕ) : ℕ := (keptAs P w).elim w (·.2)
def lowOf (P : Plan) (w : ℕ) : ℕ := match (node P w).op with
  | .Low a => a.val
  | _ => w
/-- The lanes in C come from new, and the others from old, or are zero. -/
def patched (C : ℕ → Prop) (count : ℕ) (new old : Vec) : Vec := match new with
  | .q l => .q ((List.range count).map fun i => if C i then l.getD i 0 else old.qs.getD i 0)
  | .ten l => .ten ((List.range count).map fun i => if C i then l.getD i 0 else old.ss.getD i 0)
  | _ => old
/-- The memory after the wanted lanes, and those in gaps of up to 15 lanes, are set from y. -/
def Glass.probed (g : Glass) (wanted : List (ℕ × ℕ)) (y : Mem) : Glass :=
  let set (new old : ℕ → Vec) (w : ℕ) := if ∃ a, (w, a) ∈ wanted then patched (fun i => ∃ a b, (w, a) ∈ wanted ∧ (w, b) ∈ wanted ∧
    a ≤ i ∧ i ≤ b ∧ b ≤ a + 16) (node g.plan w).count.val (new (maskOr g.plan w)) (old w) else old w
  { g with mem.points := set y.points g.mem.points, mem.values := set y.values g.mem.values }
/-- A run of lanes of a wire that is drawn, the low bit of a drawn wire, or kept under either. -/
def runOf (P : Plan) (y : Mem) (names w a count : ℕ) : Option Vec :=
  let u := lowOf P (maskOr P w); let v := lanesOf a count (y.points u)
  if IsDrawn P u ∧ HasName P names u ∧ a + count ≤ (node P w).count.val then some (if u = maskOr P w then v else .k v.lows) else none

/-! ## Claims -/
/-- Firm plans keep the rules that mirrors read. -/
def FirmMirrored : Prop := ∀ P, FirmOk P → Mirrored P

/-- Zeros, copies and empty lists. -/
def Blanks : Prop := Words64 → (∀ ring (count m : Usize), Degree m.val ∨ m.val = 1 → RingOk ring → Served ring → count.val < 2 ^ 48 →
    ∀ d, Degree d → (m.val ≠ 1 → m.val = d) → firm.mirror.zeros ring count m ⦃ r => IsVec d m.val ring count.val r (.zero ring count.val) ⦄) ∧
  (∀ d, firm.mirror.copy d = .ok (match d with | .Six _ => .None | d => d)) ∧
  ∀ n : Usize, firm.probe.nothing n ⦃ r => r.val = List.replicate n.val .None ⦄

/-- **New mirrors,** which serve no prover yet. -/
def Mirrors : Prop := Words64 → ∀ P, Mirrored P → let Is (g : Glass) (M : Mirror) := IsMirror M g ∧ M.provers.val = 0 ∧ M.words.val = []
  firm.mirror.Mirror.holder P ⦃ Is (.holder P) ⦄ ∧
  (∀ (r : run.Run) u, r.plan = P → Shows P r.store.publics.val u → firm.mirror.Mirror.of_run r ⦃ Is (.onReplies P u) ⦄) ∧
  (∀ (c : relay.Relay) u, c.plan = P → Shows P c.publics.val u → firm.mirror.Mirror.of_relay c ⦃ Is (.onReplies P u) ⦄) ∧
  ∀ (M : Mirror) U, firm.mirror.Mirror.serve M U ⦃ M' => M' = { M with provers := U &&& M.plan.parties.preparers, words := .new _ } ⦄

/-- **What a caller gives.** Bits past the last lane are cleared. -/
def Given : Prop := Words64 → ∀ M g, Mirrored g.plan → IsMirror M g →
  let Is (g' : Glass) (M' : Mirror) := IsMirror M' g' ∧ M'.provers = M.provers ∧ M'.words = M.words
  let m := deg g.plan
  let bits (planes count : ℕ) (l : List U64) := Vec.k ((List.range count).map fun i =>
    ∑ c ∈ Finset.range planes, bitK (bit l (64 * (c * ((count + 63) / 64)) + i)) * zeta m ^ c)
  (∀ w : Wire, w.val < g.plan.nodes.val.length → let n := node g.plan w.val
    (∀ x, n.op = .Given → n.ring = .Bit → x.val.length = m * ((n.count.val + 63) / 64) →
      firm.mirror.Mirror.give_bits M w x ⦃ Is (g.setPoint w.val (bits m n.count.val x.val)) ⦄) ∧
    (∀ x v, n.op = .Given → IsVec m m n.ring n.count.val (.Residues x) v → firm.mirror.Mirror.give_residues M w x ⦃ Is (g.setPoint w.val v) ⦄) ∧
    (∀ x h l, n.op = .Given → IsVec m m n.ring n.count.val (.Wide x) (.two h l) → h = heldBits g.plan w.val →
      firm.mirror.Mirror.give_wide M w x ⦃ Is (g.setPoint w.val (.two h l)) ⦄) ∧
    ∀ x U, n.op = .OfSet U → x.val.length = (n.count.val + 63) / 64 →
      firm.mirror.Mirror.enter_bits M w x ⦃ Is (g.setValue w.val (bits 1 n.count.val x.val)) ⦄) ∧
  ∀ p : Public, p.val < g.plan.publics.val.length → let u := shown g.plan p.val
    (∀ x, u.ring = .Bit → x.val.length = (u.count.val + 63) / 64 → firm.mirror.Mirror.give_public M p x ⦃
      Is (g.setPublic (p.val + if g.shadow then 0 else g.plan.publics.val.length) (bits 1 u.count.val x.val)) ⦄) ∧
    ∀ x, IsPicks u → x.val.length = u.count.val → firm.mirror.Mirror.give_picks M p x ⦃ Is (g.setPublic p.val (.lanes (nats x.val))) ⦄
/-- **Residues out of range do not come in.** On all mirrors give_residues returns on vectors in range alone. -/
def GivenInRange : Prop := ∀ (M M' : Mirror) (w : Wire) x, firm.mirror.Mirror.give_residues M w x = .ok M' →
  InRange (node M.plan w.val).ring (.Residues x)

/-- **form gives the wanted wires,** and tells whether nothing was missing. -/
def FormsWires : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ M g keys (names : Slice (Array U8 64#usize)) (wanted : Slice Wire),
  Mirrored g.plan → IsMirror M g → Serves g.plan keys → (∀ w ∈ wanted.val, w.val < g.plan.nodes.val.length) →
  let y := g.form aes keys (names.val.map (bytes ·.val)) (nats wanted.val)
  firm.mirror.Mirror.form M keys names wanted ⦃ b M' => b = y.1 ∧ IsMirror M' y.2 ∧ M'.provers = M.provers ∧ M'.words = M.words ⦄

/-- **Single lanes and runs of drawn wires.** probe sorts its list, and both calls refuse other wires and a shadow, runs only if its list is not empty. -/
def LaneCalls : Prop := Words64 → ∀ (X : Ext) aes, Aes X aes → Aligns X → ∀ M g k (names : Slice (Array U8 64#usize)),
  Mirrored g.plan → IsMirror M g → Serves g.plan (some k) → let P := g.plan; let y := allDrawn aes P k (names.val.map (bytes ·.val))
  (∀ wanted : Slice (Usize × Usize), let l := wanted.val.map fun a => (a.1.val, a.2.val)
    wanted.val.length < cap → (∀ a ∈ l, a.1 < P.nodes.val.length ∧ a.2 < (node P a.1).count.val ∧ HasName P names.val.length (maskOr P a.1)) →
    let Good := g.shadow = false ∧ ∀ a ∈ l, let u := maskOr P a.1; ((node P u).ring = .Residue ∨ (node P u).ring = .Short) ∧ IsDrawn P u
    firm.mirror.Mirror.probe M k names wanted ⦃ b M' s => (b = true ↔ Good) ∧ IsMirror M' (if Good then g.probed l y else g) ∧
      M'.provers = M.provers ∧ M'.words = M.words ∧ s.val.Perm wanted.val ∧
      s.val.Pairwise fun a b => a.1.val < b.1.val ∨ a.1 = b.1 ∧ a.2.val ≤ b.2.val ⦄) ∧
  ∀ wanted : Slice (Wire × Usize × Usize), wanted.val.length < cap →
    (∀ r ∈ wanted.val, r.1.val < P.nodes.val.length ∧ 0 < r.2.2.val ∧ r.2.1.val + r.2.2.val < cap) → firm.mirror.Mirror.runs M k names wanted ⦃ r => Option.Rel
      (fun d v => List.Forall₂ (fun a x => IsVec (deg P) (deg P) (node P x.1.1.val).ring x.1.2.2.val a x.2) d.val (wanted.val.zip v)) r
      (if g.shadow ∧ wanted.val ≠ [] then none else wanted.val.mapM fun a => runOf P y names.val.length a.1.val a.2.1.val a.2.2.val) ⦄

/-- The readers give the words of the store. -/
def Readers : Prop := ∀ (M : Mirror), firm.mirror.Mirror.impl.plan M = .ok M.plan ∧
  (∀ (w : Wire) d, M.store.points.val[w.val]? = some d → firm.mirror.Mirror.point M w = .ok d ∧
    firm.mirror.Mirror.bits M w = store.Data.words d ∧ firm.mirror.Mirror.residues M w = store.Data.residues d ∧
    firm.mirror.Mirror.wide M w = store.Data.wide d) ∧
  (∀ (w : Wire) d, M.store.values.val[w.val]? = some d →
    firm.mirror.Mirror.known_bits M w = store.Data.words d ∧ firm.mirror.Mirror.known_residues M w = store.Data.residues d) ∧
  ∀ (p : Public) d, M.store.publics.val[p.val]? = some d →
    firm.mirror.Mirror.public_bits M p = store.Data.words d ∧ firm.mirror.Mirror.public_residues M p = store.Data.residues d ∧
    firm.mirror.Mirror.public_wide M p = store.Data.wide d

/-- **Lanes that descriptions name.** less gives a public term less a claim on residues modulo q and p, minus the claim on bits, K, F and the check ring of p,
and nothing on vectors modulo 2^n, P or the large prime and their
check rings. -/
def Named : Prop := Words64 →
  (∀ P (w i : Usize), Framed P → firm.lanes.Plan.basic P w i ⦃ r => let n := node P w.val
    r = if w.val < P.nodes.val.length ∧ i.val < n.count.val then match n.op with
      | .Drawn .. => some (w, n.ring, none)
      | .Low a => if ∃ r b, (node P a.val).op = .Drawn r b then some (w, .Bit, none) else none
      | .OfSet U => some (w, n.ring, some U)
      | _ => none else none ⦄) ∧
  (∀ (P : Plan) w, firm.lanes.Plan.reply P w = .ok ((P.steps.val.find? (·.out = some w)).bind (·.public))) ∧
  (∀ P, Laid P → 0 < (tallies P).length → firm.lanes.Plan.last_tally P ⦃ r l => r = (tallies P)[0]!.commit ∧ l.val = ringsOf P 0 ⦄) ∧
  (∀ M g (w : Wire) (i : Usize), Mirrored g.plan → IsMirror M g → w.val < g.plan.nodes.val.length → let n := node g.plan w.val
    i.val < n.count.val → PlainRing n.ring ∨ ShortRing n.ring →
    firm.lanes.Mirror.lane M w i ⦃ d => IsVec (deg g.plan) (deg g.plan) n.ring 1 d (lanesOf i.val 1 (g.mem.points w.val)) ⦄) ∧
  (∀ m planes ring (a : U32) d v, PlainRing ring ∨ ShortRing ring → IsVec m planes ring 1 d v → v.There → a.val < (if ring = .Short then 1021 else q) →
    firm.lanes.less ring a d ⦃ r => IsVec m planes ring 1 r (match v with
      | .q l => .q (l.map ((a.val : Fq) - ·)) | .ten l => .ten (l.map ((a.val : Fs) - ·)) | v => v.neg) ⦄) ∧
  ∀ ring a d, (match d with | .None | .Wide _ | .L _ | .Six _ | .Large _ => True | _ => False) → firm.lanes.less ring a d = .ok .None

end Refine.SeedEngineFirm
