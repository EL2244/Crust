import Refine.GyreHelpedBatch.Statement.Play.Hashed
import Refine.GyreHelped.Statement.Oracle
/-! # The reduction under one random function: helpers

The reduction holds no hidden key and no secret. It draws the function as it is read, and draws nonces and MACs between honest
parties from a table of its own, at the input with zero in place of the key. It names nonces by numbers, and it reads what a
digest hashes from the digests that it has seen. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene}

/-- The calls of the reduction: moves of the model, the function, and its own table for each run. -/
abbrev Call (c : Scene) := Move c.p lock ⊕ Point ⊕ Run c.p × Point
abbrev Own (c : Scene) : Point ⊕ Run c.p × Point → Type := Two Point.V fun x => x.2.V
abbrev Steps (c : Scene) := Prog (Call c) (Two Move.Reply (Own c))
def play (mv : Move c.p lock) : Steps c mv.Reply := call (R := Two Move.Reply (Own c)) (.inl mv)
def moves {α : Type} (p : Moves c α) : Steps c α := p.via play
def look (z : Point) : Steps c z.V := call (R := Two Move.Reply (Own c)) (.inr (.inl z))
def keep (r : Run c.p) (z : Point) : Steps c z.V := call (R := Two Move.Reply (Own c)) (.inr (.inr (r, z)))
instance (z : Point) : Zero z.V := match z with | .dig _ => inferInstance | .mac _ => inferInstance | .val _ => inferInstance
/-- Oracles that hold the values at the listed points, from the own table where the flag is set, and zero elsewhere. -/
def fetch (r : Run c.p) : List (Point × Bool) → Steps c ((z : Point) → z.V)
  | [] => pure 0
  | (z, own) :: l => (if own then keep r z else look z) >>= fun v => (update · z v) <$> fetch r l

/-- The book, with the counts of helpers and nonces, the nonces given out, the strings listed as nonces, the digests seen, the
labels taken, and the streams that the forger read from the function alone. -/
structure Notes (c : Scene) extends Book c where
  (helpers nonces : ℕ) (made : List (Bytes × ℕ)) (given : List (Bytes × Fin c.N × Run c.p × ℕ)) (strange : List Bytes)
  (seen : List (Inp × Dig)) (taken : List (Fin c.N × Run c.p × Dig × Label c.p)) (asked : List Inp)
/-- A digest, which is noted. -/
def hashed (k : Notes c) (z : Inp) : Steps c (Dig × Notes c) := do
  let v ← look (.dig z)
  pure (v, { k with seen := (z, v) :: k.seen })
def Notes.list (k : Notes c) (l : List Bytes) : Notes c := { k with strange := k.strange ++ l }
/-- The number of a listed nonce: that of its helper or of the model's nonce, or else one for the string, above all of these. -/
def Notes.other (k : Notes c) (s : Bytes) : ℕ := 2 ^ 255 + k.strange.idxOf s
def Notes.helperNo (k : Notes c) (t : TaskName) (a : Fin c.M) (s : Bytes) : Nonce c.p := .ofNat _
  (((k.made.find? fun x => x.1 = s ∧ ∃ e ∈ k.procs x.2, e.j = a ∧ e.given.2 = t).map (·.2)).getD (k.other (ofFn t ++ s)))
def Notes.signerNo (k : Notes c) (r : Run c.p) (i : Fin c.N) (s : Bytes) : Nonce c.p := .ofNat _
  (((k.given.find? fun x => x.1 = s ∧ x.2.1 = i ∧ x.2.2.1 = r).map (·.2.2.2)).getD (k.other s))
def chunks (M : ℕ) (b : Bytes) (a : Fin M) : Bytes := (b.drop (64 * a)).take 64
/-- The nonces of a batch are noted alone and after its task name, so that two names give two batches. -/
def listing (M : ℕ) (t b : Bytes) : List Bytes := ofFn (chunks M b) ++ ofFn fun a => t ++ chunks M b a
/-- The model's request. -/
def Notes.request (k : Notes c) (r : Run c.p) (q : GyreHelped.Request) : Engine.Request c.p :=
  let S : List (Fin c.N) := q.S (c.setting r 0)
  { requestOf r q with nonces := fun i => if i ∈ S then k.signerNo r i (q.nonces.getD (S.idxOf i) []) else 0 }

variable (key : Keys c)
section Helper
variable (n : ℕ) (e : Entry c) (k : Notes c)
/-- The streams of both takes with corrupt helpers. -/
def bought : List (Point × Bool) :=
  (List.range 2).flatMap fun t => (List.range 3).flatMap fun u => ((List.finRange c.M).filter (· ∈ c.Ch)).flatMap fun b =>
    [(e.j, b), (b, e.j)].map fun x => (.val (label "deal", [ofFn (key e.r (.inl e.j) (.inl b)), e.y.rid,
      [.ofNat 256 (t + 1), .ofNat 256 u], le 4 x.1, le 4 x.2]), false)
/-- The MAC between the helper and `b` at a stage, to `b` if `out`. -/
def echoAt (stage : ℕ) (out : Bool) (b : Fin c.M) : Point × Bool :=
  (.mac (label "echo", [ofFn (key e.r (.inl e.j) (.inl b)), e.y.rid, le 4 (if out then e.j else b).val, le 4 (if out then b else e.j).val,
    le 4 stage, e.y.dg]), b ∉ c.Ch)
/-- `Play.hear` on the values that it needs. It reads no MAC that an honest helper has not made. -/
def hear (b : Bytes) : Steps c (Except (Abort × List (Inp × Bytes)) (Entry c) × Notes c) := do
  let node := e.blank blank key
  let z : Inp := (label "common", [e.y.dg, b])
  let (d, k') ← if node matches .show .. | .list .. then hashed k z else pure (0, k)
  let peers := (List.finRange c.M).filter fun a => a ≠ e.j ∧ (a ∈ c.Ch ∨ (a, e.rid, e.y.view) ∈ k.echoes)
  let T ← fetch e.r (bought key e ++ if node matches .echo _ then peers.map (echoAt key e (e.y.echoStage node) false) else [])
  (·, k') <$> moves (Play.hear (oraclesOf (update T (.dig z) d)) key n e k.toBook b)
/-- `Play.speak` on the values that it needs. -/
def speak : Steps c (Except Abort (Bytes × Entry c × Bool)) := do
  let peers := (List.finRange c.M).filter (· ≠ e.j)
  let T ← fetch e.r (bought key e ++ match e.blank blank key with
    | .deal _ _ (.echo _) => if 2 ^ 28 < e.y.pairs then [] else peers.map (echoAt key e 0 true)
    | .echo f => peers.map (echoAt key e (e.y.echoStage (.echo f)) true)
    | _ => [])
  moves (Play.speak (oraclesOf T) key n e)
/-- One round of helper `n`, as `Play.round`, with the nonce `ν` that it drew. -/
def round (ν b : Bytes) : Steps c (Except Abort Bytes × Notes c) :=
  let stop (k : Notes c) (a : Abort) : Except Abort Bytes × Notes c :=
    (.error a, { k with procs := update k.procs n (some { e with y := { e.y with stage := .failed } }) })
  let send (k : Notes c) (e' : Entry c) : Steps c (Except Abort Bytes × Notes c) := do
    match ← speak key n e' with
    | .ok (v, e'', made) => pure (.ok v, { k with
        procs := update k.procs n (some e''), echoes := if made then (e.j, e''.rid, e''.y.view) :: k.echoes else k.echoes })
    | .error a => pure (stop k a)
  match e.y.stage with
  | .start => pure <| if b = ofFn e.given.2 then (.ok (1 :: ν),
      { k with procs := update k.procs n (some { e with y := { e.y with stage := .nonces } }) }) else stop k .Rule
  | .nonces => if b.length ≠ 64 * c.M then pure (stop k .Malformed) else if chunks c.M b e.j ≠ ν then pure (stop k .Rule) else do
      let (rid, k') ← hashed (k.list (listing c.M (ofFn e.given.2) b)) (label "batch", [ofFn (dig e.r), ofFn e.given.2, b])
      let ns (a : Fin c.M) := k'.helperNo e.given.2 a (chunks c.M b a)
      let _ ← play (.join n ns)
      send k' { e with ns := ns, y := { e.y with stage := .running, rid := ofFn rid, dg := ofFn rid } }
  | .running => do match ← hear key n e k b with
    | (.ok e', k') => do let x ← moves (toss blank key n e'); send k' x.1
    | (.error a, k') => pure (stop k' a.1)
  | .passed | .failed => pure (.error .Step, k)
/-- The masks and the MAC between sender `a` and signer `j` under the key `s` and the label `l`. -/
def maskAt (s : Bytes) (a j : ℕ) (l : Dig) (g : Fq) : Point := .val (label "hand-off", [s, le 4 a, le 4 j, ofFn l, le 4 g.val])
def macAt (s : Bytes) (a j : ℕ) (l : Dig) : Point := .mac (label "mac", [s, le 4 a, le 4 j, ofFn l])
/-- A hand-off, as `Play.handOff`. Senders of the same bytes say one label of the model. -/
def handOff (b : Bytes) : Steps c (Except Abort Bytes × Notes c) :=
  let P := c.setting e.r 0
  match e.y.stage, e.blank blank key, readRequest b with
  | .passed, .pass _, none => pure (.error .Malformed, k)
  | .passed, .pass o, some q =>
    if ¬ (q.Rules P ∧ e.j ∈ q.A P ∧ ∀ g ∈ q.groups, g.val < e.t.val ∧ g.val ∉ e.spent) then pure (.error .Rule, k) else do
      let outs := q.groups.filterMap fun g => if h : g.val < e.t.val then some (o ⟨_, h⟩) else none
      let input := [ofFn (dig e.r), e.y.rid, q.bytes, outs.flatMap fun z => (readyOf z).shown]
      let (l, k') ← hashed (k.list q.nonces) (label "label", input)
      let x : Spoken c := (k.labels.find? (·.1 = input)).getD (input, ⟨e.rid, k'.request e.r q, outs.map pubOf⟩)
      let S : List (Fin c.N) := q.S P
      let pair (j : Fin c.N) := ofFn (key e.r (.inl e.j) (.inr j))
      let T ← fetch e.r ((q.groups.flatMap fun g => (S.filter (· ∈ c.Cs)).map fun j => (maskAt (pair j) e.j j l g, false)) ++
        S.map fun j => (macAt (pair j) e.j j l, decide (j ∉ c.Cs)))
      let out ← play (.handoff n x.2.req fun g j => Share.of S (GyreHelped.masks (oraclesOf T) (pair j) e.j j l g))
      pure (.ok (wire (out.flatMap (Share.flat S)) ++ S.flatMap fun j => GyreHelped.mac (oraclesOf T) (pair j) e.j j l),
        { k' with procs := update k.procs n (some { e with spent := e.spent ++ q.groups.map (·.val) }),
                  labels := if x ∈ k.labels then k.labels else k.labels ++ [x], spoken := (e.j, x) :: k.spoken })
  | _, _, _ => pure (.error .Step, k)
end Helper
end Refine.GyreHelpedBatch.Play.Hashed
