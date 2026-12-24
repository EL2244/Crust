import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CoreRel
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinHelped.Sealed.OnBytes.Core (answers Hist batchAt spend phaseAt commons Like Shade rooted sidOf Late lastOf echoAt quickAt stepOf bodyAt Same)
variable {G : Setup} {α β : Type} {W : Wire G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}

/-! # The relation while messages open

Between the tags of party i on a hash v and the end of the step, the parties that E names have not yet opened their messages on v,
the streams are not set, and i has not sent its string. -/
abbrev Mades (G : Setup) := List (Option (Handle G) × Party G × Party G × Dig × Tagged)
/-- The books b with the desks d, the log l and the streams pads. -/
abbrev cased (b : Books W) (d : Party G → Desk G) (l : Log (layered W)) (pads : List ((Label × Mark × Dig × Party G) × Stream)) : Books W :=
  { b with desk := d, log := l, pads := pads }
/-- A good party can be named among these. -/
def guards (t : Task G) : Finset (Party G) := if isBatch t then t.signers else everyone t
namespace Both
variable (w)
/-- The game's run of j has sent the message after H before, for a copy on another hash. -/
def Again (j : Party G) (o : Origin G) (v : Dig) (H : Path G) : Prop := Trails o.t (H.length + 1) ∧ w.B.tail.lookup (o.x.rid, j, H.length + 1) = some (w.msg o H) ∧
  (∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧ tagAt w.z (firstOf root o.x.rid) (w.A o (gist o.t H)).2 j (w.msg o H)) ∧
  (∃ p c, w.B.base.lookup (o.x.rid, j) = some p ∧ p.load = some c) ∧
  ∃ v₁ H₁, v₁ ≠ v ∧ w.At j o v₁ H₁ ∧ H₁ ≠ [] ∧ w.Open j o v₁ H₁ ∧ w.wrote o H₁ = none ∧ gist o.t H <:+ gist o.t H₁
/-- The message of j on v, after H and the reply e, is about to open, and the runs of the game stand at the hash before. -/
def Tip (j : Party G) (o : Origin G) (v : Dig) (e : Broadcast G × (Bool → Party G → Vals) × Dig) (H : Path G) : Prop :=
  w.B.said.lookup (v, j) = none ∧ ((w.B.failed.lookup (o.x.rid, j)).isSome → isBatch o.t ∧ H.length + 2 < OnBytes.Core.lockAt o.t) ∧
  (H ≠ [] ∨ isBatch o.t → (w.B.dealt.lookup (o.x.rid, j)).isSome) ∧
  (w.B.failed.lookup (o.x.rid, j) = none → w.Sent o (e :: H) → w.wrote o (e :: H) = none → w.Again j o v (e :: H) ∨ o.x.rid ∉ w.B.stored ∧ ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧
    (∀ v' o' H', v' ≠ v → w.At j o' v' H' → o'.x.rid = o.x.rid → H' ≠ [] → w.Open j o' v' H' → w.wrote o' H' = none → gist o.t H' <:+ gist o.t H ∧ o' = o) ∧
    ∀ p, w.B.base.lookup (o.x.rid, j) = some p → (p.ready = false ∧ (¬ isBatch o.t → w.Kept j o H)) ∧
      if isBatch o.t then Mirror w.z (firstOf root o.x.rid) o.t (lined w.g w.K o) (fun _ => False) p (w.A o H).2
      else if H = [] then Dealt w.g o w.z root p else Departs j o.t ∧ 3 ≤ H.length ∨ Copy w.z (firstOf root o.x.rid) p (w.A o (gist o.t H)).2)
def ViewHalf (v₀ : Dig) (i : Party G) (E : Party G → Prop) (v : Dig) (j : Party G) (f : Formed G) : Prop := ∃ o r H,
  let H' : Path G := (r, f.handed, v) :: H; let S := tagging o.t (H'.length + 1); let m := bytesAt W w.g w.K o H' v; let y := w.word o H'
  w.At j o v H' ∧ w.Passed j o H' ∧ w.Known o ∧ w.Says o H' ∧ j ∈ S ∧ w.Aged j o.x.rid (H'.length + 1) ∧
  Follows j o f.seat ∧ w.Shifted o f.seat ∧ f.seat.proc.th = v ∧ f.seat.proc.past = H'.map (·.1) ∧ Shade (w.A o H').2 f.seat.proc.memory ∧
  f.wrote = (w.wrote o H').isSome ∧ (f.wrote → o.x.rid ∈ w.B.stored) ∧ w.Held .view v j S o.ring m ∧
  ((v, j) ≠ (v₀, i) → w.B.sent.lookup (v, j) = some (under (w.pad .view v j S o.ring) (List.replicate 48 0 ++ m))) ∧
  (¬ isBatch o.t → H = [] → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H').2 0) j 0) ∈ w.B.made) ∧
  (¬ w.B.Out .view v S j o.ring → w.B.said.lookup (v, j) = none) ∧
  (w.B.Out .view v S j o.ring → ¬ (v = v₀ ∧ E j) → w.Spoke v j y ∧ (j ∈ echoAt (w.A o H').2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H').2 0) j (y.entry k)) ∈ w.B.made) ∧
    (w.B.dealt.lookup (o.x.rid, j)).isSome) ∧
  (w.B.Out .view v S j o.ring → v = v₀ → E j → w.Tip j o v (r, f.handed, v) H)
def BaseHalf (v₀ : Dig) (E : Party G → Prop) (rid : Dig) (j : Party G) (p : Base G) : Prop := ∃ o root v H,
  w.B.roots.lookup rid = some (o.t, root) ∧ root j = .inl p.no ∧
  w.At j o v H ∧ o.x.rid = rid ∧ w.B.dealt.lookup (rid, j) = some (dealtAt W w.g w.K o) ∧ (p.rounds ↔ isBatch o.t ∧ j ∈ o.t.rounders) ∧
  (w.B.failed.lookup (rid, j) = none → w.Open j o v H ∧ w.Sent o H ∧ w.wrote o H = none ∧
    (∀ v' o' H', ¬ (v' = v₀ ∧ E j) → w.At j o' v' H' → o'.x.rid = rid → H' ≠ [] → w.Open j o' v' H' → w.wrote o' H' = none →
      (gist o.t H' <:+ gist o.t H ∨ p.ready ∧ H'.tail = H) ∧ o' = o) ∧
    if ¬ isBatch o.t then (p.ready = false ∧ w.Kept j o H) ∧ if H = [] then Dealt w.g o w.z root p else if rid ∈ w.B.stored ∧ Writes o.t j then
        ∃ r v' y, w.wrote o ((r, 0, v') :: gist o.t H) = some y ∧ (j, y.1, y.2) ∈ w.z.2.stored ∧
          (∀ k ∈ storers o.t \ G.corrupt, ∃ b, w.Spoke v k b ∧ r.list k = b.entry j) ∧ Copy w.z (firstOf root rid) p (w.A o ((r, 0, v') :: gist o.t H)).2
      else Departs j o.t ∧ 3 ≤ H.length ∨ Copy w.z (firstOf root rid) p (w.A o (gist o.t H)).2
    else if p.ready then ∃ r list th, (.inl (.view v r list), th) ∈ w.s.seen ∧ ready (w.A o ((r, 0, th) :: H)).2 ∧
        (∀ k ∈ o.t.signers \ G.corrupt, w.B.Gave .view th k) ∧
        (∀ f v₀ o' th' H' a ts m, w.Began j f v₀ o' th' H' a ts m → w.Begun v₀ j → o'.x.rid = rid → th' = th) ∧
        Mirror w.z (firstOf root rid) o.t (lined w.g w.K o) (fun τ => ∃ f v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th f ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) p
          (w.A o ((r, 0, th) :: H)).2
    else (∀ f v₀ o' th' H' a ts m, w.Began j f v₀ o' th' H' a ts m → w.Begun v₀ j → o'.x.rid ≠ rid) ∧
      Mirror w.z (firstOf root rid) o.t (lined w.g w.K o) (fun _ => False) p (w.A o H).2)
/-- The streams that the books must hold. -/
def Padded (pads : List ((Label × Mark × Dig × Party G) × Stream)) : Prop := ∀ l y v i P, pads.lookup (l, y, v, i) = some P ↔
  ∃ x, w.s.formed.lookup (l, v, i) = some x ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ w.s.Out l v x.1 i x.2
structure Half (m : ℕ) (v₀ : Dig) (i : Party G) (E : Party G → Prop) : Prop where
  (static : w.Static m) (names : w.Names) (stores : w.Stores) (tags : w.Tags) (phases : w.Phases) (pads : w.Pads) (apart : w.s.Good)
  seals : ∀ pads, w.Padded pads → Seals { w with B := { w.B with pads := pads } }
  out : ∀ l v S j κ, w.s.Out l v S j κ ↔ w.B.Out l v S j κ
  gave : ∀ l v j, w.s.Gave l v j ↔ w.B.Gave l v j
  view : ∀ v j f, w.B.formed.lookup (.view, v, j) = some f → w.ViewHalf v₀ i E v j f
  fail : ∀ rid j f, w.B.formed.lookup (.failed, rid, j) = some f → w.FailRec rid j f
  line : ∀ j v o H v' o' H', w.Line j o.x.rid → w.B.Gave .view v j → w.B.Gave .view v' j → w.At j o v H → w.At j o' v' H' →
    o'.x.rid = o.x.rid → H'.length = H.length → v' = v
  failed : ∀ rid j κ, w.B.failed.lookup (rid, j) = some κ → ∃ o, w.At j o o.x.th [] ∧ isBatch o.t ∧ o.x.rid = rid ∧ κ = lined w.g w.K o ∧
    w.B.Whole .failed rid o.t.parties
  base : ∀ rid j p, w.B.base.lookup (rid, j) = some p → w.BaseHalf v₀ E rid j p
  dealt : ∀ c, (w.B.dealt.lookup c).isSome ↔ (w.B.base.lookup c).isSome
  roots : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Ran w.S.log t rid ∧
    (∀ j c, root j = .inl c → c < w.z.1.runs.length) ∧
    (∀ j ∈ everyone t \ G.corrupt, ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (rid, j) = none → w.z.1.runs[c]? = some (freshRun j t))) ∧
    Tabled w.g w.z t root rid
  sids : ∀ rid x, w.d.sids.lookup rid = some x → w.B.roots.lookup rid = some x
  once : ∀ rid t root j rid' t' root' j' c, w.B.roots.lookup rid = some (t, root) → w.B.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'
/-- Party i is about to send for the first time on v, after H with the reply r, and its step made the tags new. -/
structure Sending (i : Party G) (o : Origin G) (v : Dig) (r : Broadcast G) (H : Path G) (f : Formed G) (new : Mades G) : Prop where
  (at' : w.At i o v ((r, f.handed, v) :: H)) (passed : w.Passed i o ((r, f.handed, v) :: H)) (known : w.Known o) (sent : w.Says o ((r, f.handed, v) :: H))
  (mem : i ∈ tagging o.t (H.length + 2)) (aged : w.Aged i o.x.rid (H.length + 2)) (follows : Follows i o f.seat) (shifted : w.Shifted o f.seat)
  (th : f.seat.proc.th = v) (past : f.seat.proc.past = ((r, f.handed, v) :: H).map (·.1)) (shade : Shade (w.A o ((r, f.handed, v) :: H)).2 f.seat.proc.memory)
  (wrote : f.wrote = (w.wrote o ((r, f.handed, v) :: H)).isSome) (stored : f.wrote → o.x.rid ∈ w.B.stored) (fresh : ¬ w.B.Gave .view v i)
  top : w.Line i o.x.rid → ¬ w.B.Gave .failed o.x.rid i ∧ ∀ v' o' H', w.B.Gave .view v' i → w.At i o' v' H' → o'.x.rid = o.x.rid → H'.length ≤ H.length
  good : ∃ g ∈ guards o.t \ G.corrupt, w.Line g o.x.rid
  made : ∀ y, y ∈ new ↔ i ∈ echoAt (w.A o ((r, f.handed, v) :: H)).2 ∧ ∃ k, y = (o.ring k, i, k, v,
    W.said (faceOf (w.A o ((r, f.handed, v) :: H)).2 0) i ((w.word o ((r, f.handed, v) :: H)).entry k))
/-- The books after the tags of i on v among S. -/
def marked (i : Party G) (v : Dig) (S : Finset (Party G)) (f : Formed G) : Books W := let κ := f.seat.ring; let a := f.seat.proc
  { w.B with
    formed := ((.view, v, i), f) :: w.B.formed
    fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ w.B.Met .view v j i (κ j)).map (v, ·, i) ++ w.B.fresh
    left := (((others S i).zip ((others S i).map fun j => mark w.g w.K i κ .view j true v)).filter
      fun y => (v, i, y.1) ∈ w.B.fresh ∧ w.B.Met .view v y.1 i (κ y.1)).map (fun y => (v, i, y.1, y.2)) ++ w.B.left
    made := (if ¬ a.t matches .batch .. ∧ a.depth = 2 then (List.finRange G.n).map fun j => (κ j, i, j, v, W.said (faceOf a.memory 0) i 0) else []) ++ w.B.made }
/-- The state after these tags. -/
def tagged' (i : Party G) (o : Origin G) (v : Dig) (r : Broadcast G) (H : Path G) (f : Formed G) (new : Mades G) : Both W :=
  { w with
    s := Mid.closed w.g true i o.ring { w.s with made := new ++ w.s.made } .view v (tagging o.t (H.length + 2)) (bytesAt W w.g w.K o ((r, f.handed, v) :: H) v)
    B := w.marked i v (tagging o.t (H.length + 2)) f }
/-- The state after some parties have opened. -/
abbrev fed' (said : List ((Dig × Party G) × Message G)) (made : Mades G) (dealt : List ((Dig × Party G) × Message G)) (base : List ((Dig × Party G) × Base G))
    (σ : Under G) (tail : List ((Dig × Party G × ℕ) × Message G) := w.B.tail) : Both W :=
  { w with B := { w.B with said := said, made := made, dealt := dealt, base := base, tail := tail }, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 }
end Both
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Core
