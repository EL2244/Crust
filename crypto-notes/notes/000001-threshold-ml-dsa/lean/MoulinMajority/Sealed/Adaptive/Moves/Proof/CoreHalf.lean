import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreRel
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}

/-! # The relation while messages open

Between the tags of a party on a hash, or a fall, and the end of the step, the records that E names have not yet opened,
the streams are not set, and the strings that N names have not been sent. -/
abbrev Mades (G : Setup) := List (Option (Handle G) × Party G × Party G × Dig × Tagged)
/-- The books b with the desks d, the log l and the streams pads. -/
abbrev cased (b : Books W) (d : Party G → Desk G) (l : Log (layered W)) (pads : List ((Label × Mark × Dig × Party G) × Stream)) : Books W :=
  { b with desk := d, log := l, pads := pads }
/-- A good party can be named among these. -/
def guards (t : Task G) : Finset (Party G) := if isBatch t then t.signers else everyone t
namespace Both
variable (w)
/-- The message of j on v, after H and the reply e, is about to open, and the runs of the game stand at the hash before. -/
def Tip (j : Party G) (o : Origin G) (v : Dig) (e : Broadcast G × (Bool → Party G → Vals) × Dig) (H : Path G) : Prop :=
  w.B.said.lookup (v, j) = none ∧ ((w.B.failed.lookup (o.x.rid, j)).isSome → isBatch o.t ∧ H.length + 2 < OnBytes.Core.lockAt o.t) ∧
  (H ≠ [] ∨ isBatch o.t → (w.B.dealt.lookup (o.x.rid, j)).isSome) ∧
  (w.B.failed.lookup (o.x.rid, j) = none → w.wrote o (e :: H) = none → o.x.rid ∉ w.B.stored ∧ ∃ root, w.B.roots.lookup o.x.rid = some (o.t, root) ∧
    (∀ v' o' H', v' ≠ v → w.At j o' v' H' → o'.x.rid = o.x.rid → H' ≠ [] → w.Open j o' v' H' → w.wrote o' H' = none → H' <:+ H ∧ o' = o) ∧
    ∀ p, w.B.base.lookup (o.x.rid, j) = some p → p.ready = false ∧
      if ¬ isBatch o.t ∧ H = [] then Dealt w.g w.K o w.z root p else Mirror w.z (firstOf root o.x.rid) (fun _ => False) p (w.A o H).2)
def ViewHalf (N E : Dig → Party G → Prop) (v : Dig) (j : Party G) (f : Formed G) : Prop := ∃ o r H,
  let H' : Path G := (r, f.handed, v) :: H; let S := tagging o.t (H'.length + 1); let m := bytesAt W w.g w.K o H' v; let y := w.msg o H'
  w.At j o v H' ∧ w.Passed j o H' ∧ w.Known o ∧ w.Sent o H' ∧ j ∈ S ∧ w.Aged j o.x.rid (H'.length + 1) ∧
  Follows j o f.seat ∧ w.Shifted o f.seat ∧ f.seat.proc.th = v ∧ f.seat.proc.past = H'.map (·.1) ∧ Shade (w.A o H').2 f.seat.proc.memory ∧
  f.wrote = (w.wrote o H').isSome ∧ (f.wrote → o.x.rid ∈ w.B.stored) ∧ w.Held .view v j S o.ring m ∧
  (¬ N v j → w.B.sent.lookup (v, j) = some (under (w.pad .view v j S o.ring) (List.replicate 48 0 ++ m))) ∧
  (¬ isBatch o.t → H = [] → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H').2 0) j 0) ∈ w.B.made) ∧
  (¬ w.B.Out .view v S j o.ring → w.B.said.lookup (v, j) = none) ∧
  (w.B.Out .view v S j o.ring → ¬ E v j → w.Spoke v j y ∧ (j ∈ echoOf (w.A o H').2 → ∀ k, (o.ring k, j, k, v, W.said (faceOf (w.A o H').2 0) j (y.entry k)) ∈ w.B.made) ∧
    (w.B.dealt.lookup (o.x.rid, j)).isSome) ∧
  (w.B.Out .view v S j o.ring → E v j → w.Tip j o v (r, f.handed, v) H)
def BaseHalf (E : Dig → Party G → Prop) (rid : Dig) (j : Party G) (p : Base G) : Prop := ∃ o root v H,
  w.B.roots.lookup rid = some (o.t, root) ∧ root j = .inl p.no ∧
  w.At j o v H ∧ o.x.rid = rid ∧ w.B.dealt.lookup (rid, j) = some (dealtAt W w.g w.K o) ∧ (p.rounds ↔ isBatch o.t ∧ j ∈ o.t.rounders) ∧
  (w.B.failed.lookup (rid, j) = none → w.Open j o v H ∧ w.Sent o H ∧ w.wrote o H = none ∧
    (∀ v' o' H', ¬ E v' j → w.At j o' v' H' → o'.x.rid = rid → H' ≠ [] → w.Open j o' v' H' → w.wrote o' H' = none → H' <:+ H ∧ o' = o) ∧
    if ¬ isBatch o.t then p.ready = false ∧ if H = [] then Dealt w.g w.K o w.z root p else if rid ∈ w.B.stored ∧ Writes o.t j then
        ∃ r v' y, w.wrote o ((r, 0, v') :: H) = some y ∧ (j, y.1, y.2) ∈ w.z.2.stored ∧
          (∀ k ∈ everyone o.t \ G.corrupt, ∃ b, w.Spoke v k b ∧ r.list k = b.entry j) ∧ Mirror w.z (firstOf root rid) (fun _ => False) p (w.A o ((r, 0, v') :: H)).2
      else Mirror w.z (firstOf root rid) (fun _ => False) p (w.A o H).2
    else if p.ready then ∃ r list th, (.inl (.view v r list), th) ∈ w.s.seen ∧ ready (w.A o ((r, 0, th) :: H)).2 ∧
        (∀ v₀ o' th' H' a ts m, w.Began j v₀ o' th' H' a ts m → w.Begun v₀ j → o'.x.rid = rid → th' = th) ∧
        Mirror w.z (firstOf root rid) (fun τ => ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) p (w.A o ((r, 0, th) :: H)).2 ∧
        ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen
    else (∀ v₀ o' th' H' a ts m, w.Began j v₀ o' th' H' a ts m → w.Begun v₀ j → o'.x.rid ≠ rid) ∧
      Mirror w.z (firstOf root rid) (fun _ => False) p (w.A o H).2)
/-- The streams that the books must hold. -/
def Padded (pads : List ((Label × Mark × Dig × Party G) × Stream)) : Prop := ∀ l y v i P, pads.lookup (l, y, v, i) = some P ↔
  ∃ x, w.s.formed.lookup (l, v, i) = some x ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ (i ∈ G.corrupt ∨ w.s.Out l v x.1 i x.2)
structure Wide (m : ℕ) (N E : Dig → Party G → Prop) : Prop where
  (static : w.Static m) (names : w.Names) (stores : w.Stores) (tags : w.Tags) (phases : w.Phases) (apart : w.s.Good) (clean : w.s.Clean)
  seals : ∀ pads, w.Padded pads → Seals { w with B := { w.B with pads := pads } }
  out : ∀ l v S j κ, w.s.Out l v S j κ ↔ w.B.Out l v S j κ
  gave : ∀ l v j, w.s.Gave l v j ↔ w.B.Gave l v j
  view : ∀ v j f, j ∉ G.corrupt → w.B.formed.lookup (.view, v, j) = some f → w.ViewHalf N E v j f
  fail : ∀ rid j f, j ∉ G.corrupt → w.B.formed.lookup (.failed, rid, j) = some f → w.FailRec rid j f
  line : ∀ j v o H v' o' H', w.Line j o.x.rid → w.B.Gave .view v j → w.B.Gave .view v' j → w.At j o v H → w.At j o' v' H' →
    o'.x.rid = o.x.rid → H'.length = H.length → v' = v
  failed : ∀ rid j κ, w.B.failed.lookup (rid, j) = some κ → w.Failed rid j κ
  hist : ∀ v j f o H, w.B.formed.lookup (.view, v, j) = some f → w.At j o v H → f.path = H
  shape : ∀ l v j x, w.s.formed.lookup (l, v, j) = some x → w.Shaped v x.1 x.2.new l
  base : ∀ rid j p, j ∉ G.corrupt → w.B.base.lookup (rid, j) = some p → w.BaseHalf E rid j p
  dealt : ∀ c, (w.B.dealt.lookup c).isSome ↔ (w.B.base.lookup c).isSome
  roots : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → w.Rooted rid t root
  sids : ∀ rid, w.d.sids.lookup rid = w.B.roots.lookup rid
  once : ∀ rid t root j rid' t' root' j' c, w.B.roots.lookup rid = some (t, root) → w.B.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
  based : ∀ rid j p, w.B.base.lookup (rid, j) = some p → ∃ t root, w.B.roots.lookup rid = some (t, root) ∧ root j = .inl p.no
  unlisted : ∀ rid, w.B.roots.lookup rid = none → w.u.listed.lookup rid = none
  single : (w.B.roots.map (·.1)).Nodup
  /-- In each session the records that wait and follow no write lie on one hash. -/
  one : ∀ v j o H v' k o' H', E v j → E v' k → w.At j o v H → w.At k o' v' H' → o'.x.rid = o.x.rid → w.wrote o H = none → w.wrote o' H' = none → v' = v
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'
/-- The round on v₀ opens, and party i has not sent its string. -/
abbrev Half (m : ℕ) (v₀ : Dig) (i : Party G) (E : Party G → Prop) : Prop := w.Wide m (fun v j => (v, j) = (v₀, i)) fun v j => v = v₀ ∧ E j
/-- Party i is about to send for the first time on v, after H with the reply r, and its step made the tags new. -/
structure Sending (i : Party G) (o : Origin G) (v : Dig) (r : Broadcast G) (H : Path G) (f : Formed G) (new : Mades G) : Prop where
  (at' : w.At i o v ((r, f.handed, v) :: H)) (passed : w.Passed i o ((r, f.handed, v) :: H)) (known : w.Known o) (sent : w.Sent o ((r, f.handed, v) :: H))
  (mem : i ∈ tagging o.t (H.length + 2)) (aged : w.Aged i o.x.rid (H.length + 2)) (follows : Follows i o f.seat) (shifted : w.Shifted o f.seat)
  (th : f.seat.proc.th = v) (past : f.seat.proc.past = ((r, f.handed, v) :: H).map (·.1)) (shade : Shade (w.A o ((r, f.handed, v) :: H)).2 f.seat.proc.memory)
  (wrote : f.wrote = (w.wrote o ((r, f.handed, v) :: H)).isSome) (stored : f.wrote → o.x.rid ∈ w.B.stored) (fresh : ¬ w.B.Gave .view v i) (hist : f.path = (r, f.handed, v) :: H)
  top : w.Line i o.x.rid → ¬ w.B.Gave .failed o.x.rid i ∧ ∀ v' o' H', w.B.Gave .view v' i → w.At i o' v' H' → o'.x.rid = o.x.rid → H'.length ≤ H.length
  good : ∃ g ∈ guards o.t \ G.corrupt, w.Line g o.x.rid
  made : ∀ y, y ∈ new ↔ i ∈ echoOf (w.A o ((r, f.handed, v) :: H)).2 ∧ ∃ k, y = (o.ring k, i, k, v,
    W.said (faceOf (w.A o ((r, f.handed, v) :: H)).2 0) i ((w.msg o ((r, f.handed, v) :: H)).entry k))
/-- The books after the tags of i on v among S. -/
def marked (i : Party G) (v : Dig) (S : Finset (Party G)) (f : Formed G) : Books W := let κ := f.seat.ring; let a := f.seat.proc
  { w.B with
    formed := ((.view, v, i), f) :: w.B.formed
    fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ w.B.Met .view v j i (κ j)).map (v, ·, i) ++ w.B.fresh
    left := (((others S i).zip ((others S i).map fun j => mark w.g w.K i κ .view j true v)).filter
      fun y => y.1 ∉ G.corrupt ∧ (v, i, y.1) ∈ w.B.fresh ∧ w.B.Met .view v y.1 i (κ y.1)).map (fun y => (v, i, y.1, y.2)) ++ w.B.left
    made := (if ¬ a.t matches .batch .. ∧ a.depth = 2 then (List.finRange G.n).map fun j => (κ j, i, j, v, W.said (faceOf a.memory 0) i 0) else []) ++ w.B.made }
/-- The state after these tags. -/
def tagged' (i : Party G) (o : Origin G) (v : Dig) (r : Broadcast G) (H : Path G) (f : Formed G) (new : Mades G) : Both W :=
  { w with
    s := Mid.closed W w.g true i o.ring { w.s with made := new ++ w.s.made } .view v (tagging o.t (H.length + 2)) (bytesAt W w.g w.K o ((r, f.handed, v) :: H) v)
    B := w.marked i v (tagging o.t (H.length + 2)) f }
/-- The state after some parties have opened. -/
abbrev fed' (said : List ((Dig × Party G) × Message G)) (made : Mades G) (dealt : List ((Dig × Party G) × Message G)) (base : List ((Dig × Party G) × Base G))
    (σ : Under G) : Both W :=
  { w with B := { w.B with said := said, made := made, dealt := dealt, base := base }, d := σ.1, z := σ.2.1, u := σ.2.2.1, used := σ.2.2.2 }
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
