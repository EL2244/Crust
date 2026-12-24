import MoulinMajority.Sealed.OnBytes.Proof.CoreGive
import MoulinMajority.Sealed.OnBytes.Proof.CoreMark
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Fix ora val up Rel Party Live Phased Phases Logged Signed' Good Base Seats world opening Did Ideal Sim Now start moving judged closing left moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i j : Party G} {t : Task G} {x : Sown G} {v : Dig} {r : Broadcast G} {H : Hist G} {f : Formed G} {E : Party G → Prop}

/-! # The relation while a round opens

Between the last tags on a hash v and the end of the step, the parties that E names have not yet given their reply to the game,
the streams are not set, and party i has not sent its string. -/
namespace Both
variable (w)
def ViewHalf (v₀ : Dig) (i : Party G) (E : Party G → Prop) (v : Dig) (j : Party G) (f : Formed G) : Prop := ∃ t x r H,
  let H' := (r, f.2) :: H; let S := taggers t (H'.length + 1); let m := bytesAt D w.g w.K w.S.recs t x H' v; let y := w.msg t x H'
  w.At j t x v H' ∧ w.Passed j t x v H' ∧ w.Known t x ∧ w.Sent t x H' ∧ j ∈ S ∧ w.Aged j x.rid (H'.length + 1) ∧
  f.1.t = t ∧ f.1.sown j = x ∧ f.1.th = v ∧ f.1.past = H'.map (·.1) ∧ Shade (w.A t x H').2 f.1.memory ∧ w.Held .view v j S m ∧
  ((v, j) ≠ (v₀, i) → w.B.sent.lookup (v, j) = some (under (w.pad .view v j S) (List.replicate 48 0 ++ m))) ∧
  (w.B.Whole .view v S → ¬ (v = v₀ ∧ E j) → w.Spoke v j y ∧ (j ∈ echoOf (w.A t x H').2 → ∀ k, (j, k, v, D.wire.said (faceOf (w.A t x H').2 0) j (y.entry k)) ∈ w.B.made)) ∧
  (w.B.Whole .view v S → v = v₀ → E j → w.B.said.lookup (v, j) = none ∧ ((w.B.failed.lookup (x.rid, j)).isSome → H'.length + 1 < lockAt t) ∧
    (w.B.failed.lookup (x.rid, j) = none → ∀ p, w.B.base.lookup (x.rid, j) = some p → ∃ root, w.B.roots.lookup x.rid = some (t, root) ∧
      p.ready = false ∧ Twin w.z (firstReply root x.rid) (fun _ => False) p (w.A t x H).2 ∧
      ∀ v' t' x' H'', v' ≠ v → w.At j t' x' v' H'' → x'.rid = x.rid → H'' ≠ [] → j ∈ taggers t' (H''.length + 1) →
        w.B.Whole .view v' (taggers t' (H''.length + 1)) → H'' <:+ H ∧ x' = x))
def BaseHalf (v₀ : Dig) (E : Party G → Prop) (rid : Dig) (j : Party G) (p : Base G) : Prop := ∃ t root x v H,
  w.B.roots.lookup rid = some (t, root) ∧ root j = .inl p.no ∧
  w.At j t x v H ∧ x.rid = rid ∧ w.B.dealt.lookup (rid, j) = some (w.msg t x []) ∧ (w.B.failed.lookup (rid, j) = none →
    w.Open t v H ∧ w.Sent t x H ∧ (∀ v' t' x' H', ¬ (v' = v₀ ∧ E j) → w.At j t' x' v' H' → x'.rid = rid → H' ≠ [] → j ∈ taggers t' (H'.length + 1) →
      w.B.Whole .view v' (taggers t' (H'.length + 1)) → H' <:+ H ∧ x' = x) ∧
    if p.ready then ∃ r list th, (.inl (.view v r list), th) ∈ w.s.seen ∧ ready (w.A t x ((r, 0) :: H)).2 ∧
        (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid = rid → th' = th) ∧
        Twin w.z (firstReply root rid) (fun τ => ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen ∧ τ ∈ ts) p (w.A t x ((r, 0) :: H)).2 ∧
        ∃ v₀ ts m, w.Begun v₀ j ∧ (.inl (.opening th ts m), v₀) ∈ w.s.seen
    else (∀ v₀ t' x' th' H' a ts m, w.Began j v₀ t' x' th' H' a ts m → w.Begun v₀ j → x'.rid ≠ rid) ∧
      Twin w.z (firstReply root rid) (fun _ => False) p (w.A t x H).2)
structure Half (m : ℕ) (v₀ : Dig) (i : Party G) (E : Party G → Prop) : Prop where
  (static : w.Static m) (tags : w.Tags) (phases : w.Phases) (apart : Apart w.s.seen)
  /-- The seals are right once the streams are. -/
  seals : ∀ pads, (∀ l y v i P, pads.lookup (l, y, v, i) = some P ↔
    ∃ S, w.s.formed.lookup (l, v, i) = some S ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ w.s.Whole l v S) →
    Seals { w with B := { w.B with pads := pads } }
  gave : ∀ l v j, w.s.Gave l v j ↔ w.B.Gave l v j
  view : ∀ v j f, w.B.formed.lookup (.view, v, j) = some f → w.ViewHalf v₀ i E v j f
  fail : ∀ rid j f, w.B.formed.lookup (.failed, rid, j) = some f → w.FailRec rid j f
  line : ∀ j v t x H v' t' x' H', w.Line j x.rid → w.B.Gave .view v j → w.B.Gave .view v' j → w.At j t x v H → w.At j t' x' v' H' →
    x'.rid = x.rid → H'.length = H.length → v' = v
  failed : ∀ rid j κ, w.B.failed.lookup (rid, j) = some κ → κ = streams w.g w.K j rid ∧
    ∃ t nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen ∧ t.Ok ∧ Batched t ∧ j ∈ t.parties ∧ w.B.Whole .failed rid t.parties
  base : ∀ rid j p, w.B.base.lookup (rid, j) = some p → w.BaseHalf v₀ E rid j p
  dealt : ∀ c, (w.B.dealt.lookup c).isSome ↔ (w.B.base.lookup c).isSome
  roots : ∀ rid t root, w.B.roots.lookup rid = some (t, root) → (∃ nonces, (.inl (.rid t nonces), rid) ∈ w.s.seen) ∧ t.Ok ∧ Batched t ∧
    (∀ j c, root j = .inl c → c < w.z.1.runs.length) ∧
    (∀ j ∈ t.parties \ G.corrupt, (w.z.2.share t j).isSome → ∃ c, root j = .inl c ∧ (w.B.dealt.lookup (rid, j) = none → w.z.1.runs[c]? = some (freshRun j t))) ∧
    ∀ T ∈ w.z.1.tables.lookup (sidOf t root rid), ∀ a b, Shut (pairOf a b) → T a b = Core.base w.g (.streams (w.g (.inl (.key rid (pairOf a b)))) a b)
  once : ∀ rid t root j rid' t' root' j' c, w.B.roots.lookup rid = some (t, root) → w.B.roots.lookup rid' = some (t', root') →
    root j = .inl c → root' j' = .inl c → rid = rid' ∧ j = j'
  procs : ∀ i ∉ G.corrupt, ∀ p, (w.S.desk i).procs p = none ∧ (w.B.desk i).procs p = none ∨
    ∃ a a', (w.S.desk i).procs p = some a ∧ (w.B.desk i).procs p = some a' ∧ w.ProcOk i a a'
/-- Party i is about to send for the first time on v, after H with the reply r. -/
structure Sending (i : Party G) (t : Task G) (x : Sown G) (v : Dig) (r : Broadcast G) (H : Hist G) (f : Formed G) : Prop where
  (at' : w.At i t x v ((r, f.2) :: H)) (passed : w.Passed i t x v ((r, f.2) :: H)) (known : w.Known t x) (sent : w.Sent t x ((r, f.2) :: H))
  (mem : i ∈ taggers t (H.length + 2)) (aged : w.Aged i x.rid (H.length + 2)) (task : f.1.t = t) (sown : f.1.sown i = x) (th : f.1.th = v)
  (past : f.1.past = ((r, f.2) :: H).map (·.1)) (shade : Shade (w.A t x ((r, f.2) :: H)).2 f.1.memory) (new : ¬ w.B.Gave .view v i)
  top : w.Line i x.rid → ¬ w.B.Gave .failed x.rid i ∧ ∀ v' t' x' H', w.B.Gave .view v' i → w.At i t' x' v' H' → x'.rid = x.rid → H'.length ≤ H.length
  good : ∃ g ∈ t.signers \ G.corrupt, w.Line g x.rid
/-- The state after the tags of i on v. -/
def tagged' (i : Party G) (t : Task G) (x : Sown G) (v : Dig) (r : Broadcast G) (H : Hist G) (f : Formed G) : Both D :=
  let y := w.A t x ((r, f.2) :: H)
  { w with
    s := Mid.closed w.g true i { w.s with made := madeBy D i v 0 y ++ w.s.made } .view v (taggers t (H.length + 2)) (bytesAt D w.g w.K w.S.recs t x ((r, f.2) :: H) v)
    B := marks w.B w.g w.K i .view v (taggers t (H.length + 2)) f }
end Both
end MoulinMajority.Sealed.OnBytes.Core
