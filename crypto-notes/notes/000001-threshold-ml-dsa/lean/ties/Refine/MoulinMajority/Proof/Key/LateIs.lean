import Refine.MoulinMajority.Proof.Channel.Send
import Refine.MoulinMajority.Proof.Key.Keying
import Refine.MoulinMajority.Proof.Prepare.Program
import Rust.MoulinMajority.Funs.Keygen
open Common MoulinMajority
/-! # How key generation is read past the commit point -/
noncomputable section
namespace Refine.Moulin.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

/-- The points that a party keeps: the key and the multiples of q, the autocorrelation, the bits of the key test, and masks. -/
structure KeptIs (role : Role) (s : keygen.KeyGen) (keep : OutputShares) : Prop where
  tied : PointsP role s.tied.val 4352 fun k => if k < 2816 then keep .key k else keep .quotient (k - 2816)
  gram : PointsP role s.gram.val 128 (after 2816 (keep .key))
  bits : PointsP role s.bits.val 2 (keep .testBits)
  masks : PointsP role s.masks.val 33 fun k => if k < 21 then keep .tieMask k else keep .seedCoin (k - 21)
  masksQ : PointsQ role s.masks_q.val 1301 (keep .tieMask)
  seeds : keep .seedCoin = cut (12, 0) (keep .seedCoin)
  more : s.more.1.val = [] ∧ s.more.2.val = []
/-- The rows hold the bytes of the weights. -/
def WeightsAre (w : List (alloc.vec.Vec U8)) (g : Weights) : Prop := owned w = List.ofFn fun l => List.ofFn (g l)
/-- What stays the same from the commit point on. y holds the bytes of committee ρ, and the identifier names the session. -/
structure Lately (role : Role) (ρ : ℕ) (y : Bytes) (sid : Dig) (keep : OutputShares) (s : keygen.KeyGen) (H : Here G) : Prop where
  runs : role ≠ .replay
  laid : Laid G
  ch : ChannelIs role false 0 s.ch H
  task : H.l.task = .keygen ρ
  attempts : H.l.attempts = 0
  past : H.l.n ≠ 0
  named : H.l.sid = List.ofFn sid
  committee : CommitteeIs (G := G) s.committee ρ y
  kept : KeptIs role s keep
  keys : role = .live → H.keys H.l.party = [] ∧ ∀ j ∈ partyList H.l.task, j ≠ H.l.party → (H.keys j).length = 64
def SumsAre (s : keygen.KeyGen) (d : Vals) : Prop := HoldsP s.sums.1.val 1301 d ∧ HoldsQ s.sums.2.val 1301 d
/-- The matrix and the weights that follow from the opened values ω. -/
def DrawnAre (sid : Dig) (s : keygen.KeyGen) (ω : Omega) : Prop :=
  (∃ m, s.matrix = some m ∧ MatrixIs m (rhoOf ω) (X.ora (.a (rhoOf ω)))) ∧ WeightsAre s.weights.val (X.ora (.tie sid ω))
/-- The state s waits in H for the reply to one of the rounds 24 to 27, and the steps go on as k. -/
structure LateAt (role : Role) (ρ : ℕ) (y : Bytes) (sid : Dig) (keep : OutputShares) (s : keygen.KeyGen) (H : Here G) (k : Rest G) : Prop
    extends Lately role ρ y sid keep s H where
  stage : (H.l.n = 23 ∧ H.spread = false ∧ s.weights.val = [] ∧ k = after24 H.l.task H.l.party sid) ∨
    (H.l.n = 24 ∧ H.spread = false ∧ s.weights.val = [] ∧ ∃ d, SumsAre s d ∧ k = after25 H.l.task H.l.party sid d) ∨
    (H.l.n = 25 ∧ H.spread = true ∧ ∃ d ω, SumsAre s d ∧ DrawnAre X sid s ω ∧ k = after26 H.l.task H.l.party d ω (X.ora (.tie sid ω)) ∧
      PointsP role s.own.val (H.l.task.groups 1536) (H.l.last.entry H.l.party) ∧
      H.l.last.entry H.l.party = cut (H.l.task.groups 1536, 0) (H.l.last.entry H.l.party)) ∨
    (H.l.n = 26 ∧ H.spread = false ∧ ∃ d ω, SumsAre s d ∧ DrawnAre X sid s ω ∧ k = after27 H.l.task d ω (X.ora (.tie sid ω)))
/-- The steps, once the tables have answered the calls for the matrix and the weights. -/
def answered : PostCommit G Unit → PostCommit G Unit
  | .ask (.matrix rho) k => match k (X.ora (.a rho)) with | .ask (.weights sid ω) k' => k' (X.ora (.tie sid ω)) | f => f
  | f => f
theorem late_answered {β : Type} (keep : OutputShares) (f : PostCommit G Unit) (rest : Last Unit → Run G β) (H : Here G) (l : Line) :
    next X ((late X.K keep (serve keep) f >>= rest).run H).run l = next X ((late X.K keep (serve keep) (answered X f) >>= rest).run H).run l := by
  unfold answered
  split
  · rw [late_ask X H l keep _ _ rest (serve_matrix ..)]
    split
    · rename_i e; rw [e, late_ask X H l keep _ _ rest (serve_weights ..)]
    · rfl
  · rfl
/-- What the state needs in which a message has left, so that the channel sends it and takes the reply. -/
structure Staged (role : Role) (H : Here G) : Prop where
  (flies : Flies role H) (sized : H.Sized X) (more : ¬ H.IsLast) (back : role = .live → H.ReadsBack X) (fields : H.l.fields ≠ [])
abbrev Message := alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)
/-- The call gave r from the state s in H, which has taken the reply, where the steps go on as f. -/
def LateGoes (role : Role) (ρ : ℕ) (y : Bytes) (sid : Dig) (keep : OutputShares) (s : keygen.KeyGen) (H : Here G) (f : PostCommit G Unit)
    (r : core.result.Result Message Abort × keygen.KeyGen) : Prop :=
  r.2.ch = s.ch ∧ match f with
  | .fail => r.1 = .Err (faultOf H.why)
  | .send S k => let H' := H.sending (S.body keep) S.echo S.lists S.spread S.step
    ∃ m, r.1 = .Ok m ∧ S.step = .other ∧ MessageIs X role H' (S.body keep) m ∧ Staged X role H' ∧ LateAt X role ρ y sid keep r.2 H' k
  | _ => False
/-- The share that the steps store in H. -/
def storedAt (H : Here G) (key : KeyInfo) (share : Vals) : Stored := ⟨H.l.digest, key.rho, key.t, share, fun p =>
  if h : ∃ j ∈ (G.members (G.committee H.l.party)).erase H.l.party, G.point j = p then H.keys h.choose else List.replicate 64 0⟩
theorem serve_store (keep : OutputShares) (key share) (H : Here G) (l : Line) : next X ((serve keep (.store key share)).run H).run l =
    .done (.ok ((), H)) { l with stored := some (storedAt H key (share keep)) } := rfl
/-- The code's share, which a follower holds in its public part alone. -/
def MadeShare (role : Role) (y : Bytes) (H : Here G) (key : KeyInfo) (share : Vals) (x : committee.Share) : Prop :=
  SharedIs (G := G) X x.public H.l.digest key y ∧ (role = .live → ShareIs X x H.l.party key y (storedAt H key share))
/-- The call store gave r from the state s in H, which has taken the reply to round 27. -/
def Stores (role : Role) (y : Bytes) (keep : OutputShares) (s : keygen.KeyGen) (H : Here G) (f : PostCommit G Unit)
    (r : core.result.Result (moulin_majority.Step committee.Share) Abort × keygen.KeyGen) : Prop :=
  match f with
  | .fail => r.1 = .Err (faultOf H.why) ∧ r.2.ch = s.ch
  | .ask (.store key share) k => let H' := H.sending {} H.l.task.parties false false .other
    k () = .send { echo := H.l.task.parties } (after28 key) ∧ key = ⟨0, 0, H.l.task.committee, key.rho, key.t⟩ ∧ ∃ x v, r.1 = .Ok (.Done x v) ∧
      MadeShare X role y H key (share keep) x ∧ bytes v.val = sentAt X role H' {} ∧ ChannelIs role false 0 r.2.ch H' ∧
      Waits X role r.2.ch H' ∧ Staged X role H'
  | _ => False

variable {X} {role : Role} {ρ : ℕ} {y : Bytes} {sid : Dig} {keep : OutputShares} {s : keygen.KeyGen} {H : Here G} {k : Rest G}
/-- The state after send. -/
theorem LateAt.sent (h : LateAt X role ρ y sid keep s H k) (fs ls) :
    LateAt X role ρ y sid keep { s with ch := { s.ch with fields := fs, listed := ls } } H k :=
  ⟨⟨h.runs, h.laid, h.ch.fields fs ls, h.task, h.attempts, h.past, h.named, h.committee,
    ⟨h.kept.tied, h.kept.gram, h.kept.bits, h.kept.masks, h.kept.masksQ, h.kept.seeds, h.kept.more⟩, h.keys⟩, h.stage⟩
end Refine.Moulin.Key
