import Refine.MoulinHelpedSealed.ChosenMoves.Files
import Refine.MoulinHelped.Statement.Party
/-! # Each start on a key file serves a request that fits

`Files` says that the three calls on key files refuse another sharing, another request and the other role. A call that refuses
all requests meets that claim. Here the calls also serve. In the sealed game on the code, each call returns a phase on the share of
the batch, in its own role, on the request of its kind for attempts that are left. That claim reads neither the phase nor its message. On single calls, the two calls in six rounds
start the phase of the model on the string of the key file and take its attempts, and the rounds that follow are those of any other message.
No bound on forgery covers a caller that signs key files in six rounds, and no witness passes a call in six rounds. -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables)
variable {G : Setup}

/-- The numbers rise and name attempts that the batch still holds. -/
def Left (b : moulin_helped.deposit.Ready) (numbers : Slice U8) : Prop := numbers.val ≠ [] ∧ (nats numbers.val).Pairwise (· < ·) ∧
  ∀ τ ∈ nats numbers.val, ∃ a, b.batch.attempts.val[τ]? = some (some a)
/-- y is the request for this kind on b, these attempts and the key file of x. -/
def Asks (X : Tables) (b : moulin_helped.deposit.Ready) (x : committee.Share) (y numbers old : Slice U8) (kind : Fin 256) : Prop := letI := X.ext
  ∃ report m, key_file.report x.public old = .ok report ∧ key_file.message report.deref = .ok m ∧
    bytes y.val = fileRequest b (bytes numbers.val) (bytes m.val) kind
/-- The call returns some phase and some message. -/
def Begins {σ : Type} (r : Result (core.result.Result σ Abort × moulin_helped.deposit.Ready)) : Prop := ∃ s b, r = .ok (.Ok s, b)
/-- The call of six rounds at a signer, or at a helper. -/
def longFile (X : Tables) (signer : Bool) := letI := X.ext
  if signer then moulin_helped.long_file.Ready.sign_own_file_long else moulin_helped.long_file.Ready.help_own_file_long
/-- Some machine holds a ready batch that lives, on which a call for a key file, in its own role and on the share of the batch, does not begin on a request that fits. -/
def Unserved (X : Tables) (w : World X.K G) : Prop := letI := X.ext; ∃ i p s share b phases, ∃ y numbers old : Slice U8,
  (w.bench i).procs p = some (.using s (some share)) ∧ s.stands = .ready b phases ∧ b.dropped = false ∧
  (∀ u ∈ [y, numbers, old], u.val.length < 2 ^ 60) ∧ Left b numbers ∧
  (i ∈ s.t.signers ∧ Asks X b share y numbers old 1 ∧ ¬ Begins (moulin_helped.deposit.Ready.sign_own_file b y share old) ∨
    Asks X b share y numbers old 2 ∧ ¬ Begins (longFile X (i ∈ s.t.signers) b y share old))
/-- An attacker reaches such a world with at most the chance of `OneSharing`. -/
def Serves : Prop := ∀ (G : Setup) (α : Type) (X : Tables) e e' (seed hedge : Party G → Dig) (spare : Party G × Party G → Dig) (A : Adversary G α),
  Suits G X.K → let pk := RealKem.publicKeys X.K seed
  let state (i : Party G) : (onBytes X.K G).State := ((((fun j => spare (Sessions.pairOf i j), hedge i), {}), { seed := seed i, pk := pk }), [], [])
  (lawWith (fun x w => .pure (World.move X x w)) (A fun i => if i ∈ G.corrupt then some (seed i, hedge i) else none)
      (⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, seed, hedge, fun _ => {}, false⟩ : World X.K G)).toOuterMeasure {r | Unserved X r.2} ≤
    (fixed (spared X e e') (((lift X.K G α).run A (([], ()), fun i => if i ∈ G.corrupt then some (state i) else none)).serve
      (Model.static fun c => c.T - 1 : Model (onBytes X.K G)).answer ⟨⟨([], ()), G.corrupt.toList.map .corrupt⟩, state, pk⟩)).toOuterMeasure
      {r | RealKem.Twice X.K (wire X.K G) (asRead r.2) ∨ Split r.2}

open Refine.Helped
/-- Each batch that a party ends with its deposit is read by Ready, as in `BatchClaim`. -/
def Makes (X : Tables) (Ready : moulin_helped.deposit.Ready → Here G → OutputShares → ReadyBatch → Prop) : Prop := letI := X.ext
  ∀ share j key y x, ShareIs X share j key y x →
  let parts (S K) := taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G)
  ∃ At : moulin_helped.deposit.Prepare → Stage G (Last (OutputShares × ReadyBatch × Bytes)) → Prop,
    (∀ S K (task : Slice U8) seed l, (Task.batch S key K : MoulinHelped.Task G).Ok ∧ j ∈ S ∧ bytes task.val = encode (parts S K) → Given none 2 [seed] l →
      moulin_helped.deposit.Prepare.start share task seed ⦃
        Starts At (opening X (batchRun X.K { share := x.share, keys := fun i => x.keys (G.point i) } key) j (.batch S key K) (parts S K) l) ⦄) ∧
    Rounds X none At (fun _ _ => False)
      (fun b m e H => match e with | .last z => b = none ∧ m = z | .done (keep, p, z) => m = z ∧ ∃ b' ∈ b, Ready b' H keep p)
      (fun s y _ => moulin_helped.deposit.Prepare.round s y)
/-- The batch started on the share x of the committee with the bytes y: it holds the pair keys of x, zeros at the own place, the hash of y and the name of the sharing.
No claim shows that a batch of Makes holds the zeros and the two names. -/
def On (X : Tables) (b : moulin_helped.deposit.Ready) (H : Here G) (y : Bytes) (x : Stored) : Prop :=
  (∀ i ∈ H.l.task.parties, i ≠ H.l.party → H.keys i = x.keys (G.point i)) ∧ ((bytes (alloc.vec.Vec.val b.batch.ch.pair_keys)).drop (64 * b.batch.ch.me.val)).take 64 = List.replicate 64 0 ∧ x.keys (G.point H.l.party) = List.replicate 64 0 ∧
  bytes b.named.1.val = List.ofFn (X.hashOf "cohort" [y]) ∧ bytes b.named.2.val = x.view
/-- On such a batch, the call in its own role acts as the model's phase of six rounds on the request: it sends the model's first message and takes the attempts,
or refuses with the model and leaves the batch as it is. -/
def Follows : Prop := System.Platform.numBits = 64 → ∀ (G : Setup) (X : Tables), Laid G → Sized X.K →
  ∃ Ready Erased AtLong AtShort, Online (G := G) X Ready Erased AtLong AtShort ∧ Makes X Ready ∧
    ∀ b H keep p share y x (request numbers old : Slice U8) l, Ready b H keep p → ShareIs X share H.l.party p.key y x → On X b H y x →
      (∀ u ∈ [request, numbers, old], u.val.length < 2 ^ 60) → Asks X b share request numbers old 2 →
      longFile X (H.l.party ∈ H.l.task.signers) b request share old ⦃ r =>
        Starts (AtLong H keep p) (next X ((onlineRun X.K keep p (bytes request.val)).run H).run l) r.1 ∧
        if r.1 matches .Ok _ then Ready r.2 H keep (spent p (bytes request.val)) else r.2 = b ⦄
end Refine.MoulinHelpedSealed.ChosenMoves
