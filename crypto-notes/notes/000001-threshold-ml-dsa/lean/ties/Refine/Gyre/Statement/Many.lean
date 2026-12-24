import Gyre.Party.Many.Statement.More
import Refine.Gyre.Statement.Game
/-! # The game with many records and resharing, played with the code

Members and newcomers are the translated calls. A member joins any task, steps, takes approvals and gives up its share as in `Game`, and a newcomer runs
`newcomer::receive`. As there, the member of the specification that stands beside a Rust member gives only the log of openings and gifts, and the
game makes identities, link records and endorsements by the functions of `Gyre.Party`, which `Records` ties to the code. A caller can name a key on
which ExpandA ends, since `Key::new` builds no other (`Expands`). The scope, the rules on callers and the test that no party makes are those of
`Gyre.Party.Many.Statement.Game`. The game keeps these rules and makes this test, and the code does not. The adversary erases shares at will, so `may_erase` does not run. As in `Game`, a caller approves under the record of the
member's task, and its store is never damaged. -/
noncomputable section
namespace Refine.Gyre.Many
open Aeneas Aeneas.Std Aeneas.Std.WP Classical Common gyre Rust
open _root_.Gyre _root_.Gyre.Party.Many

/-- The decoder of poly.rs, on the Rust values that hold its input. -/
def decoder : Decoder := fun f n l => do
  let a ← pick fun a : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares × Usize × Usize =>
    nats a.1.val = l.map (·.1) ∧ List.Forall₂ (fun s c => Holds s.val c.2) a.2.1.val l ∧ a.2.2.1.val = f ∧ a.2.2.2.val = n
  let r ← (got (poly.decode a.1 a.2.1 a.2.2.1 a.2.2.2)).join
  pure ((nats r.1.val).zip (r.2.val.map (·.val.map fun x => (x.val : Fq))))
/-- The code as a machine. In a join, a task that names a key holds the key of the stored share. A call that fails, or an input that no Rust value holds, gives
an abort, and in an approval or a take leaves the member as it was. -/
def code [Ext] (O : Party.Oracles) : Machine where
  σ := member.Member × Party.Member
  Held := task.Share
  sharing h := sharing h.sharing
  log x := logOf x.2
  ends := Ends
  join me m i link held fresh := do
    let a ← pick fun a : task.Identity × task.Task × U32 × Array U8 64#usize × Array U8 64#usize =>
      identity a.1 [] = me ∧ TaskIs a.2.1 m ∧ a.2.2.1.val = i ∧ bytes a.2.2.2.1.val = link ∧ bytes a.2.2.2.2.val = fresh ∧
        a.2.1.sharing = m.sharing.bind fun _ => held.map (·.sharing)
    let (x, hello) ← (got (member.Member.join a.1 a.2.1 a.2.2.1 a.2.2.2.1 (heldAs held) a.2.2.2.2)).join
    pure ((x, (Party.join O me m i link (held.map share) fresh).elim (unjoined m) (·.1)), bytes hello.val)
  step := (Refine.Gyre.code O false).step
  approve := (Refine.Gyre.code O false).approve
  take := (Refine.Gyre.code O false).take
  receive me m i link held b := (do
    let a ← pick fun a : task.Identity × task.Task × U32 × Array U8 64#usize × Slice U8 × Array U8 64#usize =>
      identity a.1 (bytes a.2.2.2.2.2.val) = me ∧ TaskIs a.2.1 m ∧ a.2.2.1.val = i ∧ bytes a.2.2.2.1.val = link ∧ bytes a.2.2.2.2.1.val = b
    let r ← got (newcomer.receive a.1 a.2.1 a.2.2.1 a.2.2.2.1 (heldAs held) a.2.2.2.2.1 a.2.2.2.2.2)
    pure (outcome (fun v : task.Share × alloc.vec.Vec U8 => (v.1, bytes v.2.val)) r)).getD (.error .notApproved)
/-- **The decoder of the code** meets its specification on the inputs that a newcomer gives it. -/
def Decodes : Prop := Decoder.Good decoder
/-- **A newcomer of the code** gives what the specification gives with this decoder. -/
def Receives [Ext] (O : Party.Oracles) : Prop := ∀ me task m i link held h (b : Slice U8) fresh, TaskIs task m → Option.Rel ShareIs held h →
  newcomer.receive me task i link (heldAs held) b fresh ⦃ r =>
    match r, receive O decoder (identity me (bytes fresh.val)) m i.val (bytes link.val) h (bytes b.val) with
    | .Ok a, .ok c => ShareIs a.1 c.1 ∧ bytes a.2.val = c.2
    | .Err e, .error e' => abort e = e'
    | _, _ => False ⦄
/-- **The game on the code is the game on the specification**, for each family of calls that answers by the random tables. -/
def Played : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) wide NG N 𝒜,
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) →
  game p κ K (fun g => @code (X g) (Party.oracles κ g)) wide H E NG N 𝒜 =
    game p κ K (fun g => machine (Party.oracles κ g) H E Ends decoder) wide H E NG N 𝒜
/-- **Unforgeability of the code** with many records and resharing, for short masks and for wide ones, when each label of cSHAKE256 in hash.rs is a random
function. The premises and the bounds are those of `Gyre.Party.Many`, at SHAKE256 for the hash of FIPS 204 and at the code's ExpandA, with ML-DSA-87 for the
identity keys. `Decodes` meets the premise on the decoder. -/
def Unforgeable : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) enc₀ 𝒜 (NG N Q a F G L : ℕ),
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) →
  (Premises false p κ K decoder enc₀ 𝒜 Q a F G L → game p κ K (fun g => @code (X g) (Party.oracles κ g)) false H E NG N 𝒜 ≤
    bound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L) ∧
  (Premises true p κ K decoder enc₀ 𝒜 Q a F G L → game p κ K (fun g => @code (X g) (Party.oracles κ g)) true H E NG N 𝒜 ≤
    wideBound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L)
/-- **The same against the signer with `t₁` alone**, whose forgers ask for at most `N + n` signatures. -/
def HighBits : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) enc₀ 𝒜 wide (NG N Q a F G L n : ℕ) pre R,
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → Premises wide p κ K decoder enc₀ 𝒜 Q a F G L →
  game p κ K (fun g => @code (X g) (Party.oracles κ g)) wide H E NG N 𝒜 ≤ highBound p κ K H E Ends enc₀ 𝒜 wide NG N Q a F G L n pre R ∧
  ∀ g pk, (LowBits.reduce (.plain H E) pre R n (forger p κ K H E Ends enc₀ 𝒜 wide N L g) pk).Calls Sum.isRight (N + n)
/-- **The same down to FIPS 204 as written**, at SHAKE and the code's bounds on loops, as in `Standard`. The adversary wins with bytes that Verify_internal accepts.
One more term pays for seeds on which ExpandA passes its bound. The terms for MLWE and on ExpandA in `others` stand at the code's matrix, which is
the standard's on all other seeds (`Expands`). -/
def ToStandard : Prop := Words64 → ∀ (p : Engine.Setup) (κ : Party.Fixed) K (X : Party.Table → Ext) enc₀ (𝒜 : Attacker p) wide (NG N Q a F G n : ℕ) pre R,
  Stock κ → (∀ g, Answers (X := X g) (Party.oracles κ g)) → Premises wide p κ K decoder enc₀ (decoded 𝒜) Q a F G Mldsa.used.tries →
  let B := forger p κ K H E Ends enc₀ (decoded 𝒜) wide N Mldsa.used.tries
  onBytes p κ K (fun g => @code (X g) (Party.oracles κ g)) wide Fips204.real Mldsa.used NG N 𝒜 ≤
    ∑ g ∈ Finset.range NG, Standard.forging Fips204.real Mldsa.used pre R n false (B g) N + NG * Fips204.matrixFails Fips204.real.G Mldsa.used +
      others p κ K H E Ends enc₀ (decoded 𝒜) wide NG N Q a F G Mldsa.used.tries ∧
  ∀ g, Standard.Requests Fips204.real Mldsa.used pre R n (B g) N
end Refine.Gyre.Many
