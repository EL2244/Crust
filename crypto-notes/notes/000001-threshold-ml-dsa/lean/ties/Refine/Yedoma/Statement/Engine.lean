import Refine.Yedoma.Statement.Gates
import Rust.YedomaEngine.Models
/-! # The calls of the engine as steps

Sections 2, 10, 11 and 12 of specs/seed-engine.md, as this design calls them. Each step is the call of X on words, and returns only on
numbers under the caps. No law on X is needed to say that the code follows a step. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine (keys.Terms keys.Keys name.Salt name.Request Abort)
open _root_.seed_engine.program (Wire Public Place Tie Picks Early Check Ring Form View Dot Family Factors Parties)
open Common (Bytes)
variable [X : Engine] {σ α : Type}

/-- A call that answers, one that only changes the state, and one that only reads it. -/
def answers (fits : Prop) (f : σ → Result (α × σ)) : Does σ α := fun s => if fits then returns (f s) else none
def changes (fits : Prop) (f : σ → Result σ) : Does σ Unit := fun s => if fits then (returns (f s)).map ((), ·) else none
def reads {β : Type} (f : σ → Result β) (g : β → Option α) : Does σ α := fun s => ((returns (f s)).bind g).map (·, s)
/-- A word under a cap, and a value or a refusal. -/
def under (cap : ℕ) (k : Usize) : Option ℕ := if k.val < cap then some k.val else none
def outcome {β : Type} (g : β → α) : Outcome β → Except Abort α
  | .Ok b => .ok (g b)
  | .Err e => .error e
def form (products : List (Wire × Wire)) (linear : Option Wire) : Form := ⟨vec products, linear, none⟩
def view (x : Side Wire) : View := ⟨x.wire, signed x.start, signed x.row, signed x.step⟩
def dotOf (a b : Side Wire) (z : Sizes) : Dot := ⟨view a, view b, word z.outer, word z.rows, word z.cols, word z.inner⟩

/-! ## Programs -/
namespace Build
abbrev Makes := Does X.Program
def new (t : keys.Terms) (p : Parties) : Option X.Program := returns (X.program_new t p)
def run (t : keys.Terms) (online : U32) (fixed folds : Bool) : Option X.Program := returns (X.program_run t online fixed folds)
def turnTo (s : ℕ) : Makes Unit := changes (s < 32) (X.program_turn_to · (word s))
def follow : Makes Unit := changes True X.program_follow
def pack (on : Bool) : Makes Unit := changes True (X.program_pack · on)
def guard (U : U32) (lean : Bool) : Makes Unit := changes True (X.program_guard · U lean)
def «seal» (on : Bool) : Makes Unit := changes True (X.program_seal · on)
def output (w : Wire) : Makes Unit := changes True (X.program_output · w)
def count (w : Wire) : Makes ℕ := reads (X.program_count · w) (under lanes)
def ready (w : Wire) : Makes ℕ := reads (X.program_ready · w) (under late)
def readyPublic (p : Public) : Makes ℕ := reads (X.program_ready_public · p) (under late)
def source (family : Family) (ring : Ring) (n : ℕ) : Makes Wire := answers (n < lanes) (X.program_source · family ring (word n))
def given (ring : Ring) (n r : ℕ) : Makes Wire := answers (n < lanes ∧ r < late) (X.program_given · ring (word n) (word r) 0#u32)
def ofSet (U : U32) (n r : ℕ) : Makes Wire := answers (n < lanes ∧ r < late) (X.program_of_set · U (word n) (word r))
def givenPublic (n r : ℕ) : Makes Public := answers (n < lanes ∧ r < late) (X.program_given_public · (word n) (word r))
def xor (a b : Wire) : Makes Wire := answers True (X.program_xor · a b)
def not (a : Wire) : Makes Wire := answers True (X.program_not · a)
def and (a : Wire) (p : Public) : Makes Wire := answers True (X.program_and · a p)
def concat (l : List (Run Wire)) : Makes Wire := answers (l.length < lanes ∧ ∀ x ∈ l, x.2.1 < lanes ∧ x.2.2 < lanes)
  (X.program_concat · (slice (l.map fun x => (x.1, word x.2.1, word x.2.2))))
def zeros (n : ℕ) : Makes Wire := answers (n < lanes) (X.program_zeros · (word n))
def picks (n r : ℕ) : Makes Picks := answers (n < lanes ∧ r < late) (X.program_picks · (word n) (word r))
def pick (l : List Wire) (p : Picks) : Makes Wire := answers (l.length < lanes) (X.program_pick · (slice l) p)
def input (j : ℕ) (ring : Ring) (n r : ℕ) : Makes Wire :=
  answers (j < 32 ∧ n < lanes ∧ r < late) (X.program_input · (word j) ring (word n) (word r))
def keep (l : List (Wire × Wire)) (a : Option Wire) (U : U32) : Makes Wire :=
  answers (l.length < lanes) (X.program_keep · (form l a) U 0#usize)
def keepIn (l : List (Wire × Wire)) (a : Option Wire) (U slots : U32) : Makes (List Wire) :=
  (·.val) <$> answers (l.length < lanes) (X.program_keep_in · (form l a) U 0#usize slots)
def «open» (l : List (Wire × Wire)) (a : Option Wire) (U : U32) (r : ℕ) : Makes Public :=
  answers (l.length < lanes ∧ r < late) (X.program_open · (form l a) U (word r))
def openParts (l : List Wire) (U : U32) (r : ℕ) : Makes Public :=
  answers (l.length < lanes ∧ r < late) (X.program_open_parts · (slice l) U (word r))
def keepDot (a b : Side Wire) (z : Sizes) (U : U32) (r : ℕ) : Makes Wire :=
  answers (Bounded a b z ∧ r < late) (X.program_keep_dot · (dotOf a b z) U (word r))
def openDot (a b : Side Wire) (z : Sizes) (linear : Wire) (U : U32) (r : ℕ) : Makes Public :=
  answers (Bounded a b z ∧ r < late) (X.program_open_dot · (dotOf a b z) (some linear) U (word r))
def sum (U : U32) (n r : ℕ) : Makes (Place × Public) := answers (n < lanes ∧ r < late) (X.program_sum · U (word n) (word r))
def tie (w : Wire) : Makes Tie := answers True (X.program_tie · w)
def tieParts (l : List Wire) : Makes Tie := answers (l.length < lanes) (X.program_tie_parts · (slice l))
/-- The numbers of dealer j with the digits l and the weights 2^i, each in its own tie with the factor 1. -/
def numbers (j : ℕ) (l : List Wire) (t : Tie) : Makes Unit := changes (j < 32 ∧ l.length ≤ 32)
  (X.program_numbers · (word j) (slice (l.zipIdx.map fun x => (x.1, word32 (2 ^ x.2)))) (.Direct t 1#u32))
def finish (p : X.Program) : Option (Except Abort X.Plan) := (returns (X.program_finish p)).map (outcome id)
def named (a position : ℕ) : Makes Unit := changes (a < lanes ∧ position < 2 ^ 16) (X.program_named · (word a) (word position))
def tag (rule : U64) : Makes Unit := changes True (X.program_tag · rule)
def early (left a b : Side Wire) (z : Sizes) (linear : Wire) (r : ℕ) : Makes (Early × Public) :=
  answers (Bounded a b z ∧ Bounded left left z ∧ r < late) (X.program_early · (view left) (dotOf a b z) linear (word r))
def lateKeep (e : Early) (r : ℕ) : Makes Wire := answers (r < late) (X.program_late · e (word r))
def check (r : ℕ) : Makes Check := answers (r < late) (X.program_check · (word r))
def verdict (c : Check) : Makes ℕ := reads (X.program_verdict · c) (under late)
def grow : Makes (Except Abort X.Plan) := outcome id <$> answers True X.program_grow
end Build

/-! ## Public replies, as a party or the coordinator holds them -/
/-- Words under the cap on lanes, and residues under a modulus m. -/
def someWords (l : Slice U64) : Option (List U64) := if l.val.length < lanes then some l.val else none
def someUnder (m : ℕ) (l : Slice U32) : Option (List ℕ) := if l.val.length < lanes ∧ ∀ x ∈ l.val, x.val < m then some (nats l.val) else none
structure Replies where
  bits : Public → Option (List U64)
  residues : ℕ → Public → Option (List ℕ)
def Replies.of (bits : Public → Result (Slice U64)) (residues : Public → Result (Slice U32)) : Replies :=
  ⟨fun p => (returns (bits p)).bind someWords, fun m p => (returns (residues p)).bind (someUnder m)⟩
def replies (r : X.Run) : Replies := .of (X.run_public_bits r) (X.run_public_residues r)
def relayed (c : X.Relay) : Replies := .of (X.relay_public_bits c) (X.relay_public_residues c)

/-! ## A party's run -/
namespace Play
abbrev Plays := Does X.Run
def bytesOf (v : alloc.vec.Vec U8) : Bytes := bytes v.val
def digestOf (b : Bytes) : Digest := arr 64#usize (fix 64 b)
def start (k : keys.Keys) (s : name.Salt) (q : name.Request) (held : Bytes) (P : X.Plan) : Option (Except Abort (X.Run × Bytes)) :=
  if held.length < lanes then (returns (X.run_start k s q (slice (unbytes held)) P)).map (outcome fun a => (a.1, bytesOf a.2)) else none
def «open» (k : keys.Keys) (g : Digest) (names : List Digest) (P : X.Plan) : Option (Except Abort X.Run) :=
  if names.length < lanes then (returns (X.run_open k g (slice names) P)).map (outcome id) else none
def take (k : keys.Keys) (reply : Slice U8) : Plays (Except Abort Unit) := outcome id <$> answers True (X.run_take · k reply)
def send (k : keys.Keys) : Plays (Except Abort Bytes) := outcome bytesOf <$> answers True (X.run_send · k)
def grow (k : keys.Keys) (P : X.Plan) : Plays (Except Abort Unit) := outcome id <$> answers True (X.run_grow · k P)
def finish (reply : Slice U8) : Plays (Except Abort Digest) := outcome id <$> answers True (X.run_finish · reply)
def rid : Plays Digest := reads X.run_rid some
def done : Plays ℕ := reads X.run_done (under (2 ^ 40))
def waits : Plays Bool := reads X.run_waits_for_verdict some
def count (w : Wire) : Plays ℕ := reads (fun r => X.run_plan r >>= (X.plan_count · w)) (under lanes)
def terms : Plays keys.Terms := reads (fun r => X.run_plan r >>= X.plan_terms) some
def preparers : Plays U32 := reads (fun r => X.run_plan r >>= X.plan_parties) (some ·.preparers)
def shown : Plays Replies := fun r => some (replies r, r)
def bits (w : Wire) : Plays (List U64) := reads (X.run_bits · w) someWords
def knownBits (w : Wire) : Plays (List U64) := reads (X.run_known_bits · w) someWords
def residues (m : ℕ) (w : Wire) : Plays (List ℕ) := reads (X.run_residues · w) (someUnder m)
def knownResidues (m : ℕ) (w : Wire) : Plays (List ℕ) := reads (X.run_known_residues · w) (someUnder m)
/-- Numbers that fit words of 32 bits. -/
def Fit32 (l : List ℕ) : Prop := l.length < lanes ∧ ∀ x ∈ l, x < 2 ^ 32
def giveBits (w : Wire) (l : List U64) : Plays Unit := changes (l.length < lanes) (X.run_give_bits · w (vec l))
def giveResidues (w : Wire) (l : List ℕ) : Plays Unit := changes (Fit32 l) (X.run_give_residues · w (vec (l.map word32)))
def givePublic (p : Public) (l : List U64) : Plays Unit := changes (l.length < lanes) (X.run_give_public · p (vec l))
def givePicks (p : Picks) (l : List ℕ) : Plays Unit := changes (Fit32 l) (X.run_give_picks · p (vec (l.map word32)))
def enterBits (w : Wire) (l : List U64) : Plays Unit := changes (l.length < lanes) (X.run_enter_bits · w (vec l))
def handResidues (p : Place) (l : List ℕ) : Plays Unit := changes (Fit32 l) (X.run_hand_residues · p (vec (l.map word32)))
end Play

/-! ## The coordinator's relay -/
namespace Pass
abbrev Passes := Does X.Relay
def new (P : X.Plan) (g : Digest) : Option X.Relay := returns (X.relay_new P g)
def «open» (P : X.Plan) (g : Digest) : Option X.Relay := returns (X.relay_open P g)
/-- The replies, each under 2^60 bytes. -/
def round (m : Slice (alloc.vec.Vec U8)) : Passes (Except Abort (List Bytes)) := do
  let out ← outcome (owned ·.val) <$> answers True (X.relay_round · m)
  need (∀ l ∈ out.toOption, ∀ b ∈ l, b.length < 2 ^ 60)
  pure out
def grow (P : X.Plan) : Passes (Except Abort Unit) := outcome id <$> answers True (X.relay_grow · P)
def ended : Passes Bool := reads X.relay_ended some
def digest : Passes Digest := reads X.relay_digest some
end Pass

end Refine.Yedoma
