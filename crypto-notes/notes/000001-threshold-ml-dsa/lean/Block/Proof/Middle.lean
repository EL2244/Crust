import Block.Statement.Claims
import Common.Hops.Proof.Eval
/-! # The middle game between the scheme and the core

The parties run on zero values, as in the reduction, but the resource holds the true values itself and adds the core's
message to a sum by a formula in the place. The first step of the proof moves from the scheme to this game by linearity. The
second shows that the core gives the same answers when it is asked in order. -/
noncomputable section
namespace Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

abbrev Table := (z : Oracle) → z.Answer
variable (g : Table) (bad : ℕ → Prop)
def _root_.Block.Task.gen (t : Task) : Bool := t matches .keygen _
/-- The key that a task reads. -/
def _root_.Block.Task.key : Task → Key | .reshare _ h .. | .batch _ h .. => h.key | .keygen _ => default
/-- The coin that a task holds. -/
def _root_.Block.Task.coin : Task → kit.Pub | .batch _ _ _ k => k | _ => Classical.arbitrary _
/-- The draw of a coin. -/
def toss (_ : ℕ) : Prog Oracle Oracle.Answer kit.Pub := sample (unif kit.Pub)
/-- The pick at the table `g`. -/
def pickAt (key : Key) (msg : Bytes) (w : Digits) : Option Pick := Hop.eval g (Core.pickOn call key msg w)
variable (u : Secrets) (b : Prep) (B : Board rounds)
/-- What `i₀` of the session got on zero values. -/
def lead (p : Place) : Fetched := (b.drawn p.sid).elim default (· (p.task.lead bad))
/-- The challenge for the returned `W`. -/
def challenge (p : Place) (a : Slot) (msg : Bytes) (W : Fin 768 → Fp) : Poly :=
  ((pickAt g p.task.key msg (unpack W + pubDigits (g (.expandA p.task.key.1)) ((lead bad b p).pub a))).map (·.c)).getD 0
/-- The true sum at the place `p`, less the sum on zero values. -/
def truth (p : Place) : Val :=
  let t := p.task; let x := u.keying p.sid; let y := u.batch p.sid; let A := g (.expandA t.key.1)
  let old := u.keying (t.old.getD 0); let me := lead bad b p; let first := t.first (t.lead bad)
  match p.attempt, p.view with
  | none, [] => match t with
    | .batch .. => (y.total row).first old.M (fun j => packed A (u.y p.sid j)) - Field.dw.of fun j => packed A (me.lifted first j)
    | _ => (x.total u.s).first t.gen x.wide (if t.gen then 0 else old.M)
  | none, [.sums ..] => (x.total u.s).seed
  | none, [.go, _, .seed sd, _] => (x.total u.s).opened t.gen (g (.weights (label p.sid) sd)) (g (.expandA sd.rho))
  | some (a, _), [.loaded ..] => Field.W.of (y.tries a).mw
  | some (a, msg), [.W W, .loaded D _] =>
    Field.v.of (∑ j, vCoef row (challenge g bad b p a msg W) D.1 j * (y.tries a).test row y.M.1 j)
  | some (a, msg), [.v v, .W W, .loaded D dw] =>
    Field.masked.of ((((y.total row).2.2 a).1).masked (attemptClaims row D.1 (challenge g bad b p a msg W) (W - dw a) v))
  | some (a, msg), [.sum σ, .v _, .W W, .loaded ..] =>
    let own := (B.sent p.at (t.lead bad)).getD 0 .z - (me.batch.2.2 a).1.cover σ
    Field.z.of (embed ((u.y p.sid a).1 + scale (challenge g bad b p a msg W) (modq old.wide.1) + (reduce own - (me.lifted first a).1)) +
      (((y.total row).2.2 a).1).cover σ) - Field.z.of own
  | _, _ => 0
/-- The same for the check at `p`. -/
def truthCheck (p : Place) : F :=
  let t := p.task; let x := (u.keying p.sid).total u.s
  match p.view with
  | [.seed sd, .sums D _ _] => x.seedCheck t.gen sd D
  | [.opened Xi bits t', _, _, .seed sd, .sums D _ db] => let w := g (.weights (label p.sid) sd)
    x.openedCheck t.gen w (g (.expandA sd.rho)) (Xi - shift w (if t.gen then 0 else D) db) bits t'
  | [.loaded D _] => ((u.batch p.sid).total row).check D
  | _ => 0
/-- The same for the list of receiver `j`. -/
def truthList (sid : ℕ) (sd : LateSeed) (j : ℕ) : Fin 21 → Fq :=
  (((b.named sid).bind (·.1.receivers)).elim 0 fun c => vanish Fq c bad j) •
    listing (g (.weights (label sid) sd)) (modq (u.keying sid).wide.1, fun l => (u.keying sid).wide.2 l)
def sum (a : rounds.At) : Option Val := (B.look bad (.sum a)).1.map fun v => if Memo.Known b a then v + truth g bad u b B a.1 else v
def check (a : rounds.At) : Option F := (B.check bad a).map fun v => if Memo.Known b a then v + truthCheck g u a.1 else v
/-- The draw of a session: what the parties get on zero values, and the true values. -/
def draw (sid : ℕ) (t : Task) (N : Named) (u : Secrets) : Prog Oracle Oracle.Answer ((ℕ → Fetched) × Secrets) := do
  let f := deliver bad t N ⟨0, 0, 0, 0⟩ (← sample Extra.law); let i₀ := t.lead bad
  match t with
  | .batch _ _ _ k =>
    let x ← sample (Batch.law k)
    let y (j : Slot) := (IdealSigner.Attempt.make kit.size (x.tries j).x 0 0 (-(f i₀).nonce (t.first i₀) j) (x.tries j).e).y
    pure (f, { u with batch := update u.batch sid x, y := update u.y sid y })
  | _ =>
    let x ← sample (Keying.law (if t.gen then authOf u.s <$> unif F else unif Auth))
    pure (f, { u with keying := update u.keying sid x })

@[reducible] def middle (Q : Caps) : Scheme τ Oracle Oracle.Answer where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine
  Shared := (Prep × Secrets) × Board rounds
  Ask := (scheme Q).Ask ⊕ ℕ × LateSeed
  Ans := Two (scheme Q).Ans fun _ => Fin 21 → Fq
  setup := do pure ((), fun _ => .init, (.empty, ⟨← sample Stock.key, default, default, 0⟩), .init _)
  card _ i := i
  coins := .pure ()
  step i n x _ m := do
    let ((out, notes), m) ← ((scheme Q).step i n x () m).via fun
      | .inl z => .ask (.inl z) .ret
      | .inr y => .ask (.inr (.inl y)) .ret
    match out with
    | some (sid, sd, l) => .ask (.inr (.inr (sid, sd))) fun d => .ret ((some (sid, sd, l + d), notes), m)
    | none => pure ((none, notes), m)
  ideal bad caller
    | .inl (.inl y), (s, B) => (fun r => (r.1, r.2, B)) <$> Prep.answer Q bad (draw bad) toss caller y s
    | .inl (.inr (.inl (.passes a))), ((b, u), B) => pure <|
      if ¬ (∀ i ∈ caller, bad i) ∧ B.leave (caller.getD 0) = some a ∧
          ∃ x ∈ check g bad u b B a, ∀ j ∈ honest bad a.2, ∃ σ ∈ B.counted a j, σ + x = 0 then
        (True, (b, u), { B with heads := B.heads ++ [.passes a] }) else (False, (b, u), B)
    | .inl (.inr (.inl y)), (s, B) => pure <|
      if ∀ i ∈ caller, bad i then (Act.idle (τ := τ) y, s, B) else ((B.act bad (caller.getD 0) y).1, s, (B.act bad (caller.getD 0) y).2)
    | .inl (.inr (.inr (.sum a))), ((b, u), B) => pure (sum g bad u b B a, (b, u), B)
    | .inl (.inr (.inr (.check a))), ((b, u), B) => pure (check g bad u b B a, (b, u), B)
    | .inl (.inr (.inr y)), (s, B) => pure ((B.look bad y).1, s, (B.look bad y).2)
    | .inr (sid, sd), ((b, u), B) => pure (truthList g bad u b sid sd (caller.getD 0), (b, u), B)
  verify := (scheme Q).verify
def model (Q : Caps) : Model (middle g Q) := capped _ Q
def toMiddle (Q : Caps) : (x : Move (scheme Q)) → Prog (Move (middle g Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := middle g Q) z)
  | .step i n x => call (Move.step (S := middle g Q) i n x)
  | .corrupt i => call (Move.corrupt (S := middle g Q) i)
  | .ideal c x => call (Move.ideal (S := middle g Q) c (.inl x))
/-- The chance of a forgery in the middle game at the table `g`. -/
def wins (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : ENNReal :=
  fixed g ((model g Q).game C ((model g Q).unanswered 4) fun x => (A x).via (toMiddle g Q)) True

/-- The first step: from the scheme to the middle game. -/
def First : Prop := ∀ g Q C A, fixed g ((Block.model Q).game C ((Block.model Q).unanswered 4) A) True ≤ wins g Q C A
/-- The second step: from the middle game to the core. -/
def Second : Prop := ∀ g Q C A, Q.names = 1 → wins g Q C A ≤ fixed g ((Core.game Q).play (toCore Q C A)) true
end Block.Middle
