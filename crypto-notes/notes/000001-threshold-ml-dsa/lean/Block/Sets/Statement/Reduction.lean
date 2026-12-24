import Block.Statement.Reduction
import Block.Sets.Statement.Core
/-! # From the scheme to the core

The reduction of `Block.Statement.Reduction`, with the lifts of each session's set. -/
noncomputable section
namespace Block.Sets
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (lines18)
attribute [local instance] lines18
variable [U : Rules]
namespace Zero
variable (bad : ℕ → Prop) (b : Prep) (B : Board rounds)
/-- A session starts at the core. In a batch the core holds each nonce less the negated padded share of `i₀`. -/
def draw (sid : ℕ) (t : Task) (N : Named) (n : Memo) : Cored ((ℕ → Fetched) × Memo) := do
  let f := deliver bad t N ⟨0, 0, 0, 0⟩ (← sample (extraLaw sid)); let i₀ := t.lead bad
  let first ← match t with
    | .batch old h _ k => do
      let A ← call (Core.Call.oracle (.expandA h.key.1))
      let x ← call (Core.Call.batch sid old k (fun j => -(f i₀).nonce (t.first i₀) j) fun j => pubDigits sid A (N.pub j))
      pure (x.getD 0 - Field.dw.of fun j => packed A (lifted sid (f i₀) (t.first i₀) j))
    | _ => (·.getD 0) <$> call (Core.Call.keying sid t.old)
  pure (f, { n with first := update n.first sid first })
/-- The rounds of an attempt up to the view `L`, each asked once and in order. In the last round the core's response takes
the place of the one that `i₀` formed on zero values. -/
def online (sid : ℕ) (t : Task) (a : Slot) (msg : Bytes) : (L : List In) → Memo → Cored (Val × Memo)
  | L, n =>
    let once (n : Memo) (ask : Cored (Option Val)) (own : Val) : Cored (Val × Memo) := (n.round (sid, a, L.length)).elim
      ((fun r => (r.getD 0 - own, { n with round := update n.round (sid, a, L.length) (some (r.getD 0 - own)) })) <$> ask)
      fun x => pure (x, n)
    match L with
    | [] => pure (0, n)
    | [_] => once n (call (Core.Call.commit sid a msg)) 0
    | x :: L' => do
      let (_, n) ← online sid t a msg L' n
      match x with
      | .W W' => once n (call (Core.Call.test sid a W')) 0
      | .v v' => once n (call (Core.Call.mask sid a v')) 0
      | .sum σ' =>
        let i₀ := t.lead bad; let me := (b.drawn sid).elim default (· i₀)
        let own := (B.sent (Place.at ⟨sid, t, (a, msg), x :: L'⟩) i₀).getD 0 .z - (me.batch.2.2 a).1.cover σ'
        once n (call (Core.Call.respond sid a σ' (reduce own - (lifted sid me (t.first i₀) a).1))) (Field.z.of own)
      | _ => pure (0, n)
/-- The core's message for the place `p`. -/
def message (p : Place) (n : Memo) : Cored (Val × Memo) := match p.attempt, p.view with
  | some (a, msg), L => if L.length ≤ 4 then online bad b B p.sid p.task a msg L n else pure (0, n)
  | none, [] => pure (update (n.first p.sid) .seed 0, n)
  | none, [.sums ..] => pure (Field.seed.of (n.first p.sid .seed), n)
  | none, _ => pure ((n.second p.sid).1, n)
/-- The true sum of the messages at a place. -/
def sum (a : rounds.At) (n : Memo) : Cored (Option Val × Memo) := match (B.look bad (.sum a)).1 with
  | some v => if Memo.Known b a then (fun r => (some (v + r.1), r.2)) <$> message bad b B a.1 n else pure (some v, n)
  | none => pure (none, n)
end Zero
open Zero

/-- The scheme on zero values, whose resources call the core. A party asks the resource what its list lacks. -/
@[reducible] def shadow (Q : Caps) : Scheme τ Core.Call Core.Call.Reply where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine
  Shared := (Prep × Memo) × Board rounds
  Ask := (scheme Q).Ask ⊕ ℕ
  Ans := Two (scheme Q).Ans fun _ => Fin 21 → Fq
  setup := pure ((), fun _ => .init, (.empty, ⟨0, 0, fun _ => none, fun _ => none⟩), .init _)
  card _ i := i
  coins := .pure ()
  step i n x _ m := do
    let ((out, notes), m) ← ((scheme Q).step i n x () m).via fun
      | .inl z => .ask (.inl (.oracle z)) .ret
      | .inr y => .ask (.inr (.inl y)) .ret
    match out with
    | some (sid, sd, l) => .ask (.inr (.inr sid)) fun d => .ret ((some (sid, sd, l + d), notes), m)
    | none => pure ((none, notes), m)
  ideal bad caller
    | .inl (.inl y), (s, B) => (fun r => (r.1, r.2, B)) <$> prepare Q bad (draw bad) Memo.toss caller y s
    | .inl (.inr (.inl (.passes a))), ((b, n), B) => if ∀ i ∈ caller, bad i then pure (False, (b, n), B) else do
      let (δ, n) ← n.checks bad b B a
      pure <| if B.leave (caller.getD 0) = some a ∧ ∃ x ∈ δ, ∀ j ∈ honest bad a.2, ∃ σ ∈ B.counted a j, σ + x = 0 then
        (True, (b, n), { B with heads := B.heads ++ [.passes a] }) else (False, (b, n), B)
    | .inl (.inr (.inl y)), (s, B) => pure <|
      if ∀ i ∈ caller, bad i then (Act.idle (τ := τ) y, s, B) else ((B.act bad (caller.getD 0) y).1, s, (B.act bad (caller.getD 0) y).2)
    | .inl (.inr (.inr (.sum a))), ((b, n), B) => (fun r => (r.1, (b, r.2), B)) <$> sum bad b B a n
    | .inl (.inr (.inr (.check a))), ((b, n), B) => (fun r => (r.1, (b, r.2), B)) <$> n.checks bad b B a
    | .inl (.inr (.inr y)), (s, B) => pure ((B.look bad y).1, s, (B.look bad y).2)
    | .inr sid, ((b, n), B) => pure (n.lack bad b sid (caller.getD 0), (b, n), B)
  verify _ _ _ _ := pure False
/-- The adversary's moves, as moves against the scheme on zero values. -/
def toShadow (Q : Caps) : (x : Move (scheme Q)) → Prog (Move (shadow Q)) Move.Reply x.Reply
  | .oracle z => call (Move.oracle (S := shadow Q) (.oracle z))
  | .step i n x => call (Move.step (S := shadow Q) i n x)
  | .corrupt i => call (Move.corrupt (S := shadow Q) i)
  | .ideal c x => call (Move.ideal (S := shadow Q) c (.inl x))
/-- The caller of the core that the reduction makes of `A`, for the corrupt parties `C`. -/
def toCore (Q : Caps) (C : Finset ℕ) (A : Adversary (scheme Q) (Forgery τ)) : Core.Adversary := fun _ =>
  (fun r => (r.1.msg, r.1.sig)) <$> (capped (shadow Q) Q).play C fun x => (A x).via (toShadow Q)

end Block.Sets
