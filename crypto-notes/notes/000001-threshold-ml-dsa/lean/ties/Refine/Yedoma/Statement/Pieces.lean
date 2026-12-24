import Refine.Yedoma.Statement.Builder
import Rust.YedomaEngine.Funs.Layout
/-! # Vectors that open in pieces, and public numbers

Batches and key generation open residues in pieces, each from a panel in turn, and read numbers from opened digits. -/
noncomputable section
namespace Refine.Yedoma.Pieces
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (bit)
open Common (q)
variable [X : Engine]
open Builder (Makes on)

/-- The last round after which one of these vectors stands. -/
def latest (l : List Public) : Makes ℕ := l.foldlM (fun r p => max r <$> on (Build.readyPublic p)) 0
/-- The lanes of piece k among parts. -/
def size (count parts k : ℕ) : ℕ := count * (k + 1) / parts - count * k / parts
/-- Forms that the parties give after round r. Panel k of this size opens piece k. -/
def pieces (parts members count r : ℕ) : Makes (List (Wire × Public)) := do
  let U := (← get).preparers
  need (parts ≤ 32 ∧ members ≤ 32 ∧ count < lanes ∧ 0 < card U)
  (List.range parts).mapM fun k => do
    let w ← on (Build.given .Residue (size count parts k) r)
    pure (w, ← on (Build.open [] (some w) (panel U k members) 0))
/-- Gives the forms, piece by piece. -/
def give (l : List (Wire × Public)) (form : List ℕ) : Play.Plays Unit := do
  let _ ← l.foldlM (init := 0) fun a x => do
    let n ← Play.count x.1
    need (a + n ≤ form.length)
    Play.giveResidues x.1 ((form.drop a).take n)
    pure (a + n)
/-- The replies, end to end. -/
def opened (y : Replies) (l : List (Wire × Public)) : Option (List ℕ) :=
  if l.length ≤ 32 then List.flatten <$> l.mapM fun x => y.residues q x.2 else none
/-- The number with these public digits in a lane. -/
def number (y : Replies) (digits : List Public) (lane : ℕ) : Option ℕ :=
  if digits.length ≤ 32 then Nat.ofDigits 2 <$> digits.mapM fun p =>
    (y.bits p).bind fun l => if lane / 64 < l.length then some (bit l lane).toNat else none else none

/-- **The code follows these steps.** -/
def PiecesFollow : Prop := SeedEngine.Words64 → ∀ [X : Engine],
  (∀ (c : gates.Builder) (l : Slice Public), Tells (layout.latest c l) (latest l.val (.of c)) fun k x => k.val = x.1 ∧ x.1 < late ∧ x.2 = .of c) ∧
  (∀ (c : gates.Builder) (parts members count r : Usize),
    Follows (layout.pieces c parts members count r) (pieces parts.val members.val count.val r.val (.of c)) Lists IsBuilder) ∧
  (∀ (r : X.Run) (l : Slice (Wire × Public)),
    (∀ form : Slice U32, Moves (layout.give_pieces r l form) (give l.val (nats form.val) r) Eq) ∧
    Tells (layout.opened r l) (opened (replies r) l.val) fun v x => nats v.val = x ∧ (∀ a ∈ x, a < q) ∧ x.length < 2 ^ 29) ∧
  ∀ (S : Type) (I : sign.Shown S) (s : S) (digits : Slice Public) (lane : Usize),
    Tells (layout.number I s digits lane) (number (.of (I.bits s) (I.residues s)) digits.val lane.val) fun k x =>
      k.val = x ∧ x < 2 ^ digits.val.length

/-- The pieces hold count lanes in order. Each form is given after round r and opens in the next round. -/
def Cover (n : Net) (count r : ℕ) (l : List (Wire × Public)) : Prop := count < lanes ∧ l.length ≤ 32 ∧ 0 < l.length ∧
  ∀ k (h : k < l.length), let c := size count l.length k
    (∃ o, n.node l[k].1 = some ⟨.Residue, c, r, .given, .free, 0#u32, o⟩) ∧
      n.shown l[k].2 = some ⟨.Residue, c, r + 1, true, .form [] (some l[k].1)⟩

/-- **Under the laws on calls that add to a program and on a run that has begun, these steps return.** -/
def PiecesReturn : Prop := ∀ [Engine] (E : Sight) V, Builds E → Serves E →
  (∀ (u : Built) l, (∀ p ∈ l, ∃ x ∈ u.net.shown p, x.ready ≤ u.net.last) → (reading E V).Gives 0 u (latest l) fun r u' =>
    u' = u ∧ r ≤ u.net.last ∧ (∀ p ∈ l, ∀ x ∈ u.net.shown p, x.ready ≤ r) ∧ (l ≠ [] → ∃ p ∈ l, ∃ x ∈ u.net.shown p, x.ready = r)) ∧
  (∀ (u : Built) parts members count r, 0 < parts → parts ≤ 32 → members ≤ 32 → count < lanes → r ≤ 8 * u.net.calls + 4 →
    (reading E V).Gives (133 * parts + 3 * count) u (pieces parts members count r) fun l u' =>
      l.length = parts ∧ Cover u'.net count r l ∧ r + 1 ≤ u'.net.last) ∧
  (∀ x count r l form, Cover x.net count r l → x.Until r → form.length = count → (∀ a ∈ form, a < q) →
    E.Plays x (give l form) fun _ r => E.Runs r x) ∧
  ∀ bits residues n done, let y := Replies.of bits residues; y.Stand n done →
    (∀ count r l, Cover n count r l → r + 1 ≤ done → ∃ v ∈ opened y l, v.length = count ∧ ∀ a ∈ v, a < q) ∧
    ∀ digits lane, digits.length ≤ 32 → (∀ p ∈ digits, ∃ x ∈ n.shown p, x.ring = .Bit ∧ x.reply ∧ x.ready ≤ done ∧ lane < x.count ∧
      x.count < lanes) → ∃ k ∈ number y digits lane, k < 2 ^ digits.length

end Refine.Yedoma.Pieces
