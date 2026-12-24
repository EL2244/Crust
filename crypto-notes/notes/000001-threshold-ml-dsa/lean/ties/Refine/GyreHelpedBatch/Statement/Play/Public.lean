import Refine.GyreHelpedBatch.Statement.Play.Game
import Refine.GyreHelped.Statement.Among
import GyreHelped.Approved.Statement
/-! # The engine's game on the code, through the public call of round 1

`Statement/Play/Game` plays round 1 by the crate's private call. Here the forger has the public call `round1_among` in its place,
and names the signers that the caller approves beside the message. Each such call counts as an approval by its holder, for its run,
its message and the holders among the named signers, whether or not the crate answers. So the claim is for a host that makes this call
only with a message and signers that it approves, on the signer of the approved key. The forger wins if a call fails, or with a
signature on a message that is not approved in the sense of `GyreHelped.Approved`: for no set of `T` holders have all honest members
approved it for that set. All other requests, the record, the ideal values and the limits are those of `Statement/Play/Game`. No claim
joins this call to the games under a random function, and `Play.Costs` is not restated for this reduction. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Public
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Query
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Approved (Word Approved)
open gyre_helped.sign.among.Signer (round1_among)
open Common.Regularity
open scoped BigOperators
variable {c : Scene} (O : Oracles) (key : Keys c)

/-- A public call of round 1: the holder, the run, the approved signers and message, and the request. -/
structure First (c : Scene) where (i : Fin c.N) (r : Run c.p) (S : Slice U32) (msg b : Bytes)
/-- A request of the game on the code other than round 1, or the public call. -/
abbrev Query (c : Scene) := {a : Ask c // ∀ i r msg b, a ≠ .round1 i r msg b} ⊕ First c
abbrev Query.Reply : Query c → Type | .inl a => a.1.Reply | .inr _ => Except Abort Bytes
abbrev Forger (c : Scene) := Prog (Query c) Query.Reply (Run c.p × Bytes × Bytes)

namespace First
variable (f : First c)
/-- The approval that the call stands for. -/
def word : Word c.p := (f.i, f.r, univ.filter fun j : Fin c.N => j.val ∈ nats f.S.val, f.msg)
/-- By the book, the request starts with the name of a held attempt of other signers. -/
def Others (k : Book c) : Prop := (Small f.msg ∧ Small f.b) ∧ ∃ z ∈ k.signers f.i f.r, ∃ (n : GyreHelped.Name) (rest : Bytes), ∃ h ∈ z.held[z.place n]?,
  f.b = n.bytes ++ rest ∧ ¬ ∀ j, j ∈ h.2.1.map Fin.val ↔ j ∈ nats f.S.val
/-- The moves and the reply: a refusal with no move, or those of round 1. -/
def shim (k : Book c) : Moves c (Except Abort Bytes × Hint c × Book c) :=
  if f.Others k then pure (.error .Message, .plain, k) else Play.shim O key (.round1 f.i f.r f.msg f.b) k
/-- The crate's public call. -/
def act [Streams] (x : Code c) : Result (Option (Except Abort Bytes) × Code c) := match x.signers f.i f.r with
  | some (pub, y) => do
    let m ← need (slice? f.msg)
    let b ← need (slice? f.b)
    let (v, y') ← round1_among y pub f.S m b
    ok (some (sent (bytes ·.val) v), { x with signers := update x.signers f.i (update (x.signers f.i) f.r (some (pub, y'))) })
  | none => ok (none, x)
/-- The call in the game, as `Play.host` answers a request. -/
def host (ω : Table c.p lock) (st : State c) : Run' c (Except Abort Bytes × State c) := do
  let g ← sample (unif F11)
  let ((v, h, book), s) ← ((f.shim O key st.book).serve (answerAt g ω) st.record).via lift
  if h matches .skip then pure (v, { st with book := book, record := s }) else do
    let O' ← ideal O key ω g (some (f.i, f.r)) h
    pure <| match some? fun y => @act c f (calls O') st.code = ok y with
      | some (some v', x) => (v', ⟨book, s, x, st.failed ∨ v'.isOk ≠ v.isOk⟩)
      | some (none, x) => (v, ⟨book, s, x, st.failed⟩)
      | none => (v, ⟨book, s, st.code, True⟩)
end First

/-- One request, with the list of approvals. -/
def host (ω : Table c.p lock) : (q : Query c) → List (Word c.p) × State c → Run' c (q.Reply × List (Word c.p) × State c)
  | .inl a, u => (fun y => (y.1, u.1, y.2)) <$> Play.host O key ω a.1 u.2
  | .inr f, u => (fun y => (y.1, f.word :: u.1, y.2)) <$> f.host O key ω u.2
/-- **The game**, as `Play.game` with *approved* in place of *signed*. -/
def game (count n : ℕ) (B : Forger c) : W.Prog Prop := do
  let ω ← sample (tables c.p lock)
  let ((r, m, sig), l, st) ← aside Raw.law (B.serve (host O key ω) ([], ⟨.empty, .empty, ⟨fun _ => none, fun _ _ => none⟩, False⟩))
  let pk := keyOf GyreHelped.expand ω st.record r
  pure (st.failed ∨ ((∃ pub, IsPublic pub (c.setting r (pk.1.1, pk.2)) ∧ ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧
      mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true) ∧ r ∈ st.record.born ∧ ¬ Approved l r m ∧
    st.record.born.length ≤ count ∧ ∀ r' ∈ st.record.born, (st.record.lanes r').length ≤ n))

/-- The reduction's answer to a request. -/
def answered : (q : Query c) → Book c → Moves c (q.Reply × Book c)
  | .inl a, k => (fun x => (x.1, x.2.2)) <$> shim O key a.1 k
  | .inr f, k => (fun x => (x.1, x.2.2)) <$> f.shim O key k
/-- **The reduction.** It runs the forger once, and decodes its signature. -/
def toModel (B : Forger c) : Adversary c.p lock := do
  let ((r, m, sig), _) ← B.serve (answered O key) Book.empty
  let (ct, z, h) := Fips204.sigDecode Fips204.ml65 sig
  pure (r, m, Fips204.toSig ct z (h.getD (.replicate _ (.replicate _ false))))
/-- A mark on the requests other than the public call. -/
def marks (o : Ask c → Bool) : Query c → Bool | .inl a => o a.1 | .inr _ => false
/-- The counts of `Play.Bounds`. -/
structure Bounds (B : Forger c) (Qc QG Qb Rk E R : ℕ) : Prop where
  coin : B.Calls (marks fun | .model ⟨.coin _, _⟩ => true | _ => false) Qc
  lock : B.Calls (marks fun | .model ⟨.oracle _, _⟩ => true | _ => false) QG
  start : B.Calls (marks fun | .start j .. => decide (j ∈ c.p.first) | _ => false) Qb
  keygen : B.Calls (marks fun | .model ⟨.keygen (.inl j) _, _⟩ => decide (j ∈ c.p.first) | _ => false) Rk
  enrol : B.Calls (marks (· matches .enrol ..)) E
  round : B.Calls (marks (· matches .round ..)) R
/-- **The game on the public call reduces to the model's game.** -/
def Carries : Prop := Wide → ∀ (c : Scene) (O : Oracles) (key : Keys c) (B : Forger c) count n,
  W.Pr (game O key count n B) ≤ W.Pr (Engine.game H GyreHelped.expand slots count n (toModel O key B)) ∧
  ∀ Qc QG Qb Rk E R, Bounds B Qc QG Qb Rk E R → Bounded (toModel O key B) (Qc + R) QG (Qb + E) Rk
/-- **Unforgeability at level 4 through the public call**, with the bound of `Play.Unforgeable`. -/
def Unforgeable : Prop := Wide → ∀ (c : Scene) (O : Oracles) (key : Keys c) (B : Forger c) (count n Qc QG Qb Rk E R L : ℕ),
  Bounds B Qc QG Qb Rk E R → 6 ≤ L →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (toModel O key B)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  W.Pr (game O key count n B) ≤ ∑ g ∈ range count, (W.euf65 true L (prep.toStock H x L (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x L (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * QG / q ^ 11) + luck c.p (Qc + R) (Qb + E) Rk
end Refine.GyreHelpedBatch.Play.Public
