import MoulinUnaided.Whole.Parts.Register
import MoulinUnaided.Whole.Parts.Rules
/-! # A game over real channels, with committees split across sub-games
This module defines a game made of several copies of one base game, one copy for each
part of a split, and the condition `Kit.Ok` on its kit. A split gives each part a set
of places. It sends each key generation to at most one part, and it may send a key
generation to no part. The split `every` has 128 parts for each colour of a colouring
of committees. The parts share one stack under the public key and share the oracle
calls, and each part keeps its own state. An oracle call uses the value in the reply
when the reply holds one. Otherwise it draws a fresh sample from the distribution of
that oracle. -/
open MoulinUnaided.Whole.ProtocolLayer
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Act)
open MoulinUnaided.Engine.Shared (simulator)
open MoulinUnaided.Whole.DigestLayer (Splits)
open MoulinUnaided.Whole.DigestLayer.Lines (Many Reach)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (pulled)
open MoulinUnaided.Whole.KeyStore (Store Covered)
open MoulinUnaided.Whole.CrsLayer (upper swapping naming)
open Common (Gains Sends)
open Moulin.Proof.Box (X)
variable {G : Setup} {α : Type}

structure Split (G : Setup) where (n : ℕ) (D : Fin (n + 1) → Finset (Fin 256)) (route : ℕ → ℕ → Option (Fin (n + 1)))
def spot (G : Setup) (ρ : ℕ) : Fin 128 := (lead (G.on ρ)).elim 0 fun h => .ofNat 128 (G.point h - 1)
def every (G : Setup) (m : ℕ) (c : ℕ → Fin (m + 1)) : Split G :=
  ⟨128 * m + 127, fun x => univ.erase ((Fin.ofNat 128 x).castLE (by decide)),
    fun _ ρ => some ⟨128 * c ρ + spot G ρ, by have := (spot G ρ).2; have := (c ρ).2; omega⟩⟩

variable (s : Split G) (k : Kit G) (last : α → State G → X Bool)
/-- The type of replies in the game over the setup `G`. It is the reply type of the upper interface of the face of `G`,
and every part of the split and every oracle call use it. -/
abbrev Reply (G : Setup) := LatticeCommit.Reply (F := upper (ProtocolLayer.face G))
abbrev below (D : Finset (Fin 256)) := ProtocolLayer.game D last (Parts.rules G k.nb)
abbrev lines : DigestLayer.Lines.Many s.n (Reply G) α where
  σ x := (below k last (s.D x)).σ
  Z := (below k last ∅).Z
  V := (below k last ∅).V
  ν := (below k last ∅).ν
  init _ := ((.empty, ⟨[], [], [], []⟩, ([], CheckLayer.start ⟨(.init, []), fun _ => none, 0⟩), none, fun _ => none, false), ())
  host x := (below k last (s.D x)).host
  last x := (below k last (s.D x)).last
def ask : (z : (below k last ∅).Z) → Prog (Act (upper (ProtocolLayer.face G))) (Reply G) ((below k last ∅).V z)
  | .inl z => .ask (.move (.base (.inl (.up ⟨.ora z, trivial⟩)))) fun r => r.1.elim (sample (Moulin.Proof.Box.Ora.law z)) (pure ·.1.1)
  | .inr (.inl p) => call (Act.oracle p)
  | .inr (.inr y) => .ask (.move (.base (.inr y))) fun r => r.1.elim (sample (unif CrsLayer.Block)) pure
abbrev world : Family G s.n (Reply G) α (below k last ∅).σ :=
  ⟨stack ∅ last k.pk, lines s k last,
    fun x => let B := stack (s.D x) last k.pk; ⟨B.sealed, B.regate, B.pads, B.repad⟩, s.route, false, ask k last⟩
/-- The kit `k` is fine. For each `p`, the component `k.A p` also satisfies `Splits` on the stack built with no places,
the last step `broken`, and the key map `k.pk`. -/
def Kit.Ok : Prop := k.Fine ∧ ∀ p, Splits (k.A p) (stack ∅ broken k.pk)

end MoulinUnaided.Whole.Committees
