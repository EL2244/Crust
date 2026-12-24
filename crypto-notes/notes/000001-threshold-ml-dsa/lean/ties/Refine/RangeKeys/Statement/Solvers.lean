import Refine.RangeKeys.Statement.Game
/-!
# The solvers in the bound are quantum programs

Each reduction in the bound of SecureRules runs after toBase and toFull. Around a quantum adversary of the code's game it is a
quantum program in the sense of Common.Hop.Reduction (Solvers). Guesses stay classical and cost the solvers no call
(Muted), the forger of an identity key asks for at most N + 5 signatures for each request to a party or an identity key (Signs), and SecureQuantum is the bound
at such an adversary.

Calls are counted. Work, draws and memory are not, and these costs stand beside those that RangeKeys.Statement.Quantum names.
- *Draws.* After alone holds of a program that draws its output from any law, so the claim rests on the programs that it
  names. Two of their draws are hard as written. Full.Own.bits is a uniform string of 270,336 bytes that gives a shown
  vector, and Serves gives a fast draw for the bytes that the sampler reads, without the opening. ShortLived.copied in toKey
  draws from exact continuous Gaussians on up to 1,536 L coordinates (2^20.6 at L = 1,024). Cost.oneSigner prices a finite form of it for
  one signer, Cost.rangeSeeds carries that price to the model's game with seeds, and no claim carries it to the game on the code.
- *Memory.* The routines read three tables in superposition. The premise on data bounds the set points of H by L. It does not
  bound the seeds shown and the lots shown. As the reductions are written, these gain one entry at most for each lot of a
  session that runs, which no claim states. An entry for the seed of a spare lot holds 270,336 bytes, so a session needs up
  to 2^30.7 bytes with quantum access at 100 parties and 63 spares, and 2^36 at the largest shape. A solver keeps this for each
  session that runs.
-/
noncomputable section
namespace Refine.RangeKeys.Code
open Common ShortLived Bridge
open _root_.RangeKeys _root_.RangeKeys.Lists
variable {Y : Setting} {Q Z I' α' T : Type} {R : Q → Type} {V : Z → Type}

/-- The reduction F of the first game, run after toBase and toFull. The oracles below F are those that o' marks. F answers a
call of a hash by the routine ans, on data that meet fits and with at most k calls. It makes at most n calls for each other
move of the first game, and c is the factor on quantum calls in the usual model. One move on the code makes at most f + 3
calls of the hashes, each at k calls below, and sends at most N + 5 requests. After toBase a request costs 2 n calls
(Full.SolvesAfter), and the composition of layers charges one request more, which gives (N + 6) 2 n. -/
def After (E' : Fin Y.G.D ↪ Party Y.G) (E : Fin Y.G.f ↪ Party Y.G) (o' : Q → Bool)
    (F : _root_.RangeKeys.Adversary Y.G → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : _root_.RangeKeys.Move Y.G) → Prog (Q ⊕ Z) (Two R V) x.Reply) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → Unit × Full.Shown Y.G (eight Y.sam) × T),
    Hop.Reduction ⟨σ, _, _, ν, first, host, last⟩ Move.isPoint o' (fun A : Adversary Y => F (Full.toBase E (toFull E' A))) data
      (fun t => fits t.2.2) (fun t x => (passOn t.1 x).via (Hop.readsBoth (Full.after ans) t.2)) ((Bits × Op) :: Solver.kinds Y.G) k
      ((Y.f + 3) * k + (Y.n + 6) * (2 * n)) c
open Solver in
/-- **Each reduction in the bound is a quantum program** around a quantum adversary of the code's game, on 64-bit words. The
cuts change nothing. -/
def Solvers : Prop := ∀ (Y : Setting) E' (E : Fin Y.G.f ↪ Party Y.G), Y.Ok → (∀ j ∈ Y.C, j ∈ Set.range E) → ∀ (W : Widths) (m : ℕ),
  (∀ (A : Adversary Y) u n, Sends A u n m → let B := Full.toBase E (toFull E' A)
    Solver.cut m B = B ∧ ∀ j, ShortLived.cut m (toRank E B j) = toRank E B j) ∧
  (∀ i : Party Y.G, After E' E Sum.isLeft (_root_.RangeKeys.toEuf · i) (fun _ => True)
    (passing fun x => call (Sum.inl (Sum.inl x))) 1 (perMove Y.G 0) 1) ∧
  After E' E (fun _ : Bytes => true) (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True) (passing fun x => call (Sum.inl x))
    1 (perMove Y.G 0 + 7 * m) 1 ∧
  ∀ j, After E' E (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ Y.G.L) reading 2 (perMove Y.G 0 + 2 * (Y.G.L + 7 * m + 2)) 3 ∧
    After E' E (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ Y.G.L) reading 2 (perMove Y.G 0 + 2 * (Y.G.L + 3 * m + 2)) 3

/-- The same tree, with each classical guess answered by none in its place, as toFull answers it. -/
def mute {S : Quantum.Regs} {α : Type} : Quantum.Tree S (Move Y) Move.Reply α → Quantum.Tree S (Move Y) Move.Reply α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => mute (k b)
  | .ask (.guess _) k => mute (k none)
  | .ask x k => .ask x fun r => mute (k r)
  | .act m op k => .act m op fun o => mute (k o)
  | .layer l f k => .layer l f (mute k)
abbrev Attacker (Y : Setting) := Quantum.Attacker ((Rho × Mat) × (Fin Y.n → Bytes)) (Move Y) Move.Reply Output
/-- **Guesses cost the solvers nothing.** Hop.Reduction charges each message of the adversary, and a guess is one. The muted
adversary has the same counts, in the usual model too, gives the same player of the full game, and sends the n requests of SecureRules alone. -/
def Muted : Prop := ∀ (Y : Setting) E' (A : Attacker Y) q d h n, A.Caps Move.isPoint 1 q d h →
  (∀ i, (A.shadow i).Calls Move.isSent n) → let A' : Attacker Y := ⟨A.S, A.start, fun i => mute (A.tree i)⟩
  A'.Caps Move.isPoint 1 q d h ∧ toFull E' A'.shadow = toFull E' A.shadow ∧ Common.Sends Move.isPoint A'.shadow n ∧
    ∀ enc, A.Usual Move.isPoint enc q d h → A'.Usual Move.isPoint enc q d h
/-- **Calls of the signing oracle.** For n requests to parties and identity keys the forger of an identity key asks for at most (N + 5) n signatures. -/
def Signs : Prop := ∀ (Y : Setting) E' (E : Fin Y.G.f ↪ Party Y.G) (A : Adversary Y) u n m, Sends A u n m → ∀ i pk,
  Law.Calls Sum.isRight (_root_.RangeKeys.toEuf (Full.toBase E (toFull E' A)) i pk) ((Y.n + 5) * n)
/-- **The bound of SecureRules at a quantum adversary** with k quantum calls of the tables in d layers and h classical ones,
on 64-bit words. It has no numbers, and no claim bounds the chance of a failed link. -/
def SecureQuantum : Prop := ∀ (Y : Setting) E' (A : Attacker Y) (E : Fin Y.G.f ↪ Party Y.G) W eS μ u n m k d h, Y.Ok →
  (∀ j ∈ Y.C, j ∈ Set.range E) → Y.G.signer.Fit W eS μ → Sends A.shadow u n m → A.Caps Move.isPoint 1 k d h →
  let B := Full.toBase E (toFull E' A.shadow); let v := (Rules.quantum k d h).under id ((Y.f + 3) * n)
  let c := Y.G.extra 0 ((Y.n + 5) * n) m
  chance A.shadow (·.1) ≤ chance A.shadow (¬ ·.2) + ENNReal.ofReal (liftFew v 0 0 (outer B m + liftFew v c
    (v.collide 2 c (1 / 2 ^ 512) + v.factor 1 c (2 ^ 512))
    (u * v.set 2 (4 * Y.G.L + 8 * m + 4 + c) Y.G.L (Y.G.L * μ) + latticeFew E B u W eS)))

end Refine.RangeKeys.Code
