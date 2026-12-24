import MoulinHelped.Sealed.OnBytes.ChosenMoves.Statement
/-! # The sealed game of helped Moulin on bytes with key runs, with no copy and no repeated draw

The bounds of `ChosenMoves/Statement` count a win only while each session keeps a good party. Here that condition leaves the goal. The adversary copies no process and names no period and seed twice
at one machine for one kind of run and one side of a move (Theorem A of proofs/resets-moulin-majority.md asks this over all kinds), and committees have the indices 1 to N. Then no honest party forks, but for a collision among the first 64 bytes of Hash, XOF
and PRF. The caps leave the goals too where the starts of key runs that machines take, counted at each machine, lie within them. The trust of new parties stays, so one start on a public part that nobody stored still ends the claims. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Common Common.Threshold Finset MoulinMajority
variable {G : Setup} {α : Type} {K : MoulinHelped.Kem}

/-- The draw of a start: the period with the kind of the task and the side of the party, and the seed. -/
def drawOf (task : Bytes) (period : Fin (2 ^ 64)) (seed : Dig) (joins : Option KeyInfo) : Source :=
  (period + 2 ^ 64 * (((decodeParts task).getD []).getD 1 []).headD 0 + 2 ^ 72 * joins.isSome.toNat, seed)
/-- The draws of the starts that machine i was asked for. -/
def seedsAsked (w : Log (onBytes K G)) (i : Party G) : List Source := w.events.filterMap fun
  | .step j _ (.inr (.open _ task period seed joins ..)) _ _ => if j = i then some (drawOf task period seed joins) else none
  | _ => none
/-- No process was copied, and no machine was given one draw twice. -/
def Unhit (w : Log (onBytes K G)) : Prop := (∀ i run p p' y notes, .step i run (.inr (.copy p p')) y notes ∉ w.events) ∧ ∀ i, (seedsAsked w i).Nodup
/-- The goals with no budget. -/
def forgedAll {W : Wire G} (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Capped g.log)
def exposedAll {W : Wire G} (a : Guess G) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do pure ((← found a g) ∧ Capped g.log)
/-- The machine answers with a nonce, so it takes the start. -/
def greeted (y : Said G) : Bool := y.word matches .nonce _
/-- The starts of key runs that machines took, of both kinds together, lie within both caps. -/
def Few (w : Log (onBytes K G)) : Prop := let n := w.events.countP fun | .step i run x y _ => keyStart (K := K) (.step i run x) && greeted y | _ => false
  n ≤ G.maxKeys ∧ n ≤ G.maxReshares
/-- The goals with no budget and no cap. -/
def forgedTrusted {W : Wire G} (f : Claim) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do
  pure ((← (layered W).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Fed g.log ∧ Trusted g.log)
def exposedTrusted {W : Wire G} (a : Guess G) (g : Config (layered W)) : Prog (Oracle G) (Oracle.Ans G) Prop := do pure ((← found a g) ∧ Fed g.log ∧ Trusted g.log)
variable (K)
/-- The chance of what `reach` counts, in a run whose record meets R. -/
def reachIn (R : Log (onBytes K G) → Prop) (win : Goal (layered (wire K G)) α) (A : Threshold.Adversary (onBytes K G) α) : ℝ :=
  (Model.static fun c => c.T - 1 : Model (onBytes K G)).adv (.random (Octet.law G)) G.corrupt
    (fun a g => (fun b => (b ∨ RealKem.Twice K (wire K G) (asRead g) ∨ Split g) ∧ R g.log) <$> (win a (RealKem.plain (asRead g))).via (oracle (fun _ => []) fun _ => [])) A
/-- A bound on the calls of Hash, XOF and PRF in M steps. -/
def hashed (G : Setup) (M : ℕ) : ℕ := (2 ^ 11 * G.n + 2 ^ 19) * M
/-- For each adversary with the gains v and M steps. -/
def UnhitBorne : Prop := ∀ (G : Setup) (K : MoulinHelped.Kem) (v : Gains) M, G.Ok → (∀ ρ, (G.members ρ).image G.point = Icc 1 #(G.members ρ)) →
  let e := v.collide 1 (hashed G M) (1 / 2 ^ 512)
  (∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M → reachIn K Unhit forgedAll A ≤ reach (G := G) K forged A + e ∧
    reachIn K (fun w => Unhit w ∧ Few w) forgedTrusted A ≤ reach (G := G) K forged A + e) ∧
  ∀ A, v.Bounds Threshold.Move.isOracle A → Sends Threshold.Move.isOracle A M → reachIn K Unhit exposedAll A ≤ reach (G := G) K (RealKem.exposed (wire K G)) A + e ∧
    reachIn K (fun w => Unhit w ∧ Few w) exposedTrusted A ≤ reach (G := G) K (RealKem.exposed (wire K G)) A + e
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
