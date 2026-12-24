import MoulinTables.Statement.Engine.Digested
import MoulinTables.Statement.Two.Engine.Digested
import SeedEngine.Setup.Statement.Honest

/-! # The terms of the set-up: the calls of their solvers, and the rest in numbers

`Build.terms` holds one term for each solver against the KEM or a PRF, the chances of the finders of collisions, and terms with no solver. Each solver and finder runs the
whole game once, with a function `F` that it draws itself. This file counts the calls of a solver to its challenge, and gives a figure for the terms with no solver. Running
time is not counted, and neither are calls of oracles that a solver answers itself. `F` can be read entry by entry, which no claim states. Solvers on a KEM first make one
encapsulation for each run and honest party. One call gives the whole answer under a label, of any length. No claim counts these calls for the game with exact noise.

**The work of the solvers,** as a remark. They run the honest engine, where each Join, reply and Verdict reads all seeds of a holder anew, 735,471 at 17 of 25. At `2^99` steps this is over `2^138` pages of 1,088 bytes
with `2^20` pages under a seed (`Witness/Engine/Sampled`), and over `2^150` at the cap of `2^32` pages. A search for keys of 256 bits gives `2^-59` on the `2^69` terms of one kind at work `2^128`, but over `2^-49` and `2^-37`
at the work of these solvers. One set-up of 25 runs has up to 1,250 terms of both kinds, and the three figures are then about `2^-118`, `2^-107` and `2^-95`. The count `t` of messages to runs has no cap in any
figure. `Witness/Engine/Remarks` checks the arithmetic. -/
noncomputable section
namespace MoulinTables
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified
open Setup.Setting (Look reorder unhedged wiredTerms client dealt Slot)
namespace Opened
namespace Origin
variable {P : Setup.Setting}
/-- The messages to runs on a KEM. -/
def sends : (O : Origin P) → O.Post → Bool
  | kem .., .inl .keys | kem .., .inl (.hash _) | kem .., .inr _ | dealer _, _ => false
  | kem .., _ => true
/-- The terms of solvers and finders, for `d` deals. -/
def solvers : (O : Origin P) → Prog (O.Post ⊕ P.Look) (Two O.Ans Look.Ans) Prop → ℕ → ℝ
  | kem _ D, A, _ => wiredTerms (unhedged D (A.via (reorder D)))
  | dealer D, A, d => dealtTerms D A d
/-- The calls of the solvers, for `t` messages to runs, `r` reads of pair keys and at most `σ` keys of sets at a party. On a KEM a solver against it asks for one decapsulation for each
message and peer, a solver against the PRF makes the calls of its messages and reads, and the finders run an environment with these counts. From a dealer a solver for the key of a
deal makes one call for each pair of parties, equal ones included, and each name of a set, and a solver for a pair key one for each read. -/
def Counted : (O : Origin P) → Prog (O.Post ⊕ P.Look) (Two O.Ans Look.Ans) Prop → ℕ → ℕ → ℕ → Prop
  | kem W D, A, t, r, σ => let A' := unhedged D (A.via (reorder D)); let B := Setup.Setting.inner A'; let N := Fintype.card P.H
    (∀ x w, (GyreHelped.Links.Kem.opener Slot.host (client A') x w).Calls Sum.isRight (t * N)) ∧
    (∀ n out, (Setup.solver W.F n (Setup.Setting.game out B)).Calls Sum.isRight (t * (σ + N * σ + N) + r)) ∧
    B.Calls Setup.Setting.Call.isStep t ∧ B.Calls Setup.Setting.Call.isRead r
  | dealer D, A, _, r, _ => (∀ n, (Setup.solver (Y := fun _ => P.K) D.derive n (masters D A)).Calls Sum.isRight (Fintype.card (Dealt P))) ∧
    ∀ n, (Setup.solver D.F n (dealt Dealing.Post.opens (dealtSimulator D) id A)).Calls Sum.isRight r
/-- Fresh strings of 64 bytes, at most `2^128` calls of the hash for pair keys, and `2^128` of the hashes for salts and coins together, or of the dealer's two hashes together. On a KEM, failures have a rate of at most `2^-174`. A dealer deals at most `2^64` times. -/
def Sized : Origin P → ℕ → ℕ → Prop
  | kem W D, d, e => Fintype.card D.Fresh = 2 ^ 512 ∧ W.κ.failure ≤ 1 / 2 ^ 174 ∧ d ≤ 2 ^ 128 ∧ e ≤ 2 ^ 128
  | dealer D, d, e => Fintype.card D.Fresh = 2 ^ 512 ∧ d ≤ 2 ^ 64 ∧ e ≤ 2 ^ 128
/-- The figure for the terms with no solver. -/
def rest : Origin P → ℝ | kem .. => 1 / 2 ^ 124 + Fintype.card P.Id / 2 ^ 169 | dealer _ => 1 / 2 ^ 319
end Origin
namespace Build
variable {G : Setting} [G.Chosen] (V : Build G)
/-- The messages to runs, and the looks that read a pair key. -/
def sends : V.Call → Bool | .inl (.inl (.inl c)) => V.O.sends c | _ => false
@[inherit_doc sends] def looks : V.Call → Bool | .inl (.inl (.inr (.read ..))) => true | _ => false
/-- No party holds more than `σ` keys of sets. -/
def Holds (σ : ℕ) : Prop := ∀ τ j, #{U | j ∈ V.P.members τ U} ≤ σ
/-- The calls of the solvers at each `F`, for `m` steps that read, calls for time among them, `t` messages to runs and `q` looks that read. A step makes at most `n (n + 1)^2 / 2` reads among `n` holders, which is
8,450 at 25. -/
def Solved (X : G.Profile) (A : V.Game Prop) (m t q σ : ℕ) : Prop :=
  ∀ f, V.O.Counted (above V.T X V.I f (A.at f)) t (m * (Fintype.card (Sym2 G.H) * (Fintype.card G.H + 1)) + q) σ
end Build

/-- **The calls of the solvers in the terms of the set-up.** -/
def SolverCalls : Prop := ∀ (G : Setting) [G.Chosen] (V : Build G) (X : G.Profile) (A : V.Game Prop) (m t q σ : ℕ), V.Holds σ →
  A.Calls (Sum.elim (Top.mark Streaming.Act.reads) fun _ => false) m → A.Calls V.sends t → A.Calls V.looks q → V.Solved X A m t q σ
/-- **The other terms in numbers.** Take keys of 32 bytes, names of 64, at most `2^64` runs, 32 parties and the sizes of `Origin.Sized`. Beside the terms of solvers and finders, the set-up on a KEM adds at most
`2^-124` and `2^-169` for each run, and the dealer at most `2^-319`. A run is one party's part of a set-up and counts used or not, so failures give `2^-105` at the cap. Up to two terms of solvers for each run and
party, one for each deal, and three finders get no figure and may lead (see the head of this file, and `Setup.Figures`). -/
def SetupFigures : Prop := ∀ (G : Setting) [G.Chosen] (V : Build G) (X : G.Profile) (A : V.Game Prop) (d e : ℕ), Fintype.card V.P.K = 2 ^ 256 →
  Fintype.card V.P.Dg = 2 ^ 512 → Fintype.card V.P.Id ≤ 2 ^ 64 → Fintype.card V.P.H ≤ 32 → V.O.Sized d e →
  V.terms X A d e ≤ overF V.S V.P (fun f => V.O.solvers (above V.T X V.I f (A.at f)) d) + V.O.rest
end Opened
open Opened KeyOnly

/-- **The calls of these solvers in three rounds.** Honest code sends no message of the set-up, so the adversary's own moves count. -/
def Run.SolversOnKeys : Prop := ∀ (p : Profile) (F : Run.Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C')) (N : ℕ)
  (ν : Shares → PMF Pair) (P : KeyShown → Run.Frame.KeyedPlayer V (Bytes × Sig)) (c : Tally) (t q σ : ℕ), V.Holds σ → (∀ w, Run.Frame.KeyedCalls (P w) c) →
  (∀ w, (P w).Calls (fun | .inr ⟨.engine z, _⟩ => V.sends z.call | _ => false) t) → (∀ w, (P w).Calls (fun | .inr ⟨.engine z, _⟩ => V.looks z.call | _ => false) q) →
  V.Solved X.profile (Run.Frame.onKeysShown N ν P) c.steps t q σ
/-- **The same in two rounds.** -/
def Two.Run.SolversOnKeys : Prop := ∀ (p : Two.Profile) (F : Two.Run.Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C'))
  (N : ℕ) (ν : Shares → PMF Pair) (P : KeyShown → Two.Run.Frame.KeyedPlayer V (Bytes × Sig)) (c : Tally) (t q σ : ℕ), V.Holds σ →
  (∀ w, Two.Run.Frame.KeyedCalls (P w) c) → (∀ w, (P w).Calls (fun | .inr ⟨.engine z, _⟩ => V.sends z.call | _ => false) t) →
  (∀ w, (P w).Calls (fun | .inr ⟨.engine z, _⟩ => V.looks z.call | _ => false) q) → V.Solved X.profile (Two.Run.Frame.onKeysShown N ν P) c.steps t q σ
/-- **The same on layer keys and on digests,** in three rounds, with `p.N^2` more steps for the reads of layer keys. -/
def Run.SolversAfter : Prop := ∀ (p : Profile) (F : Run.Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C'))
  (L : Run.Frame.Layers V) (N : ℕ) (c : Tally) (k t q σ : ℕ), V.Holds σ →
  let Few (P : L.Player (Bytes × Sig)) : Prop :=
    P.Calls (fun | .inr ⟨.engine (.inl z), _⟩ => V.sends z.call | _ => false) t ∧ P.Calls (fun | .inr ⟨.engine (.inl z), _⟩ => V.looks z.call | _ => false) q
  (∀ P : KeyShown → L.Player (Bytes × Sig), (∀ w, L.Calls (P w) c k ∧ Few (P w)) → V.Solved X.profile (L.play N P) (c.steps + p.N ^ 2) t q σ) ∧
  ∀ (G : Run.Frame.Digests L) (r : ℕ) (P : KeyShown → G.Player (Bytes × Sig)), (∀ w, G.Calls (P w) c k r ∧ Few (G.plain (P w))) →
    V.Solved X.profile (G.play N P) (c.steps + p.N ^ 2) t q σ
/-- **The same in two rounds.** -/
def Two.Run.SolversAfter : Prop := ∀ (p : Two.Profile) (F : Two.Run.Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (V : Build (F.setting C C'))
  (L : Two.Run.Frame.Layers V) (N : ℕ) (c : Tally) (k t q σ : ℕ), V.Holds σ →
  let Few (P : L.Player (Bytes × Sig)) : Prop :=
    P.Calls (fun | .inr ⟨.engine (.inl z), _⟩ => V.sends z.call | _ => false) t ∧ P.Calls (fun | .inr ⟨.engine (.inl z), _⟩ => V.looks z.call | _ => false) q
  (∀ P : KeyShown → L.Player (Bytes × Sig), (∀ w, L.Calls (P w) c k ∧ Few (P w)) → V.Solved X.profile (L.play N P) (c.steps + p.N ^ 2) t q σ) ∧
  ∀ (G : Two.Run.Frame.Digests L) (r : ℕ) (P : KeyShown → G.Player (Bytes × Sig)), (∀ w, G.Calls (P w) c k r ∧ Few (G.plain (P w))) →
    V.Solved X.profile (G.play N P) (c.steps + p.N ^ 2) t q σ

end MoulinTables
