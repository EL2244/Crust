import Refine.Nilas.Statement.Game
/-!
# The bounds on the code with numbers, and quantum adversaries

The small terms of `Secure` and `SecureRules` are summed at the rows of specs/nilas.md. What is left are the forgeries
of identity keys, in whatever scheme they use, and ML-DSA-65's own MSIS, MLWE and SelfTargetMSIS. A quantum adversary calls
the hashes in superposition, its other moves are classical, and the games run its classical shadow.
-/
noncomputable section
namespace Refine.Nilas.Code
open Common ShortLived
variable {Y : Setting}

abbrev Attacker (Y : Setting) := Quantum.Attacker ((Rho × Mat) × List Bytes) (Move Y) Move.Reply Output
/-- The quantum program that the reduction makes of a quantum adversary. -/
def relayed (mat : Rho × Mat → Rho → Mat) (A : Attacker Y) :
    Quantum.Attacker ((Rho × Mat) × List Bytes) (Nilas.Move Y.P Y.I) Nilas.Move.Reply (Nilas.Output Y.I) :=
  ⟨A.S, A.start, fun i => (A.tree i).serve relay (fun o _ => pure (o.read (mat i.1))) ⟨[], fun _ => none, 0, []⟩⟩
/-- **The reduction keeps a quantum adversary quantum.** The code's game answers an oracle call by that one call. Around an
adversary with `q` quantum calls in `d` layers and `h` classical calls, the reduction is an adversary of the model's game with
the same counts, so the model's claims on its own reductions apply to it. -/
def StaysQuantum : Prop := ∀ Y : Setting,
  (∀ X O, Law.Pointwise Move.isOracle (fun _ => true) 1 (host (Y := Y) X O)) ∧
  ∀ mat (A : Attacker Y) q d h, A.Caps Move.isOracle 1 q d h → (relayed mat A).Caps Nilas.Move.isOracle 1 q d h ∧
    ∀ i, Alike (toModel mat A.shadow i) ((relayed mat A).shadow i)

/-- MLWE and SelfTargetMSIS, once for each Offer. -/
def stockTerms (n U : ℕ) (B : Nilas.Adversary Y.P Y.I) : ℝ := ∑ u ∈ Finset.range U,
  (max 0 (World.rom.mlwe65 (toKey Y.row.widths (Nilas.toCore Y.P Y.I n U u B))) +
    World.rom.stmsis65 (toSis Y.row.widths (Nilas.toCore Y.P Y.I n U u B)))
/-- **The code is unforgeable, with numbers.** First against a classical adversary, for at most `2^128` calls of the oracles
in all and `2^40` Offers. Then against a quantum adversary, where `N` bounds all calls of the oracles, the game's own included. By estimate, a search among challenges puts each SelfTargetMSIS term near `d N / 2^225`, so this half is void once `U d N` nears `2^225`, as at `2^128` calls in `2^64` layers from about `2^33` Offers. `Nilas.Searched` has the case of `2^40`. -/
def SecureAtRows : Prop := ∀ (Y : Setting) (C : Calls Y) (n qS U w qI : ℕ), Y.Ok → Nilas.Bounded Y.I qI →
  (∀ (A : Adversary Y) q, Counted A q qS U w → Nilas.calls Y.P n q qS w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
    chance C.toOutside n A ≤ ENNReal.ofReal (Nilas.outside Y.P Y.I n w (toModel C.mat A) +
      1.004 * stockTerms n U (toModel C.mat A) + 1 / 2 ^ 203) + n / 2 ^ 256) ∧
  ∀ (A : Attacker Y) (q d h N : ℕ), A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
    q + h + Nilas.own Y.P n qS w qI ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
    chance C.toOutside n A.shadow ≤ ENNReal.ofReal (Nilas.outside Y.P Y.I n w (toModel C.mat A.shadow) +
      1.006 * stockTerms n U (toModel C.mat A.shadow) + N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359) + n / 2 ^ 256
end Refine.Nilas.Code
