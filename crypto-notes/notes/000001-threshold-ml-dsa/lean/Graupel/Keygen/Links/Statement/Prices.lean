import Graupel.Keygen.Links.Statement.Own
/-! # What the keys of pairs cost, and the calls of the solvers, in the games of Made and of Own

Each solver against IND-CCA draws all capsules first and runs all sessions. One of the three terms for the PRF is for stored keys of
the exchange, which these games never read. Read key by key, a search with 2 ^ 180 steps on keys of 32 bytes gives the PRF part
2 ^ (-36.4) at 2 ^ 38 capsules, where proofs/graupel-keygen.md keeps five terms under many keys. No claim prices the terms under keys of coins or the
collisions. None counts work, the engine's solvers, the three solvers of coinTerms in OnKem or the solvers of OnKeys. -/
noncomputable section
namespace Graupel.Keygen.Links.OnKem
open Classical Finset Function Common Common.Channels Whole MoulinUnaided

abbrev Always (p : ∀ T N C R (J : Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) Q (_ : EngineWire.Limits) (_ : ℕ)
    (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin N)
    (_ : K₀ → Written.Input (format J) κ → Key) (_ : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (format J) κ) Key)), Prop) : Prop :=
  ∀ T N C R J loads E F Q L n K₀ κ σ [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G A, p T N C R J loads E F Q L n K₀ κ σ party G A
/-- **The terms for the KEM and the PRF under keys of pairs are at most σ.n (ε + 3 ε')** for σ.n capsules, if each host is an honest party
of its own, each solver against IND-CCA gains ε at most, and each solver against G or the PRF under one key gains ε' at most. -/
def Priced : Prop := Always fun T N C R J _ _ _ _ L n _ κ σ _ _ _ party G A => Injective party →
  (∀ u, party u ∉ (Program.setup T N C R).C) → ∀ ε ε', ∀ D ∈ [reading L n A, Own.reading L n A], let E := Env.random Outer.dist
  (∀ a, κ.kem.cca E (toCca (half party G) (Crossed.network party J.prf J.flat D) a) ≤ ε) →
  Written.Random (format J) party G J.prf J.flat D E ε' → Crossed.terms party (half party G) J.prf J.flat D E ≤ σ.n * (ε + 3 * ε')
/-- **The solvers are counted**, for caps as in Bounded that hold on all paths, and d capsules that each host decapsulates. The last line
gives the counts that Derives asks, so it also counts the four solvers of rootTerms in Own. -/
def Solvers : Prop := Always fun _ _ _ _ J _ _ _ Q L n _ _ _ _ _ _ party G A => ∀ qH q₂ M m d,
  let Cap (c) (b) (k) := ∀ y, (A y).Calls (Sum.elim (Program.wireMark (among' c ∘ .inl) b) fun _ => false) k
  Cap isOracle false qH → Cap isHash false q₂ → Cap isMessage true M →
  (∀ y, (A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m) →
  (∀ y j, (A y).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d) → let k := qH + q₂ + 8960 * M + 4 * Q
  (∀ D ∈ [reading L n A, Own.reading L n A],
    Crossed.Counted party (half party G) J.prf J.flat D (.random Outer.dist) (k + M) (384 * M + 1280 * m) d) ∧
  Law.Calls Sum.isLeft (Own.real L n party G A) k ∧ Law.Calls Sum.isRight (Own.real L n party G A) M
/-- At 2 ^ 38 capsules, failures below 2 ^ (-174) and secrets of chance 2 ^ (-240) the faults of the KEM cost 2 ^ (-134), where the terms of
proofs/graupel-keygen.md give 2 ^ (-136.8). At 2 ^ 64 messages and moves the guesses in rounds 0 to 22, with those of Own, cost 2 ^ (-149) for 2 ^ 180 calls of
G and
2 ^ (-131) for 2 ^ 180 blocks of 544 calls, and the later guesses cost 2 ^ (-150) for each session. The last line is the search above. -/
def Figures : Prop := Always fun _ _ _ _ J _ _ _ _ _ _ _ κ σ _ _ _ _ _ _ => ∀ m q M : ℕ, m ≤ 2 ^ 64 → q ≤ 2 ^ 180 → M ≤ 2 ^ 64 →
  (σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) → Crossed.faults κ σ ≤ 1 / 2 ^ 134) ∧
  EngineWire.guesses J.engine m q + 768 * m / 2 ^ 256 ≤ 1 / 2 ^ 149 ∧ EngineWire.guesses J.engine m (544 * q) + 768 * m / 2 ^ 256 ≤ 1 / 2 ^ 131 ∧
  guesses (q + 256 * M) M ≤ 1 / 2 ^ 150 ∧ (2 ^ 38 * (3 * (2 ^ 180 / 2 ^ 256)) : ℝ) ≤ 1 / 2 ^ 36
end Graupel.Keygen.Links.OnKem
