import ExactSeeds.SlotSpecified.Statement.Met
/-! # The whole protocol on slots, on the engine as specified: the game can be won

The game is played on data that meet `Instance` of `Statement.Met` with no corrupt holder and no pages under keys, and `F` is not built from the cipher. The function under seeds is chosen for the run: under each
key and name it gives streams on which key generation passes, so it is no PRF. The hash, ExpandA, the three hashes of the set-up, the KEM and the functions
under pair keys are any. In the proof the forger makes no call under a key, and `Statement.Signs` shows a batch and a signature. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Specified (Sizes Dealing)
open SeedEngine.Setup.Setting (Serves Wire Hedging Derive)

/-- On the set-up `P`, some function under seeds lets a forger win, ordinary and strong, from each dealer and from each run on a KEM. The forger keeps to the
small counts with one input for key generation, makes at most one deal, and calls no hash of the set-up. In the proof it relays one run on a KEM. -/
def Paging.Won {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Z : Paging S) (P : SeedEngine.Setup.Setting) : Prop :=
  ∃ (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn), ∀ (H : Bytes → Out) (cap : ℕ) (strong : Bool),
    (∀ D : Dealing P, ∃ A : Attacker Z P (Dealing.Post.Ans (D := D)), Keeps A (small 1) smallUnder 0 ∧
      A.Calls (fun | .setup (.inl c) => c.deals | _ => false) 1 ∧ A.Calls (fun | .setup (.inl c) => c.hashes | _ => false) 0 ∧
      1 - 1 / 2 ^ 190 ≤ onDealer H ∅ cap strong T F D A) ∧
    ∀ (W : P.Wiring) (D : Hedging W), ∃ A : Attacker Z P (Two (Wire.Ans (W := W)) (Derive.Ans D)), Keeps A (small 1) smallUnder 0 ∧
      A.Calls (fun | .setup (.inl (.inl (.hash _))) => true | _ => false) 0 ∧ A.Calls (fun | .setup (.inl (.inr _)) => true | _ => false) 0 ∧
      1 - 1 / 2 ^ 190 - Γ.N * Γ.N * W.κ.failure - Γ.N * Γ.N / Fintype.card D.Fresh ≤ onKem H ∅ cap strong T F D A

/-- **Control: the game can be won** on the instance, by a forger with no bound on its work. In the proof it runs key generation and finds a short key. So
an honest party can store a key, with and without lever (b), with whole and with short verdicts, and in both ways to give out the key. -/
def Wins : Prop := ∀ lever brief again : Bool, ∃ Γ : Profile, Wide Γ ∧ ∀ expandA : Rho → Mat,
  ∃ (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (z : Sizes) (β : ℕ) (P : SeedEngine.Setup.Setting),
    Z.Instance expandA ∅ z β true lever brief again P ∧ ∀ h₁ h₂ h₃, Z.Won { P with hashName := h₁, hashKey := h₂, hashList := h₃ }
end ExactSeeds.SlotBatch.Joined.Specified
