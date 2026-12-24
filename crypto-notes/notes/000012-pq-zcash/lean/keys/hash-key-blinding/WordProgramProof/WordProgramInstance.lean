import WordProgramProof.VerifierText
import WordProgramProof.CommitmentFront
import TowerProofs.NlSafe
/-! The instance of the word-program proof. -/
open Finset Classical
namespace TowerProofs.SlotPrograms
open ReferenceVerifier GeneratorTree
open FamilyFormats (Cell0)
variable (π : FamilyFormats.Par) (s : Sh) (P : Prog)
/-- x = the 12 public lanes s, c, c' -/
noncomputable def F0 (x : ℕ → W) : Fr Q (List Q) (Cell0 π) :=
  ⟨P, fun n => x (4 + n), s.w, s.m, s.t + 1, s.LR, fun l => Q.of (2 ^ l), tHi, [4, 5, 6, 0, 1, 2, 3].map tQ, dK, fun g => (cA π).rd (g + s.x) (· 0), (cA π).rd (3 + s.x) fun w i => w (if i.1 < 6 then i else 13 - i)⟩
noncomputable def C0 (x : ℕ → W) : PC Q (Fin 7 → Q) (List Q) (Cell0 π) (List TowerField.K) :=
  { n := s.t * 2 ^ s.d, w := s.w + 2, k := s.K0, r := s.r, As := s.As, t := s.t, pt y := om cbQ y, B := XP, key c := ∀ i < 4, c.getD i 0 = x i, dK
    dU c i := ∑ k ∈ range 4, Q.apl ((SM.getD (4 * k + i % 4) #[]).getD · 0) (dK ((c.take 20).map KeccakPrograms.e) (2 + i / 4 * 4 + k)) 128
    seed c j := ((cS π).wd ((cS π).cw c) (2 * j), (cS π).wd ((cS π).cw c) (2 * j + 1)), qch := (cA π).rd s.gq fun w i => w (1 + i)
    ps w j := finProdFinEquiv (j, ⟨Nat.ofBits fun b : Fin s.d => (w (.ofNat 7 (j / 8))).bit (16 * (j % 8) + b), Nat.ofBits_lt_two_pow _⟩) }
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell)
def CT.v (c : CT) : Co Q := ⟨C.dl c.ta, C.dl c.rho, C.dl c.s, C.dl c.r, C.dl c.sg, C.dl c.u, C.D c.ab, C.D c.bb, C.D c.th, C.D c.be⟩
def CT.Len (c : CT) : Prop := c.rho.length = 9 ∧ c.s.length = 6 ∧ c.r.length = 7 ∧ c.sg.length = 7 ∧ c.u.length = s.LR
/-- values of the public part -/
def V1 : Prop := ∀ x (rho z u : LV) th, rho.length = 9 → z.length = 6 → (∀ n < 8, C.D (g u n) = KeccakPrograms.e (x (4 + n))) →
  C.D (P.pubT (P.kT (gT z th)) (eT rho 0) u) = P.pubK (eqT (C.dl rho)) ((F0 π s P x).gW (C.dl z) (C.D th)) (F0 π s P x).u
/-- value of the output step -/
def V2 : Prop := ∀ x (c : CT) v n (Y : Array Tm), c.Len s → let a := (F0 π s P x).out (c.v C) (C.D v) fun i => C.D (NL.ms n i)
  C.D (P.finT s c (P.kT (gT c.s c.th)) (eT c.rho 0) (Prog.rwT s c) v n Y) = a.2.2 + dot s.K0 a.2.1 fun i => C.D (ga Y i)
end TowerProofs.SlotPrograms
