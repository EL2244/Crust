import HelpedWhiteout.Statement.Rows
import HelpedWhiteout.Statement.Sums
/-! # Two controls: too many corrupt parties, and a place with no honest signer -/
noncomputable section
namespace HelpedWhiteout.Wit
open Common Common.Hop Classical Finset Function

/-! ## The number of corrupt parties -/
variable {G : Setting}
/-- What the shares of the corrupt parties give at 0, lifted to the integers around 0. -/
def rebuilt (share : Party G → Share G) : Vec 5 ℤ := fun k => ((∑ j ∈ G.C, lagrange G.C j • share j) k).valMinAbs
/-- The forger calls `H` four times and makes no other move. It rebuilds `s₁`, and stops with no signature if a coefficient is above
`6 · 143`, the cut of the key's sampler. Else it signs the empty message with the nonce 0: `z = c s₁`, with hints from public values. -/
def forger (G : Setting) : Adversary G 1 := fun i =>
  let H (y : Bytes) : Prog (Move G) Move.Reply Out := call (Move.ask (.h y))
  if size (rebuilt i.share) ≤ 858 then do
    let pk := PK.of i.a i.t
    let ch ← challengeOf H (← digest H pk []) (highBits 0)
    let z := scale ch.2 (modq (rebuilt i.share)); let u := pk.A.app z - scale ch.2 (scaleUp pk.t1)
    pure ⟨[], 1, le_rfl, fun _ => ⟨ch.1, z, makeHint (0 - u) u⟩⟩
  else pure ⟨[], 0, Nat.zero_le _, Fin.elim0⟩
/-- The premises of the bound, without `#C ≤ f < T`. -/
def Others (G : Setting) (eS η a1 a2 : ℝ) : Prop := G.N < G.p ∧ (7 ≤ G.b ∧ 64 ≤ G.σ1 ∧ 0 ≤ eS) ∧
  RatioLe (.ofReal (1 + eS)) G.key (gauss₂ G.π1 G.π2) ∧ RatioLe (.ofReal (1 + eS)) G.piece (gauss₂ G.σ1 G.σ2) ∧
  Nonces.Keeps G.row G.π1 G.π2 a1 a2 ∧ Nonces.Even G.row η
/-- **The premise on `C` is needed.** Take two of three with three makers on the rows, and two corrupt parties. At `f = 1` the premise
`#C ≤ f` fails, and at `f = 2` the premise `f < T`. All other premises hold, and the forger wins with certainty. The reductions give it
uniform shares, so they solve nothing: the bound of `Unforgeable` is under `2^-200`, and that of `Rows.Figures` under `2^-126`. -/
def NeedsThreshold : Prop :=
  (∀ (G : Setting) eS η a1 a2, G.Meets eS η a1 a2 ↔ (#G.C ≤ G.f ∧ G.f < G.T) ∧ Others G eS η a1 a2) ∧
  ∀ f most pick, let G := Rows.setting 3 2 f 3 most {1, 2} pick; let 𝒜 := forger G
    let n := requests G 0; let Q : ℝ := hashes G 4 0 1
    Others G (1 / 2 ^ 77) (1 / 2 ^ 220) 8.9 6 ∧ Sends Move.isAsk 𝒜 0 ∧ (∀ i, Law.Calls Move.isAsk (𝒜 i) 4) ∧
    hashes G 4 0 1 = 33 ∧ n = 0 ∧ odds 𝒜 Wins = 1 ∧
    twinTerm 𝒜 + ((Q + G.N * (0 : ℕ)) / 2 ^ 256 + 4 * Q ^ 2 / 2 ^ 512 + 2 * Q * n / 2 ^ 384) + (1 + 1 / 2 ^ 77) ^ (n + 1) *
      (1 / 2 ^ 500 + Q * n / 2 ^ 486 + Sessions.lattice (1 / 2 ^ 220) 8.9 6 n (front 𝒜)) < 1 / 2 ^ 200 ∧
    twinTerm 𝒜 + 1.61 * (|World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜))| + World.rom.stmsis65 (Sessions.toSis (front 𝒜))) +
      1 / 2 ^ 127 < 1 / 2 ^ 126

/-! ## A place with no honest signer -/
section
open Sums (Call State)
variable {n : ℕ} {V Pl Θ : Type} [AddCommGroup V] [Fintype V]
/-- The tests of `Sums.Ok`. A helper asks for a signer at its place only if `test` holds. -/
def Loose (test : Prop) (s : State n V Pl Θ) : Call n V Pl Θ → Prop
  | .lend π S J j _ => (∀ e ∈ s.sets π, e = (S, J)) ∧ (test → S.Nonempty) ∧ j ∈ J ∧ (π, j) ∉ s.lent
  | x => Sums.Ok s x
variable (n V Pl Θ) in
/-- The box of `Sums.game` on these tests. -/
def loose (test : Prop) (b : Bool) : Game Unit (fun _ : Call n V Pl Θ => Option V) Bool :=
  Hop.box (fun _ => unif V) ⟨fun _ => none, [], [], 0⟩ (fun x s => if Loose test s x then
    (fun z => (some z, s.after x z)) <$> (if b then Sums.real x else Sums.ideal s x) else pure (none, s)) fun _ => True
/-- The caller lets helper `j` show `y` at a place with no signer, and accepts if it sees `y`. -/
def peeker (π : Pl) (j : Fin n) (y : V) : Caller fun _ : Call n V Pl Θ => Option V :=
  fun _ => (fun r => decide (r = some y)) <$> call (Call.lend π ∅ {j} j y)
end
/-- **A place needs an honest signer.** With the test the copy is the box of `OnlySums`. Without it a correction shows the helper's value,
which the ideal box shows only by chance. -/
def NeedsSigner : Prop := ∀ (n : ℕ) (V Pl Θ : Type) [AddCommGroup V] [Fintype V], (∀ b, loose n V Pl Θ True b = Sums.game n V Pl Θ b) ∧
  ∀ π j y, (loose n V Pl Θ False true).chance (peeker π j y) = 1 ∧
    (loose n V Pl Θ False false).chance (peeker π j y) = 1 / Fintype.card V
end HelpedWhiteout.Wit
