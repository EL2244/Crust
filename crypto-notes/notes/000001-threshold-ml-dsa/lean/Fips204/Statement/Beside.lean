import Fips204.Statement.FromKeyOnly
import Common.Ladder.Statement.Further
import Common.Ladder.Statement.Stock
/-! # Forgers beside further oracles
A protocol may use random oracles of its own beside H (`World.romWith`), and it may read its matrix from a random oracle ExpandA
(`Seeded.oracles`). A classical forger in such a world is a forger in `World.rom` that keeps these oracles as private tables, and
that writes the matrix of the key into its table of ExpandA. So the steps to the standard hold in these worlds, with no further loss.
Calls are counted on the branches that can occur (`Law.Calls`). Calls of the further oracles, the work of drawing their answers and the size of the
tables are not counted. -/
noncomputable section
namespace Fips204
open Common Common.Ladder Classical
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
/-- The forger with private tables, with requests and from the key alone. -/
def alone (B : Chosen (V := V)) : RomForger := fun k => aside ν ((B k).via fun
  | .inl (.inl y) => call (R := Two (Two (fun _ => Out) fun _ => Option Sig) V) (.inl (.inl y))
  | .inl (.inr z) => call (R := Two (Two (fun _ => Out) fun _ => Option Sig) V) (.inr z)
  | .inr m => call (R := Two (Two (fun _ => Out) fun _ => Option Sig) V) (.inl (.inr m)))
def aloneKey (B : KeyOnly (.romWith ν)) : KeyOnly .rom := fun k => aside ν (B k)
/-- A forger beside ExpandA and the oracles Z. -/
abbrev Expanding (V : Z → Type) := Chosen (V := Two (fun _ : Rho => Mat) V)
/-- It gets the matrix of the key where it calls ExpandA at the seed of the key. -/
def planted (B : Expanding V) : Expanding V := fun k => (B k).via fun
  | .inl (.inr (.inl rho)) => if rho = k.1.1 then pure k.1.2 else
      call (R := Two (Two (fun _ => Out) (Two (fun _ => Mat) V)) fun _ => Option Sig) (.inl (.inr (.inl rho)))
  | x => call x
def plantedKey (B : KeyOnly (.romWith (Seeded.withExpand ν))) : KeyOnly (.romWith (Seeded.withExpand ν)) :=
  fun k => embed ν k.1 (B k)
/-- The chance of a forgery on ideal draws, existential or strong. -/
def forges (W : World) (strong full : Bool) (χ : PMF Common.Pair) (L ω : ℕ) (B : LowBits.Forger W (Bytes × Sig)) : ℝ :=
  if strong then (W.mldsa full χ L ω).suf W.env B else (W.mldsa full χ L ω).euf W.env B
/-- At most qH calls of H and qS requests, beside further oracles and in `World.rom`. -/
def CountsBeside (B : Chosen (V := V)) (qH qS : ℕ) : Prop :=
  ∀ k, Law.Calls (· matches .inl (.inl _)) (B k) qH ∧ Law.Calls (·.isRight) (B k) qS
def RomForger.Counts (B : RomForger) (qH qS : ℕ) : Prop := ∀ k, Law.Calls (·.isLeft) (B k) qH ∧ Law.Calls (·.isRight) (B k) qS

/-- **Further oracles change nothing.** The chances are equal, the counts do not grow, and the form of Algorithms 2 and 3 is kept. -/
def Beside : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) full χ ω,
  let E := Seeded.withExpand ν; let W := (Seeded.oracles ν).world
  (∀ B, (World.romWith ν).nma full χ ω B = World.rom.nma full χ ω (aloneKey ν B) ∧
    ∀ q k, Law.Calls Sum.isLeft (B k) q → Law.Calls (fun _ => true) (aloneKey ν B k) q) ∧
  (∀ B, W.nma full χ ω B = World.rom.nma full χ ω (aloneKey E (plantedKey ν B)) ∧
    ∀ q k, Law.Calls Sum.isLeft (B k) q → Law.Calls (fun _ => true) (aloneKey E (plantedKey ν B) k) q) ∧
  (∀ B : Chosen (V := V), (∀ strong L, forges (.romWith ν) strong full χ L ω B = forges .rom strong full χ L ω (alone ν B)) ∧
    (∀ qH qS, CountsBeside B qH qS → (alone ν B).Counts qH qS) ∧ ∀ k, KeepsForm (B k) → KeepsForm (alone ν B k)) ∧
  ∀ B : Expanding V, (∀ strong L, forges W strong full χ L ω B = forges .rom strong full χ L ω (alone E (planted B))) ∧
    (∀ qH qS, CountsBeside B qH qS → (alone E (planted B)).Counts qH qS) ∧
    ∀ k, KeepsForm (B k) → KeepsForm (alone E (planted B) k)

/-- The chance `ideal` is at most that of the forger that probes, solves for `t₀` and runs B against the standard's internal functions under
the standard's public key, plus the loss of `BothBridges`. If `formed` holds, the end is Algorithms 2 and 3. -/
def Target.Bridged (τ : Target) (strong : Bool) (ideal : ℝ) (B : RomForger) (qH qS : ℕ) (formed : Prop) : Prop :=
  let loss := lossOnH τ.b (qH + 2 ^ 38) (qS + 2 ^ 38) + 1 / 2 ^ 249 + 1 / 2 ^ 199
  (∀ pre, let F := fun G => probing pre τ.S G τ.b B
    ideal ≤ (mean (onTable τ.D τ.n (·.G)) fun G => .ofReal (realChance strong false G τ.b (F G))).toReal + loss ∧
    ∀ G k, Law.Calls (·.isLeft) (F G k) (qH + 2 ^ 38) ∧ Law.Calls (·.isRight) (F G k) (qS + 2 ^ 38)) ∧
  (formed → let F := fun G => outward (probing [0, 0] τ.S G τ.b B)
    ideal ≤ (mean (onTable τ.D τ.n (·.G)) fun G => .ofReal (outerChance strong false G τ.b (F G))).toReal + loss ∧
    ∀ G k, Law.Calls (·.isLeft) (F G k) (qH + 2 ^ 38) ∧ Law.Calls (·.isRight) (F G k) (qS + 2 ^ 38))
/-- **Both bridges in the three worlds,** for forgery with requests and all of `t` shown. A forger that sends or forges a string of another
form ends at the internal functions alone. -/
def BridgesBeside : Prop := ∀ (τ : Target) (strong : Bool) (qH qS : ℕ), let L := τ.b.tries
  (∀ B : RomForger, B.Counts qH qS → τ.Bridged strong (forges .rom strong true Stock.key L 55 B) B qH qS (∀ k, KeepsForm (B k))) ∧
  ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)),
    (∀ B : Chosen (V := V), CountsBeside B qH qS →
      τ.Bridged strong (forges (.romWith ν) strong true Stock.key L 55 B) (alone ν B) qH qS (∀ k, KeepsForm (B k))) ∧
    ∀ B : Expanding V, CountsBeside B qH qS → τ.Bridged strong (forges (Seeded.oracles ν).world strong true Stock.key L 55 B)
      (alone (Seeded.withExpand ν) (planted B)) qH qS (∀ k, KeepsForm (B k))
/-- **Key-only forgery beside further oracles** ends at Algorithms 2 and 3, whatever string is forged. -/
def KeyOnlyBeside : Prop := ∀ (τ : Target) (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (q : ℕ),
  (∀ B, (∀ k, Law.Calls Sum.isLeft (B k) q) →
    (World.romWith ν).nma65 true B ≤ τ.chance (aloneKey ν B) + τ.loss q ∧ τ.Counts (aloneKey ν B) q) ∧
  ∀ B, (∀ k, Law.Calls Sum.isLeft (B k) q) → let B' := aloneKey (Seeded.withExpand ν) (plantedKey ν B)
    (Seeded.oracles ν).world.nma65 true B ≤ τ.chance B' + τ.loss q ∧ τ.Counts B' q
/-- A forger that calls ExpandA at the seed of the key and sends one request meets the counts, with no call of H, and keeps the form. Its call
is answered by the matrix of the key. -/
def BesideIsMet : Prop := ∀ (Z : Type) (V : Z → Type) (f : Mat → Sig),
  let B : Expanding V := fun k => .ask (.inl (.inr (.inl k.1.1))) fun A => .ask (.inr [0, 0]) fun _ => .ret ([0, 0, 1], f A)
  CountsBeside B 0 1 ∧ (∀ k, KeepsForm (B k)) ∧ ∀ k, planted B k = .ask (.inr [0, 0]) fun _ => .ret ([0, 0, 1], f k.1.2)
end Fips204
