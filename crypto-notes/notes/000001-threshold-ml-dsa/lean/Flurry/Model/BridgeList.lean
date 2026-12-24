import Flurry.Model.Bridge
/-! # The attacker names the list hash

Secure fixes the hash of the list before the matrix seed and the oracles are drawn. The list hash of specs/flurry.md is
G(flurry/list; ids ‖ G(flurry/kem-keys; ρ ‖ keys)), so it reads ρ, and it reads keys that corrupt parties may choose after
they have seen ρ and called the hashes. Here the attacker names the hash itself, after any such calls, and the parties
then play under it. So the bound speaks of that list hash, however it is formed. SecureList and FiguresList are proved from CarriesAt, and so rest on the
premises on steps of Flurry.Model.Bridge. The sizes N and T, the last
date and the corrupt places stay fixed in advance, and with ideal vouches no step reads the keys in the list. A Namer is an
attacker of Bridge with one more move, the naming, and liftNamed turns it into a Player of the game. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Function
variable {W : Scene} {w : ℕ}

/-- The moves of the game on the model's steps, and the naming of a list hash. -/
abbrev Named (W : Scene) := Two (Move.Reply (W := W)) fun _ : Dig => Unit
abbrev Course (W : Scene) (w : ℕ) := Prog (Move W ⊕ Dig) (Named W) (Claimed w)
abbrev Namer (W : Scene) (w : ℕ) := Rho → Mat → Course W w
/-- What the attacker does after it has named the hash. A later naming changes nothing. -/
def rest (q : Course W w) : Attacker W w := fun _ _ => q.via fun | .inl x => call x | .inr _ => pure ()
/-- Before the naming the hashes answer, and no party does. -/
def early : (x : Move W) → Below W x.Reply
  | .g x => some <$> ask x | .h y => some <$> call (Sum.inl y) | _ => pure none
/-- The played game at a matrix and at pair keys, under the first hash that the attacker names. -/
def naming (E : Prop → Table W → Prop) (a : Rho × Mat) (p : Seat W → Seat W → Tag) : Course W w → Below W Prop
  | .ret _ => pure False
  | .draw μ k => .draw μ fun b => naming E a p (k b)
  | .ask (.inl x) k => early x >>= fun r => naming E a p (k r)
  | .ask (.inr lh) k => (played lh E a p (rest (k ()))).via (lower lh)
/-- The probability that the attacker wins, on random oracles, a uniform matrix with its seed, and uniform pair keys. -/
def chanceNamed (ℬ : Namer W w) : ℝ := Pr (aside GIn.law do
  let A ← sample (unif Mat); let p ← sample (unif _); let rho ← sample (unif Rho)
  naming (fun won _ => won) (rho, A) p (ℬ rho A))
/-- The wrapper's answer before the naming. -/
def earlyCall : (x : Move W) → Prog (Call W.G) Call.Reply x.Reply
  | .g x => call (Call.g x) | .h y => call (Call.h y) | _ => pure none
/-- The reduction passes the first hash calls on, and then runs lift under the named hash. -/
def lifting (rho : Rho) (A : Mat) : Course W w → Prog (Call W.G) Call.Reply (Strong.Many W.G w)
  | .ret c => pure ⟨toVouch W c.head, c.pk, c.msg, c.m, c.few, c.sig⟩
  | .draw μ k => .draw μ fun b => lifting rho A (k b)
  | .ask (.inl x) k => earlyCall x >>= fun r => lifting rho A (k r)
  | .ask (.inr lh) k => lift lh (rest (k ())) rho A
def liftNamed (ℬ : Namer W w) : Player W.G (Strong.Many W.G w) := fun rho A => lifting rho A (ℬ rho A)
/-- A mark on moves, which no naming bears. -/
def onMoves (o : Move W → Bool) : Move W ⊕ Dig → Bool | .inl x => o x | .inr _ => false
/-- At most qS requests, of which at most qD draw and at most v ask for a Reveal. -/
def Requests (ℬ : Namer W w) (qS qD v : ℕ) : Prop := ∀ rho A, (ℬ rho A).Calls (onMoves (!·.isHash)) qS ∧
  (ℬ rho A).Calls (onMoves Move.isDraw) qD ∧ (ℬ rho A).Calls (onMoves Move.isReveal) v
/-- **The model's plain steps are unforgeable under any list hash that the attacker names**, in the one-more sense (no SUF-CMA claim), with ideal
pair keys and vouches, on fresh draws. The attacker's hash calls, before and after the naming, follow the rules r, which
are read for classical attackers as in Secure. The last term, for two equal lives, is 2^10 times that of Secure, since
the attacker may pick a hash under which several openings give one digest. -/
def SecureList (W : Scene) : Prop := ∀ w (ℬ : Namer W w) qS qD v (r : Rules), Requests ℬ qS qD v →
  (r.Bounds (onMoves Move.isHash) fun i : Rho × Mat => ℬ i.1 i.2) →
  chanceNamed ℬ ≤
    Strong.terms (1 / 2 ^ 77) 25 6 (liftNamed ℬ) ((W.L.n + 1) * qS) qD v (r.under id 0) + qD ^ 2 / 2 ^ 374
/-- The attacker that names the hash lh at once. -/
def atOnce (lh : Dig) (ℬ : Attacker W w) : Namer W w := fun rho A => .ask (.inr lh) fun _ => (ℬ rho A).via fun x => call (Sum.inl x)
/-- The game of Secure is the case of an attacker that names its hash at once: it has the same chance, reduction, requests
and rules. So SecureList gives Secure's bound, with the larger last term. -/
def Includes (W : Scene) : Prop := ∀ lh w (ℬ : Attacker W w), chanceNamed (atOnce lh ℬ) = chance lh ℬ ∧
  liftNamed (atOnce lh ℬ) = lift lh ℬ ∧ (∀ qS qD v, Asks ℬ qS qD v → Requests (atOnce lh ℬ) qS qD v) ∧
  ∀ r : Rules, Follows r ℬ → r.Bounds (onMoves Move.isHash) fun i : Rho × Mat => atOnce lh ℬ i.1 i.2
/-- The reduction sends at most N + 1 calls for a request, the rules on hash calls pass through it, and it calls the hashes at
most as often as the attacker. So the solvers in the three lattice terms call H at most m times. The premise counts the
attacker's calls on all its paths (Prog.Calls), while FiguresList counts the paths that can occur (Law.Calls); the work of
the solvers is not counted. -/
def CountsList (W : Scene) : Prop := ∀ w (ℬ : Namer W w) qS qD v, Requests ℬ qS qD v → let 𝒜 := liftNamed ℬ
  Sends 𝒜 ((W.L.n + 1) * qS) qD v ∧
  (∀ r : Rules, (r.Bounds (onMoves Move.isHash) fun i : Rho × Mat => ℬ i.1 i.2) → Obeys (r.under id 0) 𝒜) ∧
  ∀ q, (∀ rho A, (ℬ rho A).Calls (onMoves Move.isHash) q) → (∀ rho A, (𝒜 rho A).Calls Call.isHash q) ∧
    ∀ τ a t, let m := q + 3 * ((W.L.n + 1) * qS) + 7 * w + 7
      Law.Calls (fun _ => true) (toKey 25 6 Strong.Past (Strong.wrap 𝒜) τ a t) m ∧
      Law.Calls (fun _ => true) (Strong.toSis 𝒜 τ a t) m ∧ Law.Calls (fun _ => true) (Strong.toMsis 𝒜 a) m
/-- **The same bound in numbers**, for a classical attacker with 2^128 hash calls in all (its own q and the game's), up to 2^64
requests, and up to 2^64 opened offers and Reveals together. A win costs ML-DSA-65's own MLWE and SelfTargetMSIS once for each
of the U opened offers at a factor 1.63, MSIS if two signatures may be output, and 2^-127. SelfTargetMSIS has the form with
the standard's two calls of H. The step to the published form with one oracle adds 1.63 U (c + 2)²/2^384 at c hash calls,
which at c = 2^128 passes 2^-127 from U = 2 on and is 2^-87.3 at U = 2^40 (computed, and joined by no claim). The solver
toKey keeps a distribution, and no claim on the model has one that draws integers. -/
def FiguresList (W : Scene) : Prop := ∀ w (ℬ : Namer W w) q qS qD v, Requests ℬ qS qD v →
  (∀ i : Rho × Mat, Law.Calls (onMoves Move.isHash) (ℬ i.1 i.2) q) → q + mine W.G ((W.L.n + 1) * qS) + 7 * w ≤ 2 ^ 128 →
  qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → W.U + v ≤ 2 ^ 64 → let 𝒜 := liftNamed ℬ
  chanceNamed ℬ ≤ (if 1 < w then World.rom.msis65 (Strong.toMsis 𝒜) else 0) + 1.63 * ∑ τ ∈ Finset.range W.U,
    (|World.rom.mlwe65 (toKey 25 6 Strong.Past (Strong.wrap 𝒜) τ)| + World.rom.stmsis65 (Strong.toSis 𝒜 τ)) + 1 / 2 ^ 127

/-! ## Open: draws that come from a seed, under a named hash -/
abbrev SeedCourse (W : Scene) (w : ℕ) :=
  Prog (((Move W × Bytes) ⊕ Source) ⊕ Dig) (Two (Seeded W) fun _ => Unit) (Claimed w)
/-- The attacker names the fields of each draw and the list hash, and may call G at the inputs of draws at any time. -/
abbrev SeedNamer (W : Scene) (w : ℕ) := Rho → Mat → SeedCourse W w
/-- The played game on derived draws, under the first hash that the attacker names. -/
def seedNaming (a : Rho × Mat) (p : Seat W → Seat W → Tag) :
    SeedCourse W w → Prog ((Bytes ⊕ GIn W.G) ⊕ Source) (Two (Flurry.Low W.G) fun _ => Stream) Prop
  | .ret _ => pure False
  | .draw μ k => .draw μ fun b => seedNaming a p (k b)
  | .ask (.inl (.inl x)) k => ((early x.1).via fun z => call (Sum.inl z)) >>= fun r => seedNaming a p (k r)
  | .ask (.inl (.inr y)) k => .ask (.inr y) fun r => seedNaming a p (k r)
  | .ask (.inr lh) k => (seeded lh a p fun _ _ => (k ()).via fun | .inl x => call x | .inr _ => pure ()).via fun
      | .inl x => (lower lh x).via fun z => call (Sum.inl z)
      | .inr y => call (Sum.inr y)
/-- The probability that the attacker wins on derived draws. -/
def derivedNamed (ℬ : SeedNamer W w) : ℝ := Pr (aside GIn.law do
  let A ← sample (unif Mat); let p ← sample (unif _); let rho ← sample (unif Rho)
  aside (fun _ : Source => unif Stream) (seedNaming (rho, A) p (ℬ rho A)))
/-- The same attacker on fresh draws, with a table of its own for those inputs. -/
def unseededNamed (ℬ : SeedNamer W w) : Namer W w := fun rho A => aside (fun _ : Source => unif Stream) ((ℬ rho A).via fun
  | .inl (.inl x) => call (Sum.inl (Sum.inl x.1))
  | .inl (.inr y) => call (Sum.inr y)
  | .inr lh => call (Sum.inl (Sum.inr lh)))
/-- **Open.** Derived under a named hash. It is meant to chain with SecureList and FiguresList, but no claim gives the
requests and rules of the unseeded attacker from the seeder's counts, so that chain is not stated. Its term is 2^-128 at
q = 2^128. No form is stated on bytes or for the full set-up. -/
def DerivedList : Prop := ∀ W : Scene, W.Ok → ∀ (w : ℕ) (ℬ : SeedNamer W w) (q : ℕ),
  (∀ rho A, (ℬ rho A).Calls (Sum.elim (Sum.elim (·.1.isHash) fun _ => true) fun _ => false) q) →
  derivedNamed ℬ ≤ chanceNamed (unseededNamed ℬ) + q / 2 ^ 256
end Flurry.Model.Bridge
