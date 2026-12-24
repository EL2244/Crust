import Aggregate.RandomSet.Statement
import Aggregate.Statement.LazyShown
/-! # The random set, with entries on demand

The reductions of `RandomSet.Statement` draw the digest's table whole. Here a classical adversary reads the table by
calls, as in `Statement.Lazy`, and each reduction makes an entry at its first read, or asks its challenger for it. It still
makes all keys and the set before the first read, and tests at each read whether the place is in the set. The premise on
the proof system is extraction at each table, which plain extraction implies (`Lazy.PaidOnce`). The challenger of the
game on sets is as before. The reductions draw each salt whole and run the free fields of the form, so a bound has content
only where these are efficient and salts are short. `Lazy.Counts` counts the salts of a run. -/
noncomputable section
namespace Aggregate.RandomSet.OnDemand
open Classical Common Function Form Finset
open Aggregate.Lazy (Pointwise Reader Reading run gap lwe mix family streams overStreams)
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  (E : Pointwise D) (names : F.Sub → List Place) (B : Reader F U) (addr : Γ.PK → Place) (coin : PMF Bool)

/-- The entry at `β` when the trapdoor points at each place of `P`. -/
def atSet (P : Finset Place) (β : Place) (x : D.Entry) : D.Entry := if β ∈ P then E.bump x else x
/-- The tester asks its challenger for entries. -/
def tester : Prog Place (fun _ => D.Entry) Prop := do
  let keys ← inside (each U fun _ => Γ.keygen)
  let P ← sample (picks addr coin (pub keys))
  let s₀ ← sample (unif F.Salt)
  let (r, T) ← run names B keys s₀ fun β => atSet E P β <$> call β
  pure ((target r P (pub keys)).isSome ∧ F.proof.rel (F.stmt T s₀ r.sub) r.wit)
/-- The forger holds the secret `k`, and makes an entry from the coins that it reads at that place. -/
def forging [Inhabited Γ.Sig] (u : Fin U) (pk : Γ.PK) (k : E.Secret) : Reading (Empty ⊕ Bytes)
    (Two (fun _ => Unit) fun _ => Option Γ.Sig) Place E.Coins (Bytes × Γ.Sig) := do
  let made ← inside (each U fun _ => Γ.keygen)
  let keys := update made u (pk, (made u).2)
  let P := insert (addr pk) (← sample (picks addr coin (pub keys)))
  let (r, T) ← run names B keys (← sample (unif F.Salt))
    (fun β => (fun c => atSet E P β (E.make k c)) <$> call (Sum.inr β)) (sign := fun i m =>
      if i = u then call (Sum.inl (Sum.inr m)) else inside (Γ.sign (keys i).2 m))
  pure ((target r P (pub keys)).elim default fun y => (y.2.2, decoded (E.trapdoor k) T r.sub r.wit y.2))
/-- It draws the secret first, and the coins of a place at the first read. -/
def forger [Inhabited Γ.Sig] (u : Fin U) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  aside (fun _ => unif E.Coins) (forging E names B addr coin u pk (← sample (unif E.Secret)))
/-- The player asks its challenger for salts and entries. -/
def playing (keys : Fin U → Γ.PK × Γ.SK) (P : Finset Place) (s₀ : F.Salt) :
    Reading F.List' (fun _ => F.Salt) Place D.Entry (Option F.Candidate) := do
  let (r, _) ← run names B keys s₀ (fun β => call (Sum.inr β)) (salt := fun l => call (Sum.inl l))
  pure ((target r P (pub keys)).map fun y => ⟨r.sub, r.wit, y.2⟩)
@[inherit_doc playing] def player : Player F where
  State := (Fin U → Γ.PK × Γ.SK) × Finset Place
  names := do let keys ← each U fun _ => Γ.keygen; let P ← sample (picks addr coin (pub keys)); pure (P, keys, P)
  plays z _ T s₀ := (playing names B z.1 z.2 s₀).via (Lazy.given T)

variable [Inhabited Γ.Sig]
/-- The bound of `RandomSet.TwoLayer`, with `hides` in the place of the tester's advantage. -/
def Bound (hides : Prog Place (fun _ => D.Entry) Prop → ℝ) : Prop := ∀ W n ε, Lazy.Local names → Covers F addr W →
  (∀ T s, (F.at T s).Extracts ε) → Hashes B.whole n → 0 < rate coin → rate coin < 1 →
  advantage B.whole.machine ≤
    ε n + loss (rate coin) W U * (hides (tester E names B addr coin) + inner (player names B addr coin)) +
      loss (rate coin) W U * rate coin * ∑ u, Γ.euf .closed (forger E names B addr coin u)
/-- **Any digest that is made entry by entry.** -/
def TwoLayer : Prop := E.Lawful → Bound E names B addr coin (gap E.make)
/-- **Counts.** Each reduction reads at most `t + L` entries. A forger asks for no more signatures than the adversary, and
the player for no more salts than the adversary registers lists. -/
def Counts : Prop := (∀ t L, B.Reads names t L → (tester E names B addr coin).Calls (fun _ => true) (t + L) ∧
    (∀ u pk k, (forging E names B addr coin u pk k).Calls (·.isRight) (t + L)) ∧
    ∀ keys P s, (playing names B keys P s).Calls (·.isRight) (t + L)) ∧ ∀ n,
  ((∀ pk s, (B pk s).Calls (· matches .inl (.inl (.sign ..))) n) →
    ∀ u pk, (forger E names B addr coin u pk).Calls (fun _ => true) n) ∧
  (B.Registers n → ∀ keys P s, (playing names B keys P s).Calls (·.isLeft) n)
variable (U) in
/-- **The module digest on streams and each digest of the family on matrices,** at their own Module-LWE with samples on demand, which
`Lazy.ModuleBounds` and `Lazy.FamilyBounds` count. -/
def Lattices : Prop := (∀ (F : Form Γ (moduleDigest Place)) names (B : Reader F U), Bound (streams Place) names B addr coin
    fun test => ∑ r, lwe Digest.Family.module (mix Digest.Family.module r (overStreams test))) ∧
  ∀ p (F : Form Γ (familyDigest p Place)) names (B : Reader F U),
    Bound (family p Place) names B addr coin fun test => ∑ r, lwe p (mix p r test)
end Aggregate.RandomSet.OnDemand
