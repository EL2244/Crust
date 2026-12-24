import Gyre.Unfiltered.Proof.Plan
import Gyre.Unfiltered.StrongStatement
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal
variable {α : Type}

def playListing (p : Coin.Prog Call Call.Reply Forgery) (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (fin : Finisher)
    (last : Forgery → St × List Forgery → Coin.P α) : Coin.P α := do
  let tr := take 64 (← Coin.call (pkEncode rho t))
  let (f, s) ← p.serve (respondListing A t tr fin) (St.init A, [])
  last f s
def GameListingEq : Prop := ∀ (α : Type) (𝒜 : Attacker) (A : Mat) (fin : Vec 5 Fq → Vec 6 Fq → Finisher) (void : α)
    (last : (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St × List Forgery → Coin.P α),
  gameListing 𝒜 A fin void last = Coin.unif (Fin 32 → Fin 256) >>= fun rho => setup A >>= fun r =>
    r.2.elim (pure void) fun key => playListing (𝒜 rho A key.2 r.1) A rho key.2 (fin key.1 key.2) (last rho key.2)
def keyedListing (𝒜 : Attacker) (swap : ℕ → Prop) : Coin.P Bool := do
  let A ← Coin.unif Mat
  gameListing 𝒜 A (fun s1 t => drawFree A s1 (t - A.app s1) 0 (fun _ => none) swap) false (winsStrongly A)
def passesFree (A : Mat) (rho : Fin 32 → Fin 256) (t : Vec 6 Fq) (f : Forgery) (s : St) : Coin.P Bool := do
  let (mu, w1) ← recompute s.hash rho A t f
  pure ((← verify s.hash rho A t f) && (s.set (mu ++ w1Encode w1)).isNone)
def keyedFree (𝒜 : Attacker) : Coin.P Bool := do
  let A ← Coin.unif Mat
  game 𝒜 A (fun s1 t => (t, drawFree A s1 (t - A.app s1) 0 (fun _ => none) fun _ => True)) false (passesFree A)

def StrongAhead : Prop := ∀ p A rho t s1,
  prob (playListing p A rho t (realFin A t s1) (winsStrongly A rho t)) (fun _ => none) =
  prob (playListing p A rho t (unset A t s1) (winsStrongly A rho t)) (fun _ => none)
def StrongMet : Prop := ∀ p A rho t s1 (qH N : ℕ) (m : ℝ≥0∞), Caps p qH N → MassLe A m →
  prob (playListing p A rho t (unset A t s1) (winsStrongly A rho t)) (fun _ => none) ≤
  prob (playListing p A rho t (drawFree A s1 (t - A.app s1) 0 (fun _ => none) fun _ => False) (winsStrongly A rho t))
    (fun _ => none) + N * (qH + 3 * N + 4) * m
def StrongMask : Prop := ∀ (𝒜 : Attacker) (qH N τ : ℕ), (∀ rho A t v, Caps (𝒜 rho A t v) qH N) →
  Coin.Pr (keyedListing 𝒜 (· < τ)) ≤ Coin.Pr (keyedListing 𝒜 (· < τ + 1))
         + ∑ second, mlwe (box 5 (-16) 31) (box 6 (-64) 127) (toMasks' 𝒜 τ second) + (qH + 3 * N + 4) / 2 ^ 6144
def StrongAll : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ), (∀ rho A t v, Caps (𝒜 rho A t v) qH N) →
  Coin.Pr (keyedListing 𝒜 (· < N)) = Coin.Pr (keyedListing 𝒜 fun _ => True)
def StrongSplit : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ), (∀ rho A t v, Caps (𝒜 rho A t v) qH N) →
  Coin.Pr (keyedListing 𝒜 fun _ => True) ≤ Coin.Pr (keyedFree 𝒜) + msis (toMsis 𝒜) + (qH + 3 * N + 4) ^ 2 / 2 ^ 512
def StrongKey : Prop := ∀ 𝒜, Coin.Pr (keyedFree 𝒜) =
  Coin.Pr (do let A ← Coin.unif Mat; toKey' 𝒜 A (A.app (← box 5 (-4) 8) + (← box 6 (-4) 8)))
def StrongEnd : Prop := ∀ 𝒜, Coin.Pr (do toKey' 𝒜 (← Coin.unif Mat) (← Coin.unif (Vec 6 Fq))) ≤ stmsis (toSis' 𝒜)
def StrongCalls : Prop := ∀ (𝒜 : Attacker) (qH N : ℕ), (∀ rho A t v, Caps (𝒜 rho A t v) qH N) →
  ∀ A t, (toSis' 𝒜 A t).Calls (fun _ => true) (qH + 2 * N + 4)

end Gyre.Unfiltered
