import SeedEngine.Setup.Statement.Kem

/-! # The set-up of keys: salts and coins from fresh bytes

In Algorithm 6 of `specs/seed-engine.md` a run draws 64 fresh bytes. Its salt is their hash, and the coins of each encapsulation
are the hash of the seed of its lasting KEM key, these bytes, the name and both ends. This file states the protocol in this form,
with the hash as a further random oracle with classical calls. The claims take fresh bytes as uniform. They say nothing on what
the seed of the lasting key adds if these bytes are weak. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common
open GyreHelped.Links (eachOf Key)

namespace Setting
variable {G : Setting}

/-- The KEM on explicit seeds and coins, and the fresh bytes of a run. -/
structure Hedging (W : G.Wiring) where
  (Seed Coins Fresh : Type)
  [seed : Fintype Seed] [seed' : Nonempty Seed] [coins : Fintype Coins] [coins' : Nonempty Coins]
  [fresh : Fintype Fresh] [fresh' : Nonempty Fresh]
  gen : Seed → W.κ.EK × W.κ.DK
  enc : W.κ.EK → Coins → W.κ.CT × Key
  keygen : W.κ.keygen = (unif Seed).map gen
  encaps : ∀ e, W.κ.encaps e = (unif Coins).map (enc e)

attribute [instance] Hedging.seed Hedging.seed' Hedging.coins Hedging.coins' Hedging.fresh Hedging.fresh'

variable {W : G.Wiring} (D : Hedging W) {α : Type}

/-- Inputs of the hash for salts, and of the hash for coins. -/
abbrev Derive := D.Fresh ⊕ D.Seed × D.Fresh × G.Dg × G.H × G.H
/-- The answers. -/
abbrev Derive.Ans : Derive D → Type := Two (fun _ => G.Dg) fun _ => D.Coins
/-- They are uniform. -/
def Derive.law : (z : Derive D) → PMF (Derive.Ans D z)
  | .inl _ => unif G.Dg
  | .inr _ => unif D.Coins

/-- An environment that also calls these hashes. -/
abbrev Caller := Prog ((Wire W ⊕ G.Look) ⊕ Derive D) (Two (Two Wire.Ans Look.Ans) (Derive.Ans D))

/-- The honest parties, for the seeds `d` of their lasting keys. The state holds the fresh bytes of each run until it has sent its
ciphertexts. All steps but the first two are those of `Statement.Kem`. -/
def hedging (d : G.H → D.Seed) : (c : (Wire W ⊕ G.Look) ⊕ Derive D) → (G.Id → Option D.Fresh) × G.Kept Key × G.State G.K →
    Prog (G.Pairing Key ⊕ Derive D) (Two (fun _ => G.K) (Derive.Ans D))
      (Two (Two Wire.Ans Look.Ans) (Derive.Ans D) c × (G.Id → Option D.Fresh) × G.Kept Key × G.State G.K)
  | .inl (.inl (.start m i τ)), u =>
    match u.2.2 m with
    | .unused =>
      if i ∉ G.corrupt ∧ i ∈ G.holders τ then do
        let s ← sample (unif D.Fresh)
        .ask (.inr (.inl s)) fun a => pure (some a, update u.1 m (some s), u.2.1, update u.2.2 m (.salted i τ a))
      else pure (none, u)
    | _ => pure (none, u)
  | .inl (.inl (.name m salts)), u => do
    let r ← (steps (.name m salts) u.2.2).via fun y : G.K × G.Plain => pure (W.F y.1 y.2.label)
    match r.1, u.1 m with
    | some h, some s =>
      let out ← eachOf fun l => if l ∈ (G.holders h.terms).erase h.party then
        .ask (.inr (.inr (d h.party, s, h.name, h.party, l))) fun c =>
          pure (some (D.enc (if l ∈ G.corrupt then W.ek h.terms l else (D.gen (d l)).1) c))
        else pure none
      pure (some (h, fun l => (out l).map Prod.fst), update u.1 m none,
        update u.2.1 m (some (h, fun l => (out l).map Prod.snd)), r.2)
    | _, _ => pure (none, u)
  | .inl c, u => (fun r => (r.1.1, u.1, r.1.2, r.2)) <$>
      ((layer (onBytes fun j => (D.gen (d j)).1) c u.2.1).serve underBytes u.2.2).via fun
        | .inl (.link x) => sample (W.κ.encaps (D.gen (d x.host)).1)
        | .inl (.open j c) => pure (W.κ.decaps (D.gen (d j)).2 c)
        | .inr z => .ask (.inl z) .ret
  | .inr z, u => .ask (.inr z) fun a => pure (a, u)

/-- **The real world,** over both random oracles. -/
def hedged (A : Caller D Prop) : ℝ :=
  (Env.random (R := Two (fun _ => G.K) (Derive.Ans D)) fun | .inl _ => unif G.K | .inr z => Derive.law D z).Pr do
    let d ← sample (unif (G.H → D.Seed))
    Prod.fst <$> A.serve (hedging D d) (fun _ => none, fun _ => none, fun _ => .unused)

/-- The environment with a random function of its own for these hashes. -/
def unhedged (A : Caller D α) : Network W α := aside (Derive.law D) A

end Setting
open Setting

/-- **Derived salts and coins are as good as uniform ones,** unless one of `q` calls holds the fresh bytes of a run or two runs draw
the same bytes. -/
def Hedged : Prop := ∀ (G : Setting) (W : G.Wiring) (D : Hedging W) (A : Caller D Prop) (q : ℕ), A.Calls Sum.isRight q →
  hedged D A ≤ wired (unhedged D A) + (q + Fintype.card G.Id) * Fintype.card G.Id / Fintype.card D.Fresh

/-- **Algorithm 6 realizes the ideal step,** with the other departures that `Statement.Real` and `Statement.Kem` list. -/
def FromFresh : Prop := ∀ (G : Setting), G.Ok → ∀ (W : G.Wiring) (D : Hedging W) (A : Caller D Prop) (q q' : ℕ),
  A.Calls (Sum.elim Wire.isHash fun _ => false) q → A.Calls Sum.isRight q' →
  hedged D A ≤ (wiredIdeal W).Pr (unhedged D A) + wiredBound (unhedged D A) q +
    (q' + Fintype.card G.Id) * Fintype.card G.Id / Fintype.card D.Fresh

/-- **The calls of the environment that the solvers run** are those of the given one. -/
def UnhedgedCalls : Prop := ∀ (G : Setting) (W : G.Wiring) (D : Hedging W) (A : Caller D Prop) (o : Wire W ⊕ G.Look → Bool) (n : ℕ),
  A.Calls (Sum.elim o fun _ => false) n → (unhedged D A).Calls o n

end SeedEngine.Setup
