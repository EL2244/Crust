import MoulinUnaided.Carries.Statement.Party
import MoulinUnaided.Witness.EngineParty
/-! # Carries under an honest coordinator, part 1: one party's messages

A name that ends in `C` stands for the definition of `MoulinUnaided.Witness.EngineParty` without this letter. `sentC` and `replayC`
differ from it in round 3. -/
open Common.Coin Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α σ : Type}

namespace Tape
variable (τ : Tape G) (D : Scene G) (j : Party G) (γ : O)
/-- The representatives `X` of the party's terms. -/
def term : Fin 192 → O := D.term j fun p => D.J (τ.w .sk) (fun r => τ.w (.lk r)) p - τ.ow D p + τ.pm p
/-- The slots `ps` that the party keeps. -/
def slots (p : Fin 192) : Cell → Fp := if p ∈ D.pairs then cell (τ.term D j p - τ.pm p + τ.ow D p) else τ.u p
/-- Each field that the party sends. Ko stands less its pad, which changes no sum if the pads sum to zero. -/
def sentC : Engine.Field G → O
  | .line (.ko r) => cut 41 (D.plain τ.w (.ko r) + τ.ga 1 r - τ.on r + τ.pad) - τ.pad
  | .x p => D.digits j (τ.term D j) p
  | .line (.cl c) => pos (Relation.cl (G := G) c).mod (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)
  | .tau l => tau (D.map τ.mask + τ.noise) l
  | .z (.rk i e) => τ.z γ (.rk i e) | .z .ck => τ.z γ .ck
  | f => D.first τ.x 0 f
/-- The party passes its own tests. -/
def GoesC : Prop := E2 1 (τ.pr D) ∧ τ.E3 D ∧ τ.E4 γ ∧ D.Binds {j} 1 γ (τ.sentC D j γ) (τ.z γ)
/-- The party's steps on the tape, with `c` as its values for the first three tosses. The tests in `skip` are left out. -/
def replayC (skip : Set Test) (c : Fin 3 → Coins G) : Steps G (Kept G) := do
  let test (n : Test) (p : Prop) : Steps G Unit := guard (n ∈ skip ∨ p)
  let step (D : Scene G) (γ : O) (n : ℕ) (f : Engine.Field G) : O := if f.step = n then τ.sentC D j γ f else 0
  let (r1, D) ← D.exchange j 1 { body.ring := step D 0 1 }
  let σ : Var → Fp := Sum.elim (fun y => cell (D.phase τ.x y.1) y.2) 0
  let (r2, D) ← D.exchange j 2 { body.ring := τ.key D (padOf r1.held), echo := some .one, dealing := D.dealing j σ τ.x.loose, coin := c 0 }
  test .e1 D.E1
  let D := { D with c1 := r2.coin.1 }
  test .ownE2 (E2 1 (τ.pr D))
  let ps := τ.slots D j
  let (r3, D) ← D.exchange j 3 { body := { ring := step D 0 3, pr := τ.pr D
                                           cells := fun p c => if D.L.Shown D.t p c then ps p c else 0 }
                                 echo := if D.t.to.isSome then some .four else none }
  test .e2 (E2 D.T r3.body.pr)
  let σ : Var → Fp := Sum.elim (σ ∘ .inl) (D.keeps j ps r3)
  let (some out, h, seen) ← D.shows j σ r2.given (program D.L r3.body.cells r3.g) ⟨r3.g, 0, []⟩ [] | failure
  let c2 : Coin2 := (← opening .two (c 1)).2.1
  let lane (l : Fin 3) : Form × Fp :=
    ∑ x : Fin 192 × Cell with D.L.Shown D.t x.1 x.2, c2.2 l (.inl x) • (one (.inr x), r3.body.cells x.1 x.2) +
      ∑ i : Fin 2097152, c2.2 l (.inr i) • seen.getD i 0
  let D := { D with c2 := c2, lane := lane }
  test .e3 (τ.E3 D)
  let (_, D) ← D.exchange j 6 { body.ring := step D 0 6 }
  let γ := challenge (← opening .three (c 2)).2.2
  test .e4 (τ.E4 γ)
  test .ownE5 (D.Binds {j} 1 γ (τ.sentC D j γ) (τ.z γ))
  let (_, D) ← D.exchange j 8 { body.ring := step D γ 8 }
  let z := D.answer γ
  test .binds (D.Binds D.t.old D.T γ D.V z)
  test .claims (∀ c, D.err γ D.V z (.cl c) = 0)
  test .ko (∀ r, size (z (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧ size (D.err γ D.V z (.ko r)) ≤ 27 * 2 ^ 45 * D.T)
  test .e6 (D.E6 r3.body.pr)
  test .e7 D.E7
  pure ⟨σ, r2.given, out, h, r3.body.cells, seen, τ.x.loose⟩
end Tape
/-- The same steps on fresh draws. -/
def copyC (skip : Set Test) (D : Scene G) (j : Party G) : Steps G (Kept G) := do
  let τ ← taped j
  let c ← (unif (Fin 3 → Coins G) : PartyProg G _)
  τ.replayC D j skip c
/-- With no test left out, the copy acts as the party does, against any coordinator. -/
def CopiedC : Prop := ∀ (G : Setup) (D : Scene G) j exact (σ : Type) (h : Network G σ) u,
  flows exact h (copyC ∅ D j).run u = flows exact h (do D.partyC j (← drawn j) : Steps G _).run u
end MoulinUnaided.Engine.Witness
