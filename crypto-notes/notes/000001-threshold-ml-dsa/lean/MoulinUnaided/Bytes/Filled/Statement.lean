import MoulinUnaided.Bytes.Witness
import MoulinUnaided.Bytes.Tested.Statement
import MoulinUnaided.Refused.Level.Statement
/-! # The term for collisions at a digest that skips an unused field

The cost of real messages holds the chance of a collision of the hash on whole replies of the model. The reply to round 1 has a field for announced sums, which that
round does not use and the specified digest does not read. A coordinator that fills this field in two ways, for two honest parties of the key generation, puts the term
at 1. So each bound with this term speaks of a hash that reads all fields. The specified bytes are not written out: that round 1 has no such field is read from
specs/moulin-unaided.md, sections 6.1 and 11. Pair keys are ideal here, and the games with keys from a KEM are not played. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α : Type}

/-- The hash skips the announced sums in the reply to round 1 of the session `s`. It may read them at each other digest. -/
def Skips (Γ : Suite G) (s : Name G) : Prop := ∀ r y,
  Γ.hash (.inl (.inr (Γ.hash (.inl (.inl s)), { r with body.y := y }))) = Γ.hash (.inl (.inr (Γ.hash (.inl (.inl s)), r)))
/-- The nonces of runs 0 and 1, for the parties `i` and `j`. -/
def pair (i j : Moulin.Engine.Party G) : Moulin.Engine.Party G → ℕ ⊕ ℕ := fun k => if k = i then .inl 0 else if k = j then .inl 1 else .inr 0
/-- The reply to the first messages `m` and `m'`: fields formed by `b`, the announced sums `y`, the nonces and the commitments of both parties. -/
def answered (i j : Moulin.Engine.Party G) (b : Body G → Body G → Body G) (y : Moulin.Fp) (m m' : Option (Message Γ)) : Common G :=
  ⟨{ b (m.elim {} (·.body)) (m'.elim {} (·.body)) with y := fun _ _ => y }, pair i j,
    fun k => if k = i then m.elim [] (·.listed) else if k = j then m'.elim [] (·.listed) else [], 0⟩
/-- Eight moves: two parties start the key generation, get the nonces, get replies that differ in the announced sums alone, and are handed the last echo. -/
def filling (L : Limits) (i j : Moulin.Engine.Party G) (b : Body G → Body G → Body G) (v : F.W) : Prog (Move F Γ) Move.Reply Unit :=
  .ask (.start i ⟨.make L.first⟩) fun _ => .ask (.start j ⟨.make L.first⟩) fun _ =>
  .ask (.begin 0 (pair i j)) fun m => .ask (.begin 1 (pair i j)) fun m' =>
  .ask (.reply 0 (answered i j b 0 m m') 0 0 default) fun _ => .ask (.reply 1 (answered i j b 1 m m') 0 0 default) fun _ =>
  .ask (.pass 0 v default) fun _ => .ask (.pass 1 v default) fun _ => .ret ()
/-- **Control.** Each function of the writing `skipping` is such a hash, and the eight moves hold six messages and no call of `G`. Let two honest parties be in the committee that makes the key,
let `b` form the other fields in any way, and let any adversary follow the eight moves. Then the term for collisions is 1 from the start of the game, in `cost`, `paddedCost`, `wholeCost` and
`costParts`, and `cost` and `wholeCost` alone are at least the chance of a win. -/
def Filled : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α : Type), (∀ H : Hashed G → Piece, Γ.hash = H ∘ (skipping G).write → ∀ s, Skips Γ s) ∧
  ∀ (ρ : Rules G) (L : Limits) (K : After F α) i j b v, let p : Prog (Move F Γ) Move.Reply Unit := filling L i j b v
  (6 ≤ G.R → Bounded (fun _ => p) 6 0) ∧ (Skips Γ (⟨.make L.first⟩, pair i j) → G.t L.first ≤ (G.on L.first).card → (G.on L.first).card ≤ 256 →
  i ∈ G.on L.first \ G.C → j ∈ G.on L.first \ G.C → i ≠ j → 2 ≤ ρ.nb → 2 ≤ L.tries → 2 ≤ G.R → ∀ n q,
  (∀ A : Attacker F Γ α, let A' : Attacker F Γ α := fun x => p >>= fun _ => A x
    onWhole K (openGame ρ L K A') = 1 ∧ chance ρ L K A' ≤ cost ρ L K A' n q ∧ ∀ Φ : Wider Γ, onWhole K (openGame ρ L K (drawing Φ A')) = 1) ∧
  ∀ (Φ : Wider Γ) (A : Asker F Γ α), let A' : Asker F Γ α := fun x => (p.via fun y => .ask (.inl y) .ret) >>= fun _ => A x
    onWhole K (openParts ρ L K (drawingParts Φ A')) = 1 ∧ wholeChance Φ ρ L K A' ≤ wholeCost Φ ρ L K A' n q ∧ onWhole K (openParts ρ L K A') = 1)
/-- The moves of `p` as calls of another game, and then `q`. A call without an answer goes on to `q`. -/
def lifted {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (up : Q → Q') (down : (y : Q) → R' (up y) → Option (R y)) (q : Prog Q' R' α) : Prog Q R Unit → Prog Q' R' α
  | .ret _ => q
  | .draw d k => .draw d fun b => lifted up down q (k b)
  | .ask y k => .ask (up y) fun r => (down y r).elim q fun a => lifted up down q (k a)
open Joined Active.Level Common.Threshold in
/-- **The same in the bounds of `JoinedReal.Secure` and `JoinedWhole.Secure`, at 17 of 25 with 16 corrupt parties in each committee and `2^22` tries.** The adversary on real messages makes the eight moves in the
engine and goes on as any `A`. At the attacker `B` that the bounds read, the term for collisions is 1 and the last term of `total` alone is at least the chance of a forgery on the engine's
network. The later game `K` is any, so both that of these claims and that of `Refused/Real` are covered. The eight moves keep the caps at six messages. -/
def Seated : Prop := seats.Ok taken ∧ ∀ (Q : Caps) (R : ℕ) (Γ : Suite (seats.setup taken R)) n (f : Functions) (K : After (rest Q seats taken R).face (Forgery τ)) b v m q,
  let L : Limits := ⟨0, 2 ^ 22⟩; let p : Prog (Move (rest Q seats taken R).face Γ) Move.Reply Unit := filling L (0 : Fin 50) (1 : Fin 50) b v
  Skips Γ (⟨.make 0⟩, pair (0 : Fin 50) (1 : Fin 50)) → 2 ≤ n → 6 ≤ R →
  (let first (A : Adversary (Real (JoinedReal.joined Q Γ L n) (suite f)) (Forgery τ)) : Adversary (Real (JoinedReal.joined Q Γ L n) (suite f)) (Forgery τ) :=
      fun w => lifted (fun y => .ideal none (.inl (.engine y))) (fun _ => Option.join) (A w) p;
    (∀ φ, JoinedReal.Bounded f (first fun _ => .ret φ) 6 0) ∧ ∀ A, let B := JoinedReal.lower (simulator 2 (first A));
      onWhole K (openGame (rules n) L K B) = 1 ∧ chance (rules n) L K B ≤ cost (rules n) L K B m q) ∧
  ∀ Φ : Wider Γ, let first (A : Adversary (Real (JoinedWhole.joined Q Φ L n) (suite f)) (Forgery τ)) : Adversary (Real (JoinedWhole.joined Q Φ L n) (suite f)) (Forgery τ) :=
      fun w => lifted (fun y => .ideal none (.inl (.engine (.inl y)))) (fun _ => Option.join) (A w) p;
    (∀ φ, JoinedWhole.Bounded f (first fun _ => .ret φ) 6 0) ∧ ∀ A, let B := JoinedWhole.lower (simulator 2 (first A));
      onWhole K (openParts (rules n) L K (drawingParts Φ B)) = 1 ∧ wholeChance Φ (rules n) L K B ≤ wholeCost Φ (rules n) L K B m q
end MoulinUnaided.EngineWire.Bytes
