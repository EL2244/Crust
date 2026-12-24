import Graupel.Keygen.Joins.Statement.Own
/-! # A later game that uses the KEM keys of key generation again

In Own the later game reads no KEM key of key generation. Here it may read the encapsulation keys of the hosts, the capsules of key
generation, and a PRF H under the secret that a host gets from any capsule, at labels P of its own. So a capsule of key generation may be
replayed to it. All else is the game of Own, with its limits. The claim does not ask that hosts be honest, and its terms are small only if
they are. G and H are free functions, and the terms read them as one function on the sum of their labels. That the two kinds of labels never
meet is a premise inside these terms. They can also be small if H does not read the host and the capsule, since each solver asks under a slot
at its own host and capsule alone.

The reduction first makes the exchange of key generation ideal, as in Own. The later game then holds the keys, and it answers the
adversary's calls of the exchange as moves. One step back gives H its real secret on a replayed capsule, at the price that back names. This
ends in the game holding, on which a form needs a bound after the ideal key generation. There the adversary gets G under the secret of each
capsule but those of key generation. The d calls of the exchange count as messages.

The step back is paid for each of the Q sessions and for all slots, so it grows as the square of Q, and it stands under the power of price.
Its solvers play the ideal key generation whole. So they run the engine's simulator and the sampler of Engine (2 ^ 51 products, estimated),
and they decide Passes, which is written as a test over all sets of T honest parties (2 ^ 124 sets at 64 of 128). Interpolation decides it
too, which no claim states. OneKeyCounts counts the calls of the solvers for the KEM, the PRF and the hash, and no claim counts those of
the engine. -/
noncomputable section
namespace Graupel.Keygen.Joins
open Common
/-- The later game, with the calls Y answered by h on a state that starts at t. -/
def Later.under {O Y D α τ : Type} {RO : O → Type} {RY : Y → Type} (F : Later (O ⊕ Y) (Two RO RY) D α)
    (h : (y : Y) → τ → Prog O RO (RY y × τ)) (t : τ) : Later O RO D α :=
  let host : (y : O ⊕ Y) → τ → Prog O RO (Two RO RY y × τ) := fun | .inl z, t => (·, t) <$> call z | .inr y, t => h y t
  { F with
    S := F.S × τ
    init := (F.init, t)
    answer x s := (fun r => (r.1.1, r.1.2, r.2)) <$> (F.answer x s.1).serve host s.2
    store y s := (F.store y s.1, s.2)
    last a s := Prod.fst <$> (F.last a s.1).serve host s.2 }
end Graupel.Keygen.Joins

namespace Graupel.Keygen.Links.Joins.OneKey
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins
open MoulinUnaided MoulinUnaided.EngineWire
open KeyChain (publicSide)
open Program (rules Sized)
open Cut (session)
/-- The calls of the exchange at the labels Z: the keys, a capsule, or the PRF under the secret that a party gets from a capsule. -/
abbrev Exchanged {K₀ : Type} (κ : Capsule K₀) (σ : Slots) (Z : Type) := Channels.Public.Ans κ σ (X := Z) Key
/-- A later game with these calls. -/
abbrev Opener {K₀ : Type} (κ : Capsule K₀) (σ : Slots) (Z D α : Type) := Later (Oracle ⊕ Channels.Public κ σ Z) (Two Oracle.Ans (Exchanged κ σ Z)) D α
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α β K₀ P Z Z' : Type} {κ : Capsule K₀}
  {σ : Slots} (F : Opener κ σ P J.late.Hist α) {Q : ℕ} (L : Limits) (n : ℕ) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) (H : K₀ → P × Fin σ.U × κ.CT → Key)

/-! ## The game -/
variable (J κ σ) in
/-- The labels of key generation that name a corrupt sender. -/
abbrev Sender := Written.Sender (OnKem.format J) κ
variable (κ σ) in
/-- The keys of the hosts and the capsules of key generation. -/
abbrev Drawn := (Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)
/-- The real answers, for a PRF f on labels, hosts and capsules. -/
def opens (f : K₀ → Z × Fin σ.U × κ.CT → Key) (w : Drawn κ σ) : (y : Channels.Public κ σ Z) → Exchanged κ σ Z y
  | .keys => fun j => (w.1 j).1 | .send a => (w.2 a).1 | .half j c z => f (κ.decaps (w.1 j).2 c) (z, j, c)
/-- The later game on the real keys, which its state holds. The game below sets them. -/
def real : After J.late.Hist α := F.under (fun y w => pure (opens H w y, w)) (drawAll (κ := κ) (σ := σ)).support_nonempty.some
variable (loads Q) in
abbrev Adversary := Player J loads (real F H) Q (Crossed.Asks.Ans J.plan κ σ (Sender J κ) Key)
/-- The last lines of Own.reading. -/
def named {X : Type} {RX : X → Type} {F : After J.late.Hist α} (p : Named.Open (Own.Later J loads F Q) J.engine RX Prop) :
    Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two Outer.Ans RX) fun _ => Broad) Prop := p.via fun
  | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
  | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
  | .inr (.inl z) => .ask (.inl (.inr z)) .ret
  | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1
variable {F H} (A : Adversary loads F Q H)
/-- **The game under the keys of pairs.** It is Own.real, where the later game starts on the drawn keys. -/
def played : Prog (Outer J) Outer.Ans Prop := do
  let w ← sample (drawAll (κ := κ) (σ := σ)); let F₀ := OnKem.half party G
  (Crossed.gated party <| named do
    let s ← constants
    let (a, t) ← (A ((), s)).serve (Own.host J loads (real F H) Q L n s)
      ((Program.Fixed.start L s, ((J.late.neN.default, none, F.init, w), []), []), fun _ => none)
    (· = true) <$> ((Own.Later J loads (real F H) Q).last a t.1.2).via fun y => .ask (.inl y) .ret).via fun
    | .inl (.inl y) => call y
    | .inl (.inr y) => pure (opens (fun k x => F₀ k (.inr (.inl x))) w y)
    | .inr ((s, b), p, stored, x) => pure (Crossed.stream J.prf J.flat (‹AddCommGroup Key›.add (F₀ (w.2 p.slot).2 (.inr (.inr (J.plan.origin s, b, p.both))))
        (F₀ (κ.decaps (w.1 p.host).2 (p.from !b)) (.inr (.inr (J.plan.origin s, !b, p.both))))) s stored x)
/-- **The chance of a win.** -/
def forgery (Φ : Rooted J.late) : ℝ := (Env.random Public.dist).Pr (derived Φ (played L n party G A))

/-! ## The solvers of key generation -/
/-- A call of the exchange under the label f z. -/
def relabeled {O : Type} {RO : O → Type} (f : Z → Z') (k : (y : Channels.Public κ σ Z') → Prog O RO (Exchanged κ σ Z' y)) :
    (y : Channels.Public κ σ Z) → Prog O RO (Exchanged κ σ Z y)
  | .keys => k .keys | .send a => k (.send a) | .half j c z => k (.half j c (f z))
variable (H) in
/-- G and H as one function. -/
def joint (k : K₀) : Half κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)) → Key
  | .inr (.inl (.inr p, y)) => H k (p, y) | .inr (.inl (.inl z, y)) => OnKem.half party G k (.inr (.inl (z, y)))
  | .inr (.inr y) => OnKem.half party G k (.inr (.inr y)) | .inl y => OnKem.half party G k (.inl y)
/-- The game with the exchange left open. The later game's own calls go to it too. -/
def reading : Crossed.Reader J.plan κ σ (Outer J) Outer.Ans (Sender J κ ⊕ P) Key Broad :=
  let RX := Crossed.Asks.Ans J.plan κ σ (Sender J κ ⊕ P) Key
  let out : (y : Oracle ⊕ Channels.Public κ σ P) → Named.Open (Own.Later J loads (real F H) Q) J.engine RX (Two Oracle.Ans (Exchanged κ σ P) y) := fun
    | .inl z => .ask (.inl (.inl (.inl (.inl z)))) .ret | .inr y => relabeled .inr (fun y => .ask (.inr (.inl (.inl y))) .ret) y
  named do
    let s ← constants
    let (a, t) ← (A ((), s)).serve (σ := Own.State J loads (real F H) Q) (fun
      | .inl (.inl (.base (.inl (.later x)))), ((w, ((m, o, g, k), l), e), p) =>
          (fun r => (some r.1, (w, ((m, o, r.2, k), l), e), p)) <$> (F.answer x g).via out
      | .inl x, u => Own.host (RX := RX) J loads (real F H) Q L n s (.inl x) u
      | .inr (.inl y), u => (·, u) <$> relabeled .inl (fun y => .ask (.inr (.inl (.inl y))) .ret) y
      | .inr (.inr y), u => (·, u) <$> .ask (.inr (.inl (.inr y))) .ret)
      ((Program.Fixed.start L s, ((J.late.neN.default, none, (real F H).init), []), []), fun _ => none)
    let u := t.1.2.1
    (fun b => u.1.2.1.isSome ∧ b ∨ Twice N C u.2) <$> (F.last a u.1.2.2.1).via out
/-- The terms of Own.keyTerms, on G and H together. -/
def keyTerms (Φ : Rooted J.late) (M : ℕ) : ℝ := rootTerms Φ (played L n party G A) (.random Public.dist) M + Crossed.faults κ σ +
  Crossed.terms party (joint party G H) J.prf J.flat (reading L n A) (.random Outer.dist) +
  collisions (Crossed.apart (Crossed.judged party (joint party G H) (reading L n A)))

/-! ## The later game with the keys -/
variable (F H)
/-- The later game also passes on the adversary's calls of the exchange. -/
def offering : Opener κ σ (Sender J κ ⊕ P) J.late.Hist α :=
  let out : (y : Oracle ⊕ Channels.Public κ σ P) → Prog _ (Two Oracle.Ans (Exchanged κ σ (Sender J κ ⊕ P))) (Two Oracle.Ans (Exchanged κ σ P) y) := fun
    | .inl z => call (Sum.inl z) | .inr y => relabeled .inr (fun y => call (Sum.inr y)) y
  { S := F.S, Q := F.Q ⊕ Channels.Public κ σ (Sender J κ), R := Two F.R (Exchanged κ σ (Sender J κ)), init := F.init, store := F.store
    isOracle := Sum.elim F.isOracle fun _ => false
    answer := fun | .inl x, s => (F.answer x s).via out | .inr y, s => (·, s) <$> relabeled .inl (fun y => call (Sum.inr y)) y
    last a s := (F.last a s).via out }
variable (J κ σ P) in
/-- The keys, and the values of a random function on the capsules of key generation. -/
abbrev Kept := Drawn κ σ × Origins κ σ (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)) Key
/-- This game over the answers h, on keys that it draws. -/
def keeping (h : (y : Channels.Public κ σ (Sender J κ ⊕ P)) → Kept J P κ σ → Prog Oracle Oracle.Ans (Exchanged κ σ _ y × Kept J P κ σ)) :
    After J.late.Hist α := let first (w : Drawn κ σ) : Kept J P κ σ := (w, fun _ => none)
  ((offering F).under h (first drawAll.support_nonempty.some)).drawn (drawAll.map fun w => (F.init, first w))
/-- On the ideal exchange, where each value on a capsule of key generation is random. -/
def ideal := keeping F fun y t => (fun r => (r.1, t.1, r.2)) <$> publicSide (joint party G H) t.1 y t.2
/-- **The game on which a form needs a bound.** H reads the real secret of each capsule. -/
def holding := keeping F fun
  | .half j c (.inr p), t => pure (H (κ.decaps (t.1.1 j).2 c) (p, j, c), t)
  | y, t => (fun r => (r.1, t.1, r.2)) <$> publicSide (joint party G H) t.1 y t.2
variable {F H}
/-- The adversary against ideal. The last two cases turn calls of the exchange into moves and cut a side as in Joined, the third refuses
a move that no session takes, and all others pass on. The value w stands for a reply that always comes. -/
def absorbed : Cutting J loads (ideal F party G H) Q := fun y =>
  let move (x : (ideal F party G H).Q) (d) : Prog _ (Two (Asking (face J loads (ideal F party G H) Q) J.engine) fun _ : Crossed.Side J.plan => Unit) _ :=
    .ask (.inl (.inl (.base (.inl (.later x))))) fun r => .ret (r.getD d)
  let w := (drawAll (κ := κ) (σ := σ)).support_nonempty.some
  Prod.fst <$> (A y).serve (σ := Crossed.Side J.plan → Option (Crossed.Held κ σ)) (fun
    | .inl (.inl (.base (.inl (.pub z)))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.pub z))))) .ret
    | .inl (.inl (.base (.inl (.name s)))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.name s))))) .ret
    | .inl (.inl (.base (.inl (.within _ (.inl _))))), t => pure (some none, t)
    | .inl (.inl (.base (.inl (.within s (.inr (.inl x)))))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.within s (.inr (.inl x))))))) .ret
    | .inl (.inl (.base (.inl (.within s (.inr (.inr (.inl x))))))), t =>
        (·, t) <$> .ask (.inl (.inl (.base (.inl (.within s (.inr (.inr (.inl x)))))))) .ret
    | .inl (.inl (.base (.inl (.within s (.inr (.inr (.inr x))))))), t =>
        (·, t) <$> .ask (.inl (.inl (.base (.inl (.within s (.inr (.inr (.inr x)))))))) .ret
    | .inl (.inl (.base (.inl (.later x)))), t => (·, t) <$> .ask (.inl (.inl (.base (.inl (.later (.inl x)))))) .ret
    | .inl (.inl (.base (.inr x))), t => (·, t) <$> .ask (.inl (.inl (.base (.inr x)))) .ret
    | .inl (.inl (.start j x)), t => (·, t) <$> .ask (.inl (.inl (.start j x))) .ret
    | .inl (.inl (.begin c x)), t => (·, t) <$> .ask (.inl (.inl (.begin c x))) .ret
    | .inl (.inl (.reply c r held sum tags)), t => (·, t) <$> .ask (.inl (.inl (.reply c r held sum tags))) .ret
    | .inl (.inl (.pass c v tags)), t => (·, t) <$> .ask (.inl (.inl (.pass c v tags))) .ret
    | .inl (.inl (.key a i j k)), t => (·, t) <$> .ask (.inl (.inl (.key a i j k))) .ret
    | .inl (.inl (.G x)), t => (·, t) <$> .ask (.inl (.inl (.G x))) .ret
    | .inl (.inr x), t => (·, t) <$> .ask (.inl (.inr x)) .ret
    | .inr (.inl x), t => (·, t) <$> move (.inr x) (opens (fun _ _ => 0) w x)
    | .inr (.inr (s, a, u, c)), t => if Crossed.Free party t s a u then do
        let p := Crossed.held s a u (← move (.inr (.send a)) (w.2 a).1) c
        (·, update t s p) <$> if ∃ q ∈ t s.peer, q.both ≠ p.both then .ask (.inr s) .ret else pure ()
      else pure ((), t)) fun _ => none
/-- The same calls to a later game with the same moves. -/
def retold {O O' D : Type} {RO : O → Type} {RO' : O' → Type} {X : Later O RO D α} {Y : Later O' RO' D α} (ι : X.Q → Y.Q) (m : ∀ x, Y.R (ι x) → X.R x)
    (B : Ideal.Adversary X) : Ideal.Adversary Y := fun t => (B t).via fun
  | .later x => .ask (.later (ι x)) fun r => .ret (m x r) | .oracle z => .ask (.oracle z) .ret | .choose c => .ask (.choose c) .ret
  | .name d => .ask (.name d) .ret | .store i => .ask (.store i) .ret
/-- The ideal key generation as a network of PairKeys, which wins if B loses. It keeps its own table for G on capsules of key generation. -/
def network (B : Ideal.Adversary (ideal F party G H)) : Network κ σ Oracle Oracle.Ans (KeyChain.Context J.plan κ σ (Sender J κ ⊕ P)) Key := fun ek => do
  let ct ← each σ.n fun a => .ask (.inr (.send a)) .ret
  (fun r : Prop × _ => ¬ r.1) <$> (Ideal.game T N C (offering F) (fun z => call (Sum.inl z)) Joins.seeds (retold (X := ideal F party G H) id (fun _ => id) B)).serve
    (σ := Fin σ.n × Sender J κ × Fin σ.U × κ.CT → Option Key) (fun
      | .inl z, t => (·, t) <$> .ask (.inl z) .ret
      | .inr .keys, t => pure (ek, t)
      | .inr (.send a), t => pure (ct a, t)
      | .inr (.half j c (.inr p)), t => (·, t) <$> .ask (.inr (.half j c (.inl (.inr p, j, c)))) .ret
      | .inr (.half j c (.inl z)), t => (slotOf ct j c none).elim ((·, t) <$> .ask (.inr (.half j c (.inl (.inl z, j, c)))) .ret)
          fun a => Suite.lookup t (a, z, j, c)) fun _ => none
/-- The price of the step back: the terms of PairKeys. -/
def back (B : Ideal.Adversary (ideal F party G H)) : ℝ := let E := Env.random Oracle.dist; let D := network party G B
  σ.n * κ.failure + ∑ a, κ.kem.cca E (toCca (joint party G H) D a) + prfMany E (joint party G H) (toPrfOfSlots (joint party G H) D)

/-! ## Claims -/
variable (F H loads) in
/-- **The chance of a win lies under the terms of key generation, around the step back and the bound b**, for d calls of the exchange. -/
def Within (b : Ideal.Adversary (holding F party G H) → ℕ → ℕ → ℝ) : Prop := ∀ Q (L : Limits) (n : ℕ) qH q₂ M m q₁ d (A : Adversary loads F Q H) (Φ : Rooted J.late),
  Sized T N C → Injective party → Bounded A qH q₂ M m q₁ → (∀ y, (A y).Calls Sum.isRight d) →
  let B := kept (Own.passed (absorbed party G A))
  forgery L n party G A Φ ≤ total L n B m q₁ (Own.summed L n (fun B q k => back party G B +
    b (retold (X := ideal F party G H) id (fun _ => id) B) q k) B qH q₂ (M + d)) + keyTerms L n party G A Φ M + 512 * m / 2 ^ 256
/-- **Each bound on holding after the ideal key generation gives a bound after the protocol.** -/
def Carries : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (α K₀ P : Type) (κ : Capsule K₀) (σ : Slots)
  (F : Opener κ σ P J.late.Hist α) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G H b,
  (∀ B qH M, Ideal.Counted B qH M → Ideal.chance T N C (holding F party G H) B ≤ b B qH M) → Within loads F party G H b
end Graupel.Keygen.Links.Joins.OneKey
