import Refine.Glaze.Statement.Crate
/-! # Provers that write the crate's bytes

Calls in Statement/Carried writes proofs in a form that reads back with no table, and the crate's bytes are no such form. Here the
premise names the crate's bytes: Crated holds functions whose prover gives the game's proofs as crateBytes writes them, with shared
paths. The form is then the reduction's own. InBytes shows that each such family is one that Recoded and Statement/Crate count,
and the two bounds are those of the typed game, with reasons shown. All other limits are those of Statement/Carried. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Prog Pair Dig fixed lawWith)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- The laws of ReadsAll on hash and prover, with proofs in the crate's bytes. -/
structure ReadsCrate (X : Outer) (g : Y.Tables) (B : ℕ) : Prop where
  gives : ∀ z, Gives X B z (g z)
  commits : ∀ (b : Name Y.G) seed κ f, Short κ → b.2.2 < 2 ^ 16 → fixed (argued g) ((sealedAt g b seed κ).commit b) = .pure f →
    X.blockCommit (named b) (str seed) (.ofFn κ) = some (some (str (widen f.digest)))
  opens : ∀ (b : Name Y.G) seed (x : Leaf), b.2.2 < 2 ^ 16 → X.leaf (named b) (str seed) (before x) =
    some (if x.1.Fits then some (leafList fun c => x.entries c - held (sealedAt g b seed x.1.κ).col c.1) else none)
  proves : ∀ k (r : Root Y.G) (s : FullClaim Y.G) seed seed' (m : Glaze.Game.Made) (a : Fin Y.ρ.K) f (radius : ℕ) (o : Option Opening),
    let b : Name Y.G := (r.1, r.2.1, s.n / Y.ρ.K); let x := m.values s.n; let z := sealedAt g b seed x.1.κ
    b.2.2 < 2 ^ 16 → a.val = s.n % Y.ρ.K → s.n < m.B * Y.ρ.K → m.block b.2.2 = some (z, f) → fixed (argued g) (z.commit b) = .pure f →
    (m.leaf s.n).1 = (fun c => x.entries c - held z.col c.1) →
    fixed (argued g) (feed (fun _ => g (.inr (.start seed' b a))) (m.prove r.1 r.2.1 s radius) 0) = .pure o →
    X.prove (statement (Y.numbers X k) r s (str (widen f.digest)) (leafList (m.leaf s.n).1)) (before x) radius (str seed) (str seed') =
      some (o.map fun o => Argument.crateBytes o.proof)
/-- Functions that read each table, and whose proofs have fewer than 2^24 bytes. -/
structure Crated (Y : Setup) where
  X : Y.Tables → ℕ → Outer
  reads : ∀ g B, Y.Drawn g → ReadsCrate (X g B) g B
  short : ∀ g B st x r s s', ∀ y ∈ ((X g B).prove st x r s s').join, y.length < 2 ^ 24
variable (C : Crated Y)
/-- Steering is the game's. -/
def Crated.Steers : Prop := ∀ g B, Y.Drawn g → ∀ k mu w, ((C.X g B).steer k mu (padList w)).map (·.c) = (picked g k mu w).map chal
/-- The functions with the verifier V g on the table g. -/
def Crated.under (V : Y.Tables → Hash → Input → Bytes → Option Bool) (g : Y.Tables) (B : ℕ) : Outer := { C.X g B with verify := V g }
/-- The functions with the texts of the crate's verifier and steering. -/
def Crated.crate (g : Y.Tables) (B : ℕ) : Outer :=
  { C.X g B with verify := (Argument.accepts · Argument.level192), steer := steerOn Y (C.X g B).shake }
/-- The form in which the reduction keeps proofs: the written form after 2^24 zeros. No signer reads or writes it. -/
def Form.Own (φ : Form) : Prop := (∀ π, φ.enc π = List.replicate (2 ^ 24) 0 ++ writeProof π) ∧
  ∀ b, φ.dec b = if 2 ^ 24 ≤ b.length then readProof (b.drop (2 ^ 24)) else none

/-- **Functions with the crate's bytes are those of Statement/Crate and of Recoded**, at some K with the reduction's form. -/
def InBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ (Y : Setup) (C : Crated Y), Y.ρ ∈ rows → ∃ K : Calls Y, K.φ = φ ∧ K.toFuns.crate.X = C.crate ∧
  (C.Steers → ∀ V, (K.toFuns.recode V).X = C.under fun _ => V)
/-- **The text forges no more often than the game behind the rewriting and the front**, with proofs in the crate's bytes and reasons shown, on each
table of values that the oracles can give, and in the mean. They add at most 2^23 calls of oracles and one move to a move. -/
def CarriedInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ (Y : Setup) (C : Crated Y) V (A : Listener Y) R, C.Steers → Y.ρ ∈ rows → Y.Δ.Sound R →
  Y.C.card < Y.ρ.T → let F : Funs Y := ⟨φ, C.under V⟩; let D := toModel F (recoded φ A)
  (∀ g, Y.Drawn g → Vets g (V g (C.X g 0).H) → winsTold F g A ≤ fixed g (Y.model.game Y.C (Y.model.unapproved 0) D) True) ∧
  ((∀ g, Y.Drawn g → Vets g (V g (C.X g 0).H)) → chanceTold F A ≤ Y.model.adv (.random (Streams.oracles Y.N)) Y.C (Y.model.unapproved 0) D) ∧
  ∀ q M, (∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Sum.isRight (A x) M) → ∀ x,
    Common.Law.Calls Common.Threshold.Move.isOracle (D x) (q + 2 ^ 23 * M) ∧ Common.Law.Calls (!·.isOracle) (D x) (2 * M)
/-- **The text and the game behind the rewriting and the front reply alike.** For a program with any output, such as all that it saw, the output
and the answered blocks have one law on each table of values that the oracles can give, and each call of the text ends. -/
def RepliesInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ (Y : Setup) (C : Crated Y) V R, C.Steers → Y.ρ ∈ rows → Y.Δ.Sound R → ∀ g, Y.Drawn g →
  Vets g (V g (C.X g 0).H) → ∀ (α : Type) (A : (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Tells Y) α),
  ((fixed g Y.S.setup).bind fun d => (lawWith (hostTold ⟨φ, C.under V⟩ g fun i => (d.2.1 i).1.1.1)
    (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z => (z.1, z.2.broke, z.2.answered)) =
  (fixed g (Y.model.play Y.C fun x => Prod.fst <$> (Prod.fst <$> (A x).serve (recoding φ x.1.1) {}).serve (front φ x.1.1) {})).map fun z => (z.1, false,
    z.2.log.events.filterMap fun | .step _ _ (.inr (.answer id b _, _)) (.inner (.response _), _) _ => some (str id, b) | _ => none)
/-- **The bound in print holds for the text**, with proofs in the crate's bytes and reasons shown, at a listed row with a sound dealer, a
sampler that covers and the caps (Specified), if kappa^-1 and phi have the errors that the game asks. R, spill and Qr are free. -/
def SecureInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ (Y : Setup) (C : Crated Y) V (A : Listener Y) (U : PieceSet Y.ρ) j q M, C.Steers →
  (∀ g, Y.Drawn g → Vets g (V g (C.X g 0).H)) → Y.G.Specified Y.n → Y.C ⊆ U.1 → Y.shape.Sharp Y.ρ →
  (∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Sum.isRight (A x) M) →
  q + 2 ^ 23 * M ≤ Y.n.q → 2 * M ≤ Y.n.qM → Y.n.total ≤ 2 ^ 180 →
  let F : Funs Y := ⟨φ, C.under V⟩; Bounded (toModel F (recoded φ A)) U j (chanceTold F A)
/-- **The bound with the choices of Setup.written**, for q₀ calls of oracles and M moves. The functions C and V, the length L and the two
starts stay free. The one premise on keys is that the starts have 21 bits. hardness is the sum of the solver's advantages against SelfTargetMSIS of
ML-DSA-65 and against MLWE with Gaussian deviations 7.2 and 1.475 at T = N, or 1 + 2^-16 times such a sum with grid MLWE down to
7.1982 and 1.4666 at T < N. Neither is the MLWE of ML-DSA. The bound is the coarser form of SecureInBytes. If the total
q₀ + 3 · 2^23 M + 2^23 + 2^17 Qa is at most 2^128 and Qr at most 2^64, the other terms are below 2^-63. -/
def ClosedInBytes : Prop := ∃ φ : Form, φ.Own ∧ ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ listed L C Qa Qs Qr q₀ M,
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → let Y := Setup.written ρ listed reciprocal root L C Qa Qs Qr (q₀ + 2 ^ 23 * M) (2 * M)
  Y.n.total ≤ 2 ^ 180 → ∀ (P : Crated Y) V (A : Listener Y) (U : PieceSet Y.ρ) j, P.Steers → (∀ g, Y.Drawn g → Vets g (V g (P.X g 0).H)) →
  Y.C ⊆ U.1 → (∀ x, Common.Law.Calls Sum.isLeft (A x) q₀ ∧ Common.Law.Calls Sum.isRight (A x) M) →
  let F : Funs Y := ⟨φ, P.under V⟩; let D := toModel F (recoded φ A); let B := solving₅ D U j
  chanceTold F A ≤ printed D U j 204 1.053 0.56 ∧
  (Y.n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → chanceTold F A ≤ 2⁻¹ ^ 63 + 2 ^ (1.2 : ℝ) * max (2⁻¹ ^ 192) (hardness (Γ := Y.G) U B + 2⁻¹ ^ 199)) ∧
  ∀ o k, Common.Law.Calls (fun _ => true) (B o k) (Y.n.total + 2 ^ 22 * Qa)
/-- Witness: at each row such functions exist, with the game's steering and a verifier as the bounds ask. -/
def CratedMet : Prop := ∀ Y : Setup, Y.ρ ∈ rows → ∃ (C : Crated Y) (V : Y.Tables → Hash → Input → Bytes → Option Bool), C.Steers ∧
  ∀ g, Y.Drawn g → Vets g (V g (C.X g 0).H)
/-- Witness: the premises of SecureInBytes, at some R up to 1.55, and of ClosedInBytes with its second clause hold together at each row, with all
sets listed, T - 1 corrupt parties, 2^127 calls and 2^99 moves. In the proof the adversary makes no call. -/
def ClosedMet : Prop := ∀ ρ ∈ rows, ∃ a b, Starts a b ∧ ∃ U : PieceSet ρ,
  let Y := Setup.written ρ (fun _ => True) a b (2 ^ 40) U.1 (2 ^ 72) (2 ^ 64) (2 ^ 64) (2 ^ 127 + 2 ^ 23 * 2 ^ 99) (2 * 2 ^ 99)
  (∃ (C : Crated Y) (V : Y.Tables → Hash → Input → Bytes → Option Bool), C.Steers ∧ ∀ g, Y.Drawn g → Vets g (V g (C.X g 0).H)) ∧
  Y.n.total ≤ 2 ^ 128 ∧ (∃ r ≤ 1.55, Y.G.Specified { Y.n with R := r }) ∧ Y.shape.Sharp Y.ρ ∧
  ∃ A : Listener Y, ∀ x, Common.Law.Calls Sum.isLeft (A x) (2 ^ 127) ∧ Common.Law.Calls Sum.isRight (A x) (2 ^ 99)

end Refine.Glaze.Play
