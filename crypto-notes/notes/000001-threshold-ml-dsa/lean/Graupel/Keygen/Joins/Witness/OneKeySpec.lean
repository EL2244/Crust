import Graupel.Keygen.Joins.Statement.Moving
import Graupel.Keygen.Joins.Witness.FormsSpec
import Graupel.Keygen.Joins.Witness.OwnSpec
import Graupel.Witness.IdealKeygen.Resharing.Spec
/-! # The games with one KEM key can be won, and their new parts do work

The first claims tie OneKey to Own and show that the games of OneKey, Moving and Sides can be won. In the game of all rounds the chance is
shown to be positive and no more, along the one path of OwnSpec, with honest parties alone, a constant PRF of coins and a KEM that never
fails. A guess wins there too. The forger has unbounded time and sends no message, so no claim runs a step of signing or a move of the key.
The controls on a replayed capsule read one step at a given state, and no claim shows that a run reaches this state. No control ends in a
forgery. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.OneKey.Control
open Classical Finset Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins Keygen.Joins.Control
open MoulinUnaided
open Links.Control (Laid)
variable {K₀ P D α : Type} (κ : Capsule K₀) (σ : Slots)

/-! ## The game of all rounds -/
variable (P) in
/-- A later game that makes no call of the exchange. -/
def lift (F : After D α) : Opener κ σ P D α :=
  { F with answer x s := (F.answer x s).via fun z => call (Sum.inl z), last a s := (F.last a s).via fun z => call (Sum.inl z) }
abbrev Each (p : ∀ T N C R (J : Joint (Program.setup T N C R)) (K₀ P : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀]
    [Inhabited K₀] (_ : Fin σ.U → Fin N) (_ : K₀ → Written.Input (OnKem.format J) κ → Key) (_ : K₀ → P × Fin σ.U × κ.CT → Key), Prop) : Prop :=
  ∀ T N C R J K₀ P κ σ [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G H, p T N C R J K₀ P κ σ party G H
/-- **For such a game, the chance is that of Own.** -/
def Lifts : Prop := Each fun _ _ _ _ J _ P κ σ _ _ _ party G H => ∀ loads (α : Type) (F : After J.late.Hist α) Q L n
  (A : Adversary loads (lift P κ σ F) Q H) Φ, forgery L n party G A Φ = Own.forgery L n party G A Φ
/-- **A store is reached and the later game is won**, by the relay of OwnSpec and a program that wins once all parties have stored. -/
def Reached : Prop := ∀ T N R (J : Joint (Program.setup T N ∅ R)) Q n, Program.Sized T N ∅ → 0 < Q → N ≤ n → 23 * N ≤ R →
  ∃ own, let J := { J with own }; ∃ Φ : Rooted J.late, ∀ (α K₀ P : Type) (κ : Capsule K₀) (σ : Slots) (F : Opener κ σ P J.late.Hist α)
  [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G H (a : Fin N → Fin N → Fin σ.n) p k m,
    SureAll (real F H) N p → Few p k m → Laid party a → Injective party → κ.failure = 0 →
    let A := Joins.Control.handing (κ := κ) J (real F H) Q p a
    0 < forgery ⟨0, 0⟩ n party G A Φ ∧ Bounded A (6 + k) 0 (1281 + N + m) (23 * N) 0 ∧ ∀ y, (A y).Calls Sum.isRight (2 * N * N)

/-! ## A replayed capsule -/
variable (P D) in
/-- A later game with one move, which shows H under the secret that host j gets from the capsule c. -/
def probe : Opener κ σ P D Unit :=
  { S := Unit, Q := Fin σ.U × κ.CT × P, R := fun _ => Key, isOracle := fun _ => false, init := (), store := fun _ s => s
    answer x s := (·, s) <$> call (Sum.inr (Channels.Public.half x.1 x.2.1 x.2.2)), last _ _ := pure True }
/-- **The value on the capsule of slot a** is H under the secret that its sender holds in real and in holding, if the capsule does not fail,
and it is uniform in ideal. If the label p meets the context x of a pair, the move shows the half that the sender adds to the key. -/
def Replayed : Prop := Each fun _ _ _ _ J _ P κ σ _ _ _ party G H => ∀ (w : Drawn κ σ) a p g, let F := probe P J.late.Hist κ σ
  let j := σ.host a; let c := (w.2 a).1; let s := Sum.inr ((), w, fun _ => none)
  fixed g (Prod.fst <$> (ideal F party G H).answer (.inl (j, c, p)) s) = unif Key ∧ (κ.decaps (w.1 j).2 c = (w.2 a).2 →
    fixed g (Prod.fst <$> (holding F party G H).answer (.inl (j, c, p)) s) = .pure (H (w.2 a).2 (p, j, c)) ∧
    (real F H).answer (j, c, p) ((), w) = pure (H (w.2 a).2 (p, j, c), (), w) ∧
    ∀ x, (∀ k, H k (p, j, c) = OnKem.half party G k (.inr (.inr x))) →
      (real F H).answer (j, c, p) ((), w) = pure (OnKem.half party G (w.2 a).2 (.inr (.inr x)), (), w))
/-- With labels that meet, a program that compares the two values under one key tells G and H from random. It is no named solver, and on
contexts that no network asks another program does so for each G and H. So this does not show that a term of the bound grows. -/
def Met : Prop := Each fun _ _ _ _ _ _ _ _ σ _ _ _ party G H => ∀ (a : Fin σ.n) y x, (∀ k, H k y = OnKem.half party G k (.inr (.inr x))) →
  1 - 1 / 2 ^ 256 ≤ prfMany (.random Oracle.dist) (joint party G H)
    (.ask (.inr (a, .inr (.inl (.inr y.1, y.2)))) fun u => .ask (.inr (a, .inr (.inr x))) fun v => .ret (u = v))
end Graupel.Keygen.Links.Joins.OneKey.Control

namespace Graupel.Reshare.Joins.Moving.Control
open Classical Finset Function Common Common.Channels Graupel.Keygen Graupel.Keygen.Joins Keygen.Joins.Control
open Links.Joins (OneKey.real OneKey.ideal OneKey.forgery OneKey.Adversary)
open AfterKeygen.Control (after)

/-! ## Resharing under one key -/
abbrev Each (p : ∀ (_ : Count) (E : Evaluator) (L : Line) (kem : Kem) (C : Finset (Seat L)) R
    (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) (σ : Slots) [AddCommGroup Key] (_ : Fin σ.U → Fin (L.n 0))
    (_ : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key) (_ : Prims E L kem.CT), Prop) : Prop :=
  ∀ c E L kem C R J σ [AddCommGroup Key] party G F, p c E L kem C R J σ party G F
/-- **The forger wins after the stores**, on the real keys, on the ideal exchange and after the step back, plain and by points. -/
def Won : Prop := Each fun c E L _ C _ J _ _ party G F => #(bad C 0) < L.t 0 → ∀ msg, let H := fun k (y : _ × _) => half F k y.1
  let All {α : Type} (win : Strong.Win E L (shown C J party G) α) (out : α → α) (f : PK → Sig → α) := let X := opener C J party G F c win out
    Wins (OneKey.real X H) msg f ∧ Wins (OneKey.ideal X party G H) msg f ∧ Wins (held C J party G F c win out) msg f
  All plainGoal id (fun pk s => ⟨⟨pk, committee 0⟩, msg, s⟩) ∧
    ∀ n, 0 < n → All Strong.pointGoal (Keygen.Joins.first n) fun pk s => (⟨pk, committee 0⟩, msg, [s])
/-- **So the game of all rounds is won with positive chance**, if no party of committee 0 is corrupt. The proof takes the relay of OwnSpec. -/
def Reached : Prop := ∀ (c : Count) (E : Evaluator) (L : Line) (kem : Kem) (C : Finset (Seat L)) R
  (J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)) Q n, bad C 0 = ∅ → Program.Sized (L.t 0) (L.n 0) ∅ → 0 < Q → L.n 0 ≤ n →
  23 * L.n 0 ≤ R → ∃ own, let J := { J with own }; ∃ Φ : Links.Rooted J.late, ∀ (σ : Slots) [AddCommGroup Key] (party : Fin σ.U → _) G (F : Prims E L kem.CT) a,
    Links.Control.Laid party a → Injective party → (capsule kem).failure = 0 →
    ∃ A : OneKey.Adversary (fun _ => True) (opener C J party G F c plainGoal id) Q (fun k y => half F k y.1), 0 < OneKey.forgery ⟨0, 0⟩ n party G A Φ ∧
      Links.Joins.Bounded A 10 0 (1281 + L.n 0) (23 * L.n 0) 0 ∧ ∀ y, (A y).Calls Sum.isRight (2 * L.n 0 * L.n 0)
/-- **The premise on hosts can be met.** -/
def Hosts : Prop := ∀ (L : Line) (C : Finset (Seat L)), L.n 0 ≤ 128 → ∃ (σ : Slots) (party : Fin σ.U → Fin (L.n 0)), Injective party ∧
  ∀ i, (∃ u, (0, i) = seat party u) ↔ i ∈ Whole.honest (L.n 0) (bad C 0)
/-- **A capsule of key generation, replayed in round 2 of a move.** If host j is handed the capsule of slot a for its peer k, and the capsule
does not fail, then j forms the pair key from its own half and the secret that the sender of slot a holds. -/
def InMove : Prop := Each fun c E L _ C _ J σ _ party G F => Injective (seat party) → ∀ (α : Type) (win : Strong.Win E L (shown C J party G) α) out
  (b : Board (kem := shown C J party G) F) t (w : Links.Joins.OneKey.Drawn _ σ) a r u caps k y, let m := seat party (σ.host a)
  let x := Sum.inr (.inr (.greetings u caps)); Runs b.stored m → Allowed (kem := shown C J party G) F b.g.log m r x →
  wanted (kem := shown C J party G) F (b.g.state m) r x k = some y → y.1 = (w.2 a).1 → (capsule _).decaps (w.1 (σ.host a)).2 y.1 = (w.2 a).2 →
  Leaves (fun v => ∃ b', v.2.1.1 = .inr b' ∧ (b'.g.state m).2.1.made r k = xor y.2.2 (half F (w.2 a).2 y.2.1))
    ((OneKey.real (opener C J party G F c win out) fun k y => half F k y.1).answer (.inl (m, r, x)) ((.inr b, t), w))
/-- **The forger wins the game of Sides exactly if the keys pass the test**, with no call for γ. -/
def SidesWon : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (Z : Type) (γ : Key → kem.CT → Z → Key) (F : Prims E L (kem.showing γ).CT) C test c d msg,
  Fits C → let A : Sides.Asking F _ := fun y => (after F c d (AfterKeygen.Control.forger F msg) y).via fun x => call (Sum.inl x)
  (∀ y, Law.Calls Sum.isRight (A y) 0) ∧ AfterKeygen.Bounded F (Sides.answered A) 4 2 ∧
    AfterKeygen.forge F C test (Sides.answered A) = IdealKeygen.Control.passes c d
/-- **The term on ML-KEM of IdealKeygen.Resharing is near 1 for the scheme with tables**, if no capsule fails and γ keeps keys apart at the label z. The caller
compares the table with γ under the key of one capsule. So Sides needs terms of its own. -/
def Void : Prop := ∀ (L : Line) (kem : Kem) (Z : Type) (γ : Key → kem.CT → Z → Key) (s : Seat L) z,
  (∀ k ∈ kem.keygen.support, ∀ u, kem.decaps k.2 (kem.encaps k.1 u).1 = (kem.encaps k.1 u).2) → (∀ c, Injective (γ · c z)) →
  let B (ek : Seat L → (kem.showing γ).EK) : Prog (KemCall L kem.CT) KemCall.Ans Bool :=
    .ask (.enc s) fun y => .ret (decide ((ek s).2 y.1 z = γ y.2 y.1 z))
  1 - 1 / 2 ^ 256 ≤ (kems L (kem.showing γ) true).chance B - (kems L (kem.showing γ) false).chance B
end Graupel.Reshare.Joins.Moving.Control

namespace Graupel.Keygen.Joins.Control
def OneKeyWon : Prop := Links.Joins.OneKey.Control.Lifts ∧ Links.Joins.OneKey.Control.Reached ∧ Reshare.Joins.Moving.Control.Won ∧
  Reshare.Joins.Moving.Control.Reached ∧ Reshare.Joins.Moving.Control.Hosts ∧ Reshare.Joins.Moving.Control.SidesWon
def OneKeyControls : Prop := Links.Joins.OneKey.Control.Replayed ∧ Links.Joins.OneKey.Control.Met ∧ Reshare.Joins.Moving.Control.InMove ∧
  Reshare.Joins.Moving.Control.Void
end Graupel.Keygen.Joins.Control
