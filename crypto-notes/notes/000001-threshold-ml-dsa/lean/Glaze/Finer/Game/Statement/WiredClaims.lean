import Glaze.Finer.Game.Statement.Wired
-- A copy of `Glaze.Game.Statement.WiredClaims` for cells of 11 bits and more signers.
/-! # Glaze with key generation, on signatures and a KEM: unforgeability

A variant of Corollary 2 (b), with the differences that `Statement/KeyGen` and `Statement/Wired` list, over ideal coins. Runs draw directly, so the terms for their
secrets are absent. The proof has three steps. The game is a *client* of a service that holds the honest secret keys (`Served`). The
service may log signatures, and give uniform keys to the encapsulations of honest parties to greater ones (`Provides`). The simulator `wiring` then plays the game of
`Statement/Generated` (`Seals`). The solvers for the two primitives run the whole game with all random oracles, once. With `h` honest parties there are `h` terms for
signatures and `R₀ C(h, 2)` for the KEM, where proofs/glaze.md has `m` in the place of `h`, since it counts `T - 1` parties as corrupt. Work is not counted: each
solver draws all `R₀ N²` encapsulations at the start (`2^49.3` at `2⁴⁰` runs, and twice as many in `kemTester`) and searches them for each ciphertext. It also runs
all key checks. At 17 of 25 with 18 signers, if zero terms are skipped, the verdicts of all parties on one key take up to `2^54.8` additions, so `2^94.8` at `2⁴⁰` runs and
`2^104.8` at `2⁵⁰` runs. As the programs are written these are `2^58.6`, `2^98.6` and `2^108.6` (computed). At 25 parties the hash terms of key generation are
at most `5200 R₀ q'/2²⁵⁶ + 8 q'²/2⁵¹²` at `q' = q + 2³⁰ qM`, where Corollary 2 (b) of that file gives 683 and 1 for these factors.
The limits that `Statement/Generated` names hold here too. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
variable {Γ : Setting} {α : Type} (π : Suite Γ.ρ) (R₀ : ℕ)

/-! ## The service -/
/-- The encapsulation of a party to another in one of its runs: run, sender and receiver. -/
abbrev Link (Γ : Setting) (R₀ : ℕ) := Fin R₀ × Party Γ.ρ × Party Γ.ρ
inductive Service | sign (i : Party Γ.ρ) (m : Bytes) | verify (i : Party Γ.ρ) (m : Bytes) (s : π.sig.Sig) | link (x : Link Γ R₀)
  | decaps (l : Party Γ.ρ) (c : π.kem.CT)
abbrev Service.Reply {π : Suite Γ.ρ} {R₀ : ℕ} : Service π R₀ → Type
  | sign .. => Option π.sig.Sig | verify .. => Prop | link _ => π.kem.CT × Shared32 | decaps .. => Shared32
/-- The keys of all parties, the encapsulations, and the key that each carries in the ideal service. -/
structure Stock where
  (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK) (link : Link Γ R₀ → π.kem.CT × Shared32) (key : Link Γ R₀ → Shared32)
def stock : Prog Empty Nil (Stock π R₀) := do
  let id ← each _ fun _ => π.sig.keygen; let kem ← each _ fun _ => π.kem.keygen
  let link ← across fun x : Link Γ R₀ => π.kem.encaps (kem x.2.2).1
  let u ← sample (Common.unif (Link Γ R₀ → Shared32))
  pure ⟨id, kem, link, fun x => if x.2.1 < x.2.2 then u x else (link x).2⟩
/-- A program over the service, which gets the public keys. -/
abbrev Client := (Party Γ.ρ → π.sig.PK × π.kem.EK) → Prog (Service π R₀) Service.Reply Prop
variable {π R₀} (C : Finset (Party Γ.ρ))
def Stock.public (z : Stock π R₀) (i : Party Γ.ρ) : π.sig.PK × π.kem.EK := ((z.id i).1, (z.kem i).1)
/-- The listed key for a ciphertext of an honest party to `l`, if `S` holds. Lesser senders come first. -/
def Stock.listed (S : Prop) (z : Stock π R₀) (l : Party Γ.ρ) (c : π.kem.CT) : Option Shared32 :=
  ((univ.toList.filter (fun x : Link Γ R₀ => x.2.1 < x.2.2) ++ univ.toList).find? fun x : Link Γ R₀ => S ∧ x.2.1 ∉ C ∧ x.2.2 = l ∧ (z.link x).1 = c).map z.key
/-- The service, with the list of signed texts. `logs` makes signatures ideal, and `S` the encapsulations. `signer` and `opener` stand for the secret keys. -/
def serving {Q : Type} {R : Q → Type} (logs S : Prop) (z : Stock π R₀) (signer : Party Γ.ρ → Bytes → Prog Q R (Option π.sig.Sig))
    (opener : Party Γ.ρ → π.kem.CT → Prog Q R Shared32) : (x : Service π R₀) → List (Party Γ.ρ × Bytes) → Prog Q R (x.Reply × List (Party Γ.ρ × Bytes))
  | .sign i m, b => if i ∈ C then pure (none, b) else (·, (i, m) :: b) <$> signer i m
  | .verify i m s, b => pure (i ∉ C ∧ π.checks (z.id i).1 m s ∧ (logs → (i, m) ∈ b), b)
  | .link x, b => pure (if x.2.1 ∈ C ∨ x.2.2 ∈ C then z.link x else ((z.link x).1, (z.listed C S x.2.2 (z.link x).1).getD (z.link x).2), b)
  | .decaps l c, b => if l ∈ C then pure (0, b) else (·, b) <$> (z.listed C S l c).elim (opener l c) pure
/-- The chance that the client returns true, with the real or the ideal service. -/
def served (ideal : Prop) (B : Client π R₀) : ℝ := Env.closed.Pr do
  let z ← stock π R₀
  Prod.fst <$> (B z.public).serve (serving C ideal ideal z (fun i m => π.sig.sign (z.id i).2 m) fun l c => pure (π.opens (z.kem l).2 c)) []
/-- The forger for party `i`. It plants the key, and returns the first valid signature on a text that was not signed. From then on it asks for no signature. -/
def signForger [Inhabited π.sig.Sig] (B : Client π R₀) (i : Party Γ.ρ) : π.sig.Forger (Bytes × π.sig.Sig) := fun vk => do
  let z₀ ← closed (stock π R₀)
  let z := { z₀ with id := update z₀.id i (vk, (z₀.id i).2) }
  let ask (m : Bytes) := call (R := Two Nil fun _ => Option π.sig.Sig) (Sum.inr m)
  let h (done : Bool) := serving C True False z (fun j m => if j ≠ i then closed (π.sig.sign (z.id j).2 m) else if done then pure none else ask m)
    fun l c => pure (π.opens (z.kem l).2 c)
  let r ← (B z.public).serve (fun x (s : List (Party Γ.ρ × Bytes) × Option (Bytes × π.sig.Sig)) => (fun y => (y.1, y.2, s.2 <|> match x with
    | .verify j m t => if j = i ∧ π.checks vk m t ∧ (i, m) ∉ s.1 then some (m, t) else none
    | _ => none)) <$> h s.2.isSome x s.1) ([], none)
  pure (r.2.2.getD ([], default))
/-- The distinguisher for the encapsulation `y`. Earlier ones carry their ideal keys, and this one the challenge. -/
def kemTester (B : Client π R₀) (y : Link Γ R₀) (x : π.kem.EK × π.kem.CT × Shared32) :
    Prog (Empty ⊕ π.kem.CT) (Two Nil fun _ => Option Shared32) Prop := do
  let z₀ ← closed (stock π R₀); let l := y.2.2
  let fresh ← closed (across fun _ : Link Γ R₀ => π.kem.encaps x.1)
  let link (a : Link Γ R₀) := if a.2.2 ≠ l then z₀.link a else if a = y then x.2 else fresh a
  let z : Stock π R₀ := { z₀ with
    kem := update z₀.kem l (x.1, (z₀.kem l).2), link
    key a := if a.2.1 < a.2.2 ∧ Fintype.equivFin _ a < Fintype.equivFin _ y then z₀.key a else (link a).2 }
  let ask (c : π.kem.CT) := (·.getD 0) <$> call (R := Two Nil fun _ => Option Shared32) (Sum.inr c)
  Prod.fst <$> (B z.public).serve (serving C True True z (fun j m => closed (π.sig.sign (z.id j).2 m))
    fun j c => if j = l then ask c else pure (π.opens (z.kem j).2 c)) []
/-- The terms for the two primitives. -/
def primitiveTerms [Inhabited π.sig.Sig] (B : Client π R₀) : ℝ := ∑ i ∈ Cᶜ, π.sig.euf Env.closed (signForger C B i) +
  ∑ y : Link Γ R₀ with y.2.1 ∉ C ∧ y.2.2 ∉ C ∧ y.2.1 < y.2.2, π.kem.cca Env.closed (kemTester C B y) + R₀ * #Cᶜ ^ 2 * π.failure

/-! ## The game as a client -/
abbrev OnService (π : Suite Γ.ρ) (R₀ : ℕ) := Prog (Service π R₀ ⊕ Hash₆ Γ) (Two Service.Reply (Hashes₆ Γ))
def service (x : Service π R₀) : OnService π R₀ x.Reply := call (R := Two Service.Reply (Hashes₆ Γ)) (.inl x)
def checkBy (l : Party Γ.ρ) (vk : π.sig.PK) (m : Bytes) (s : π.sig.Sig) : OnService π R₀ Prop :=
  if l ∈ C then pure (π.checks vk m s) else service (.verify l m s)
/-- The primitives through the service, where honest keys are used. -/
def byService (i : Party Γ.ρ) (_ : π.sig.SK × π.kem.DK) : (x : Crypt π) → OnService π R₀ x.Ans
  | .sign m => service (.sign i m) | .verify l vk m s => checkBy C l vk m s
  | .encaps k l ek => if h : l ∉ C ∧ k < R₀ then service (.link (⟨k, h.2⟩, i, l)) else closed (π.kem.encaps ek)
  | .decaps c => service (.decaps i c)
variable (test : Pair → Prop) (n : Numbers) (Qr R : ℕ) (R₀) (A : Adversary (scheme₆ π test) (Claimed π))
/-- The whole game, with all random oracles. -/
def client : Client π R₀ := fun keys =>
  let ora (z : Hash₆ Γ) : OnService π R₀ (Hashes₆ Γ z) := call (R := Two Service.Reply (Hashes₆ Γ)) (.inr z)
  let S := schemeOn test ora (byService C) fun i k => if i ∈ C then k else keys i
  aside laws₆ ((modelOn test ora (byService C) (fun i k => if i ∈ C then k else keys i) R₀ n.Qa n.Qs Qr).game C (forgedOn (checkBy C) R) fun x => (A x).via fun
    | .oracle z => call (Q := Move S) (.oracle (.inr z)) | .step i run y => call (Q := Move S) (.step i run y)
    | .corrupt i => call (Q := Move S) (.corrupt i) | .ideal c y => call (Q := Move S) (.ideal c y))

/-! ## The simulator of the channels -/
/-- Its oracles, the register, and for each run the first message, the keys sent, the view so far and the identifier. -/
structure Bench (π : Suite Γ.ρ) where
  (table : (z : Ora₆ Γ.ρ) → Option z.Ans := fun _ => none) (register : Register π) (count : Party Γ.ρ → ℕ := 0)
  (first : Party Γ.ρ × ℕ → Option (Body Γ.ρ × (Party Γ.ρ → Shared32)) := fun _ => none)
  (view : Party Γ.ρ × ℕ → Option (Trail Γ.ρ × Option (Ident Γ.ρ)) := fun _ => none)
abbrev On₅ (Γ : Setting) (test : Pair → Prop) := Prog (Move (scheme₅ Γ test)) Move.Reply
variable {test R₀} (z : Stock π R₀)
def Bench.read (g : Bench π) (y : Ora₆ Γ.ρ) : On₅ Γ test (y.Ans × Bench π) :=
  (g.table y).elim ((fun v => (v, { g with table := update g.table y (some v) })) <$> sample y.law) fun v => pure (v, g)
def askAs (l : Party Γ.ρ) (x : Ask₅ Γ) : On₅ Γ test (Option x.Ans) := call (Q := Move (scheme₅ Γ test)) (.ideal (some l) x)
/-- The key of the honest party `i` with the corrupt party `l` on the view `v`, if a run of `i` sent the message in `v`. -/
def mixedKey (v : Entries Γ.ρ) (i l : Party Γ.ρ) (g : Bench π) : On₅ Γ test (Option B32 × Bench π) := do
  let some (y : Body Γ.ρ × (Party Γ.ρ → Shared32)) := anyOf fun y => y.1 = v i ∧ ∃ run, g.first (i, run) = some y | pure (none, g)
  let c := π.ofBytes ((v l).tag.1 i); let got := (z.listed C True i c).getD (π.opens (z.kem i).2 c)
  Prod.map some id <$> if i < l then g.read (.link v i l (y.2 l) got) else g.read (.link v l i got (y.2 l))
/-- The pad of a seed between `i` and the corrupt party `l`. -/
def mixedPad (v : Entries Γ.ρ) (i : Party Γ.ρ) (x : PieceSet Γ.ρ × Party Γ.ρ) (g : Bench π) : On₅ Γ test (B32 × Bench π) := do
  let (k, g) ← mixedKey C z v i x.2 g; g.read (.pad (k.getD 0) x.1)
/-- A step of the honest party `i` in the game of `Statement/KeyGen`. The simulator signs what the party signed, and notes its view. -/
def stepping (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₅ Γ) (t : Trail Γ.ρ) (g : Bench π) :
    On₅ Γ test (((Said₅ Γ × Option π.sig.Sig) × List (Note (types₅ Γ))) × Bench π) := do
  let (y, notes) := (← call (Q := Move (scheme₅ Γ test)) (.step i run x)).getD (.quiet, [])
  match y with
  | .signed a => do
    pure (((y, ← closed (π.sig.sign (z.id i).2 (π.text (i, a)))), notes), { g with view := update g.view (i, run) (some (a.elim (·.1) fun _ => t, a.getRight?)) })
  | .inner _ => pure (((y, none), notes), g)
  | .loaded a => pure (((y, none), notes), { g with view := update g.view (i, run) none, register.live := insert a g.register.live })
  | .quiet => pure (((y, none), notes), if x matches .inl (.keygen ..) | .inr (.next _) | .inr (.seal _) | .inr .last then
      { g with view := update g.view (i, run) none } else g)
/-- The step of party `i`. If a signature fails, the input `seal` ends the run. Else the simulator enters the signatures and seeds of corrupt parties. -/
def wiringStep (i : Party Γ.ρ) (run : ℕ) (x : Command (types₅ Γ) ⊕ In₆ π) (g : Bench π) :
    On₅ Γ test (((Said₅ Γ × Option π.sig.Sig) × List (Note (types₅ Γ))) × Bench π) := do
  let g := { g with register.fixed := True }; let keys := g.register.keys
  let checked (a : Party Γ.ρ → Item Γ.ρ) (sigs : Party Γ.ρ → Option π.sig.Sig) (go : On₅ Γ test _) :=
    if ∀ l, ∃ s ∈ sigs l, π.checks (keys l).1 (π.text (l, a l)) s then do let _ ← forMembers C none fun l => askAs l (.sign (a l)); go
    else stepping z i run (.inr (.seal (fun _ => [], 0))) [] g
  match x with
  | .inl (.keygen c a) =>
    if Injective (keys · |>.1) ∧ Injective (keys · |>.2) then
      let e ← each _ fun l => if l = i then pure ([], 0) else Prod.map π.toBytes id <$> if h : l ∉ C ∧ g.count i < R₀ then
        let y := z.link (⟨_, h.2⟩, i, l); pure (y.1, (z.listed C True l y.1).getD y.2) else closed (π.kem.encaps (keys l).2)
      let (y, g) ← stepping z i run (.inl (.keygen c (a.1, (e · |>.1), 0))) [] { g with count := update g.count i (g.count i + 1) }
      pure (y, match y.1.1 with | .signed (.inl b) => { g with first := update g.first (i, run) (some (b.2, (e · |>.2))) } | _ => g)
    else pure (((.quiet, none), []), g)
  | .inl t => stepping z i run (.inl t) [] g
  | .inr (.session a y) => stepping z i run (.inr (.session a y)) [] g
  | .inr (.last sigs) =>
    let go := stepping z i run (.inr .last) [] g
    ((g.view (i, run)).bind (·.2)).elim go fun a => checked (fun _ => .inr a) sigs go
  | .inr (.next es sigs) =>
    let some (t, _) := g.view (i, run) | pure (((.quiet, none), []), g)
    let v := (t ++ [es]).step 1
    let pads (P : PieceSet Γ.ρ × Party Γ.ρ → Prop) := (across (M := Prog (PieceSet Γ.ρ × Party Γ.ρ) fun _ => B32) fun x =>
      if x.2 ∈ C ∧ P x then call x else pure 0).serve (mixedPad C z v i) g
    checked (fun l => .inl (t, es l)) sigs do
      if t.length = 0 then
        let _ ← call (Q := Move (scheme₅ Γ test)) (.step i run (.inr (.next es)))
        let (p, g) ← pads fun x => Deals i x.1 ∧ x.2 ∉ x.1.1
        let sealed ← across fun x : PieceSet Γ.ρ × Party Γ.ρ => if ¬ Deals i x.1 ∨ x.2 ∈ x.1.1 ∨ x.2 = i then pure 0 else
          if x.2 ∈ C then (fun s => s.join.getD 0 + p x) <$> askAs x.2 (.read v x.1) else sample (Common.unif B32)
        stepping z i run (.inr (.seal (fun _ => [], sealed))) t g
      else if t.length = 1 then
        let (p, g) ← pads fun x => Deals x.2 x.1 ∧ i ∉ x.1.1
        let _ ← across fun x : PieceSet Γ.ρ × Party Γ.ρ => if x.2 ∈ C ∧ Deals x.2 x.1 ∧ i ∉ x.1.1 then
          askAs x.2 (.send v x.1 i ((es x.2).tag.2 (x.1, i) - p x)) else pure none
        stepping z i run (.inr (.next es)) t g
      else stepping z i run (.inr (.next es)) (t ++ [es]) g
variable (test R₀)
/-- How the simulator answers the moves of the adversary. A mask under the key of an honest and a corrupt party is that of the ideal channel. -/
def wirer : (x : Move (scheme₆ π test)) → Log (scheme₆ π test) × Bench π → On₅ Γ test (x.Reply × Log (scheme₆ π test) × Bench π)
  | .oracle (.inl y), g => (·, g) <$> call (Q := Move (scheme₅ Γ test)) (.oracle y)
  | .oracle (.inr (.mask k v a b)), (w, g) => do
    let (i, l) := if a ∈ C then (b, a) else (a, b)
    let (k', g) ← if a < b ∧ i ∉ C ∧ l ∈ C then mixedKey C z v i l g else pure (none, g)
    if k' = some k then (·.getD 0, w, g) <$> askAs l (.mask v i) else (fun r => (r.1, w, r.2)) <$> g.read (.mask k v a b)
  | .oracle (.inr y), (w, g) => (fun r => (r.1, w, r.2)) <$> g.read y
  | .corrupt _, g => pure (none, g)
  | .ideal c x, (w, g) => if ∀ i ∈ c, i ∈ C then
      let own (x : Ask₆ π) := (fun r => (some r.1, w, { g with register := r.2 })) <$> register (· ∈ C) c x g.register
      match x with
      | .coins a y => if a ∈ g.register.live then (·, w, g) <$> call (Q := Move (scheme₅ Γ test)) (.ideal c (.coins a y)) else own (.coins a y)
      | x => own x
    else pure (none, w, g)
  | .step i run x, (w, g) => if i ∉ C ∧ (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      (fun r => (some r.1, w.add (.step i run x r.1.1 r.1.2), r.2)) <$> wiringStep C z i run x g
    else pure (none, w, g)
/-- The adversary over ideal signatures and channels. At the end it enters the corrupt signatures on the identifier. -/
def wiring : Adversary (scheme₅ Γ test) (Ident Γ.ρ × Bytes × Sig) := fun _ => do
  let z ← closed (stock π R₀)
  let ((x, _, M, σ), _) ← (A ((), fun i => if i ∈ C then some (((z.id i).2, (z.kem i).2), (fun _ => (none, {}), fun _ => none), fun _ => {}, 0) else none)).serve
    (wirer R₀ C test n Qr z) (⟨(), C.toList.map .corrupt⟩, { register := { keys := z.public } })
  let _ ← forMembers C none fun l => askAs l (.sign (.inr x))
  pure (x, M, σ)

/-! ## The claims -/
/-- Guessed keys of encapsulations and of pairs, and first messages that repeat. -/
def wireLoss (N : ℕ) : ℝ := let Q : ℝ := 2 * n.q + 2 ^ (N + 6) * n.qM; 4 * N ^ 2 * R₀ * Q / 2 ^ 256 + Q ^ 2 / 2 ^ 512
def doubled : Numbers := { n with qM := 2 * n.qM }
/-- **The game is a client of the real service.** -/
def Served : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test C n Qr R R₀ (A : Adversary (scheme₆ π test) _),
  generated₆ test C n Qr R R₀ A = served C False (client R₀ C test n Qr R A)
/-- **Lemma G, Games 1 and 2.** For each client, real signatures and encapsulations act as ideal ones. -/
def Provides : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] R₀ C (B : Client π R₀), served C False B ≤ served C True B + primitiveTerms C B
/-- **Pads and masks under hashed keys act as ideal channels.** -/
def Seals : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test C n Qr R R₀ (A : Adversary (scheme₆ π test) _), Γ.ρ ∈ rows → Counted₆ n A →
  served C True (client R₀ C test n Qr R A) ≤ generated test C n Qr R R₀ (wiring R₀ C test n Qr A) + wireLoss R₀ n Γ.ρ.N ∧
  Counted₅ (doubled n) (wiring R₀ C test n Qr A)
/-- **The variant of Corollary 2 (b), on signatures and a KEM.** -/
def UnforgedWired : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) [Inhabited π.sig.Sig] test (C : Finset (Party Γ.ρ)) (n : Numbers) Qr R [NeZero R] R₀
  (U : PieceSet Γ.ρ) j (A : Adversary (scheme₆ π test) _), let n' := doubled n
  Ready Γ test (guessed n') → C ⊆ U.1 → Counted₆ n A →
  generated₆ test C n Qr R R₀ A ≤ primitiveTerms C (client R₀ C test n Qr R A) + wireLoss R₀ n Γ.ρ.N + generationLoss n' R₀ Γ.ρ.N +
    (1 + 2⁻¹ ^ 53) * R * (guessed n').inPrint Qr (lattices U
      (solver' C (guessed n') Qr U j (picking test C n' Qr (planting test C n' Qr R₀ R (wiring R₀ C test n Qr A)))))
/-- **The calls of the client.** It asks each party for at most `8 R₀` signatures and `N R₀` decapsulations. -/
def ClientCalls : Prop := ∀ (Γ : Setting) (π : Suite Γ.ρ) test C n Qr R R₀ (A : Adversary (scheme₆ π test) _) keys i,
  let B := client R₀ C test n Qr R A keys
  Law.Calls (fun | .sign l _ => l = i | _ => false) B (8 * R₀) ∧ Law.Calls (fun | .decaps l _ => l = i | _ => false) B (Γ.ρ.N * R₀)

end Glaze.Game.Generated
