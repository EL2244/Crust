import Ml87.Glaze.Centred.Statement.Names
import Ml87.Glaze.Joined.Statement.Honest
import Ml87.Glaze.Joined.Statement.List
-- A copy of `Glaze.Joined.Statement.Names` at the constants of ML-DSA-87.
/-! # The joined form: files, their test and their names

Section 4 of specs/glaze-joined.md with sections 6 and 7 of specs/glaze-centred.md, and lemma N3 as section 4 of proofs/glaze-joined.md reads it. In the layers below, the adversary names the file of each pool, and
one steering name has one file. Here each party installs files, keeps each under its *steering name*, and finds the file of a pool by the name in the request. The adversary has each party install any string at
any time, so approval (B1) is no premise. `unnamed` runs the installs itself and names the files to the game below. The claim holds over each protocol whose first request of a pool names an order (`Below`).

**Ideal here.** The hashes under basis, rate, rate-picks and steer-name are random oracles on typed inputs. The stream of a trial answers with the values that Rate reads from it.
**Differences from the specification.** At each install the adversary lets the party run Rate or hands it a digest of picks as a kept pass, true or false. A request that a party refuses counts against the
caps. The tests on the forms of `t₁`, `t₀` and `u₀` are left out, since these values are typed and come from the dealer. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {α : Type}

/-! ## The layer below -/
/-- A protocol on the dealt key: its further oracles, messages, states and resource, the first request of a pool, and how requests and replies are read for the caps. -/
structure Below (Γ : Setting) : Type 1 where
  {O : Type} {RO : O → Type} (ν : (z : O) → PMF (RO z)) (In Out State Shared Ask : Type) (Ans : Ask → Type)
  setup : Prog (Bytes ⊕ O) (Two (fun _ => Common.Out) RO) ((types Γ).Pub × (Party Γ.ρ → State) × Shared)
  step : Party Γ.ρ → ℕ → Command (types Γ) ⊕ In → Unit → State → Prog ((Bytes ⊕ O) ⊕ Ask) (Two (Two (fun _ => Common.Out) RO) Ans) ((Out × List (Note (types Γ))) × State)
  ideal : (Party Γ.ρ → Prop) → Option (Party Γ.ρ) → (x : Ask) → Shared → Prog (Bytes ⊕ O) (Two (fun _ => Common.Out) RO) (Ans x × Shared)
  (list : Sid → Finset (Party Γ.ρ) → Order Γ → In) (listed : In → Option (Sid × Order Γ)) (answer : In → Option (Sid × ℕ)) (responds : Out → Prop) (refused : Out)
  reads : ∀ id S B, listed (list id S B) = some (id, B) ∧ answer (list id S B) = none
namespace Below
variable (P : Below Γ)
abbrev world : World := .romWith P.ν
abbrev scheme : Scheme (types Γ) (Bytes ⊕ P.O) (Two (fun _ => Common.Out) P.RO) where
  In := P.In
  Out := P.Out
  State := P.State
  Shared := P.Shared
  Ask := P.Ask
  Ans := P.Ans
  setup := P.setup
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step := P.step
  ideal := P.ideal
  verify _ key M σ := accepts P.world.hash 75 key M σ
variable {P}
/-- The requests for pools so far, and the blocks in which an honest party sent a response. -/
def joins (w : Log P.scheme) : List (Sid × Order Γ) := w.events.filterMap fun | .step _ _ (.inr x) _ _ => P.listed x | _ => none
def answers (w : Log P.scheme) : List (Sid × ℕ) := w.events.filterMap fun | .step _ _ (.inr x) y _ => if P.responds y then P.answer x else none | _ => none
variable (P)
/-- Static corruption of at most `T - 1` parties, the caps on attempts and answered blocks, and one file for each steering name. -/
def model (Qa Qs : ℕ) : Model P.scheme := { Model.static fun c => c.T - 1 with
  allows w _ _
    | .inr x => (∀ y ∈ P.listed x, ∑ p ∈ insert y (joins w).toFinset, p.2.size ≤ Qa ∧ ∀ p ∈ joins w, p.2.sn = y.2.sn → p.2.file = y.2.file) ∧
        ∀ y ∈ P.answer x, #(insert y (answers w).toFinset) ≤ Qs
    | _ => True }
def advantage (n : Numbers) (C : Finset (Party Γ.ρ)) (A : Adversary P.scheme (Forgery (types Γ))) : ℝ :=
  let M := P.model n.Qa n.Qs; M.adv P.world.env C (M.unapproved 0) A
end Below
/-- At most `q` oracle calls and `qM` other moves. -/
def Moves {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (n : Numbers) (A : Adversary 𝒮 α) : Prop :=
  ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM

/-! ## The test of a file -/
/-- A steering name: the number of a row and a digest. -/
abbrev Sn := ℕ × Dig
inductive Ora₇
  | basis (rho : Rho) (file : Bytes) | trial (bd : Dig) (record : List ℤ) (r : Fin 1024) | picks (l : Fin 1024 → Dig) | name (record : List ℤ) (bd pd : Dig)
abbrev Ora₇.Ans : Ora₇ → Type | trial .. => Named.Trial | basis .. | picks _ | name .. => Dig
def Ora₇.law : (z : Ora₇) → PMF z.Ans
  | trial .. => given (Common.unif Named.Trial) fun x => ∀ a j, 2 ^ 28 ≤ (x.2.2.2 a j).1.val
  | basis .. | picks _ | name .. => Common.unif _
/-- A program that calls the verifier's hash and these oracles. -/
abbrev Public₇ := Prog (Bytes ⊕ Ora₇) (Two (fun _ => Out) Ora₇.Ans)
def ora₇ (z : Ora₇) : Public₇ z.Ans := call (R := Two (fun _ => Out) Ora₇.Ans) (.inr z)
/-- One trial under the rules `R` and the matrix `a`: whether it passes, and the commitment hash of its pick, or zero bytes. The rules read a vector `t` whose low part is `t₀'`. -/
def rateTrial (L : Line) (R : Rules) (a : Rho × Mat) (x : Named.Trial) : Public₇ (Prop × Dig) := do
  let t₀ : Common.Vec 8 ℤ := fun i => (x.2.2.1 i).val - 4095; let k : Public := (a, modq (t₀ + 8192))
  let some p ← steered R (fun y => call (R := Two (fun _ => Out) Ora₇.Ans) (.inl y)) k (List.ofFn x.1) x.2.1 | pure (False, 0)
  let e : Common.Vec 8 ℤ := fun i => Named.noise (if i.val < 256 then L.dev₀ else L.dev₂) (x.2.2.2 i.divNat.succ) i.modNat
  let r := R.point k x.2.1 + modq (scale p.c t₀ - e); let h : Common.Vec 8 Bool := fun i => highBits r i ≠ p.high i
  pure ((∀ j : Fin 256, |Named.noise L.dev₁ (x.2.2.2 0) j + p.offset (j.castLE (by norm_num))| < 524288 - 120) ∧
    (∀ i, useHint (h i) (r i) = p.high i) ∧ Common.weight h ≤ 75, p.seed)
/-- **Rate.** It passes if at least the bar of 1,024 trials pass, and then it gives the digest of the picks. -/
def rate (L : Line) (R : Rules) (a : Rho × Mat) (bd : Dig) : Public₇ (Option Dig) := do
  let y ← each 1024 fun r => do rateTrial L R a (← ora₇ (.trial bd L.record r))
  if L.bar ≤ #{r | (y r).1} then some <$> ora₇ (.picks fun r => (y r).2) else pure none
/-- **Install**: (B2), (B3), (B4), and the steering name. A kept pass takes the place of Rate. -/
def install (Γ : Setting) (a : Rho × Mat) (r : ℕ) (file : Bytes) (kept : Option Dig) : Public₇ (Option Sn) :=
  if file.length = 619072 ∧ ∃ S, Γ.Δ.listed S r then do
    let bd ← ora₇ (.basis a.1 file)
    (← kept.elim (rate (Γ.line r) (Γ.rules r file) a bd) (pure ∘ some)).elim (pure none) fun pd => (fun d => some (r, d)) <$> ora₇ (.name (Γ.line r).record bd pd)
  else pure none

/-! ## The steps of a party -/
variable {P : Below Γ}
/-- The files of a party, by their names. -/
abbrev Shelf := Sn → Option Bytes
inductive In₇ (P : Below Γ) | install (row : ℕ) (file : Bytes) (kept : Option Dig) | request (id : Sid) (S : Finset (Party Γ.ρ)) (blocks : ℕ) (sn : Sn) | other (x : P.In)
inductive Said₇ (P : Below Γ) | installed (sn : Option Sn) | inner (y : P.Out)
/-- The input for the step below, or none if the party refuses. A request takes the file that the party installed under the name (B5). -/
def Shelf.inward (s : Shelf) : In₇ P → Option P.In
  | .install .. => none
  | .request id S blocks sn => (s sn).map fun file => P.list id S ⟨blocks, sn.1, sn.2, file⟩
  | .other x => if P.listed x = none then some x else none
/-- One step, where `pub` runs public programs and `below` runs a step of the layer below. -/
def wrapped {Q σ : Type} {R : Q → Type} (a : Rho × Mat) (pub : {β : Type} → Public₇ β → Prog Q R β)
    (below : Command (types Γ) ⊕ P.In → Prog Q R ((P.Out × List (Note (types Γ))) × σ)) (same : σ) (s : Shelf) :
    Command (types Γ) ⊕ In₇ P → Prog Q R ((Said₇ P × List (Note (types Γ))) × σ × Shelf)
  | .inl t => (fun r => ((.inner r.1.1, r.1.2), r.2, s)) <$> below (.inl t)
  | .inr (.install r file kept) => (fun sn => ((.installed sn, []), same, sn.elim s fun x => update s x (some file))) <$> pub (install Γ a r file kept)
  | .inr x => (s.inward x).elim (pure ((.inner P.refused, []), same, s)) fun y => (fun r => ((.inner r.1.1, r.1.2), r.2, s)) <$> below (.inr y)
abbrev Hash₇ (P : Below Γ) := (Bytes ⊕ P.O) ⊕ Ora₇
abbrev Hashes₇ (P : Below Γ) : Hash₇ P → Type := Two (Two (fun _ => Out) P.RO) Ora₇.Ans
def laws₇ (P : Below Γ) : (z : Hash₇ P) → PMF (Hashes₇ P z) | .inl (.inl _) => Common.unif Out | .inl (.inr z) => P.ν z | .inr z => z.law
/-- **The protocol with files and names.** A party also keeps the seed of the matrix with the matrix. -/
abbrev scheme₇ (P : Below Γ) : Scheme (types Γ) (Hash₇ P) (Hashes₇ P) where
  In := In₇ P
  Out := Said₇ P
  State := P.State × (Rho × Mat) × Shelf
  Shared := P.Shared
  Ask := P.Ask
  Ans := P.Ans
  setup := onOracles ((fun r => (r.1, fun i => (r.2.1 i, r.1.1.1, fun _ => none), r.2.2)) <$> P.setup)
  card _ i := i
  given pub h := h = holding pub.1
  coins := pure ()
  step i run x _ s :=
    let ora (z : Hash₇ P) := call (R := Two (Hashes₇ P) P.Ans) (.inl z)
    (fun r => (r.1, r.2.1, s.2.1, r.2.2)) <$> wrapped s.2.1 (fun p => p.via fun | .inl y => ora (.inl (.inl y)) | .inr z => ora (.inr z))
      (fun y => (P.step i run y () s.1).via fun | .inl z => ora (.inl z) | .inr x => call (R := Two (Hashes₇ P) P.Ans) (.inr x)) s.1 s.2.2 x
  ideal bad c x z := onOracles (P.ideal bad c x z)
  verify _ key M σ := onOracles (accepts P.world.hash 75 key M σ)
/-- The requests for pools so far, with blocks and name, and the blocks in which an honest party sent a response. -/
def requests (w : Log (scheme₇ P)) : List (Sid × ℕ × Sn) := w.events.filterMap fun | .step _ _ (.inr (.request id _ b sn)) _ _ => some (id, b, sn) | _ => none
def responses (w : Log (scheme₇ P)) : List (Sid × ℕ) :=
  w.events.filterMap fun | .step _ _ (.inr (.other x)) (.inner y) _ => if P.responds y then P.answer x else none | _ => none
/-- Static corruption of at most `T - 1` parties, and the caps on attempts and answered blocks. -/
def model₇ (P : Below Γ) (Qa Qs : ℕ) : Model (scheme₇ P) := { Model.static fun c => c.T - 1 with
  allows w _ _
    | .inr (.request id _ b sn) => ∑ p ∈ insert (id, b, sn) (requests w).toFinset, p.2.1 * (Γ.line p.2.2.1).K ≤ Qa
    | .inr (.other x) => ∀ y ∈ P.answer x, #(insert y (responses w).toFinset) ≤ Qs
    | _ => True }
def advantage₇ (n : Numbers) (C : Finset (Party Γ.ρ)) (A : Adversary (scheme₇ P) (Forgery (types Γ))) : ℝ :=
  let M := model₇ P n.Qa n.Qs; M.adv (.random (laws₇ P)) C (M.unapproved 0) A

/-! ## The reduction -/
variable (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ)
/-- What the reduction keeps: the log, its oracles and the shelves. -/
abbrev Clerk (P : Below Γ) := Log (scheme₇ P) × ((z : Ora₇) → Option z.Ans) × (Party Γ.ρ → Shelf)
/-- How the reduction answers a move, under the matrix `a`. -/
def clerk (a : Rho × Mat) : (x : Move (scheme₇ P)) → Clerk P → Prog (Move P.scheme) Move.Reply (x.Reply × Clerk P) :=
  let move (x : Move P.scheme) : Prog (Move P.scheme) Move.Reply x.Reply := call x
  let own (z : Ora₇) (T : (z : Ora₇) → Option z.Ans) : Prog (Move P.scheme) Move.Reply (z.Ans × ((z : Ora₇) → Option z.Ans)) :=
    (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
  fun
  | .oracle (.inl z), g => (·, g) <$> move (.oracle z)
  | .oracle (.inr z), (w, T, s) => (fun r => (r.1, w, r.2, s)) <$> own z T
  | .corrupt _, g => pure (none, g)
  | .ideal c x, g => (·, g) <$> move (.ideal c x)
  | .step i run x, (w, T, s) => if i ∉ C ∧ (model₇ P Qa Qs).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let ask (y : Move P.scheme ⊕ Ora₇) := call (R := Two Move.Reply Ora₇.Ans) y
      let (r, T) ← (wrapped a (fun p => p.via fun | .inl y => ask (.inl (.oracle (.inl y))) | .inr z => ask (.inr z))
        (fun y => (fun r => (r.getD (P.refused, []), ())) <$> ask (.inl (.step i run y))) () (s i) x).serve (fun | .inl y, T => (·, T) <$> move y | .inr z, T => own z T) T
      pure (some r.1, w.add (.step i run x r.1.1 r.1.2), T, update s i r.2.2)
    else pure (none, w, T, s)
/-- The adversary of the game below. -/
def unnamed (A : Adversary (scheme₇ P) α) : Adversary P.scheme α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map (·, pub.1.1, fun _ => none))).serve (clerk C Qa Qs pub.1.1) (⟨pub, C.toList.map .corrupt⟩, fun _ => none, fun _ _ => none)

/-! ## The claim -/
/-- The counts below: an install makes fewer than `2²²` calls of the hash. -/
def Numbers.unnamed (n : Numbers) : Numbers := { n with q := n.q + 2 ^ 22 * n.qM }
/-- Two files under one name need a collision under basis or steer-name. -/
def nameLoss (n : Numbers) : ℝ := (n.q + 2 * n.qM) ^ 2 / 2 ^ 512
/-- **Lemma N3.** Names cost their collisions. A forger with installs is a forger that names the file of each pool, for all rules and all strings as files. -/
def Names : Prop := ∀ (Γ : Setting) (P : Below Γ) C (n : Numbers) (A : Adversary (scheme₇ P) _), Moves n A →
  advantage₇ n C A ≤ P.advantage n.unnamed C (unnamed C n.Qa n.Qs A) + nameLoss n ∧ Moves n.unnamed (unnamed C n.Qa n.Qs A)

end Glaze.Game.Joined
