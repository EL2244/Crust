import Ml87.Glaze.MoulinUnaided.Bytes.Statement
import Ml87.Glaze.MoulinUnaided.Statement.EngineWhole
-- A copy of `MoulinUnaided.Bytes.Tested.Statement`, with no constant changed.
/-! # The running digest on bytes: the test of forms, calls for parts, and one call of the hash

Four steps from `Bytes/Statement` towards the digest of a pool (specs/moulin-unaided.md, section 3.1, and specs/glaze.md, section 7).
* `Tests`. A test of forms before the parties makes each network one that speaks in form. It stands for the tests of the specification on tasks and on the form of replies (C1 and C3). It reads
  the task, the nonces and the number of replies of the run in hand, which its party knows. It refuses nothing to a network that speaks in form, and it adds no move.
* `ByParts` and `Padded`. The claim holds in the game by parts, and for the network that draws the pads of the key step.
* `OneCall`. The specification hashes three times before the first reply of the model: for the name of the task, for the session identifier, and for the reply that lists the nonces, which it
  hashes as it does each later reply. For a digest of this build the term ends at two different inputs of single calls of `h`, which stands for both hash functions.
* `ByPlace`. The specified bytes of a reply depend on the session and the place, and the model's hash reads a reply and the last digest alone. So a network in form writes the shape of
  the reply into the field `y`, and repeats the nonces. These entries have no bytes, and a network on bytes knows them.

*Left out:* the bytes of each field, key generation and resharing. A format is fixed before the key is drawn, so the name of the group, a hash of the public key that the specified task holds, is a
constant here, and an honest nonce is a fixed string for each number of a run. That a pool reads no `y` is by reading: each step of its program has `say` false. No run is shown to sign under a
format by place. A refused move may come again, where a party of the specification ends its run. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
open Moulin (Fp)
variable {G : Setup} {F : Face G} {Γ : Suite G} {α B X : Type}

/-! ## Networks that also make other calls -/
/-- Which calls fit, and what the network knows after an answer. -/
structure Ear (G : Setup) {Q : Type} (R : Q → Type) where (Fits : Told G → Q → Prop) (after : Told G → (x : Q) → R x → Told G)
section
variable {Q Z : Type} {R : Q → Type} {V : Z → Type} (E : Ear G R)
/-- Calls of a second family always fit, and they tell nothing. -/
def Ear.beside : Ear G (Two R V) := ⟨fun τ => Sum.elim (E.Fits τ) fun _ => True, fun τ => fun | .inl x, y => E.after τ x y | .inr _, _ => τ⟩
/-- Each call on each path fits, and the end meets `S`. -/
def Ear.Hears : Prog Q R α → Told G → (α → Told G → Prop) → Prop
  | .ret a, τ, S => S a τ
  | .draw _ k, τ, S => ∀ b, Hears (k b) τ S
  | .ask x k, τ, S => E.Fits τ x ∧ ∀ y, Hears (k y) (E.after τ x y) S
/-- The same from the start, with no claim on the end. -/
def Ear.InForm (p : Prog Q R α) : Prop := E.Hears p .empty fun _ _ => True
end
variable (W : Writing G B) (H : B → Piece)
def moves : Ear G (Move.Reply (F := F) (Γ := Γ)) := ⟨Told.Fits W, Told.after⟩

/-! ## The test of forms -/
def refusal : (x : Move F Γ) → Option x.Reply | .start .. => some false | .begin .. | .reply .. => some none | _ => none
/-- A start, a list of nonces or a reply that is not in form is refused. -/
def test (x : Move F Γ) (τ : Told G) : Prog (Move F Γ) Move.Reply (x.Reply × Told G) :=
  let go := (fun y => (y, τ.after x y)) <$> call x
  (refusal x).elim go fun y => if τ.Fits W x then go else pure (y, τ)
/-- The host `g`, which passes other calls on. -/
def passing {Q Z : Type} {R : Q → Type} {V : Z → Type} (g : (x : Q) → Told G → Prog Q R (R x × Told G)) :
    (x : Q ⊕ Z) → Told G → Prog (Q ⊕ Z) (Two R V) (Two R V x × Told G)
  | .inl x, τ => (g x τ).via fun y => .ask (.inl y) .ret
  | .inr y, τ => .ask (.inr y) fun r => .ret (r, τ)
/-- The network behind the test. -/
def behind (A : Attacker F Γ α) : Attacker F Γ α := fun x => Prod.fst <$> (A x).serve (test W) .empty
def behindParts (A : Asker F Γ α) : Asker F Γ α := fun x => Prod.fst <$> (A x).serve (passing (test W)) .empty

/-! ## The game by parts -/
variable (ρ : Rules G) (L : Limits) (w₀ : Crs G → Desk G) (K : After F α)
/-- The game by parts, where the channel code starts from `w₀`. -/
def partsFrom (A : Asker F Γ α) : Open K Γ Prop := parted do
  let s ← constants
  let (i, k) ← toBase (K.init.via fun y => .ask (.inl y) .ret)
  let (a, z) ← (Prod.fst <$> (A (i, s)).serve (wiring L s.W) (w₀ s)).serve (belowParts ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> toBase ((K.last a z.1.2).via fun y => .ask (.inl y) .ret)

/-! ## One call -/
/-- The inputs `B` of the hash, and strings `X`. The session identifier hashes the name of the task with the other parts of the task and the nonces. A link holds the last digest and a
common part. The kinds of input carry different labels. -/
structure Format (G : Setup) (X B : Type) where
  (task : Name G → B) (other roster : Name G → X) (part : Common G → X) (opening link : Piece → X → B) (whole : Common G → B)
  (Named : Name G → Prop) (Form : Name G → ℕ → Common G → Prop)
  name : ∀ s s', Named s → Named s' → task s = task s' → other s = other s' → s = s'
  opens : ∀ d x d' x', opening d x = opening d' x' → d = d' ∧ x = x'
  links : ∀ d x d' x', link d x = link d' x' → d = d' ∧ x = x'
  reply : ∀ s k c c', Form s k c → Form s k c' → part c = part c' → c = c'
  rest : Injective whole
  labels : (∀ d x d' x', opening d x ≠ link d' x') ∧ ∀ r d x, whole r ≠ link d x
variable (V : Format G X B) (h : B → Piece)
/-- The input of the session identifier, of the last call and of all calls for one value of the model's hash. -/
def Format.sid (s : Name G) : B := V.opening (h (V.task s)) (V.other s)
def Format.outer : Hashed G → B
  | .inl (.inl s) => V.link (h (V.sid h s)) (V.roster s) | .inl (.inr (d, c)) => V.link d (V.part c) | .inr r => V.whole r
def Format.Calls (y : Hashed G) (b : B) : Prop := b = V.outer h y ∨ ∃ s, y = .inl (.inl s) ∧ (b = V.sid h s ∨ b = V.task s)
/-- The writing of this format, and the function of three calls on names. -/
def Format.writing : Writing G (B × X × X ⊕ B) where
  write | .inl (.inl s) => .inl (V.task s, V.other s, V.roster s) | .inl (.inr (d, c)) => .inr (V.link d (V.part c)) | .inr r => .inr (V.whole r)
  Named := V.Named
  Form := V.Form
  name s s' a b e := V.name s s' a b (congrArg Prod.fst (Sum.inl.inj e)) (congrArg (·.2.1) (Sum.inl.inj e))
  label _ _ := nofun
  digest _ _ e := (V.links _ _ _ _ (Sum.inr.inj e)).1
  reply s k _ c c' a b e := V.reply s k c c' a b (V.links _ _ _ _ (Sum.inr.inj e)).2
  rest r | .inl (.inl _), e => nomatch e | .inl (.inr _), e => absurd (Sum.inr.inj e) (V.labels.2 _ _ _) | .inr _, e => congrArg _ (V.rest (Sum.inr.inj e)).symm
def Format.thrice : B × X × X ⊕ B → Piece | .inl (b, x, y) => h (V.link (h (V.opening (h b) x)) y) | .inr b => h b
/-- The run of `toHash`. It returns two different inputs of `h` with one value, among those that serve the inputs met. -/
def toCalls (D : Open K Γ Prop) : Prog K.Z K.V (B × B) := do
  let (_, T) ← D.serve (keeps fun _ => unif _) fun _ => none
  let Met b := ∃ y x, T x ≠ none ∧ Γ.Hashes y x.2 ∧ V.Calls h y b
  let b₀ := V.whole ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩
  pure (if e : ∃ p : B × B, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ h p.1 = h p.2 then e.choose else (b₀, b₀))
/-- The term for collisions in the game `D`, on whole replies and on single calls, and a sum `s` with one in the place of the other. -/
def onWhole (D : Open K Γ Prop) : ℝ := collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D)
def onCalls (D : Open K Γ Prop) : ℝ := collision (.random K.ν) (fun b => pure (h b)) (toCalls K V h D)
def swapped (D : Open K Γ Prop) (s : ℝ) : ℝ := s - onWhole K D + onCalls K V h D
/-- A claim for each digest that has a format. -/
def Formatted (claim : ∀ (G : Setup) (_ : Suite G) (X B : Type) (_ : Format G X B) (_ : B → Piece), Prop) : Prop :=
  ∀ G Γ X B V h, Γ.hash = h ∘ V.outer h → claim G Γ X B V h

/-! ## Bytes by place -/
/-- A reply with the shape `y`, the nonces `ns` and no handle. -/
def marked (y : Party G → Fin 6 → Fp) (ns : Party G → ℕ ⊕ ℕ) (c : Common G) : Common G := { c with body.y := y, nonces := ns, handle := 0 }
/-- The signer set and five numbers, such as the count of attempts, the length of the chain and the place. -/
abbrev Shape (G : Setup) := Finset (Party G) × (Fin 5 → Fin (2 ^ 16))
def Shape.code (u : Shape G) : Party G → Fin 6 → Fp := fun j => Fin.cons (if j ∈ u.1 then 1 else 0) fun i => (u.2 i : ℕ)

/-! ## The claims -/
/-- **Each network behind the test speaks in form**, with no more moves of any kind, and the test changes nothing for a network that speaks in form. -/
def Tests : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α B : Type) (W : Writing G B),
  (∀ (A : Attacker F Γ α) x, Speaks W (behind W A x) .empty ∧ (Speaks W (A x) .empty → behind W A x = A x) ∧
    ∀ o n, ((A x).Calls o n → (behind W A x).Calls o n) ∧ (Law.Calls o (A x) n → Law.Calls o (behind W A x) n)) ∧
  ∀ (A : Asker F Γ α) x, (moves W).beside.InForm (behindParts W A x) ∧ ((moves W).beside.InForm (A x) → behindParts W A x = A x) ∧
    ∀ o n, ((A x).Calls o n → (behindParts W A x).Calls o n) ∧ (Law.Calls o (A x) n → Law.Calls o (behindParts W A x) n)
/-- **Other calls do not matter.** A network with private oracles, such as the program that a quantum adversary plays, speaks in form if its moves fit. -/
def Aside : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α B Z : Type) (V : Z → Type) (W : Writing G B) ν,
  (∀ p : Prog (Move F Γ) Move.Reply α, Speaks W p .empty ↔ (moves W).InForm p) ∧
  ∀ p : Prog (Move F Γ ⊕ Z) (Two Move.Reply V) α, (moves W).beside.InForm p → Speaks W (aside ν p) .empty
/-- **The term for collisions in the game by parts, on bytes.** -/
def ByParts : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α B : Type) (W : Writing G B) (H : B → Piece) ρ L w₀ (K : After F α) (A : Asker F Γ α),
  Γ.hash = H ∘ W.write → (∀ s, (w₀ s).nonces = fun _ => none) → (∀ x, (moves W).beside.InForm (A x)) → let D := partsFrom ρ L w₀ K A
  collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) ≤ collision (.random K.ν) (fun b => pure (H b)) (toBytes W H K D)
/-- **The network that draws the pads stays in form.** -/
def Padded : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α B : Type) (W : Writing G B) (Ψ : Wider Γ) (A : Asker F Γ α) x,
  (moves W).beside.InForm (A x) → (moves W).beside.InForm (drawingParts Ψ A x)
/-- **From three calls on names to single calls**, in each game. -/
def OneCall : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α X B : Type) (V : Format G X B) (h : B → Piece) (K : After F α) (D : Open K Γ Prop),
  Γ.hash = h ∘ V.outer h → Γ.hash = V.thrice h ∘ V.writing.write ∧
  collision (.random K.ν) (fun b => pure (V.thrice h b)) (toBytes V.writing (V.thrice h) K D) ≤ onCalls K V h D
/-- **Bytes that depend on the place have a format.** Let `bytes u` fix a reply among those that parse at the shape `u`, but for the three fields that `marked` sets, and let `shape` give the
shape of each place of each session. Then a format with the names and links of `V` writes these bytes, and its forms are the marked replies that parse. -/
def ByPlace : Prop := ∀ (G : Setup) (X B : Type) (V : Format G X B) (bytes : Shape G → Common G → X) (Parses : Shape G → Common G → Prop) (shape : Name G → ℕ → Shape G), 0 < G.n →
  (∀ u c c', Parses u c → Parses u c' → bytes u c = bytes u c' → ∀ y ns, marked y ns c = marked y ns c') → (∀ u c y ns, bytes u (marked y ns c) = bytes u c) →
  ∃ V' : Format G X B, V'.Named = V.Named ∧ (∀ h s, V'.outer h (.inl (.inl s)) = V.outer h (.inl (.inl s))) ∧
    (∀ s k c, V'.Form s k c ↔ ∃ c₀, Parses (shape s k) c₀ ∧ c = marked (shape s k).code s.2 c₀) ∧
    ∀ h d u ns c, V'.outer h (.inl (.inr (d, marked u.code ns c))) = V.link d (bytes u c)
end MoulinUnaided.EngineWire.Bytes
