import MoulinUnaided.Statement.EngineWire
/-! # The engine's running digest on bytes

The term for collisions of `Statement/EngineWire` reads the hash on whole replies of the model, with the fields that a round does not use, and on whole
tasks. A digest that skips a field puts this term at 1 for a network that varies it (`Needed` shows this for the count of a batch, which Glaze's task does not
hold). A network on bytes cannot vary such a field: a party parses a reply by its place in the session. Here the hash is a function `H` of what a writing makes of each input, and the writing fixes a reply only among those
that have the form of one place of one session. A network that speaks in these forms (`Speaks`) has the term for collisions under the chance of a named
solver against `H` (`OnBytes`). The claim covers sessions that move no key, from any matrices at the start.

*Left out:* resharing, and the specified bytes. The writing is any one that has the five properties below. It reads neither the session nor the place, so bytes
that depend on them are an instance only if a formed reply carries its shape in an unused field (`Bytes/Tested`). The reading at the specification is for batches: in a
key generation it gives Encrypt and the chain two values where the model has one. The specification forms what the model calls the
name with more than one call of its hash (the name of the task, the session identifier and the reply that lists the nonces), so `H` on names stands for these
calls together. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α B : Type}

/-- The inputs of the hash: a name, a digest with a reply, or the rest of a reply. -/
abbrev Hashed (G : Setup) := (Name G ⊕ Piece × Common G) ⊕ Common G
/-- What is written for each input, and the forms of names and of replies by session and place. What is written fixes a formed name, the label, the last
digest, and a reply among those of one place. Only a resharing hashes the rest of a reply, so here its writing is one to one under a label of its own. -/
structure Writing (G : Setup) (B : Type) where
  (write : Hashed G → B) (Named : Name G → Prop) (Form : Name G → ℕ → Common G → Prop)
  name : ∀ s s', Named s → Named s' → write (.inl (.inl s)) = write (.inl (.inl s')) → s = s'
  label : ∀ s x, write (.inl (.inl s)) ≠ write (.inl (.inr x))
  digest : ∀ x x', write (.inl (.inr x)) = write (.inl (.inr x')) → x.1 = x'.1
  reply : ∀ s k d c c', Form s k c → Form s k c' → write (.inl (.inr (d, c))) = write (.inl (.inr (d, c'))) → c = c'
  rest : ∀ r y, write (.inr r) = write y → y = .inr r
variable (W : Writing G B) (H : B → Piece)

/-! ## A network that speaks in form -/
/-- What the network knows of each run from its own moves and their answers: the task, the nonces and the number of replies taken. -/
structure Told (G : Setup) where (tasks : List (Task G)) (nonces : ℕ → Option (Party G → ℕ ⊕ ℕ)) (place : ℕ → ℕ)
def Told.empty : Told G := ⟨[], fun _ => none, fun _ => 0⟩
def Told.after (τ : Told G) : (x : Move F Γ) → x.Reply → Told G
  | .start _ t, true => { τ with tasks := τ.tasks ++ [t] }
  | .begin c ns, some _ => { τ with nonces := update τ.nonces c (some ns) }
  | .reply c .., some _ => { τ with place := update τ.place c (τ.place c + 1) }
  | _, _ => τ
/-- A start names a task that moves no key. Names are formed, also that of a run before its first reply, which lists no nonce. A reply, as the party keeps
it, has the form of its place. -/
def Told.Fits (τ : Told G) : Move F Γ → Prop
  | .start _ t => t.new ⊆ t.old ∧ (∀ a b c e, t.kind ≠ .hand a b c e) ∧ W.Named (t, fun _ => .inr 0)
  | .begin c ns => ∀ t ∈ τ.tasks[c]?, W.Named (t, ns)
  | .reply c r .. => ∀ t ∈ τ.tasks[c]?, ∀ ns ∈ τ.nonces c,
      W.Form (t, ns) (τ.place c) (bare { r with nonces := if τ.place c = 0 then ns else r.nonces })
  | _ => True
/-- Each move on each path fits. -/
def Speaks : Prog (Move F Γ) Move.Reply α → Told G → Prop
  | .ret _, _ => True
  | .draw _ k, τ => ∀ b, Speaks (k b) τ
  | .ask x k, τ => τ.Fits W x ∧ ∀ y, Speaks (k y) (τ.after x y)

/-! ## The game and the solver -/
variable (ρ : Rules G) (L : Limits) (w₀ : Crs G → Desk G) (K : After F α)
/-- `openGame`, where the channel code starts from `w₀`. -/
def openFrom (A : Attacker F Γ α) : Open K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (Prod.fst <$> (A (i, s)).serve (wire L s.W) (w₀ s)).serve (below ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.1.2).via fun y => .ask (.inl y) .ret
/-- The run of `toHash`. It returns two different writings of inputs that were met, with one value of `H`. -/
def toBytes (D : Open K Γ Prop) : Prog K.Z K.V (B × B) := do
  let (_, T) ← D.serve (keeps fun _ => unif _) fun _ => none
  let Met b := ∃ y x, T x ≠ none ∧ Γ.Hashes y x.2 ∧ b = W.write y
  let b₀ := W.write (.inr ⟨{}, fun _ => .inr 0, fun _ => [], 0⟩)
  pure (if h : ∃ p : B × B, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ H p.1 = H p.2 then h.choose else (b₀, b₀))

/-! ## The claims -/
/-- **The term for collisions, on bytes.** -/
def OnBytes : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α B : Type) (W : Writing G B) (H : B → Piece) ρ L w₀ (K : After F α) (A : Attacker F Γ α),
  Γ.hash = H ∘ W.write → (∀ s, (w₀ s).nonces = fun _ => none) → (∀ x, Speaks W (A x) .empty) → let D := openFrom ρ L w₀ K A
  collision (.random K.ν) (fun y => pure (Γ.hash y)) (toHash K D) ≤ collision (.random K.ν) (fun b => pure (H b)) (toBytes W H K D)
/-- The game of `Statement/EngineWire` is such a game. -/
def Own : Prop := ∀ (G : Setup) (F : Face G) (Γ : Suite G) (α : Type) ρ L (K : After F α) (A : Attacker F Γ α),
  openGame ρ L K A = openFrom ρ L (fun _ => ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩) K A
end MoulinUnaided.EngineWire.Bytes
