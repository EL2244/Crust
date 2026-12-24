import KeyMoves.Statement.Claims
import MoulinTables.Statement.Claims

/-! # Moves of a key on rows: Frazil on many working keys

Steps 2 and 5 of Theorem 5 of proofs/key-moves-by-rows.md, for Frazil in three rounds over its ideal steps (`MoulinTables`, whose model and limits hold here: classical oracles, and
`t` is given). One key serves under many working keys. Each has a profile, sets `C ⊆ C⁺`, a book and items of its own, and an oracle `H₊` of its own, since
labels hold its name. All share the key, the hash, one ranking of offsets and one cap `Q` on attempts. A message is signed once it is signed under some working key.

The first claim fixes the working keys ahead. The second lets the real steps of set-ups, rows and loads run beside them on this key, and a working key
serves only at places that hold it. This join is side by side. The ideal steps run on the true key, and they read no point, piece, seed or pair key of the
moves. So a set-up that leaked only the streams of the signer would not break the claim. The files `Engine`, `EngineGame` and `EngineClaim` hold the join that
reads them. The join has content on seeds only, at `N = 3f + 1` from 4 to 25. For large groups each set-up has the kind pairs, so no place holds a working key, no call
that signs is open, and `Rule.Ok` asks nothing of the profiles.

**Against that theorem.** A book, a vault and an oracle `H₊` for each working key stand for the rule that items, marks, names and labels hold its name. The cap is
a count over all committees that the game enforces, which stands for the premise on `Q`. The claims are for one key number `g`, whose public key shows from the
start. The adversary hands in all other keys, it reads points and pieces under no key, and the union over key generations in step 4 has no claim. The added
error is a small part of `ε_mov`. The table game leaves out `Kem`, `Col`, `Leaf`, a forgery term for each link key, the terms `2 Q_h^2 2^-512` and
`2 Q_h 2^-256` of set-ups and the term for layouts at each load. It counts no ciphertexts and has no cap `r_ct`.

**Cost.** Running time is not counted. The forger runs the adversary once, and `ForgerAllCalls` counts its calls of the hash. Beside the moves it runs each act
with zeros for key number `g`. Most acts have no count, and one act `bare` among 25 lines reads 735,471 entries of the table. The forger drops the result of the test at
the end and need not run it. It runs `H`, the rings, the layout, the picks and the rule, which are any maps, so the claims have content only where these are
cheap. Names have no collision on whole words, so they are no strings of 64 bytes, and written names must share their parts. -/
noncomputable section
namespace KeyMoves
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Book Vault Call Ask keeper floor Row)
open MoulinCores (bits smoothFactor)

/-- What is fixed for one working key. -/
structure Crew where (p : MoulinTables.Profile) (C C' : Finset p.Party)
def Crew.Ok (c : Crew) (rank : Mat → Moulin.Digits → Fin 16 → Fin 8192) : Prop := c.p.Ok ∧ c.p.rank = rank ∧ c.C ⊆ c.C' ∧ #c.C' ≤ c.p.f

section Many
variable {ι : Type} (s : ι → Crew) (Q : ℕ)
abbrev CrewCalls := (i : ι) × Call (s i).p
abbrev CrewCalls.Reply (x : CrewCalls s) : Type := x.2.Reply
abbrev Forger (α : Type) := Prog (Bytes ⊕ CrewCalls s) (Two (fun _ => Out) (CrewCalls.Reply s)) α
abbrev VaultCalls := (i : ι) × Ask (s i).p
abbrev VaultCalls.Reply (x : VaultCalls s) : Type := x.2.Reply
/-- The books, and the number of attempts that were committed under all working keys. -/
abbrev Books := ((i : ι) → Book (s i).p) × ℕ
/-- The adversary with the honest preparers of all working keys around it. -/
def aroundAll {α : Type} (A : Forger s α) : Prog (Bytes ⊕ VaultCalls s) (Two (fun _ => Out) (VaultCalls.Reply s)) (α × Books s) :=
  let ask := call (R := Two (fun _ => Out) (VaultCalls.Reply s))
  A.serve (fun
    | .inl x, B => (·, B) <$> ask (.inl x)
    | .inr ⟨i, x⟩, B => (fun r => (r.1, update B.1 i r.2, B.2 + r.2.tries - (B.1 i).tries)) <$>
      (Book.step (s i).C (s i).C' (Q - B.2 + (B.1 i).tries) x (B.1 i)).via fun | .inl y => ask (.inl y) | .inr y => ask (.inr ⟨i, y⟩)) (fun _ => {}, 0)
/-- The adversary wins with a valid signature on a message that is signed under no working key, once the key has passed its test. -/
def gameMany (A : Forger s (Bytes × Sig)) : P Prop := do
  let key ← sample (KeyOnly.ideal Stock.key)
  let (((msg, σ), B), _) ← (aroundAll s Q A).serve (σ := (i : ι) → Vault (s i).p) (fun
    | .inl x, V => (·, V) <$> call x
    | .inr ⟨i, x⟩, V => (fun r => (r.1, update V i r.2)) <$> sample (Vault.answer key x (V i))) fun _ => {}
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ (∃ i, (B.1 i).key ≠ none) ∧ ∀ i, msg ∉ (B.1 i).signed)
/-- The simulator of Frazil for each working key, side by side. -/
abbrev bareAll : Signer where
  Call := VaultCalls s
  Reply := VaultCalls.Reply s
  State := (i : ι) → Vault (s i).p
  Side := Unit
  Sim := (i : ι) → MoulinTables.Sim (s i).p
  key := pure 0
  start := fun _ => {}
  step k x V := (fun r => (r.1, update V x.1 r.2)) <$> sample (Vault.answer k x.2 (V x.1))
  valid _ := True
  simStart := fun _ => {}
  sim k x S := (fun r => (r.1, update S x.1 r.2)) <$> MoulinTables.simulate k x.2 (S x.1)
def forgerAll (A : Forger s (Bytes × Sig)) (k : Public) : P (Bytes × Sig) := toNma (bareAll s) (Prod.fst <$> aroundAll s Q A) k
/-- The bound of Frazil for one key, at `h` calls of the hash and `m` other calls. -/
def bound (A : Forger s (Bytes × Sig)) (h m : ℕ) : ℝ := floor Q h m + smoothFactor ^ (3 * Q) * Real.exp (Q * Row.three.loss) *
  (World.rom.nma65 true (forgerAll s Q A) + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512) ^ (1 - 1 / 256 : ℝ)
end Many
/-- **Many working keys add no factor.** -/
def UnforgeableMany : Prop := ∀ (ι : Type) (s : ι → Crew) rank (Q : ℕ) (A : Forger s (Bytes × Sig)) (h m : ℕ), (∀ i, (s i).Ok rank) → Q ≤ 2 ^ 65 →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → Pr (gameMany s Q A) ≤ bound s Q A h m

/-! ## Beside the moves -/
variable {T : Sorts} (D : Design T) (C : Picks T)
/-- A working key: committee, kind and members of its set-up, the name of the set-up and its own name. -/
structure Working (T : Sorts) where (K : Com T) (kind : Kind) (L : Finset ℕ) (su kid : T.Name)
/-- The public rule that gives the profile of the signer, and a crew that stands in for names that no place can hold. Party `j` is line `j + 1`. -/
structure Rule (T : Sorts) where
  profile : Com T → Kind → Finset ℕ → MoulinTables.Profile
  rank : Mat → Moulin.Digits → Fin 16 → Fin 8192
  idle : Crew
/-- The conditions of the signer on each set-up on seeds that passes its tests. In proofs/key-moves-by-rows.md each place tests them, and here they are a premise on the rule. -/
structure Rule.Ok (ρ : Rule T) : Prop where
  idle : ρ.idle.Ok ρ.rank
  fits : ∀ K kind L, K.Ok D → L ⊆ K.all → (D.forest K kind L).Fits D L K kind → kind ≠ .pairs → let p := ρ.profile K kind L
    p.Ok ∧ p.rank = ρ.rank ∧ p.N = K.N ∧ p.f = (D.forest K kind L).degree ∧ p.seeds + 1 = #(D.forest K kind L).family ∧
      (∀ j ∈ p.preparers, j.val + 1 ∈ L) ∧ ∀ a, (∀ i, ∀ j ∈ p.wide a i, j.val + 1 ∈ L) ∧ ∀ i, ∀ j ∈ p.narrow a i, j.val + 1 ∈ L
variable (ρ : Rule T)
/-- The lines of `C` among the members are corrupt, and `C⁺` is the set of the hidden seed. Lines outside `L` hold no seed and take no part. -/
def Rule.crew (w : Working T) : Crew :=
  if w.K.Admissible D ∧ w.L ⊆ w.K.all ∧ (D.forest w.K w.kind w.L).Fits D w.L w.K w.kind ∧ w.kind ≠ .pairs then let p := ρ.profile w.K w.kind w.L
    ⟨p, univ.filter fun j => j.val + 1 ∈ w.K.bad D ∩ w.L, univ.filter fun j => j.val + 1 ∈ C.star D w.K w.kind w.L⟩ else ρ.idle
/-- The place at line `j` holds this working key of key number `g`: a loaded one, or the first one on the set-up of its birth. -/
def Working.Held (w : Working T) (st : State T) (g j : ℕ) : Prop := ∃ p, w.K.line j = some (p, p) ∧ let x := st.place p
  x.seat = some (w.K, j) ∧ w.kind ≠ .pairs ∧ (∃ s ∈ x.setups w.su, s.admitted = true ∧ s.kind = w.kind ∧ s.L = w.L) ∧ ∃ G ∈ x.gen, G.key = g ∧
    ((∃ y ∈ x.works w.kid, y.su = w.su) ∨ w.kid = G.kid ∧ w.kid = D.H (.first g w.su) ∧ (x.rows.lookup w.kid).isSome)
/-- The public key and `H₊` are always open. Another call is open if its party holds the key, or some line if it names no party. -/
def Working.Opens (w : Working T) (st : State T) (g : ℕ) {p : MoulinTables.Profile} : Call p → Prop
  | .key | .plus .. => True
  | .hold j _ | .take j .. | .list j _ | .step j .. | .reclaim j .. | .close j _ | .spend j _ | .restart j => w.Held D st g (j.val + 1)
  | _ => ∃ j, w.Held D st g j
/-- The adversary calls the hash, the signer under any working key, and the steps of the moves. -/
abbrev Joint (α : Type) := Prog ((Bytes ⊕ CrewCalls (ρ.crew D C)) ⊕ Act T) (Two (Two (fun _ => Out) (CrewCalls.Reply (ρ.crew D C))) fun _ => Reply T) α
/-- The moves run inside, on a table of their own and with a record of all states. Key number `g` is `key`, and the adversary hands in all other keys. It
reads no point and no piece. The ideal steps run on the true key whatever is held. So the second value says that some place held a false point or shift at some time. -/
def inside {α : Type} (key : T.V) (g : ℕ) (A : Joint D C ρ α) : Forger (ρ.crew D C) (α × Prop) :=
  let ask := call (R := Two (Two (fun _ => Out) (CrewCalls.Reply (ρ.crew D C))) fun _ : Pos T => Val T)
  aside (fun _ => unif (Val T)) do
  let b ← A.serve (σ := (State T × (ℕ → T.V)) × List (Act T × State T × (ℕ → T.V))) (fun
    | .inl (.inl x), s => (·, s) <$> ask (.inl (.inl x))
    | .inl (.inr ⟨w, x⟩), s => if w.Opens D s.1.1 g x then (·, s) <$> ask (.inl (.inr ⟨w, x⟩)) else pure (x.refuse, s)
    | .inr (.point ..), s | .inr (.piece ..), s => pure (none, s)
    | .inr (.bear g' b key'), s => (noting (keyed (real D C)) (.bear g' b (if g' = g then key else key')) s).via fun z => ask (.inr z)
    | .inr x, s => (noting (keyed (real D C)) x s).via fun z => ask (.inr z)) (({}, 0), [])
  let r ← (falseShifts D b.2.1.2 (statesOf b)).via fun z => ask (.inr z)
  pure (b.1, r ∨ ¬ TrueState D C b.2.1.2 (statesOf b))
/-- The joined game. Key number `g` is the signing key, read as a vector of forms by any map `forms`. The adversary wins by a forgery, or by a false point or
shift at any time. -/
def joined (forms : Pair → T.V) (g Q : ℕ) (A : Joint D C ρ (Bytes × Sig)) : P Prop := do
  let key ← sample (KeyOnly.ideal Stock.key); let s := ρ.crew D C
  let ((((msg, σ), broken), B), _) ← (aroundAll s Q (inside D C ρ (forms key.2) g A)).serve (σ := (i : Working T) → Vault (s i).p) (fun
    | .inl x, V => (·, V) <$> call x
    | .inr ⟨i, x⟩, V => (fun r => (r.1, update V i r.2)) <$> sample (Vault.answer key x (V i))) fun _ => {}
  pure (((← accepts call 55 key.pub.pk msg σ) ∧ (∃ i, (B.1 i).key ≠ none) ∧ ∀ i, msg ∉ (B.1 i).signed) ∨ broken)
/-- **Theorem 5 over the ideal steps of Frazil in three rounds, on seeds.** The bound of Frazil holds at the adversary that runs all moves on a key of zeros,
and the errors of the moves are added once. -/
def UnforgeableMoved : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (ρ : Rule T) (e₁ e₂ e₃ : ℝ) forms (g Q : ℕ)
  (A : Joint D C ρ (Bytes × Sig)) (h m q₁ q₂ q₃ : ℕ),
  D.Ok e₁ e₂ e₃ → C.Ok D → ρ.Ok D → Q ≤ 2 ^ 65 → Law.Calls (fun x => x.isLeft ∧ ∀ y ∈ x.getLeft?, y.isLeft) A h →
  Law.Calls (fun x => ∃ y ∈ x.getLeft?, y.isRight) A m → Law.Calls (Sum.elim (fun _ => false) Act.opensCoin) A q₁ →
  Law.Calls (Sum.elim (fun _ => false) Act.weighs) A q₂ → Law.Calls (Sum.elim (fun _ => false) Act.tests) A q₃ →
  Pr (joined D C ρ forms g Q A) ≤ bound (ρ.crew D C) Q (Prod.fst <$> inside D C ρ 0 g A) h m + (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃)
/-- **The calls of both forgers.** Each calls the hash once for each call of the hash, and at most 544 times for each call of the signer. The moves do not call it. -/
def ForgerAllCalls : Prop :=
  (∀ (ι : Type) (s : ι → Crew) (Q : ℕ) (A : Forger s (Bytes × Sig)) (h m : ℕ) (k : Public), Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
    Law.Calls (fun _ => true) (forgerAll s Q A k) (h + 544 * m)) ∧
  ∀ (T : Sorts) (D : Design T) (C : Picks T) (ρ : Rule T) (g Q : ℕ) (A : Joint D C ρ (Bytes × Sig)) (h m : ℕ) (k : Public),
    Law.Calls (fun x => x.isLeft ∧ ∀ y ∈ x.getLeft?, y.isLeft) A h → Law.Calls (fun x => ∃ y ∈ x.getLeft?, y.isRight) A m →
    Law.Calls (fun _ => true) (forgerAll (ρ.crew D C) Q (Prod.fst <$> inside D C ρ 0 g A) k) (h + 544 * m)

end KeyMoves
