import Aggregate.Statement.Lazy
import Digest.Family.Proof.Formats
/-! # Digests of the family on tables of streams

A key's matrix is read from the output of a hash, which may be short. Here the table holds these outputs, so the hash
is a random function from places to streams. A reduction writes planted matrices over streams of its own. An opening
reads no short stream, so the claims serve forms that keep short streams out of a set of signers: registration or the
verifier refuses them, or the key counts as absent and cannot sign (the registered flat form, by a scheme of its own). A
short stream then costs liveness alone. A form that fixes a table with no short stream pays the chance of one instead. The claims
hold for each source, even one that is always short, and have content where streams are seldom short and where
drawing, reading and writing one is cheap, since each reduction does so at each read. `pairs` is the source of the
ring members modulo `P`, with one pass over 8,600 draws. The source of the flat ring stands with the flat forms. `lweOf`
draws all streams, and `Statement.QuantumLattices` has the form for reads in superposition. Bounds on forgers are `Forgers` and those of
`Statement.OnStreams`. -/
noncomputable section
namespace Aggregate.Streams
open Classical Common Finset Digest.Family Lazy

/-- A stream gives an entry or is short. Writing an entry over a stream can be undone by writing the old entry. Lean
counts no cost of `read` and `write`, which the reductions run. -/
structure Source (E : Type) where
  X : Type
  [finite : Fintype X] [inhabited : Nonempty X]
  read : X → Option E
  write : X → E → X
  read_write : ∀ x G, read (write x G) = (read x).map fun _ => G
  write_back : ∀ x G, write (write x G) ((read x).getD G) = x
attribute [instance] Source.finite Source.inhabited

variable {p : Params} (S : Source (KeyMatrix p)) {Place : Type}
/-- The matrix of a place, where its stream has one. -/
def matrices (T : Place → S.X) (α : Place) : KeyMatrix p := (S.read (T α)).getD 0
/-- Adds `c` to the matrix of a stream. A short stream stays. -/
def add (c : KeyMatrix p) (x : S.X) : S.X := (S.read x).elim x fun G => S.write x (G + c)
theorem add_back (c : KeyMatrix p) (x : S.X) : add S (-c) (add S c x) = x := by
  cases h : S.read x with
  | none => simp only [add, h, Option.elim_none]
  | some G => simpa only [add, h, Option.elim_some, S.read_write, Option.map_some, add_neg_cancel_right, Option.getD_some]
      using S.write_back x (G + c)
@[inherit_doc add]
def addTo (c : KeyMatrix p) : Equiv.Perm S.X := ⟨add S c, add S (-c), add_back S c, fun x => by simpa using add_back S (-c) x⟩
variable [Fintype Place]
variable (Place) in
/-- The member on streams. Its world writes the planted matrices over uniform streams. -/
def digest : DigestScheme Place where
  Entry := S.X
  Value := Value p
  Digits := Digits p
  Trapdoor := Trapdoor p
  limit := p.limit
  Opens T s d X := (∀ α ∈ s, (S.read (T α)).isSome) ∧ Opens p (matrices S T) s d X
  world := (world p Place).bind fun z => (unif (Place → S.X)).bind fun x => .pure (z.1, fun α => S.write (x α) (z.2 α))
  shift α := Equiv.piCongrRight fun β => if β = α then addTo S (Matrix.fromRows 0 (p.Λ • 1)) else 1
  decode K T s d := decode p K (∑ α ∈ s, matrices S T α) d
/-- The trapdoor is narrow for each set within the limit whose streams have matrices. -/
def narrow (K : Trapdoor p) (T : Place → S.X) : Prop := ∀ α s, α ∈ s → #s ≤ p.limit →
  (∀ β ∈ s, (S.read (T β)).isSome) → IsNarrow p (matrices S ((digest S Place).shift α T)) s α K
/-- The advantages against Module-LWE of a test that is run on matrices written over fresh streams. -/
def lweOf (test : (Place → S.X) → Closed Prop) : ℝ :=
  familyLwe p fun G => do let x ← sample (unif (Place → S.X)); test fun α => S.write (x α) (G α)
/-- The same on demand: the planted table entry by entry, and a test that writes each matrix over a stream of its own. -/
def pointwise (Place : Type) [Fintype Place] : Pointwise (digest S Place) where
  Secret := (family p Place).Secret
  Coins := (family p Place).Coins × S.X
  trapdoor := (family p Place).trapdoor
  make k c := S.write c.2 ((family p Place).make k c.1)
  bump := addTo S (Matrix.fromRows 0 (p.Λ • 1))
@[inherit_doc pointwise]
def written (test : Prog Place (fun _ => S.X) Prop) : Prog Place (fun _ => KeyMatrix p) Prop :=
  aside (fun _ : Place => unif S.X) (test.via fun β => do
    let G ← call (R := Two _ _) (.inl β); pure (S.write (← call (R := Two _ _) (.inr β)) G))

variable (Place) in
/-- **Streams change no term.** Narrow trapdoors decode if the modulus has room, and are at least as likely as on matrices. A test of the planted table
breaks Module-LWE, on the whole table or on demand, where `m` reads take `width · m` samples. -/
def Carries : Prop :=
  (Room p → (digest S Place).Binds (narrow S)) ∧
  (digest S Place).wide (narrow S) ≤ (familyDigest p Place).wide (allNarrow p) ∧
  (∀ test, (digest S Place).gap test ≤ lweOf S test) ∧ (pointwise S Place).Lawful ∧
  ∀ test : Prog Place (fun _ => S.X) Prop,
    gap (pointwise S Place).make test ≤ ∑ r, Lazy.lwe p (Lazy.mix p r (written S test)) ∧
    ∀ r m, test.Calls (fun _ => true) m → (Lazy.mix p r (written S test)).Calls (fun _ => true) (p.width * m)

variable (Place) in
/-- **With room and slack, each trapdoor decodes,** as on matrices. -/
def Exact : Prop := Room p → Slack p → (digest S Place).Binds ⊤
variable (Place) in
/-- **Forgers.** The three bounds with a digest hold for each form on streams, for classical adversaries that read
streams by calls. -/
def Forgers : Prop := ∀ (Γ : Scheme) [Inhabited Γ.Sig] (F : Form Γ (digest S Place)) U names (B : Reader F U),
  Lazy.Bounds (pointwise S Place) names B fun test => ∑ r, Lazy.lwe p (Lazy.mix p r (written S test))

/-- The values of a pair of ring elements, the upper element first. -/
def values {limit : ℕ} (G : KeyMatrix (ring limit)) (i : Fin 8192) : ZMod Digest.P :=
  G (if i.val < 4096 then .inl 0 else .inr 0) 0 (.ofNat 4096 i.val)
theorem pair_values {limit : ℕ} (G : KeyMatrix (ring limit)) : pair (values G) = G := by
  ext t c u
  have hu : u.val < 4096 := u.isLt
  have key (a : ℕ) (t : Row (ring limit)) (h : a < 8192) (ht : (if a < 4096 then .inl 0 else .inr 0) = t)
      (e : a % 4096 = u) : values G (.ofNat _ a) = G t 0 u := by
    simp only [values, Fin.val_ofNat, Nat.mod_eq_of_lt h, ht]
    exact congrArg _ (Fin.ext e)
  obtain rfl : c = 0 := Subsingleton.elim _ _
  rcases t with t | t <;> obtain rfl : t = 0 := Subsingleton.elim _ _
  · exact key (0 + u) _ (by omega) (if_pos (by omega)) (by omega)
  · exact key (4096 + u) _ (by omega) (if_neg (by omega)) (by omega)
/-- The streams of the ring members modulo `P`: 8,600 draws, of which the first 8,192 that are kept give a pair. -/
def pairs (limit : ℕ) : Source (KeyMatrix (ring limit)) where
  X := Draws 8600
  read x := (valuesOf 8192 x).map pair
  write x G := plantIn x (values G)
  read_write x G := by simp only [valuesOf_plantIn, Option.map_map, Function.comp_def, pair_values]
  write_back x G := by
    have := congrArg Prod.fst (exchangeIn_involutive (x, values G))
    have e (v) : values (limit := limit) (pair v) = v := (pair_bijective limit).1 (pair_values _)
    cases h : valuesOf 8192 x <;> simpa only [exchangeIn, h, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some, e] using this
/-- **Such a stream is seldom short.** For a list of `n` places the chance is at most `n` times this bound. -/
def Seldom : Prop := ∀ limit,
  Digest.chance ((unif (pairs limit).X).map fun x => ((pairs limit).read x).isNone) ≤ 2⁻¹ ^ 240
end Aggregate.Streams
