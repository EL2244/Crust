import RangeKeys.Statement.HashedLazy
import RangeKeys.Statement.Shapes
/-! # Range keys: digests for names, and a shape for each session

This game joins `RangeKeys.Statement.Hashed` and `RangeKeys.Statement.Shapes`. Names are digests, and each session has its own number of
nonces, of kept lots and of spare nonce lots, under those of the setting `G`. All sessions have the key lots of `G`, so lots keep
their numbers. Honest parties must refuse any other number of key lots. The specification's test of range passes 1,024 of them,
so it makes one number a duty of each deployment. One session with another number, on any sound list of this size, takes the
whole run out of every claim, and a sum over these numbers does not bring it back. The adversary names the shape of a session
once, at any time before its first step. In the specification the name of the session binds the shape, which gives the adversary
less. All else is as in the game with digests, with its limits but that of one shape. Its host differs in the moves `shape`,
`turn` and `vouch` alone.

The forger for one shape (`toHashed`) notes the shapes in a sparse table, passes each call of a hash on unchanged, and sends at
most one move for each move. It reads nothing off a name. So the bounds of the game with digests hold here at `toHashed`: the
bound under the rules, as a mean and at one forger, and the four with numbers. The claims under a root
(`RangeKeys.Statement.HashedRoot`) and `Hashed.OneMessage` have no form with shapes. The counts are those of the largest shape that
honest parties pass: 2,710 lots a dealer in place of 433 for 25 places, and 1,225 in place of 207 for 128. With 128 places, 1,024
identities, `w = 2002` and `2^64` moves, this raises the quantum price of names from `2^-115.8` to `2^-109.7` before any call of the
adversary. The encodings and the sampler are free here, and `RangeKeys.Statement.HashedShapesPlain` names them. Runs and a control
are in `RangeKeys.Witness.HashedShapesStatement`. -/
noncomputable section
namespace RangeKeys.HashedShapes
open Common ShortLived RangeKeys.Lists RangeKeys.Hashed Classical Finset Function
open Shapes (Shape Kinds)
open scoped BigOperators
variable {G : Setting} (B : Book G) (Z : Kinds)

/-- The pool in which every name has the corrupt places `S`. -/
abbrev marked (S : Finset (Party G)) := pool B fun _ => S
/-- The setting of the steps in session `κ`, with the corrupt places `S` and the shape `T`. -/
abbrev small (κ : Fin G.U) (S : Finset (Party G)) (T : Shape (bare G)) := Shapes.small (marked B S) (fun _ => T) κ
abbrev Request (κ : Fin G.U) (S : Finset (Party G)) (T : Shape (bare G)) := Turn (small B κ S T) (Z.dealing _)
/-- The naming of a shape, a request in a session, the vouch of a place, and the other moves of the game with digests. -/
inductive Move
  | shape (κ : Fin G.U) (T : Shape (bare G)) | turn (κ : Fin G.U) (S : Finset (Party G)) (T : Shape (bare G)) (t : Request B Z κ S T)
  | vouch (κ : Fin G.U) (i : Party G) (pk : PK)
  | hash (x : Bytes) | commit (e : Label (bare G)) (op : Op) | draw (e : Label (bare G)) (σ : Op) | name (x : Name B)
  | «open» (x : Start B) | other (j : Fin B.n) (x : Members B ⊕ Bytes) (pk : PK) (terms : Bytes) | sign (j : Fin B.n) (m : Bytes)
abbrev Forms (G : Setting) := Fin G.U → Option (Shape (bare G))
/-- As in the game with digests, with the shapes named so far and the state of the steps at each shape. -/
structure State extends Front B where
  (form : Forms G) (steps : (κ : Fin G.U) → (S : Finset (Party G)) → (T : Shape (bare G)) → Full.State (small B κ S T))
  (passed : Set (Fin G.U × ℕ)) (clash : Prop)
variable {B Z}
abbrev Move.Reply : Move B Z → Type
  | shape .. => Unit | turn κ _ _ t => Option (t.move κ).Reply | vouch .. => Option G.Γ.Sig
  | hash _ => Out | commit .. => Dig × Cover (bare G) | draw .. => Z.Bits × Op | name _ => Dig | «open» _ => Unit
  | other .. => Option G.Γ.Sig | sign .. => Option G.Γ.Sig
def Move.isHash : Move B Z → Bool | hash _ | commit .. | draw .. | name _ => true | _ => false
def State.empty : State B := ⟨⟨fun _ => none, []⟩, fun _ => none, fun _ _ _ => (.empty, ∅), ∅, False⟩
/-- A session gets one shape, with the key lots of `G`. -/
def Forms.set (f : Forms G) (κ : Fin G.U) (T : Shape (bare G)) : Forms G :=
  if f κ = none ∧ T.ks = G.ks then update f κ (some T) else f
def State.after (s : State B) (κ S T) (t : Request B Z κ S T) (u : Full.State (small B κ S T)) : State B :=
  { s with steps := update s.steps κ (update (s.steps κ) S (update (s.steps κ S) T u)),
           passed := s.passed ∪ {x | x.1 = κ ∧ t.Passes (s.steps κ S T).1 κ x.2} }
def host (a : Rho × Mat) : (x : Move B Z) → State B → Upper B (Z.dealing G) (x.Reply × State B)
  | .shape κ T, s => pure ((), { s with form := s.form.set κ T })
  | .turn κ S T t, s => if s.form κ = some T ∧ (s.opened κ).map (·.1.bad) = some S then (fun y => (some y.1, s.after κ S T t y.2)) <$>
        lots ((Full.host a (fun _ => ()) (t.move κ) (s.steps κ S T)).via (Shapes.common (Y := marked B S) (sh := fun _ => T) κ))
      else pure (none, s)
  | .vouch κ i pk, s => match (s.opened κ).bind fun x => (x.1.1 i).map (x, ·) with
    | some (x, j) =>
        if ∃ T ∈ s.form κ, (i, pk.encode ++ B.code (B.inner κ x.1.bad)) ∈ (s.steps κ x.1.bad T).1.vouched then
          (fun y => (y.1, { s with toFront := y.2 })) <$>
            signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m))) s.toFront j (.inl x.1) pk x.2.1 (some (κ, i))
        else pure (none, s)
    | none => pure (none, s)
  | .hash x, s => (·, s) <$> lots (Full.read (.h x))
  | .commit e op, s => (·, s) <$> lots (Full.read (.g e op))
  | .draw e σ, s => (·, s) <$> lots (Full.read (.draw e σ))
  | .name x, s => (·, s) <$> named x
  | .open x, s => do
    let κ := B.index (← named (.session (← named (.list (.inl x.1)), x.2)))
    pure ((), { s with toFront := s.begin κ x, clash := s.clash ∨ ∃ x' ∈ s.opened κ, x' ≠ x })
  | .other j x pk terms, s => if Foreign x then (fun y => (y.1, { s with toFront := y.2 })) <$>
        signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m))) s.toFront j x pk terms none
      else pure (none, s)
  | .sign j m, s => if Free B m then (·, s) <$> call (Sum.inr (j, m)) else pure (none, s)
abbrev Adversary (B : Book G) (Z : Kinds) := (Rho × Mat) × (Fin B.n → G.Γ.PK) → Prog (Move B Z) Move.Reply (Hashed.Forgery B)
/-- The indexes at which a hold was met in a session on this list and these terms, with a request on the message under the key. -/
def State.held (s : State B) (a : Rho × Mat) (f : Hashed.Forgery B) : Finset (Fin G.U × ℕ) :=
  {y ∈ univ ×ˢ range G.L | y ∈ s.passed ∧ (∃ more, s.opened y.1 = some (f.L, f.terms, more)) ∧
    ∃ T ∈ s.form y.1, y ∈ (s.steps y.1 f.L.bad T).1.heldOn a f.pk f.msg}
/-- The adversary wins with more valid signatures than held requests, or with two sessions under one name. -/
def game (𝒜 : Adversary B Z) : Code B (Z.dealing G) Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => Hashed.onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (Hashed.below fun j => (k j).2)
  let d : Dig ← call (Sum.inr (Name.list (.inl y.1.L)))
  let ok ← Hashed.onH (Hashed.passes a (fun j => (k j).1) y.1 d)
  pure ((ok ∧ #(y.2.held a y.1) < y.1.sigs.length) ∨ y.2.clash)
def chance (𝒜 : Adversary B Z) : ℝ := (lazy Hashed.Point.law (game 𝒜) (fun _ => none) True).toReal

/-! ## The forger for one shape -/
/-- The shapes named, and the notes of `Shapes.toLists` for each set of corrupt places. -/
abbrev Notes (G : Setting) := Forms G × (Finset (Party G) → Shapes.Notes (bare G))
abbrev Lower (B : Book G) (Z : Kinds) := Prog (Hashed.Move B (Z.dealing G)) Hashed.Move.Reply
def pass (x : Hashed.Move B (Z.dealing G)) (n : Notes G) : Lower B Z (x.Reply × Notes G) := (·, n) <$> call x
def plays : (x : Move B Z) → Notes G → Lower B Z (x.Reply × Notes G)
  | .shape κ T, n => pure ((), n.1.set κ T, n.2)
  | .turn κ S T t, n => if n.1 κ = some T then (fun r => r.elim (none, n) fun y =>
        let z := Shapes.back (Y := marked B S) (sh := fun _ => T) (n.2 S) t y; (some z.1, n.1, update n.2 S z.2)) <$>
        (call (Hashed.Move.turn κ S (Shapes.wideTurn (Y := marked B S) (sh := fun _ => T) (n.2 S) t)) : Lower B Z _)
      else pure (none, n)
  | .vouch κ i pk, n => pass (.vouch κ i pk) n
  | .hash x, n => pass (.hash x) n | .commit e op, n => pass (.commit e op) n | .draw e σ, n => pass (.draw e σ) n
  | .name x, n => pass (.name x) n | .open x, n => pass (.open x) n
  | .other j x pk terms, n => pass (.other j x pk terms) n | .sign j m, n => pass (.sign j m) n
def toHashed (𝒜 : Adversary B Z) : Hashed.Adversary B (Z.dealing G) := fun i => Prod.fst <$> (𝒜 i).serve plays (fun _ => none, 0)

/-! ## The claims -/
def Asks (𝒜 : Adversary B Z) (n m : ℕ) : Prop := Sends Move.isHash 𝒜 n ∧ ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)
/-- **Shapes do not help beside digests.** The forger for one shape wins as often, with the same moves, calls and gains. -/
def Reduces : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (𝒜 : Adversary B Z),
  chance 𝒜 ≤ Hashed.chance (toHashed 𝒜) ∧ (∀ n m, Asks 𝒜 n m → Hashed.Asks (toHashed 𝒜) n m) ∧
    (∀ k, (∀ i, Law.Calls Move.isHash (𝒜 i) k) → ∀ i, Law.Calls Hashed.Move.isHash (toHashed 𝒜 i) k) ∧
    ∀ v : Rules, v.Bounds Move.isHash 𝒜 → v.Bounds Hashed.Move.isHash (toHashed 𝒜)
/-- **Unforgeability with digests and shapes**, under the rules on oracles, which classical and quantum adversaries meet. It is a mean
over the two functions of the reduction, and no claim here makes its solvers at fixed functions quantum programs. -/
def Unforgeable : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (c : Cut G) E w, B.Fit E w → (Z.dealing G).Fit → ∀ W eS μ,
  G.signer.Fit W eS μ → ∀ (𝒜 : Adversary B Z) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 ≤ Hashed.forged (toHashed 𝒜) + price c v n + 𝔼 F, Hashed.rest c F E (toHashed 𝒜) W eS μ w n m v
/-- **The same at one forger**, which reads the two functions on demand, for gains that are not negative. Its solvers are those of
`SolvesAfter`. -/
def UnforgeableOnce : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (c : Cut G) E w, B.Fit E w → (Z.dealing G).Fit → ∀ W eS μ,
  G.signer.Fit W eS μ → ∀ (𝒜 : Adversary B Z) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 → Lazy.NotNegative v →
  let v' := (v.under (max · 1) (B.added w n)).under id ((pool B fun _ => ∅).added 0 (n + 2))
  chance 𝒜 ≤ Hashed.forged (toHashed 𝒜) + price c v n +
    liftFew v' 0 0 (innerFew (G := bare (bare G)) E (Lazy.start c E (toHashed 𝒜)) B.most W eS μ 0 (sent G (n + 2)) m v')
/-- **With numbers**, for classical adversaries, with the sizes of `Hashed.AtRows`. The first bound ends in ML-DSA-65's own problems
for each session. The second has one SelfTargetMSIS target and rests on MLWE with a Gaussian secret, an assumption of its own. -/
def AtRows : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (c : Cut G) E w, B.Fit E w → (Z.dealing G).Fit → ∀ row, G.OnRow row →
  B.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary B Z) (k n m t : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) →
  2 * k + B.more w n m ≤ t → t ≤ 2 ^ 130 → let ℬ := toHashed 𝒜
  chance 𝒜 ≤ Hashed.forged ℬ + Hashed.lattice c E ℬ m row.widths 1 1.004 + (1 / 2 ^ 249 + t ^ 2 * 2 ^ G.N / 2 ^ 511) ∧
    chance 𝒜 ≤ Hashed.forged ℬ + target c E ℬ m row.widths 1 (1 + 1 / 2 ^ 23) + (1 / 2 ^ 149 + t ^ 2 * 2 ^ G.N / 2 ^ 511)
/-- **The same two bounds against quantum adversaries**, at the classical shadow. By `Lazy.Draws` their lattice terms are those of
the solvers in `SolvesAfter`. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (c : Cut G) E w, B.Fit E w → (Z.dealing G).Fit → ∀ row,
  G.OnRow row → B.most ≤ 2 ^ 40 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move B Z) Move.Reply (Hashed.Forgery B)) (k d h n m t : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → k + h + B.more w n m + 30000 * (B.most + 1) ≤ t → d ≤ k → t ≤ 2 ^ 256 →
  let ℬ := toHashed 𝒜.shadow
  chance 𝒜.shadow ≤ Hashed.forged ℬ + Hashed.lattice c E ℬ m row.widths 1.001 1.007 +
      (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508) ∧
    chance 𝒜.shadow ≤ Hashed.forged ℬ + target c E ℬ m row.widths 1.001 1.003 +
      (t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508)
/-- The routine for calls of the hashes: the same call. -/
def routine (_ : Unit) : (x : Move B Z) → Prog (Hashed.Move B (Z.dealing G) ⊕ Empty) (Two Hashed.Move.Reply Nothing) x.Reply
  | .hash x => call (Sum.inl (Hashed.Move.hash x)) | .commit e op => call (Sum.inl (Hashed.Move.commit e op))
  | .draw e σ => call (Sum.inl (Hashed.Move.draw e σ)) | .name x => call (Sum.inl (Hashed.Move.name x))
  | .shape .. => pure () | .open _ => pure () | .turn .. => pure none | .vouch .. => pure none | .other .. => pure none
  | .sign .. => pure none
/-- Around a quantum adversary, `toHashed` is a quantum program with the same calls and layers. -/
def Solves : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds), Nonempty (Hashed.Forgery B) →
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → Unit),
    Hop.Reduction ⟨σ, Empty, Nothing, ν, first, host, last⟩ Move.isHash Hashed.Move.isHash (toHashed (B := B) (Z := Z)) data
      (fun _ => True) routine [] 1 0 1
section After
variable {Q Z' I' α' T : Type} {R : Q → Type} {V : Z' → Type}
/-- A reduction `S` of the game with digests, after `toHashed`, is the run of a layer that passes a call of a hash on to the routine
`ans`. A move costs twice the `n` calls that it costs there. -/
def Runs (B : Book G) (Z : Kinds) (o' : Q → Bool) (S : Hashed.Adversary B (Z.dealing G) → I' → Prog Q R α') (fits : T → Prop)
    (ans : T → (x : Hashed.Move B (Z.dealing G)) → Prog (Q ⊕ Z') (Two R V) x.Reply) (kinds : List Type) (k n s : ℕ) : Prop :=
  ∃ (σ : Type) (ν : _) (first : _) (host : _) (last : _) (data : σ → Unit × T),
    Hop.Reduction ⟨σ, _, _, ν, first, host, last⟩ Move.isHash o' (fun 𝒜 : Adversary B Z => S (toHashed 𝒜)) data (fun t => fits t.2)
      (fun t x => (routine t.1 x).via (Hop.readsBoth ans t.2)) kinds k (2 * n) s
/-- The same for a reduction `S` of the first game, after the forger that reads its two functions on demand (`Lazy.RunsAfter`). -/
def RunsAfter (c : Cut G) (E : Fin G.f ↪ Party G) (B : Book G) (Z : Kinds) (w : ℕ)
    (S : RangeKeys.Adversary (bare (bare G)) → I' → Prog Bytes (fun _ => Out) α') (fits : T → Prop)
    (ans : T → (x : RangeKeys.Move (bare (bare G))) → Prog (Bytes ⊕ Z') (Two (fun _ => Out) V) x.Reply) (k n : ℕ) : Prop :=
  Runs B Z (fun _ => true) (fun ℬ => S (Lazy.start c E ℬ))
    (fun t : Unit × Full.Shown (bare (bare G)) (bareDealing (bareDealing (Z.dealing G))) × T => fits t.2.2)
    (fun t x => (Lazy.reads c t.1 x).via (Hop.readsBoth (Full.after ans) t.2))
    (Fin c.M :: Bits G :: (Z.Bits × Op) :: Solver.kinds (bare (bare G))) 3 (Lazy.perStep B w * k + (G.N + 3) * (2 * n)) 6
end After
open Solver in
/-- **Each reduction in the bounds with numbers is a quantum program** around a quantum adversary of this game: the forger of an
identity key, and the lattice solvers at three calls for a call and six for a slot. The game answers a call of a hash by that one
call, and the cuts change nothing. -/
def SolvesAfter : Prop := ∀ (G : Setting) (B : Book G) (Z : Kinds) (c : Cut G) E w, B.Fit E w → ∀ (W : Widths) σ0 (u m : ℕ),
  let G' := bare (bare G)
  (∀ a sk, Law.Pointwise Move.isHash (fun _ => true) 1 fun x s => (host (B := B) (Z := Z) a x s).via (Hashed.below sk)) ∧
  (∀ (𝒜 : Adversary B Z) n, Asks 𝒜 n m → let S := Lazy.start c E (toHashed 𝒜)
    Solver.cut m S = S ∧ (∀ j, ShortLived.cut m (toRank (G := G') E S j) = toRank (G := G') E S j) ∧
      Many.cut m (Tight.toMany (G := G') E S) = Tight.toMany (G := G') E S) ∧
  (Nonempty G.Γ.Sig → ∀ j : Fin B.n, Runs B Z Sum.isLeft (Hashed.toEuf · j) (fun _ => True) Hashed.eufRoutine
    [Dig × Cover (bare G), Z.Bits × Op, Dig] 1 ((G.N + 4) * G.Λ + 3 * G.N + 6 + (B.n + 1) * w) 1) ∧
  RunsAfter c E B Z w (fun 𝒜 => toMsis (Solver.cut m 𝒜)) (fun _ => True) (passing fun x => call (Sum.inl x)) 1 (perMove G' 0 + 7 * m) ∧
  (∀ j, RunsAfter c E B Z w
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 7 * m + 2)) ∧
    RunsAfter c E B Z w
      (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis W (ShortLived.cut m (toRank (G := G') E 𝒜 j)) i.1 i.2)
      (fun t => {x | t.2 x ≠ none}.encard ≤ G.L) reading 2 (perMove G' 0 + 2 * (G.L + 3 * m + 2)) ∧
    RunsAfter c E B Z w (Tight.keySolver (G := G') E W σ0 u m j)
      (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))) ∧
  RunsAfter c E B Z w (Tight.sisSolver (G := G') E W u m)
    (fun t : Tables G' => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 (perMove G' 0 + 3 * (G.L + 7 * m + 4))
end RangeKeys.HashedShapes
