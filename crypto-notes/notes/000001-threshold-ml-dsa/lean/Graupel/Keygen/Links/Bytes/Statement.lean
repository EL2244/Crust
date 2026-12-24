import Graupel.Keygen.Links.Statement.Own
/-! # The running digest on bytes

The terms for collisions in key generation read the hash on whole replies, with their kind and all fields. The specified digest reads
bytes, which skip the kind and some fields, and it takes the list of nonces in a step of its own. Here a writing gives each history the bytes
of its name and the parts that the digest takes in turn, one to one on formed histories, and the digest of a formed history is the chain of
a function H on these bytes. Two formed histories with one digest give a collision of single calls of H. So each term for collisions in
Own.Secure is at most the chance of a named solver against H, plus the chance that the solver's run meets a history that is not formed, or a
task that moves a key. Specified shows that a digest of the specified build meets the premise.

No claim bounds these last chances. They are 0 if the adversary starts the task of key generation alone and its replies have the specified
forms (by reading). The model's hash reads a reply without its place, so such an adversary marks the place in the field of nonces, which
no step reads after the first reply. Witness/BytesSpec writes out all bytes but the common parts of the replies to rounds 1 to 31. -/
noncomputable section
namespace Graupel.Keygen.Links.Bytes
open Classical Function Common Common.Channels Whole
open MoulinUnaided MoulinUnaided.EngineWire

/-! ## Chains -/
section
variable {S C D B : Type}
/-- The bytes of the name of a history and the parts that the digest takes, newest first. They fix a history among the formed ones. -/
structure Writing (S C B : Type) where
  (bytes : S × List C → B × List B) (Formed : S × List C → Prop)
  fixes : ∀ x x', Formed x → Formed x' → bytes x = bytes x' → x = x'
variable (W : Writing S C B) (h : S ⊕ D × C → D) (H : B ⊕ D × B → D)
/-- The digest of a formed history is the chain of H on its bytes. The two kinds of input of H carry different labels. -/
def Writing.Takes : Prop := ∀ x, W.Formed x → Channels.chain h x.1 x.2 = Channels.chain H (W.bytes x).1 (W.bytes x).2
/-- The last inputs of H at which two chains differ. -/
def Writing.walk (x x' : S × List C) : (B ⊕ D × B) × (B ⊕ D × B) := parting H (W.bytes x).1 (W.bytes x').1 (W.bytes x).2 (W.bytes x').2
end
/-- **The walk finds a collision on bytes.** -/
def Walks : Prop := ∀ (S C D B : Type) (W : Writing S C B) (h : S ⊕ D × C → D) H x x', W.Takes h H → W.Formed x → W.Formed x' → x ≠ x' →
  Channels.chain h x.1 x.2 = Channels.chain h x'.1 x'.2 → (W.walk H x x').1 ≠ (W.walk H x x').2 ∧ H (W.walk H x x').1 = H (W.walk H x x').2
/-- The build of the specified digest: the bytes of a name, of its list of nonces and of a reply, and the forms by session and place. The
first reply of the model carries the list of nonces, and a later one carries none. -/
structure Format (S C B : Type) where
  (opening roster : S → B) (part : C → B) (lists : C → Option B) (Named : S → Prop) (Form : S → ℕ → C → Prop)
  name : ∀ s s', Named s → Named s' → opening s = opening s' → s = s'
  reply : ∀ s k c c', Form s k c → Form s k c' → part c = part c' → c = c'
  first : ∀ s c, Form s 0 c → lists c = some (roster s)
  later : ∀ s k c, Form s (k + 1) c → lists c = none
section
variable {S C D B : Type} (f : Format S C B)
/-- Each reply has the form of its place. -/
def Format.Shaped (s : S) : List C → Prop | [] => True | c :: l => f.Form s l.length c ∧ Shaped s l
/-- The model's hash for this build. -/
def Format.hash (H : B ⊕ D × B → D) : S ⊕ D × C → D
  | .inl s => H (.inl (f.opening s)) | .inr (d, c) => H (.inr ((f.lists c).elim d fun x => H (.inr (d, x)), f.part c))
/-- The writing takes the name, then the list of nonces, then each reply. -/
def Format.Writes (W : Writing S C B) : Prop := ∀ s l, (W.Formed (s, l) ↔ f.Named s ∧ f.Shaped s l) ∧
  W.bytes (s, l) = (f.opening s, if l = [] then [] else l.map f.part ++ [f.roster s])
end
/-- **A digest of the specified build meets the premise**, for each H. -/
def Specified : Prop := ∀ (S C B : Type) (f : Format S C B), ∃ W, f.Writes W ∧ ∀ (D : Type) (H : B ⊕ D × B → D), W.Takes (f.hash H) H
/-- Some writing skips all of a reply, two histories of different replies are formed, and some H has no collision. Two histories that are
not both formed then have one digest. -/
def Needed : Prop := ∃ (W : Writing Unit Bool ℕ) (h : Unit ⊕ ℕ × Bool → ℕ) (H : ℕ ⊕ ℕ × ℕ → ℕ), W.Takes h H ∧ Injective H ∧
  W.Formed ((), [true]) ∧ W.Formed ((), [false, true]) ∧ Channels.chain h () [true] = Channels.chain h () [false]

/-! ## Solvers -/
section
variable {Λ : Tools} {O B : Type} {RO : O → Type} (E : Env O RO) (W : Writing Λ.Name (Λ.Past ⊕ Part) B) (H : B ⊕ Digest × B → Digest)
/-- The walk from two histories that were met with one digest. -/
def found (Met : Λ.Hist → Prop) : (B ⊕ Digest × B) × (B ⊕ Digest × B) :=
  if e : ∃ p : _ × _, Met p.1 ∧ Met p.2 ∧ p.1 ≠ p.2 ∧ Λ.digest p.1 = Λ.digest p.2 then W.walk H e.choose.1 e.choose.2
  else (.inl (W.bytes default).1, .inl (W.bytes default).1)
/-- For a run p that returns the histories that it met: a collision of H, and a history that is not formed. -/
def onBytes (p : Prog O RO (Λ.Hist → Prop)) : ℝ := Common.collision E (fun y => pure (H y)) (found W H <$> p) +
  E.Pr ((fun Met => ∃ d, Met d ∧ ¬ W.Formed d) <$> p)
/-- The run of toHash. -/
def met (X : Reader Λ Λ.Name Λ.Hist RO Prop) : Prog O RO (Λ.Hist → Prop) :=
  (fun r h => ∃ x, r.2 x ≠ none ∧ Reads h x) <$> X.serve (keeps (Tools.Secret.dist Λ)) fun _ => none
end

/-! ## The terms of Own -/
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {K₀ B : Type}
/-- The histories whose digests an input of a stream reads. -/
def Serves (h : J.late.Hist) : J.Plain → Prop
  | .inl (.inl (.inl (_, _, _, d, _))) | .inl (.inr (_, _, d)) => h = (nameOf d, d.2.map .inl)
  | .inl (.inl (.inr (s, _, _))) => h = (s, [])
  | .inr x => Reads h (.inl (default, x))
/-- The input belongs to a task that moves a key. -/
def Moves : J.Plain → Prop
  | .inl (.inl (.inl (_, _, _, d, _))) | .inl (.inr (_, _, d)) => ∃ a b c e, d.1.kind = .hand a b c e
  | _ => False
variable (W : Writing J.late.Name (J.late.Past ⊕ Part) B) (H : B ⊕ Digest × B → Digest)
/-- The term collisions of Made, on bytes. A run with no clash returns one input twice and names no history. -/
def clashes (p : Prog (Outer J ⊕ Option Bool × J.Plain) (Two Outer.Ans fun _ => Broad) Prop) : ℝ :=
  let q := Crossed.toClash (π := J.plan) J.flat p (.inr (0, 0, .stored J.late.neN.default))
  onBytes (.random Outer.dist) W H ((fun x h => x.1 ≠ x.2 ∧ (Serves h x.1 ∨ Serves h x.2)) <$> q) +
    (Env.random Outer.dist).Pr ((fun x => Moves x.1 ∨ Moves x.2) <$> q)
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key))
/-- Own.keyTerms, with both terms for collisions on bytes. -/
def byteTerms (Φ : Rooted J.late) (M : ℕ) : ℝ := let Y := Own.real L n party G A; let P := Env.random Public.dist
  prfMany P Φ.F (rooted Y) + prfMany P J.late.own (toRuns Y) + prfMany P J.late.own (toErrors (Drawer.reader Y)) +
    onBytes P W H (met (Drawer.reader Y)) + M ^ 2 / 2 ^ 512 + Crossed.faults κ σ +
    Crossed.terms party (OnKem.half party G) J.prf J.flat (Own.reading L n A) (.random Outer.dist) +
    clashes W H (Crossed.apart (Crossed.judged party (OnKem.half party G) (Own.reading L n A)))
/-- **Theorem 1 for one committee, where the hash reads bytes.** -/
def Secure : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) Q L n qH q₂ M m q₁ (K₀ : Type)
  (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G A Φ (B : Type)
  (W : Writing _ _ B) (H : B ⊕ Digest × B → Digest) (ε : ℝ), W.Takes J.late.hash H → Program.Sized T N C → Injective party →
  Bounded A qH q₂ M m q₁ → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → let X := OnKem.alone party G (Own.passed A)
  Own.forgery (loads := loads) (F := F) (Q := Q) (κ := κ) L n party G A Φ ≤
    total L n X m q₁ (summed L n Program.Dealerless.plain ε X qH q₂ M) + byteTerms L n W H party G A Φ M + 512 * m / 2 ^ 256
/-- **Both steps hold for each program**, so they serve each game whose terms hold toHash or collisions. -/
def Steps : Prop := (∀ (Λ : Tools) (O B : Type) (RO : O → Type) (E : Env O RO) (W : Writing _ _ B) H (X : Reader Λ Λ.Name Λ.Hist RO Prop),
    W.Takes Λ.hash H → Common.collision E (fun y => pure (Λ.hash y)) (toHash X) ≤ onBytes E W H (met X)) ∧
  ∀ T N C R (J : Joint (Program.setup T N C R)) (B : Type) (W : Writing _ _ B) H p, W.Takes J.late.hash H → collisions (J := J) p ≤ clashes W H p
end Graupel.Keygen.Links.Bytes
