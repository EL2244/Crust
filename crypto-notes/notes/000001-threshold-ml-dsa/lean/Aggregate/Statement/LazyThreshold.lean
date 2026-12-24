import Aggregate.Statement.Threshold
import Aggregate.Statement.LazyShown
/-! # The threshold reading, with hashed salts, hashed requests and entries on demand

Here the threshold game has three random oracles: the proof's hash, the hash that gives a list its salt, and the hash that
gives the digest's table. The check asks for the salt of the list that a submission names, and for the entries at the
places that it names. Parties may sign a hash of the request, so that texts are short. A classical forger then gives an
adversary of `Statement.Lazy` with the same counts, or two requests with one text. No program draws the digest's table
whole, and salts are drawn whole, so these must be short. The reduction and the finder decide the rules of the model, so their cost is part of theirs. Drawn salts need a registrar,
which this game does not have, and `Weighted` covers them. -/
noncomputable section
namespace Aggregate.Silent
open Classical Common Common.Threshold Function Form
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} {Q : Type} {R : Q → Type}

variable (F) in
/-- The lists whose salt is a hash, the calls of the three oracles, and their answers. -/
abbrev Hashed := {l : F.List' // F.hashed l}
variable (F) in
@[inherit_doc Hashed] abbrev Oracle := (F.proof.In ⊕ Hashed F) ⊕ Place
@[inherit_doc Hashed] abbrev Answer : Oracle F → Type := Two (Two (fun _ => F.proof.Out) fun _ => F.Salt) fun _ => D.Entry
/-- Each answer is uniform. -/
def uniform : (x : Oracle F) → PMF (Answer x)
  | .inl (.inl _) => unif F.proof.Out | .inl (.inr _) => unif F.Salt | .inr _ => unif D.Entry
variable (list : F.Sub → Option (Hashed F)) (names : F.Sub → List Place)
/-- The list that a submission names, if any, with its salt. -/
def salted (ask : Hashed F → Prog Q R F.Salt) (o : F.Sub) : Prog Q R (List (F.List' × F.Salt)) :=
  (list o).elim (pure []) fun l => (fun σ => [(l.1, σ)]) <$> ask l
variable (U) in
/-- The scheme, whose check calls the three oracles. -/
abbrev hashing (encode : (ℕ × Finset Γ.PK) × Finset Γ.PK × Bytes → Bytes) (whole : Bool) :
    Threshold.Scheme (types F U F.Salt) (Oracle F) Answer :=
  signing F U encode whole (unif _) fun s₀ s => do
    let l ← salted list (fun l => call (Sum.inl (Sum.inr l))) s.1
    let T ← Lazy.look (fun β => call (Sum.inr β)) (names s.1)
    pure ((← (F.proof.verify (F.stmt T s₀ s.1) s.2).via fun c => call (Sum.inl (Sum.inl c))) ∧ F.admitted T l s.1)
variable {list names encode whole} (M : Model (hashing U list names encode whole)) (C : Finset (Fin U))
  (A : Threshold.Adversary (hashing U list names encode whole) (Forgery (types F U F.Salt)))

/-- The moves that call the proof's hash. -/
def isHash : Move (hashing U list names encode whole) → Bool | .oracle (.inl (.inl _)) => true | _ => false
variable (F U) in
/-- The reduction's programs call the honest parties, the table and the proof's hash. -/
abbrev Reaching := Prog ((F.Call U ⊕ Place) ⊕ F.proof.In) (Two (Two Call.Answer fun _ => D.Entry) fun _ => F.proof.Out)
@[inherit_doc Reaching] def reach (c : F.Call U) : Reaching F U c.Answer := .ask (.inl (.inl c)) .ret
@[inherit_doc Reaching] def widen : (c : F.Call U ⊕ F.proof.In) → Reaching F U (Two Call.Answer (fun _ => F.proof.Out) c)
  | .inl c => reach c | .inr c => call (Sum.inr c)
/-- It answers each move as the game does. A call for a salt registers the list. -/
def passes (pk : Fin U → Γ.PK) : (x : Move (hashing U list names encode whole)) → Log (hashing U list names encode whole) →
    Reaching F U (x.Reply × Log (hashing U list names encode whole))
  | .oracle (.inl (.inl c)), w => Prog.ask (.inr c) fun y => pure (y, w)
  | .oracle (.inl (.inr l)), w => (·, w) <$> reach (.register l.1)
  | .oracle (.inr β), w => Prog.ask (.inl (.inr β)) fun y => pure (y, w)
  | .step i run x, w => if ¬ w.Corrupt i ∧ M.allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then
      (fun y => (some y, w.add (.step i run x y.1 y.2))) <$> respond encode whole (pk i) (fun m => reach (.sign i m)) x
    else pure (none, w)
  | .corrupt i, w => if M.corruptible w i ∧ ¬ w.Corrupt i then
      (fun sk => (some (pk i, sk), w.add (.corrupt i))) <$> reach (.corrupt i) else pure (none, w)
  | .ideal _ x, _ => x.elim
/-- The reduction corrupts the first machines, runs the adversary once, registers the list that it names and submits. -/
def reduceReading : Lazy.Reader F U := fun pk s₀ => do
  let st ← (seize pk C.toList).via widen
  let r ← (A ((pk, s₀), st)).serve (passes M pk) ⟨(pk, s₀), C.toList.map .corrupt⟩
  let _ ← salted list (fun l => reach (.register l.1)) r.1.sig.1
  pure r.1.sig
/-- The finder plays the game, and looks for a request whose text is that of the forgery. -/
def finder : Prog (Oracle F) Answer (((ℕ × Finset Γ.PK) × Finset Γ.PK × Bytes) × (ℕ × Finset Γ.PK) × Finset Γ.PK × Bytes) := do
  let (f, g) ← M.play C A
  let input (key : ℕ × Finset Γ.PK) (by' : Finset Γ.PK) (m : Bytes) := (key, if whole then by' else ∅, m)
  let y := input f.origin.key (signers F f.sig.1) f.msg
  let asked := g.log.events.filterMap fun
    | Event.step _ _ (.inl (.sign r)) _ _ => some (input r.share.key r.signers r.msg) | _ => none
  pure ((asked.find? fun x => x ≠ y ∧ encode x = encode y).getD y, y)
/-- The chance that it gives two inputs with one text. -/
def collides : ℝ := (Env.random uniform).Pr do let x ← finder M C A; pure (x.1 ≠ x.2 ∧ encode x.1 = encode x.2)

variable (F U) in
/-- **Threshold unforgeability on demand,** at the levels of `Unforgeable`. The form must read the table at the named places
alone, and further registrations must not undo an admission. The reduction calls the hash and reads the table as often as
the adversary, names the same places, asks for at most one signature for each step, and registers one list more than the
adversary asks salts. -/
def OnDemand : Prop := ∀ list names encode whole (M : Model (hashing (F := F) U list names encode whole)) C A,
  Lazy.Local names → (∀ T l l' o, l ⊆ l' → F.admitted T l o → F.admitted T l' o) →
  let B := reduceReading M C A
  M.adv (.random uniform) C (M.unanswered (if whole then 4 else 1)) A ≤ advantage B.whole.machine + collides M C A ∧
  (Injective encode → collides M C A = 0) ∧
  (∀ n, (∀ x, (A x).Calls isHash n) → Hashes B.whole n) ∧
  (∀ t L, (∀ x, (A x).Calls (· matches .oracle (.inr _)) t ∧ Leaves (fun f => (names f.sig.1).length ≤ L) (A x)) →
    B.Reads names t L) ∧
  (∀ n, (∀ x, (A x).Calls (· matches .step ..) n) → B.Signs n) ∧
  ∀ c, (∀ x, (A x).Calls (· matches .oracle (.inl (.inr _))) c) → B.Registers (c + 1)

/-- A text with a fixed header, such as that of FIPS 204's pure form with a context kept for this use, then a hash of the
threshold, the members and the signers, then the message. -/
def prefixed {K : Type} (header : Bytes) (hash : Bytes → Bytes) (code : (ℕ × Finset K) × Finset K → Bytes)
    (x : (ℕ × Finset K) × Finset K × Bytes) : Bytes := header ++ hash (code (x.1, x.2.1)) ++ x.2.2
variable (F U) in
/-- **Hashed requests.** With a hash to 64 bytes and a one-to-one code, the finder's two inputs give a collision of the hash,
and a text has 64 bytes more than header and message. -/
def Prefixed : Prop := ∀ header hash (code : (ℕ × Finset Γ.PK) × Finset Γ.PK → Bytes), (∀ z, (hash z).length = 64) →
  Injective code → (∀ x, (prefixed header hash code x).length = header.length + 64 + x.2.2.length) ∧
  ∀ list names whole (M : Model (hashing (F := F) U list names (prefixed header hash code) whole)) C A,
    collides M C A ≤ (Env.random uniform).Pr do
      let x ← finder M C A
      let a := code (x.1.1, x.1.2.1); let b := code (x.2.1, x.2.2.1)
      pure (a ≠ b ∧ hash a = hash b)
end Aggregate.Silent
