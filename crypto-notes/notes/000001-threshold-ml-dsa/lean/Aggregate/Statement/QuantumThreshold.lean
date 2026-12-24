import Aggregate.Statement.LazyThreshold
import Aggregate.Statement.QuantumTables
import Quantum.Lift.Statement.Prf
/-! # The threshold reading, for quantum adversaries that read the table

The game is that of `Statement.LazyThreshold`, with hashed salts of lists and hashed requests. The adversary queries the
proof's hash, and reads the digest's table and the set-up's salt, in superposition, as a reader of
`Statement.QuantumTables` does. It gives a reader of the aggregate with the same budget, to which the bounds for readers
apply under their premises and with their losses, or two requests with one text. The finder of such requests is a
quantum program too. `Finds` turns its output into a collision of the hash in the text, and lets any family of functions
serve it.

Limits. Moves of the game are classical, and so are the calls for salts of lists. So a form whose lists have hashed salts
is covered against classical calls of that hash alone, and salts from the set-up's function have no such limit.
Reduction and finder decide the rules of the model `M` without the set-up's salt, so the rules must not read it, and their
cost is part of the cost. The finder's exact keyed function has the costs that `Statement.QuantumTables` names: more than `2^217` steps on bits at
`2^96` queries, where a quantum search for a collision on 64 bytes with little quantum memory takes about `2^205` calls. On a pseudorandom family it has about the adversary's size. -/
noncomputable section
namespace Aggregate.Silent.Readers
open Classical Common Common.Threshold Function Form _root_.Quantum Aggregate.Quantum Aggregate.Quantum.Tables
open _root_.Quantum.Extract (Ends)
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D}
/-- The game, whose check reads the places among the names of `Y`. -/
abbrev Game (U : ℕ) (Y : Layout F) (list : F.Sub → Option (Hashed F)) (encode whole) :=
  hashing U list (fun o => (Y.names o).filterMap Sum.getLeft?) encode whole
variable {U : ℕ} {Y : Layout F} [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out]
  [AddCommGroup F.proof.Out] {W : Type} [Fintype W] {K : ℕ} {list encode whole} (M : Model (Game U Y list encode whole))

variable (U Y W K list encode whole) in
/-- A quantum adversary of the threshold game. It gets the keys and the states of the machines that are corrupt from the
start. It makes moves, reads both tables and queries the hash. -/
structure Mover where
  start : (regs F.proof.In F.proof.Out W K).Basis → ℂ
  tree : (Fin U → Γ.PK) × (Fin U → Option (Γ.PK × Γ.SK)) → Program F.proof.In F.proof.Out W K
    (Move (Game U Y list encode whole) ⊕ (Place ⊕ Y.J)) (Two Move.Reply Y.Value) (Forgery (types F U F.Salt))
variable (C : Finset (Fin U)) (A : Mover U Y W K list encode whole) (b : Budget)
/-- The moves that call the proof's hash or the table. -/
def isRead : Move (Game U Y list encode whole) → Bool | .oracle (.inl (.inl _)) => true | .oracle (.inr _) => true | _ => false
/-- At most `s` moves that `o` marks. -/
def Mover.Moves (o : Move (Game U Y list encode whole) → Bool) (s : ℕ) : Prop :=
  ∀ x, Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (A.tree x).skel s
/-- It keeps the budget as a reader does, and reaches hash and table by no move, so that each call is counted. -/
def Mover.Meets : Prop := mass A.start = 1 ∧ (∀ x π, (F.proof.verify x π).Calls (fun _ => true) b.c) ∧ A.Moves isRead 0 ∧
  ∀ x, Spends (Law.Plain Sum.isRight · 1) (A.tree x) b.q b.d b.n b.t b.e ∧
    Law.Calls (· matches .inl (.inr _)) (A.tree x).skel b.m ∧ Ends (fun f => (Y.names f.sig.1).length ≤ b.L) (A.tree x)
/-- Its shadow in the threshold game, among the game's oracles and salt. -/
def Mover.given : Threshold.Adversary (Game U Y list encode whole) (Forgery (types F U F.Salt)) := fun x =>
  ((A.tree (x.1.1, x.2)).shadow A.start).via fun
    | .inl (.inl m) => call m | .inl (.inr (.inl β)) => call (Move.oracle (Sum.inr β))
    | .inl (.inr (.inr y)) => pure (Y.split x.1.2 y) | .inr c => call (Move.oracle (Sum.inl (Sum.inl c)))
/-- The log with the salt `s` in the place of its own. -/
def reset (s : F.Salt) (w : Log (Game U Y list encode whole)) : Log (Game U Y list encode whole) := ⟨(w.pub.1, s), w.events⟩
/-- The rules on steps and corruptions do not read the salt. -/
def Blind : Prop := ∀ s w, M.allows (reset s w) = M.allows w ∧ M.corruptible (reset s w) = M.corruptible w

variable (U Y) in
/-- The reduction's programs call the honest parties, both tables and the hash. -/
abbrev Wide := Prog ((F.Call U ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In) (Two (Two Call.Answer Y.Value) fun _ => F.proof.Out)
@[inherit_doc Wide] def wide {α : Type} (p : Reaching F U α) : Wide U Y α := p.via fun
  | .inl (.inl c) => call (Sum.inl (Sum.inl c)) | .inl (.inr β) => call (Sum.inl (Sum.inr (Sum.inl β)))
  | .inr x => call (Sum.inr x)
/-- It answers moves as `Silent.passes` does, and passes reads and queries on. -/
def passes (pk : Fin U → Γ.PK) : (x : (Move (Game U Y list encode whole) ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In) →
    Log (Game U Y list encode whole) →
    Wide U Y (Two (Two Move.Reply Y.Value) (fun _ => F.proof.Out) x × Log (Game U Y list encode whole))
  | .inl (.inl x), w => wide (Silent.passes M pk x w)
  | .inl (.inr z), w => (·, w) <$> call (Sum.inl (Sum.inr z))
  | .inr c, w => (·, w) <$> call (Sum.inr c)
/-- The reduction `reduceReading` around the quantum program, with junk for the salt in its log. -/
def reduction : Reader U Y W K := ⟨A.start, fun pk => after (wide ((seize pk C.toList).via widen)) fun st =>
  (A.tree (pk, st)).serve (passes M pk)
    (fun f _ => wide ((fun _ => f.sig) <$> salted list (fun l => reach (.register l.1)) f.sig.1))
    ⟨(pk, Classical.arbitrary _), C.toList.map .corrupt⟩⟩

variable (Y) in
/-- The finder's own functions give entries, pieces of the salt and values of the hash. It draws salts of lists at calls. -/
abbrev Own := Two Y.Value fun _ : F.proof.In => F.proof.Out
@[inherit_doc Own] def route : (x : Oracle F) →
    Prog (Hashed F ⊕ ((Place ⊕ Y.J) ⊕ F.proof.In)) (Two (fun _ => F.Salt) (Own Y)) (Answer x)
  | .inl (.inl c) => call (Sum.inr (Sum.inr c)) | .inl (.inr l) => call (Sum.inl l)
  | .inr β => call (Sum.inr (Sum.inl (Sum.inl β)))
/-- It answers moves as the game does, and reads and queries from its own functions. -/
def answers : (x : (Move (Game U Y list encode whole) ⊕ (Place ⊕ Y.J)) ⊕ F.proof.In) → Config (Game U Y list encode whole) →
    Prog (Hashed F ⊕ ((Place ⊕ Y.J) ⊕ F.proof.In)) (Two (fun _ => F.Salt) (Own Y))
      (Two (Two Move.Reply Y.Value) (fun _ => F.proof.Out) x × Config (Game U Y list encode whole))
  | .inl (.inl x), g => (M.answer x g).via route
  | .inl (.inr z), g => (·, g) <$> call (Sum.inr (Sum.inl z))
  | .inr c, g => (·, g) <$> call (Sum.inr (Sum.inr c))
/-- The finder plays the game around the quantum program, and picks two requests as `Silent.finder` does. -/
def finding : Attacker Unit (Hashed F ⊕ ((Place ⊕ Y.J) ⊕ F.proof.In)) (Two (fun _ => F.Salt) (Own Y))
    (((ℕ × Finset Γ.PK) × Finset Γ.PK × Bytes) × (ℕ × Finset Γ.PK) × Finset Γ.PK × Bytes) :=
  Attacker.inside ⟨_, A.start, A.tree⟩
  { σ := Config (Game U Y list encode whole)
    first _ := (fun keys => ((pub keys, fun i => if i ∈ C then some (keys i) else none),
      ⟨⟨(pub keys, Classical.arbitrary _), C.toList.map .corrupt⟩, keys, ()⟩)) <$> inside (each U fun _ => Γ.keygen)
    host := answers M
    last f g :=
      let input (key : ℕ × Finset Γ.PK) (by' : Finset Γ.PK) (m : Bytes) := (key, if whole then by' else ∅, m)
      let y := input f.origin.key (signers F f.sig.1) f.msg
      let asked := g.log.events.filterMap fun
        | Event.step _ _ (.inl (.sign r)) _ _ => some (input r.share.key r.signers r.msg) | _ => none
      pure ((asked.find? fun x => x ≠ y ∧ encode x = encode y).getD y, y) }
/-- The chance that it gives two inputs with one text, with its functions from `k`. -/
def clashes (k : Keyed (Own Y)) : ℝ := (Env.random fun _ => unif F.Salt).Pr do
  let x ← (k.serves (finding M C A)).shadow (); pure (x.1 ≠ x.2 ∧ encode x.1 = encode x.2)

/-- **Threshold unforgeability for readers,** at the levels of `Silent.Unforgeable`. Further registrations must not undo an
admission. The reduction keeps the budget, asks for at most one signature for each step, and registers one list more than
the adversary asks salts, in the form that `Reader.Ask` takes. The finder has `q + t` slots, and its layers call nothing. -/
def Unforgeable : Prop := Y.Local → (∀ T l l' o, l ⊆ l' → F.admitted T l o → F.admitted T l' o) → Blind M → A.Meets b →
  let B := reduction M C A
  let asks (o : F.Call U → Bool) (s : ℕ) :=
    ∀ pk, Law.Calls (Sum.elim (Sum.elim o fun _ => false) fun _ => false) (B.tree pk).skel s
  B.Meets b ∧ (∀ s, A.Moves (· matches .step ..) s → asks (· matches .sign ..) s) ∧
    (∀ s, A.Moves (· matches .oracle (.inl (.inr _))) s → asks (· matches .register _) (s + 1)) ∧
    ∀ k : Keyed (Own Y), k.Wise (2 * (b.q + b.t) + (b.n + b.m)) →
      M.adv (.random uniform) C (M.unanswered (if whole then 4 else 1)) A.given ≤
        advantage B.whole.shadow.machine + clashes M C A k ∧
      (k.serves (finding M C A)).Caps (fun _ => false) 0 (b.q + b.t) (b.d + b.e) 0 ∧ (Injective encode → clashes M C A k = 0)
/-- **The finder.** With its functions still open it has these counts, and any family `k` serves it at the family's advantage
beside the random oracle for salts. With a hash to 64 bytes in the text, its output is a collision of that hash. -/
def Finds : Prop := (Blind M → A.Meets b → (finding M C A).Caps Sum.isRight 1 (b.q + b.t) (b.d + b.e) (b.n + b.m) ∧
    ∀ k₀ k : Keyed (Own Y), k₀.Wise (2 * (b.q + b.t) + (b.n + b.m)) → clashes M C A k₀ = clashes M C A k +
      Family.gap ⟨k.Key, k.ω, k.tab⟩ (.random fun _ => unif F.Salt) (fun z => unif (Own Y z))
        ((fun x => x.1 ≠ x.2 ∧ encode x.1 = encode x.2) <$> (finding M C A).shadow ())) ∧
  ∀ header hash code, encode = prefixed header hash code → (∀ z, (hash z).length = 64) → Injective code → ∀ k,
    clashes M C A k ≤ (Env.random fun _ => unif F.Salt).Pr do
      let x ← (k.serves (finding M C A)).shadow ()
      let y := code (x.1.1, x.1.2.1); let z := code (x.2.1, x.2.2.1)
      pure (y ≠ z ∧ hash y = hash z)
end Aggregate.Silent.Readers
