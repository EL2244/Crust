import Refine.Graupel.Statement.Delivers
import Refine.Graupel.Proof.Matches
import Graupel.Proof.Top.LiveTop
/-! # The model's honest coordinator, with a test on the form of the replies after each round -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (O : Table') (t : Task) (msg : Bytes)
  (V : Bytes → Bytes → Seed → Vec 5 ℤ → Vec 6 (ZMod 16) → Option Bytes)

/-- One round, after which the run goes on if the replies meet P. -/
def hear (run : ℕ) (x : Command types ⊕ Input) (P : ByParty Output → Prop) (k : ByParty Output → Player F T N (List Bytes)) :
    Player F T N (List Bytes) := do
  let r ← Control.round F T N run x t.signers.toList
  if P r then k r else pure []
/-- The picks of the attempts, each with its rounded w. -/
def livePicks (pk : PK) (I : Finset Attempt) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) : Setting.Picks :=
  fun a => if a ∈ I then let w := openedW O t rid x o a
    (Refine.Graupel.chosen O pk.A (digestOf O pk msg) w).map (w, ·) else none
/-- The candidates from the replies to W3. -/
def candidates (pk : PK) (rid : Digest) (live : Setting.Picks) (z : Party → ByAttempt (LockShare × ResponseShare)) :
    ByAttempt Sig := fun a => (live a).map fun p => let y := picked O pk.A (digestOf O pk msg) p.1 p.2
  candidate pk y.2 (roundedHigh (offsetPoint pk.A p.1 y.1)) (response O t rid a y.1 fun j => (z j a).getD 0)
/-- What the last call makes of them. -/
def encoded (pk : PK) (rid : Digest) (live : Setting.Picks) (z : Party → ByAttempt (LockShare × ResponseShare)) :
    ByAttempt Bytes := fun a => (live a).bind fun p => let y := picked O pk.A (digestOf O pk msg) p.1 p.2
  V pk.encode (digestOf O pk msg) y.2.1 (centred (response O t rid a y.1 fun j => (z j a).getD 0))
    (roundedHigh (offsetPoint pk.A p.1 y.1))
/-- A value with the property. -/
def pick {α : Type} [Nonempty α] (P : α → Prop) : α := epsilon P
theorem pick_spec {α : Type} [Nonempty α] {P : α → Prop} (h : ∃ x, P x) : P (pick P) := epsilon_spec h
/-- One round whose replies have the form P r y for some y, on which the run goes on. -/
def heard {β : Type} [Nonempty β] (run : ℕ) (x : Command types ⊕ Input) (P : ByParty Output → β → Prop)
    (k : β → Player F T N (List Bytes)) : Player F T N (List Bytes) :=
  hear F T N t run x (fun r => ∃ y, P r y) fun r => k (pick (P r))
/-- W2 and W3. -/
def closing (pk : PK) (I : Finset Attempt) (rid : Digest) (x : Bodies) (o : Attempt → ByParty Opener) : Player F T N (List Bytes) :=
  let live := livePicks O t msg pk I rid x o
  heard F T N t 1 (.inr (.openers o)) (fun r (v : Party → ByAttempt ValueShare) =>
    r = listed t (fun j => .valueShares (v j)) ∧ ∀ j, On (fun a => (live a).isSome) (v j)) fun v =>
  heard F T N t 1 (.inr (.values fun a => (live a).map fun _ => returned t v a))
    (fun r (z : Party → ByAttempt (LockShare × ResponseShare)) =>
      r = listed t (fun j => .responseShares (z j)) ∧ ∀ j, On (fun a => (live a).isSome) (z j)) fun z =>
  pure (entries (encoded O t msg V pk rid live z))
/-- B5 and W1. -/
def opening (pk : PK) (I : Finset Attempt) (rid : Digest) (x : Bodies) : Player F T N (List Bytes) :=
  let view := F.hash (.request (F.hash (.bodies rid x)) I (digestOf O pk msg))
  heard F T N t 0 (.inr (.bodies x)) (fun r (_ : Unit) => r = listed t fun _ => .done) fun _ =>
  heard F T N t 1 (.inl (.sign (request T N pk t rid I msg))) (fun r (y : Party → ByAttempt Opener × ByParty Key) =>
    r = listed t (fun j => .openers view (y j).1 (y j).2) ∧ (∀ j, On (· ∈ I) (y j).1 ∧ On (· ∈ t.signers.erase j) (y j).2) ∧
    ∀ a j, ∀ v ∈ unmasked O t view y a j, (x a).2 j = some (O (.wCommit rid a j v)).1) fun y =>
  closing F T N O t msg V pk I rid x (unmasked O t view y)
/-- The whole run, under the key with this handle. -/
def spec (handle : Digest) (pk : PK) (I : Finset Attempt) : Player F T N (List Bytes) :=
  heard F T N t 0 (.inl (.other (.inl t))) (fun r (c : Party → Digest) => r = listed t fun j => .coinCommitment (c j)) fun c =>
  heard F T N t 0 (.inr (.coinCommitments (listed t c))) (fun r (o : Party → Opener) => r = listed t (fun j => .coinOpener (o j)) ∧
    ∀ j ∈ t.signers, c j = (O (.coinCommit (F.hash (.task handle t)) j (o j))).1) fun o =>
  heard F T N t 0 (.inr (.coinOpeners (listed t o))) (fun r (y : Digest × (Party → ByAttempt (Digest × Rounded))) =>
    r = listed t (fun j => .commitments y.1 (y.2 j)) ∧ ∀ j, On t.Has (y.2 j)) fun y =>
  opening F T N O t msg V pk I y.1 (collected t y.2)

/-! ## Comparing two players from one state of the game -/
/-- The chance that p reaches its goal from w. -/
def chance {α : Type} (win : Goal (scheme F T N) α) (p : Player F T N α) (w : Conf F T N) : ENNReal :=
  Common.fixed O (p.serve (model F T N).answer w >>= fun r => win r.1 r.2) True
/-- The goal of the crate's coordinator, in the model's game. -/
def listWin (pk : PK) : Goal (scheme F T N) (List Bytes) := fun l _ => pure (Accepted O pk msg l)
/-- The picks and the candidates of the model's coordinator. -/
abbrev Ends := ByAttempt (Rounded × Fin 8192 × Pick) × ByAttempt Sig
/-- Some candidate is valid, its hint leads back to w₁, and its challenge has the full weight. -/
def Strong (pk : PK) (p : Ends) : Prop := ∃ a y s, p.1 a = some y ∧ p.2 a = some s ∧ Valid O pk msg s ∧
  (fun i => useHint (s.h i) ((pk.A.app s.z - scale y.2.2.2 fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)) = highPart pk.A y.1 y.2.1 ∧
  #{k | y.2.2.2 k ≠ 0} = 49
def strong (pk : PK) : Goal (scheme F T N) Ends := fun p _ => pure (Strong O msg pk p)
/-- W3, with the picks kept. -/
def lastRound' (pk : PK) (r : Live.Record) : Player F T N Ends := (r.picks, ·) <$> lastRound F T N pk t r
variable {F T N O t msg} {α β γ : Type} {win : Goal (scheme F T N) α} {win' : Goal (scheme F T N) β} {w : Conf F T N}
theorem fixed_mono {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V γ} {f f' : γ → Prog Z V Prop}
    (h : Sure g p fun a => Common.fixed g (f a) True ≤ Common.fixed g (f' a) True) :
    Common.fixed g (p >>= f) True ≤ Common.fixed g (p >>= f') True := by
  have := fixed_le (g := g) (p := p) (f := f) (f' := f') (f'' := fun _ => pure False) (h.mono fun _ u => u.trans le_self_add)
  rwa [fixed_zero (p := p >>= fun _ => pure False) (sure_skip fun _ => id), add_zero] at this
theorem chance_bind (p : Player F T N γ) (k : γ → Player F T N α) : chance F T N O win (p >>= k) w =
    Common.fixed O (p.serve (model F T N).answer w >>= fun r => (k r.1).serve (model F T N).answer r.2 >>= fun r =>
      win r.1 r.2) True := by
  unfold chance
  rw [show (p >>= k).serve (model F T N).answer w = p.serve (model F T N).answer w >>= fun r =>
    (k r.1).serve (model F T N).answer r.2 from Law.serve_bind .., LawfulMonad.bind_assoc]
/-- Both players begin with p. -/
theorem chance_both {p : Player F T N γ} {k : γ → Player F T N α} {k' : γ → Player F T N β} {P}
    (h : Plays O p w P) (h' : ∀ r, P r → chance F T N O win (k r.1) r.2 ≤ chance F T N O win' (k' r.1) r.2) :
    chance F T N O win (p >>= k) w ≤ chance F T N O win' (p >>= k') w := by
  rw [chance_bind, chance_bind]; exact fixed_mono (Sure.mono h h')
/-- A player that surely misses its goal. -/
theorem chance_none {p : Player F T N α} (h : Plays O p w fun r => Sure O (win r.1 r.2) Not) : chance F T N O win p w = 0 :=
  fixed_zero (sure_bind.2 h)
theorem chance_nil {pk} : chance F T N O (listWin F T N O msg pk) (pure []) w = 0 :=
  chance_none (show Sure O (pure (Accepted O pk msg []) : Prog Oracle Oracle.Ans Prop) Not from fun ⟨_, h, _⟩ => nomatch h)
end Refine.Graupel.Deliver
