import LargeTables.Statement.Programs.Lists

/-! # Frazil for large groups on the engine: the game

Honest holders make a key, or take one from a dealer, run the engine for batches, keep the points of their own passes, and send Commit and the steps after the
message on these points. One definition, play, serves both worlds. In onMessages the adversary meets the messages of the engine, and in onRuns its functionality.

* There is one run of key generation, or one deal. A holder joins the first batch once, and its masks serve this name alone.
* A holder starts a batch of items only after it has stored the key, and only on a request that names this key.
* The adversary also wins if two honest holders store different public keys.
* The name kid of a generated key is the last digest of the first batch, where proofs/frazil-large.md hashes the name and the slots of list 4.
* With a dealer the adversary names the points of all of C', all holders store at once, and a key that fails the test ends the game.
* A refused start drops nothing, a restart leaves runs and stages alive, and a holder may run batches side by side.
* The game reads C' too, for the known streams and the dealt points. Here N is the cap on attempts, which Joined calls Q.
* The noise comes from any sampler on uniform unseen bytes, and a dealer draws the key exactly. -/
noncomputable section
namespace LargeTables.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting
open LargeTables.Wire (Desk Move With KeyPoints keyPoints still)
open MoulinTables (Shares KeyTest)

namespace Frame
variable {p : Profile} (F : Frame p)
/-- The moves of the adversary beside H, where Z holds its own calls of the engine. A holder *collects* the result of a run, and then sends list 1 or 2 or holds
the items. It *takes* the reply to a list. -/
inductive Turn (Z : Type)
  | key | share (y : p.Party → KeyPoints F.rings) (ring : Entry → p.Party → F.short.P)
  | draw (j : p.Party) | start (j : p.Party) (x : F.Order × (p.Party → F.Dg)) | collect (j : p.Party) (n : ℕ)
  | take (j : p.Party) (sum : F.Mac) (y : p.Party → F.Entries) | weights (g : F.Dg) | matrix
  | move (x : Move F.rings) | engine (z : Z)
/-- The message of a list: the points, and the MACs toward the other honest holders. -/
abbrev Sent := F.Entries × (p.Party → F.Mac)
variable {F} in
abbrev Turn.Reply {Z : Type} (β : Type) (A : Z → Type) : F.Turn Z → Type
  | key => Option Public | share .. => Unit | draw _ => Option F.Dg | start .. => Option (F.Dg × β) | collect .. | take .. => Option F.Sent
  | weights _ => Weights | matrix => Option Mat | move x => x.Reply | engine z => A z
abbrev Player (Z β : Type) (A : Z → Type) (α : Type) := Prog (Bytes ⊕ F.Turn Z) (Two (fun _ => Out) (Turn.Reply β A)) α

/-- Where a holder stands in key generation. It keeps the outputs of both batches, the newest label and its newest points. -/
inductive Stage
  | idle | joined | listed (l : F.Label) (o₁ o₂ : F.setting.Outs) (y : F.Entries) | opened (l : F.Label) (o₁ : F.setting.Outs) (o : F.Opened)
  | second (l : F.Label) (o₁ : F.setting.Outs) | stopped
  /-- It has stored the key of the first batch with this last digest, or a dealt key. -/
  | stored (kid : Option F.Dg)
structure Home where
  desk : Desk F.rings := { book := { made := Set.univ } }
  stage : p.Party → F.Stage := fun _ => .idle
  salts : p.Party → ℕ := 0
  runs : p.Party → ℕ → Option F.Order := fun _ _ => none
  /-- An honest holder has sent list 3, and two have stored different keys. -/
  (seeded split : Prop := False)
/-- How honest code reaches the engine, and how the adversary's own calls do. -/
structure Ports (Q : Type) (A : Q → Type) (Z β : Type) (B : Z → Type) where
  store : Entry → (p.Party → F.short.P) → Prog Q A Unit
  draw : p.Party → Prog Q A (Option F.Dg)
  start : p.Party → F.Order × (p.Party → F.Dg) → F.setting.Priv → Prog Q A (Option (F.Dg × β))
  result : p.Party → ℕ → Prog Q A (Option (F.Dg × F.setting.Outs))
  pass : (z : Z) → Prog Q A (B z)
/-- Code that calls the engine, H, the oracles of key generation and those of the messages. -/
abbrev Code (Q : Type) (A : Q → Type) := With F.rings ((Q ⊕ Bytes) ⊕ F.Table) (Two (Two A fun _ => Out) Table.Val)
variable {F} (C C' : Finset p.Party) (N : ℕ) {Q Z β : Type} {A : Q → Type} {B : Z → Type} (E : Ports F Q A Z β B)
def port {α : Type} (x : Prog Q A α) : F.Code Q A α := x.via fun z => call (R := Two (Two (Two A fun _ => Out) Table.Val) Wire.Table.Val) (.inl (.inl (.inl z)))
def hashed (z : Bytes) : F.Code Q A Out := call (R := Two (Two (Two A fun _ => Out) Table.Val) Wire.Table.Val) (.inl (.inl (.inr z)))
def look (z : F.Table) : F.Code Q A z.Val := call (R := Two (Two (Two A fun _ => Out) Table.Val) Wire.Table.Val) (.inl (.inr z))
def Home.at (s : F.Home) (j : p.Party) (x : F.Stage) : F.Home := { s with stage := update s.stage j x }
/-- Holder j sends a list. -/
def Home.list (s : F.Home) (j : p.Party) (l : F.Label) (o₁ o₂ : F.setting.Outs) (y : F.Entries) : F.Code Q A (Option F.Sent × F.Home) := do
  pure (some (y, ← each p.N fun i => if i ∈ Cᶜ.erase j then look (.mac l j i y) else pure 0), s.at j (.listed l o₁ o₂ y))
/-- The stage after a start on this request, if the holder may start. -/
def Stage.next : F.Stage → F.Order → Option F.Stage
  | .idle, .first => some .joined
  | .opened l o₁ o, .second g o' => if g = l.first ∧ o' = o then some (.second l o₁) else none
  | .stored kid, .attempts kid' _ | .stored kid, .kits kid' _ => if kid' = kid then some (.stored kid) else none
  | _, _ => none

/-- One move. Only the translator varies the parameters own and last. With a dealer the key is some key.
The matrix is M, own draws the masks of a holder, last gives the points of list 4, at most N attempts are committed, and the noise comes from ν. -/
def turn (dealt : Option KeyOnly.Key) (M : Mat) (own : p.Party → PMF F.setting.Priv)
    (last : F.setting.Outs → p.Party → F.Entries) (ν : Shares → PMF Pair) : (x : F.Turn Z) → F.Home → F.Code Q A (x.Reply β B × F.Home)
  | .key, s => pure <| match dealt with
    | some key => let k := if KeyTest key.2 then some key.pub else none; (k, { s with desk := { s.desk with book := { s.desk.book with key := k } } })
    | none => (none, s)
  | .share y ring, s => match dealt with
    | some key => if s.desk.book.key ≠ none ∧ ∀ j kid, s.stage j ≠ .stored kid then do
        (univ : Finset Entry).toList.forM fun e => port (E.store e (F.short.fill univ C' (fun _ => (Sum.elim key.2.1 key.2.2 e : ℤ)) (ring e)))
        pure ((), { s with
          stage := fun _ => .stored none
          desk := { s.desk with mine := fun j => { s.desk.mine j with key := keyPoints C' key.2 y j } } })
      else pure ((), s)
    | none => pure ((), s)
  | .draw j, s => (fun g => (g, if g.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s)) <$> port (E.draw j)
  | .start j x, s => match (s.stage j).next x.1 with
    | some next => if dealt.isSome ∧ x.1 = .first then pure (none, s) else do
        let b ← port (E.start j x (← if x.1 = .first then sample (own j) else pure 0))
        pure (b, if b.isSome then { s.at j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) } else s)
    | none => pure (none, s)
  | .collect j n, s => (s.runs j n).elim (pure (none, s)) fun o => do
      match ← port (E.result j n), o, s.stage j with
      | some r, .first, .joined => s.list C j { number := 1, first := r.1 } r.2 (fun _ _ => none) (firstList r.2)
      | some r, .second .., .second l o₁ => s.list C j { l with number := 2, second := some r.1 } o₁ r.2 (secondList o₁ r.2 (← look (.weights r.1)))
      | some r, _, .stored _ => pure (none, { s with
          runs := put (G := F.setting) s.runs j n none
          desk := { s.desk with
            book := (o.items r.1).foldl (fun B y => still C N B (.hold j y)) s.desk.book
            mine := update s.desk.mine j (learn (s.desk.mine j) r.1 r.2 o) } })
      | _, _, _ => pure (none, s)
  -- The own points stand, and the sum is that of the MACs of all others on their points as given or computed.
  | .take j sum y, s => match s.stage j with
    | .listed l o₁ o₂ own => do
      let tags ← each p.N fun i => if i ∈ Cᶜ.erase j then look (.mac l i j (Entries.at y (.inl i))) else pure 0
      let v := fun a => Entries.at y (.inr a); let l' := { l with number := l.number + 1, shown := l.shown ++ [v] }
      if Entries.at y (.inl j) ≠ own ∨ sum ≠ ∑ i, tags i then pure (none, s.at j .stopped)
      else if l.number = 1 then pure (none, s.at j (if ∃ i, (opened v).number i = 2 ^ 64 - 1 then .stopped else .opened l' o₁ (opened v)))
      else if l.number = 2 then (if Passes v (opened (l.shown.headD v)) then { s with seeded := True }.list C j l' o₁ o₂ (thirdList o₁)
        else pure (none, s.at j .stopped))
      else if l.number = 3 then s.list C j l' o₁ o₂ (last o₂ j)
      else let k : Public := ((seedOf (l.shown.getLastD v), M), imageOf v); pure (none, { s.at j (.stored (some l.first)) with
        split := s.split ∨ ∃ k' ∈ s.desk.book.key, k' ≠ k
        desk := { s.desk with
          book := { s.desk.book with key := some (s.desk.book.key.getD k) }
          mine := update s.desk.mine j { s.desk.mine j with key := keyOf o₁ o₂ } } })
    | _ => pure (none, s)
  | .weights g, s => (·, s) <$> look (.weights g)
  | .matrix, s => pure (if s.seeded then some M else none, s)
  | .move (.late (.plus κ l i)), s => (fun r => (r.1, { s with desk := { s.desk with shifts := r.2 } })) <$> sample (MoulinTables.lookUp s.desk.shifts (κ, l, i))
  | .move x, s => (fun r => (r.1, { s with desk := r.2 })) <$> s.desk.move C N hashed ν x
  | .engine z, s => (·, s) <$> port (E.pass z)

/-- A run of the adversary. With no dealer only the matrix of the drawn key is read. -/
def runs {α : Type} (dealer : Bool) (ν : Shares → PMF Pair) (P : F.Player Z β B α) : Prog (Q ⊕ Bytes) (Two A fun _ => Out) (α × F.Home) := do
  let key ← sample (ideal Stock.key)
  aside Table.law (aside Wire.Table.law (P.serve (fun
    | .inl z, s => (·, s) <$> hashed z
    | .inr x, s => turn C C' N E (if dealer then some key else none) key.1.2 (fun _ => masks) (fourthList · key.1.2) ν x s) {}))
/-- The game, as a program that calls the engine and H. -/
def play (dealer : Bool) (ν : Shares → PMF Pair) (P : F.Player Z β B (Bytes × Sig)) : Prog (Q ⊕ Bytes) (Two A fun _ => Out) Prop := do
  let ((msg, σ), s) ← runs C C' N E dealer ν P
  match s.desk.book.key with
  | some k => pure (s.split ∨ (← accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 k.pk msg σ) ∧ msg ∉ s.desk.book.signed)
  | none => pure False
/-- H as a random oracle beside the engine. -/
def closed {α : Type} (x : Prog (Q ⊕ Bytes) (Two A fun _ => Out) α) : Prog Q A α := aside (fun _ => unif Out) x

variable (F) in
/-- The adversary's calls of the real engine. -/
inductive Mail | hash (z : F.setting.Hash) | fix (known : F.setting.Program → F.setting.Table) | reply (j : p.Party) (n : ℕ) (e : F.setting.Reply)
def Mail.call : F.Mail → F.setting.Call | .hash z => .hash z | .fix k => .fix k | .reply j n e => .reply j n e
variable (F) in
def mailPorts : Ports F F.setting.Call (Call.Ans _) F.Mail F.setting.Sent fun z => Call.Ans _ z.call :=
  ⟨fun e y => call (Call.store (G := F.setting) .short e y), fun j => call (Call.draw (G := F.setting) j),
    fun j x a => call (Call.start (G := F.setting) j (.inl x) a), fun j n => call (Call.result (G := F.setting) j n), fun z => call z.call⟩
variable (F) in
def runPorts : Ports F F.setting.Both (Both.Ans _) F.setting.Adv ℕ (Adv.Ans _) :=
  let user (c : F.setting.User) : Prog F.setting.Both (Both.Ans _) (User.Ans _ c) := call (Sum.inl c)
  ⟨fun e y => user (.store .short e y), fun j => user (.draw j), fun j x a => user (.start j (.inl x) a), fun j n => user (.result j n),
    fun z => call (Sum.inr z)⟩
variable (F) in
abbrev Forger := F.Player F.Mail F.setting.Sent (fun z => Call.Ans _ z.call) (Bytes × Sig)
variable (F) in
abbrev Runner := F.Player F.setting.Adv ℕ (Adv.Ans _) (Bytes × Sig)
variable (X : F.Rules) (dealer : Bool) (ν : Shares → PMF Pair)
/-- The chance of a win against the engine. -/
def onMessages (P : F.Forger) : ℝ := (real C C' X.profile).Pr (closed (play C C' N F.mailPorts dealer ν P))
/-- The chance of a win against its functionality. -/
def onRuns (P : F.Runner) : ℝ := (func C C' X.profile).Pr (closed (play C C' N F.runPorts dealer ν P))
end Frame

end LargeTables.Run
