import MoulinTables.Proof.Two.Wire.Plan
import MoulinTables.Proof.Two.Use.Views

/-! # The signer in two rounds as a caller of the board, and what the book keeps -/
noncomputable section
namespace MoulinTables.Two.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p}

/-! ## Jobs -/
/-- The coin and the attempts of a list. -/
def Names (l : Listing p) (y : Item) : Prop := y = .coin l.coin ∨ ∃ x ∈ l.positions, y = .attempt x.attempt
/-- The values of the items that meet `T`, and zeros elsewhere. -/
def only (T : Item → Prop) (o : Values R) : Values R := { o with
  μ := fun a => if T (.attempt a) then o.μ a else 0, second := fun a => if T (.attempt a) then o.second a else 0
  gram := fun a => if T (.attempt a) then o.gram a else 0, mask := fun a => if T (.attempt a) then o.mask a else 0
  bit := fun a => if T (.attempt a) then o.bit a else 0, toss := fun n => if T (.coin n) then o.toss n else 0 }
/-- The job of Commit on an attempt, with the noises `y`. -/
def commitJob (key : Key) (W : Desk R) (V : Vault p) (y : p.Party → Pair) (a : Name) : Job R where
  setting := ⟨(W.setting []).A, {}, fun x => if x = .attempt a then W.at' (some x) else {}, []⟩
  values := only (· = .attempt a) (values key V)
  coin := 0
  noise := y
/-- The job of a list, which reads the key and the items of this list alone. -/
def listJob (key : Key) (W : Desk R) (V : Vault p) (l : Listing p) (chals : List Chal) : Job R where
  setting := ⟨(W.setting []).A, W.at' none, fun x => if Names l x then W.at' (some x) else {}, chals⟩
  values := only (Names l) (values key V)
  coin := V.coins l.coin
  noise := 0
def jobOf (key : Key) (W : Desk R) (V : Vault p) (y : Name → p.Party → Pair) (chals : List Chal) : Label p → Job R
  | .commit a => commitJob key W V (y a) a
  | .list l => listJob key W V l chals
  | .step v => listJob key W V v.list chals

/-! ## The caller -/
variable (R) in
/-- The desk, the vault and the noises of each attempt. -/
structure State where
  desk : Desk R := {}
  vault : Vault p := {}
  noise : Name → p.Party → Pair := 0
def post (x : Bytes ⊕ Post R) : Caller R (Two (fun _ => Out) Post.Reply x) := call (R := Two (fun _ => Out) Post.Reply) x
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The vault as the book sees it on messages, beside any code for the hash. -/
def early {X : Type} {A : X → Type} (hash : Bytes → Prog X A Out) (key : Key) :
    (z : Bytes ⊕ Ask p) → Vault p → Prog X A (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => (·, V) <$> hash z
  | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)
/-- All noises of an attempt, as the ideal Commit draws them. -/
def noises (s : Split p) (a : Name) (x : Pair) : PMF (p.Party → Pair) := each p.N fun j => if j ∈ C then pure 0 else s.noise a x j
/-- `move`, with its messages and showings left to the board. -/
def outerMove (key : Key) : (x : Move R) → State R → Caller R (x.Reply × State R)
  | .hash z, s => (·, s) <$> post (.inr (.hash z))
  | .commit j a, s => if s.desk.Waits j a then do
      let split := (s.desk.at' (some (.attempt a))).split C' a
      let ((_, B), _) ← (Book.step C C' Q (.commit a split) s.desk.book).serve (early (fun z => post (.inl z)) key) s.vault
      if a ∈ B.committed then do
        let y ← if a ∈ s.desk.book.committed then pure s.noise else update s.noise a <$> sample (noises C split a (s.vault.attempts a).x)
        let u ← post (.inr (.send j (.commit a) (commitJob key s.desk s.vault (y a) a)))
        pure (some ⟨.commit a, u⟩, { s with desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed }, noise := y })
      else pure (none, s)
    else pure (none, s)
  | .show j n i k, s => (s.desk.sentAt j n i).elim (pure (False, s)) fun a => do
      let ok : Prop ← post (.inr (.show j a k))
      if ok then
        (fun r => (True, { s with desk := { s.desk with book := r.1.2 } })) <$>
          (Book.step C univ Q (.reclaim j n i) s.desk.book).serve (early (fun z => post (.inl z)) key) s.vault
      else pure (False, s)
  | .call x named, s => if s.desk.Admits x then do
      let o ← (Book.step C C' Q x s.desk.book).serve (early (fun z => post (.inl z)) key) s.vault
      let n := s.desk.note named o.1.2 x o.1.1
      n.2.elim (pure ((o.1.1, none), { s with desk := n.1, vault := o.2 })) fun m => do
        let c ← (n.1.picks m.2).serve (early (fun z => post (.inl z)) key) o.2
        (fun u => ((o.1.1, some ⟨m.2, u⟩), { s with desk := n.1, vault := c.2 })) <$>
          post (.inr (.send m.1 m.2 (jobOf key n.1 c.2 s.noise c.1 m.2)))
    else pure ((x.refuse, none), s)
def outerHost (key : Key) : (x : Bytes ⊕ Move R) → State R → Caller R (Two (fun _ => Out) Move.Reply x × State R)
  | .inl z, s => (·, s) <$> post (.inl z)
  | .inr x, s => outerMove C C' Q key x s
/-- The whole game as a caller of the board. -/
def outer (A : Player R (Bytes × Sig)) : Caller R Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), s) ← A.serve (outerHost C C' Q key) {}
  pure ((← accepts (fun z => post (.inl z)) 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)

/-! ## Under a fixed function in place of the hash -/
variable (g : Bytes → Out) (key : Key)
/-- Honest code on messages. -/
def ran {α : Type} (d : Code p α) (V : Vault p) : PMF (α × Vault p) := fixed (V := fun _ => Out) g (d.serve (early call key) V)
/-- A step of the book on messages. -/
def stepped (F : Finset p.Party) (x : Call p) (B : Book p) (V : Vault p) : PMF ((x.Reply × Book p) × Vault p) := ran g key (Book.step C F Q x B) V
/-- The challenge that Pick gives on the shift `y`. -/
def pickOn (l : Listing p) (w : Moulin.Digits) (y : Plus) : Option Chal :=
  firstAdmitted fun j => sampleInBall (g (take 48 (g (take 64 (g (take 64 (g key.pub.pk.encode) ++ l.msg)) ++
    w1Encode (p.candidate key.1.2 w y j)))))
/-- The challenges are those of Pick at the first positions, on shifts that stand in the vault. -/
def Picked (V : Vault p) (v : View p) (chals : List Chal) : Prop := chals.length = v.steps.sum ∧
  ∀ i (h : i < chals.length), ∃ x ∈ v.list.positions[i]?, ∃ y, V.shifts (v.toss, v.list, i) = some y ∧ pickOn g key v.list x.commit y = some chals[i]

/-- What holds of the desk and the vault, also where all parties may reclaim. -/
structure Kept (s : State R) : Prop where
  keyed : ∀ k ∈ s.desk.book.key, k = key.pub
  marks : ∀ j y, s.desk.book.mark j y ≠ none → j ∈ p.preparers \ C ∧ y ∈ s.desk.book.made ∧ s.desk.named (some y) ≠ none ∧
    s.desk.named none ≠ none ∧ s.desk.book.key ≠ none
  committed : (∀ j a, (j, a) ∈ s.desk.committed → a ∈ s.desk.book.committed ∧ s.desk.book.mark j (.attempt a) ≠ none) ∧
    ∀ a ∈ s.desk.book.committed, ∃ j, (j, a) ∈ s.desk.committed
  /-- A view on which a party has sent. -/
  called : ∀ j v, v ∈ s.desk.book.called j → j ∈ v.list.signers ∧ Formed v.list ∧ (∀ y, Names v.list y → s.desk.book.mark j y ≠ none) ∧
    s.desk.book.mark j (.coin v.list.coin) = some .spent ∧ (v.steps = [] → v.toss = 0) ∧ before v ∈ s.desk.book.called j ∧
    v.steps.sum ≤ v.list.positions.length ∧ (∀ n ∈ v.steps, 0 < n) ∧ ∃ chals, Picked g key s.vault v chals
  /-- The views of a party on one coin form a chain. -/
  chain : ∀ j v v', v ∈ s.desk.book.called j → v' ∈ s.desk.book.called j → v.list.coin = v'.list.coin → v.list = v'.list ∧
    (v.steps.length ≤ v'.steps.length → v.steps <+: v'.steps ∧ (v.steps ≠ [] → v.toss = v'.toss))
  /-- An open list holds the last view. -/
  lists : ∀ j n o, s.desk.book.lists j n = some o → o.view.list.coin = n ∧ o.view ∈ s.desk.book.called j ∧
    (∀ v ∈ s.desk.book.called j, v.list.coin = n → v.steps.length ≤ o.view.steps.length) ∧ o.sent = o.view.steps.sum
/-- What a job fixes of the attempt `a`. -/
def fixedOf (s : State R) (a : Name) : Fixed R := (commitJob key s.desk s.vault 0 a).fixes a
/-- The record of the board follows the desk. -/
structure Follows (s : State R) (B : Board R) : Prop where
  whole : ¬ B.broken
  commits : ∀ j a, j ∈ B.who (.commit a) ↔ (j, a) ∈ s.desk.committed
  lists : ∀ j l, j ∈ B.who (.list l) ↔ ({ list := l } : View p) ∈ s.desk.book.called j
  steps : ∀ j v, j ∈ B.who (.step v) ↔ v.steps ≠ [] ∧ v ∈ s.desk.book.called j
  last : ∀ j n, (∀ v ∈ B.last j n, v ∈ s.desk.book.called j ∧ v.list.coin = n) ∧
    ∀ o ∈ s.desk.book.lists j n, B.last j n = some o.view
  jobs : ∀ l, (B.jobs l = none ↔ B.who l = ∅) ∧ ∀ J ∈ B.jobs l, J = jobOf key s.desk s.vault s.noise J.setting.chals l ∧
    match l with | .step v => Picked g key s.vault v J.setting.chals | _ => J.setting.chals = []
  bases : ∀ l, (B.bases l = none ↔ B.who (.list l) = ∅) ∧ ∀ J ∈ B.bases l, J = listJob key s.desk s.vault l []
  fixed : ∀ a, (∀ F ∈ B.fixed a, F = fixedOf key s a ∧ ∃ j, s.desk.book.mark j (.attempt a) ≠ none) ∧
    ∀ j v, v ∈ s.desk.book.called j → Names v.list (.attempt a) → B.fixed a ≠ none
  coins : ∀ n, ∀ F ∈ B.coins n, F = (s.desk.at' (some (.coin n)), s.vault.coins n) ∧ ∃ j, s.desk.book.mark j (.coin n) ≠ none
/-- Both. -/
def Inv (s : State R) (B : Board R) : Prop := Kept C g key s ∧ Follows g key s B
/-- Notes in which `j` has joined the senders under `l`. -/
def Joins (B : Board R) (M : Notes R) (j : p.Party) (l : Label p) : Prop := M.who = update B.who l (insert j (B.who l))
/-- The one rule that a lucky showing can break: an attempt has live positions in one opened list alone. -/
def Fresh (B : Board R) (j : p.Party) (J : Job R) : Label p → Prop
  | .step v => ∀ a, B.Claims C J j v a → B.claimed a = none ∨ B.claimed a = some v.list
  | _ => True

/-- **Each move keeps the invariant, and each of its posts is allowed, but for the rule `Fresh`.** -/
structure Keeps : Prop where
  first : Inv C g key ({} : State R) {}
  notes : ∀ (s : State R) (B : Board R) (M : Notes R), Inv C g key s B → M.who = B.who → Inv C g key s { B with toNotes := M }
  call : ∀ (s : State R) B x named, Inv C g key s B → s.desk.Admits x → ∀ o ∈ (stepped C Q g key C' x s.desk.book s.vault).support,
    let n := s.desk.note named o.1.2 x o.1.1
    match n.2 with
    | none => Inv C g key { s with desk := n.1, vault := o.2 } B
    | some (j, l) => ∀ c ∈ (ran g key (n.1.picks l) o.2).support, let J := jobOf key n.1 c.2 s.noise c.1 l
      c.2 = o.2 ∧ (Fresh C B j J l → B.Allows C (.send j l J)) ∧
        ∀ M, Joins B M j l → Inv C g key { s with desk := n.1, vault := c.2 } (B.note C M j l J)
  commit : ∀ (s : State R) B j a, Inv C g key s B → s.desk.Waits j a →
    ∀ o ∈ (stepped C Q g key C' (.commit a ((s.desk.at' (some (.attempt a))).split C' a)) s.desk.book s.vault).support, a ∈ o.1.2.committed →
    ∀ y, (y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z) → let J := commitJob key s.desk s.vault (y a) a
      B.Allows C (.send j (.commit a) J) ∧ ∀ M, Joins B M j (.commit a) →
        Inv C g key { s with desk := { s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, noise := y } (B.note C M j (.commit a) J)
  shows : ∀ (s : State R) B j n i a, Inv C g key s B → s.desk.sentAt j n i = some a →
    (∀ k, B.Allows C (.show j a k)) ∧ ((B.fixed a).elim {} (·.1) : Named R) = s.desk.at' (some (.attempt a)) ∧
    ∀ o ∈ (stepped C Q g key univ (.reclaim j n i) s.desk.book s.vault).support, Inv C g key { s with desk := { s.desk with book := o.1.2 } } B

/-! ## The parts -/
def PartKeeps : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) g key, Keeps (R := R) C C' Q g key
def PartReal : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (A : Player R (Bytes × Sig)), p.Ok → R.Ok ε → C ⊆ C' →
  #C' = p.f → Pr (game C C' Q A) ≤ Pr (run (realBoard C C') (outer C C' Q A))
def PartRelay : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (A : Player R (Bytes × Sig)), p.Ok → R.Ok ε → C ⊆ C' →
  #C' = p.f → Pr (run (lockBoard C C') (outer C C' Q A)) ≤ Pr (Two.game C C' Q (translate C C' Q A))
def PartCounts : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) h h' m,
  A.Calls h h' m → (outer C C' Q A).Calls h' m
theorem ends_of (a : PartReal) (b : PartRelay) (c : PartCounts) : StepEnds := fun p R C C' Q ε A ok hR hC hf =>
  ⟨outer C C' Q A, a p R C C' Q ε A ok hR hC hf, c p R C C' Q A, b p R C C' Q ε A ok hR hC hf⟩

end MoulinTables.Two.Wire.Ends
