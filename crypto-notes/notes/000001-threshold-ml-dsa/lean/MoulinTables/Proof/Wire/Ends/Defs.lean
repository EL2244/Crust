import MoulinTables.Proof.Wire.Plan
import MoulinTables.Proof.Use.Records

/-! # The signer as a caller of the board, and what the book keeps -/
noncomputable section
namespace MoulinTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} {R : Rings p}

/-! ## Jobs -/
/-- The coin and the items of a list. -/
def Names (l : Listing p) (y : Item) : Prop := y = .coin l.coin ∨ y ∈ l.items
/-- The job of Commit on an attempt, with the noises `y`. -/
def commitJob (W : Desk R) (V : Vault p) (y : p.Party → Pair) (a : Name) : Job R where
  setting := ⟨(W.setting []).A, {}, fun x => if x = .attempt a then W.at' (some x) else {}, []⟩
  values := { μ := fun b => if b = a then (V.nonces a).mask else 0 }
  coin := 0
  noise := y
/-- The job of a list, which reads the key and the items of this list alone. -/
def listJob (key : Key) (W : Desk R) (V : Vault p) (l : Listing p) (chals : List Chal) : Job R :=
  let o : Values R := values key V
  { setting := ⟨(W.setting []).A, W.at' none, fun x => if Names l x then W.at' (some x) else {}, chals⟩
    values := { o with
      μ := fun a => if Names l (.attempt a) then o.μ a else 0, second := fun a => if Names l (.attempt a) then o.second a else 0
      toss := fun n => if n = l.coin then o.toss n else 0
      mask := fun κ => if Names l (.kit κ) then o.mask κ else 0, bit := fun κ => if Names l (.kit κ) then o.bit κ else 0 }
    coin := V.coins l.coin
    noise := 0 }
def jobOf (key : Key) (W : Desk R) (V : Vault p) (y : Name → p.Party → Pair) (chals : List Chal) : Label p → Job R
  | .commit a => commitJob W V (y a) a
  | .list l => listJob key W V l chals
  | .step v => listJob key W V v.list chals

/-! ## The caller -/
variable (R) in
/-- The desk, the vault, the noises of each attempt, and the view in which a party released a position. -/
structure State where
  desk : Desk R := {}
  vault : Vault p := {}
  noise : Name → p.Party → Pair := 0
  body : p.Party → Name → ℕ → Option (View p) := fun _ _ _ => none
def post (x : Bytes ⊕ Post R) : Caller R (Two (fun _ => Out) Post.Reply x) := call (R := Two (fun _ => Out) Post.Reply) x
/-- The record of bodies after a message. -/
def bodies (b : p.Party → Name → ℕ → Option (View p)) (j : p.Party) : Label p → p.Party → Name → ℕ → Option (View p)
  | .step v => fun l n i => if l = j ∧ n = v.list.coin ∧ Released v i then some v else b l n i
  | _ => b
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
        let y ← if a ∈ s.desk.book.committed then pure s.noise else update s.noise a <$> sample (noises C split a (s.vault.nonces a).x)
        let u ← post (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a)))
        pure (some ⟨.commit a, u⟩, { s with desk := { s.desk with book := B, committed := insert (j, a) s.desk.committed }, noise := y })
      else pure (none, s)
    else pure (none, s)
  | .show j n i k, s => (s.desk.kitAt j n i).elim (pure (False, s)) fun _ => (s.body j n i).elim (pure (False, s)) fun v => do
      let ok : Prop ← post (.inr (.show j v (.ofNat 16 i) k))
      if ok then
        (fun r => (True, { s with desk := { s.desk with book := r.1.2 } })) <$>
          (Book.step C univ Q (.reclaim j n i) s.desk.book).serve (early (fun z => post (.inl z)) key) s.vault
      else pure (False, s)
  | .call x named, s => if s.desk.Admits x then do
      let o ← (Book.step C C' Q x s.desk.book).serve (early (fun z => post (.inl z)) key) s.vault
      let n := s.desk.note named o.1.2 x o.1.1
      n.2.elim (pure ((o.1.1, none), { s with desk := n.1, vault := o.2 })) fun m =>
        (fun u => ((o.1.1, some ⟨m.2.1, u⟩), { s with desk := n.1, vault := o.2, body := bodies s.body m.1 m.2.1 })) <$>
          post (.inr (.send m.1 m.2.1 (jobOf key n.1 o.2 s.noise m.2.2 m.2.1)))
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
/-- A step of the book on messages. -/
def stepped (F : Finset p.Party) (x : Call p) (B : Book p) (V : Vault p) : PMF ((x.Reply × Book p) × Vault p) :=
  fixed (V := fun _ => Out) g ((Book.step C F Q x B).serve (early call key) V)
/-- The challenge that Pick gives on the shift `y`. -/
def pickOn (l : Listing p) (w : Moulin.Digits) (y : Plus) : Option Chal :=
  firstAdmitted fun j => sampleInBall (g (take 48 (g (take 64 (g (take 64 (g key.pub.pk.encode) ++ l.msg)) ++
    w1Encode (p.candidate key.1.2 w y j)))))
/-- The challenges are those of Pick at the first positions, on shifts that stand in the vault. -/
def Picked (V : Vault p) (v : View p) (chals : List Chal) : Prop := chals.length = (v.steps.map (·.2)).sum ∧
  ∀ i (h : i < chals.length), ∃ y, V.shifts (v.toss, v.list, i) = some y ∧ pickOn g key v.list (position v i).commit y = some chals[i]

/-- What holds of the desk and the vault. -/
structure Kept (s : State R) : Prop where
  keyed : ∀ k ∈ s.desk.book.key, k = key.pub
  /-- The invariant of `Proof/Use`, where all parties may reclaim. -/
  loc : s.desk.book.Local C univ
  marks : ∀ j y, s.desk.book.mark j y ≠ none → j ∈ p.preparers \ C ∧ y ∈ s.desk.book.made ∧ s.desk.named (some y) ≠ none ∧
    s.desk.named none ≠ none ∧ s.desk.book.key ≠ none
  committed : (∀ j a, (j, a) ∈ s.desk.committed → a ∈ s.desk.book.committed ∧ s.desk.book.mark j (.attempt a) ≠ none) ∧
    ∀ a ∈ s.desk.book.committed, ∃ j, (j, a) ∈ s.desk.committed
  /-- A view on which a party has sent. -/
  called : ∀ j v, v ∈ s.desk.book.called j → j ∈ v.list.signers ∧ v.list.signers ⊆ p.preparers ∧ #v.list.signers = p.T ∧
    v.list.positions.length ≤ 16 ∧ v.list.items.Nodup ∧ (∀ y, Names v.list y → s.desk.book.mark j y ≠ none) ∧
    s.desk.book.mark j (.coin v.list.coin) = some .spent ∧ (v.steps = [] → v.toss = 0) ∧ before v ∈ s.desk.book.called j ∧
    (v.steps.map (·.2)).sum ≤ v.list.positions.length ∧ (v.steps.flatMap (·.1)).length = done v ∧ ∃ chals, Picked g key s.vault v chals
  /-- The views of a party on one coin form a chain. -/
  chain : ∀ j v v', v ∈ s.desk.book.called j → v' ∈ s.desk.book.called j → v.list.coin = v'.list.coin → v.list = v'.list ∧
    (v.steps.length ≤ v'.steps.length → v.steps <+: v'.steps ∧ (v.steps ≠ [] → v.toss = v'.toss))
  /-- An open list holds the last view. -/
  lists : ∀ j n o, s.desk.book.lists j n = some o → o.view.list.coin = n ∧ o.view ∈ s.desk.book.called j ∧
    (∀ v ∈ s.desk.book.called j, v.list.coin = n → v.steps.length ≤ o.view.steps.length) ∧ Picked g key s.vault o.view o.chals ∧
    o.sent = done o.view ∧ (∀ i, o.chals.length ≤ i → i < o.view.list.positions.length →
      s.desk.book.mark j (.kit (position o.view i).kit) = some (.listed n)) ∧
    ∀ i < o.sent, ∃ v ∈ s.body j n i, v ∈ s.desk.book.called j ∧ v.list = o.view.list ∧ v.steps ≠ [] ∧ Released v i
  /-- A masked kit is never freed. -/
  masked : ∀ j v i, v ∈ s.desk.book.called j → Masked v i → ∃ m ∈ s.desk.book.mark j (.kit (position v i).kit),
    m = .spent ∨ m = .masked v.list.coin
/-- The record of the board follows the desk. -/
structure Follows (s : State R) (B : Board R) : Prop where
  commits : ∀ j a, j ∈ B.who (.commit a) ↔ (j, a) ∈ s.desk.committed
  lists : ∀ j l, j ∈ B.who (.list l) ↔ ({ list := l } : View p) ∈ s.desk.book.called j
  steps : ∀ j v, j ∈ B.who (.step v) ↔ v.steps ≠ [] ∧ v ∈ s.desk.book.called j
  last : ∀ j n, (∀ v ∈ B.last j n, v ∈ s.desk.book.called j ∧ v.list.coin = n) ∧
    ∀ o ∈ s.desk.book.lists j n, B.last j n = some o.view
  masked : ∀ j, ∀ κ ∈ B.masked j, ∃ v ∈ s.desk.book.called j, ∃ i, Masked v i ∧ (position v i).kit = κ
  jobs : ∀ l, (B.jobs l = none ↔ B.who l = ∅) ∧ ∀ J ∈ B.jobs l, J = jobOf key s.desk s.vault s.noise J.setting.chals l ∧
    match l with | .step v => Picked g key s.vault v J.setting.chals | _ => J.setting.chals = []
  bases : ∀ l, (B.bases l = none ↔ B.who (.list l) = ∅) ∧ ∀ J ∈ B.bases l, J = listJob key s.desk s.vault l []
/-- Both. -/
def Inv (s : State R) (B : Board R) : Prop := Kept C g key s ∧ Follows g key s B
/-- Notes in which `j` has joined the senders under `l`. -/
def Joins (B : Board R) (M : Notes R) (j : p.Party) (l : Label p) : Prop := M.who = update B.who l (insert j (B.who l))

/-- **Each move keeps the invariant, and each of its posts is allowed.** -/
structure Keeps : Prop where
  first : Inv C g key ({} : State R) {}
  notes : ∀ (s : State R) (B : Board R) (M : Notes R), Inv C g key s B → M.who = B.who → Inv C g key s { B with toNotes := M }
  call : ∀ (s : State R) B x named, Inv C g key s B → s.desk.Admits x → ∀ o ∈ (stepped C Q g key C' x s.desk.book s.vault).support,
    let n := s.desk.note named o.1.2 x o.1.1
    match n.2 with
    | none => Inv C g key { s with desk := n.1, vault := o.2 } B
    | some (j, l, chals) => let J := jobOf key n.1 o.2 s.noise chals l
      B.Allows C (.send j l J) ∧ ∀ M, Joins B M j l → Inv C g key { s with desk := n.1, vault := o.2, body := bodies s.body j l } (B.note M j l J)
  commit : ∀ (s : State R) B j a, Inv C g key s B → s.desk.Waits j a →
    ∀ o ∈ (stepped C Q g key C' (.commit a ((s.desk.at' (some (.attempt a))).split C' a)) s.desk.book s.vault).support, a ∈ o.1.2.committed →
    ∀ y, (y = s.noise ∨ a ∉ s.desk.book.committed ∧ ∃ z, y = update s.noise a z) → let J := commitJob s.desk s.vault (y a) a
      B.Allows C (.send j (.commit a) J) ∧ ∀ M, Joins B M j (.commit a) →
        Inv C g key { s with desk := { s.desk with book := o.1.2, committed := insert (j, a) s.desk.committed }, noise := y } (B.note M j (.commit a) J)
  shows : ∀ (s : State R) B j n i κ, Inv C g key s B → s.desk.kitAt j n i = some κ → ∃ v ∈ s.body j n i, i < 16 ∧ (position v i).kit = κ ∧
    (∀ k, B.Allows C (.show j v (.ofNat 16 i) k)) ∧ (∃ J ∈ B.jobs (.step v), J.setting.kit v i = s.desk.at' (some (.kit κ))) ∧
    (∀ o ∈ s.desk.book.lists j n, v.list = o.view.list) ∧
    ∀ o ∈ (stepped C Q g key univ (.reclaim j n i) s.desk.book s.vault).support, Inv C g key { s with desk := { s.desk with book := o.1.2 } } B

/-! ## The parts -/
def PartKeeps : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) g key, Keeps (R := R) C C' Q g key
def PartReal : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (A : Player R (Bytes × Sig)), p.Ok → R.Ok ε → C ⊆ C' →
  #C' = p.f → Pr (game C C' Q A) ≤ Pr (run (realBoard C C') (outer C C' Q A))
def PartRelay : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (A : Player R (Bytes × Sig)), p.Ok → R.Ok ε → C ⊆ C' →
  #C' = p.f → Pr (run (lockBoard C C') (outer C C' Q A)) ≤ Pr (MoulinTables.game C C' Q (translate C C' Q A))
def PartCounts : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (A : Player R (Bytes × Sig)) h h' m,
  A.Calls h h' m → (outer C C' Q A).Calls h' m
theorem ends_of (a : PartReal) (b : PartRelay) (c : PartCounts) : StepEnds := fun p R C C' Q ε A ok hR hC hf =>
  ⟨outer C C' Q A, a p R C C' Q ε A ok hR hC hf, c p R C C' Q A, b p R C C' Q ε A ok hR hC hf⟩

end MoulinTables.Wire.Ends
