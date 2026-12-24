import OutsideTables.Proof.Wire.Ends.Outcomes
import OutsideTables.Proof.Use.Local

/-! # What ties the state of the caller to the board, under any form -/
noncomputable section
namespace OutsideTables.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fp Split)
variable {p : Profile} {R : Rings p} (C : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (key : Key)

/-- A noise is zero off its list of makers and at corrupt helpers. -/
def Off (y : Name → p.Helper → Pair) : Prop := ∀ n a, (a ∉ p.wide n \ C → (y n a).1 = 0) ∧ (a ∉ p.narrow n \ C → (y n a).2 = 0)
/-- The count of attempts is that of the committed ones. -/
def Counted (B : Book p) : Prop := B.committed.Finite ∧ B.tries = B.committed.ncard ∧ B.tries ≤ cap
/-- The key as it is posted. -/
def keyed (named : p.Helper → KeyPart R) : Keyed R := ⟨(truth key ({} : Vault p) 0 0).toKeyPart, named, key.1.2⟩
/-- What holds of the desk, the noises and the commitments that were sent. -/
structure Kept (s : State R) : Prop where
  pub : ∀ k ∈ s.desk.book.key, k = key.pub
  loc : s.desk.book.Local Cs
  (counted : Counted cap s.desk.book) (off : Off C s.noise)
  committed : ∀ n ∈ s.desk.book.committed, .attempt n ∈ s.desk.book.made ∧ s.desk.named n.unpair.1 ≠ none ∧
    ∃ x ∈ s.desk.book.orders n.unpair.1, x.Has n.unpair.1 (.attempt n)
  named : ∀ b, ∀ ν ∈ s.desk.named b, s.desk.book.key ≠ none ∧ ∀ a, (ν.points a).toKeyPart = s.desk.key a
  handed : ∀ a b, (a, b) ∈ s.desk.handed → a ∉ C ∧ s.desk.named b ≠ none ∧ ∃ x ∈ s.desk.book.orders b, x.Fits ∧
    (∀ n, x.Has b (.attempt n) → n ∈ s.desk.book.committed) ∧ ∀ n, x.Has b (.kit n) → .kit n ∈ s.desk.book.made
  given : ∀ a b, s.given b a ≠ none ↔ (a, b) ∈ s.desk.handed
  /-- What a signer holds or has listed comes from a batch whose commitments of honest helpers it took as they were sent. -/
  took : ∀ j y, s.desk.book.mark j y ≠ .spent ∨ (∃ l, .list l ∈ s.desk.book.called j ∧ (y = .coin l.coin ∨ y ∈ l.items)) →
    ∀ x ∈ s.desk.book.orders (batch y), ∀ a ∉ C, s.given (batch y) a = some (own (s.desk.book.kept j (batch y)) (batch y) x a)
/-- The record of the board follows the state. -/
structure Follows (s : State R) (B : Board R) : Prop where
  stored : B.key = s.desk.book.key.map fun _ => keyed key s.desk.key
  (handed : B.handed = s.desk.handed) (given : B.given = s.given)
  jobs : ∀ b, (B.jobs b = none ↔ ∀ a, (a, b) ∉ s.desk.handed) ∧
    ∀ J ∈ B.jobs b, ∃ x ∈ s.desk.book.orders b, J = jobOf key s b x (s.desk.naming b)
  count : B.count = {n ∈ s.desk.book.committed | B.jobs n.unpair.1 ≠ none}.ncard
  lists : ∀ j l, j ∈ B.who (.list l) ↔ .list l ∈ s.desk.book.called j
  masks : ∀ j l i π, j ∈ B.who (.mask l i π) ↔ .mask l i π ∈ s.desk.book.called j
  opens : (∀ j l i π v, j ∈ B.who (.open l i π v) → .mask l i π ∈ s.desk.book.called j ∧ ∀ o ∈ s.desk.book.lists j l.coin, o.told i = some v) ∧
    ∀ j n, ∀ o ∈ s.desk.book.lists j n, ∀ i π v, o.picks[i]? = some π → o.told i = some v → j ∈ B.who (.open o.list i π v)
  answers : ∀ j l i π v, (∃ e, j ∈ B.who (.answer l i π v e)) ↔ .answer l i π v ∈ s.desk.book.called j
def Inv (s : State R) (B : Board R) : Prop := Kept C Cs cap key s ∧ Follows key s B
/-- The fields of a board that the rules read. -/
def core (B : Board R) := (B.key, B.jobs, B.handed, B.given, B.count, B.who)
/-- The board once `j` has sent under `l`, as far as the rules read it. -/
def joins (B : Board R) (j : p.Holder) (l : Label R) : Board R := { B with who := update B.who l (insert j (B.who l)) }
/-- The board after a hand-off, as far as the rules read it. -/
def gave (B : Board R) (a : p.Helper) (b : Name) (J : Job R) (c : Sealed p) : Board R := { B.withJob b J with
  handed := insert (a, b) B.handed, given := update B.given b (update (B.given b) a (some c)) }
/-- The state with a new book and vault. -/
def State.after (s : State R) (B : Book p) (V : Vault p) : State R := { s with desk := { s.desk with book := B }, vault := V }
/-- The state `t` comes from `s` by Commit on some attempts of the batch `b`. -/
structure Mid (s : State R) (b : Name) (x : Order p) (t : State R) : Prop where
  desk : t.desk = { s.desk with book := { s.desk.book with committed := t.desk.book.committed, tries := t.desk.book.tries } }
  (vault : t.vault = s.vault) (given : t.given = s.given) (counted : Counted cap t.desk.book) (off : Off C t.noise)
  old : ∀ n ∈ s.desk.book.committed, n ∈ t.desk.book.committed ∧ t.noise n = s.noise n
  new : ∀ n ∈ t.desk.book.committed, n ∈ s.desk.book.committed ∨ x.Has b (.attempt n)
/-- The state once the batch is named, and after the hand-off. -/
def State.naming (t : State R) (b : Name) (ν : Named R) : State R := { t with desk := { t.desk with named := update t.desk.named b (some ν) } }
def State.gave (t : State R) (a : p.Helper) (b : Name) (c : Option (Sealed p)) : State R :=
  { t with desk := { t.desk with handed := insert (a, b) t.desk.handed }, given := update t.given b (update (t.given b) a c) }

variable (H : Bytes → Out)
/-- **Each move keeps the invariant, and each of its posts is allowed.** -/
structure Keeps : Prop where
  first : Inv C Cs cap key ({} : State R) {}
  core : ∀ (s : State R) B B', Inv C Cs cap key s B → core B' = core B → Inv C Cs cap key s B'
  /-- A step of the book, but for the key, Commit and a release. A Take passes only on the commitments that were sent. -/
  step : ∀ (s : State R) B gate x r B' V' e, Inv C Cs cap key s B → x ≠ .key → (∀ a u, x ≠ .commit a u) → (∀ n i, x ≠ .ask n i) →
    (∀ j b w c, x = .take j b w c → gate → ∀ y ∈ s.desk.book.orders b, ∀ a ∉ C, s.given b a = some (own c b y a)) →
    Goes H key C Cs cap (half key) gate s.desk.book s.vault x r B' V' → match sends B' e x r with
      | none => Inv C Cs cap key (s.after B' V') B
      | some (j, l) => B.Allows C Cs cap (.send j l) ∧ Inv C Cs cap key (s.after B' V') (joins B j l)
  keys : ∀ (s : State R) B r B' V' named, Inv C Cs cap key s B → Goes H key C Cs cap (half key) True s.desk.book s.vault .key r B' V' →
    V' = s.vault ∧ match s.desk.book.key, r with
      | none, some k => k = key.pub ∧ B.key = none ∧
          Inv C Cs cap key { s.after B' V' with desk := { (s.after B' V').desk with key := named } } { B with key := some (keyed key named) }
      | _, _ => Inv C Cs cap key (s.after B' V') B
  mid : ∀ (s : State R) B b x, Inv C Cs cap key s B → Mid C cap s b x s
  commit : ∀ (s t : State R) b x i u r B' V', Mid C cap s b x t → i < x.attempts →
    Goes H key C Cs cap (half key) True t.desk.book t.vault (.commit (nameOf b i) u) r B' V' → V' = t.vault ∧ (r = none → B' = t.desk.book) ∧
      (r ≠ none → nameOf b i ∉ t.desk.book.committed ∧ B'.committed = insert (nameOf b i) t.desk.book.committed ∧
        ∀ z, ∀ y ∈ (noises C u (nameOf b i) z).support, Mid C cap s b x { t.after B' V' with noise := update t.noise (nameOf b i) y })
  hand : ∀ (s t : State R) B a b x ν, Inv C Cs cap key s B → s.desk.book.orders b = some x → s.desk.Ready C a b x → Mid C cap s b x t →
    let ν := s.desk.naming b ν; let t := t.naming b ν
    Inv C Cs cap key t B ∧ t.desk.naming b = ν ∧ ((∀ i < x.attempts, nameOf b i ∈ t.desk.book.committed) → let J := jobOf key t b x ν
      B.Allows C Cs cap (.hand a b J) ∧ ∀ c, Inv C Cs cap key (t.gave a b (some c)) (gave B a b J c))
  seeds : ∀ (s : State R) B j n o e, Inv C Cs cap key s B → s.desk.book.lists j n = some o → o.list.coin = n ∧ B.Allows C Cs cap (.seeds j o.list e)
  shows : ∀ (s : State R) B j n o i b κ c, Inv C Cs cap key s B → s.desk.book.lists j n = some o → i ∈ o.answered → s.desk.shown j n i b = some c →
    c.1 = (o.list.at i).attempt ∧ B.Allows C Cs cap (.show j o.list i b κ c.2)
def PartKeeps : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Holder) (cap : ℕ) (ε ε' : ℝ) key H,
  Fine C C' Cs R ε ε' → Keeps (R := R) C Cs cap key H

/-! ## The caller under fixed oracles -/
variable {C Cs cap key} (g : (z : U R) → UV R z) {α : Type}
/-- The hash among the fixed oracles. -/
abbrev hashOf : Bytes → Out := fun z => g (.inl z)
theorem fixed_early {X τ : Type} {A : X → Type} {G : (x : X) → τ → PMF (A x × τ)} {hash : Bytes → Prog X A Out}
    (h : ∀ z t, lawWith G (hash z) t = .pure (H z, t)) (c : Code p α) (V : Vault p) (t : τ) :
    lawWith G (c.serve (early key hash) V) t = (lawWith (beside H (half key)) c V).map (·, t) := by
  induction c generalizing V with
  | ret a => exact (PMF.pure_map (fun x : α × Vault p => (x, t)) (a, V)).symm
  | draw l k ih => simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    have : lawWith G (early key hash x V) t = (beside H (half key) x V).map (·, t) := by
      rcases x with x | x
      · simp only [early, beside, lawWith_map, h, PMF.pure_map]
      · simp only [early, beside, half]; split
        · rfl
        · rw [lawWith_pure, PMF.pure_map]
    show lawWith G (early key hash x V >>= fun r => (k r.1).serve (early key hash) r.2) t = _
    rw [lawWith_seq, this, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
/-- The board under fixed oracles, as the host of the caller. -/
def under' (h : Host R) : (x : Bytes ⊕ Post R) → Board R → PMF (Two (fun _ => Out) Post.Reply x × Board R) := fun x B => fixed g (below h x B)
theorem under_hash (h : Host R) (z : Bytes) (B) : lawWith (under' g h) (post (.inl z)) B = .pure (hashOf g z, B) := by
  simp only [post, lawWith_call, under', below, hashed, fixed_map, fixed_call, PMF.pure_map]
theorem under_post (h : Host R) (x : Post R) (B) : lawWith (under' g h) (post (.inr x)) B = fixed g (cells (h x B)) := lawWith_call ..
theorem under_booked (h : Host R) (gate x) (s : State R) (B) : lawWith (under' g h) (booked C Cs cap key gate x s) B =
    (stepped (hashOf g) key C Cs cap gate x s.desk.book s.vault).map fun o => ((o.1.1, s.after o.1.2 o.2), B) := by
  rw [booked, lawWith_map, fixed_early (hashOf g) (under_hash g h), PMF.map_comp]; rfl
theorem fixed_boardMove {C'} (h : Host R) (x s) : fixed g (boardMove C C' Cs cap key h x s) =
    (lawWith (under' g h) (outerMove C C' Cs cap key x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [boardMove, fixed_map, fixed_serve]; rfl

end OutsideTables.Wire.Ends
