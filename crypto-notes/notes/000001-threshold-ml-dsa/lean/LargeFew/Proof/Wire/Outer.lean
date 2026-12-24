import LargeFew.Proof.Wire.Boards
import Common.KeyOnly.Proof.Whole

/-! # The book and the vault as a caller of both boards, under a fixed function in place of the hash -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

abbrev Caller := Prog (Toss.Post R ⊕ Sum.Post R) (Two Toss.Post.Reply Sum.Post.Reply)
/-- The book, the vault, what the adversary has named, and the values Ω. -/
structure State where
  (book : Book p := {}) (vault : Vault p := {}) (named : p.Req → Option (Named R) := fun _ => none) (image : p.Req → Name → Vec 6 Fq := 0)
variable {R} (g : Bytes → Out) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (key : Key)
def toss (x : Toss.Post R) : Caller R x.Reply := call (R := Two Toss.Post.Reply Sum.Post.Reply) (.inl x)
def sum (x : Sum.Post R) : Caller R x.Reply := call (R := Two Toss.Post.Reply Sum.Post.Reply) (.inr x)
/-- The true answers, with the seed e. -/
def whole (e : Word) : (z : Bytes ⊕ Ask p) → Vault p → PMF (Two (fun _ => Out) Ask.Reply z × Vault p)
  | .inl z, V => .pure (g z, V)
  | .inr .seed, V | .inr (.complete ..), V => .pure (e, V)
  | .inr z, V => Vault.answer key z V
namespace State
variable (s : State R)
/-- A step of the book. -/
def step (gate : Prop) (x : Call p) (e : Word := 0) : Caller R (x.Reply × State R) :=
  sample ((lawWith (whole g key e) (Book.step C Cs Q gate x s.book) s.vault).map fun r => (r.1.1, { s with book := r.1.2, vault := r.2 }))
/-- `Notes.asking` as steps of the book: Mask on the positions that the view masks, and Release on those that it answers. -/
def asking (v : View p) : Caller R (Shown × State R) := do
  let s ← (List.finRange 16).foldlM (fun (s : Shown × State R) (i : Fin 16) => (v.picks[i.val]?.filter fun _ => decide (Masks v i)).elim (pure s) fun π =>
    (fun r => ((update s.1.1 i r.1, s.1.2), r.2)) <$> s.2.step g C Cs Q key True (.number v.list.coin i π)) ((fun _ => none, fun _ => none), s)
  (List.finRange 16).foldlM (fun (s : Shown × State R) (i : Fin 16) =>
    if Answers v i then (fun r => ((s.1.1, update s.1.2 i r.1), r.2)) <$> s.2.step g C Cs Q key True (.ask v) else pure s) s
/-- The book after ⊥ is named with the signer b. -/
def void (l : Listing p) (b : Option p.Signer) : Caller R (State R) := b.elim (pure s) fun b => (·.2) <$> s.step g C Cs Q key True (.void l b)
/-- The honest member that the translator bars after seeds that pass early. -/
def absent (l : Listing p) : Option p.Signer := {i ∈ l.signers \ Cs | { list := l } ∉ s.book.called i}.min
/-- One move, with messages and tests left to the boards. -/
def move : (x : Move R) → Caller R (x.Reply × State R)
  | .hash (.commit j n i e) => (·, s) <$> toss (.hash j n i e)
  | .hash z => (·, s) <$> sum (.hash z)
  | .hand a x ν => do
    let (r, s) ← s.step g C Cs Q key True (.hand a x)
    if r then do
      let ν := (s.named x).getD ν
      let s ← (univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun (s : State R) z => let n := nameOf x.attempts z.1 z.2
        (fun e : Option (Vec 6 Fq) × State R => { e.2 with image := update s.image x (update (s.image x) n (e.1.getD (s.image x n))) }) <$>
          s.step g C Cs Q key True (.commit x n (ν.split n))) { s with named := update s.named x (some ν) }
      let u : Rows R × (Fin p.most → Slot R → Vec 6 Fq) ← sum (.hand a x ⟨key, s.vault, ν⟩ (s.image x) {l | (l, x) ∈ s.book.handed})
      (fun c => (some ⟨u.1, u.2, c⟩, s)) <$> toss (.macs a x)
    else pure (none, s)
  | .draw j coins => do
    let (r, s) ← s.step g C Cs Q key True (.draw j coins)
    r.elim (pure (none, s)) fun n => (fun c => (some (n, c), s)) <$> toss (.draw j n coins)
  | .take j x w mac => if s.book.Takes j x then do s.step g C Cs Q key (← toss (.take j x mac (s.book.Lets C (.take j x w)))) (.take j x w) else pure (False, s)
  | .list j n msg root pairs => let l := s.book.listing j n msg root pairs
    if s.book.key ≠ none ∧ s.book.Lists j l then do
      let r : Option p.Signer × Seeds p × Word ← toss (.list j l (∀ i ∈ (l.signers \ Cs).erase j, { list := l } ∈ s.book.called i))
      let s ← s.void g C Cs Q key l r.1
      s.step g C Cs Q key True (.list j n msg root pairs r.2.1) r.2.2
    else pure (none, s)
  | .seeds j n e => (s.book.lists j n).elim (pure (False, s)) fun v => do
    let ok : Prop ← if v.seeds = none then toss (.test j v.list (s.book.shown v.list j) e
      (s.absent Cs v.list ≠ none ∧ s.book.barred v.list = none ∨ s.book.Lets C (.seeds j n e))) else pure False
    let s ← if ok then s.void g C Cs Q key v.list (s.absent Cs v.list) else pure s
    s.step g C Cs Q key ok (.seeds j n e)
  | .step j n y count => (s.book.lists j n).elim (pure (none, s)) fun v => do
    let (r, s) ← s.step g C Cs Q key (Formed R v y) (.step j n (numbers R v y) count y)
    ((s.book.lists j n).filter fun _ => decide r).elim (pure (none, s)) fun v => do
      let (d, s) ← if s.book.Agreed Cs v then Prod.map some id <$> s.asking g C Cs Q key v else pure (none, s)
      (fun u => (some u, s)) <$> sum (.step j v (((s.named n.1).map (·.points)).getD fun _ => {}) d)
  | .respond j n i => do
    let (r, s) ← s.step g C Cs Q key True (.respond j n i)
    ((s.book.lists j n).filter fun _ => decide r).elim (pure (none, s)) fun v => (fun u => (some u, s)) <$> sum (.respond j (home v i) i)
  | .show j n i k => (s.book.lists j n).elim (pure (False, s)) fun v => do
    s.step g C Cs Q key (← if p.chain ∧ i < v.answered then sum (.show j (home v i) i k (s.book.Lets C (.show j n i))) else pure False) (.show j n i)
  | .call x => if Plain x then s.step g C Cs Q key True x else pure (x.refuse, s)
end State
/-- The last test. -/
def won (a : Bytes × Sig) (B : Book p) : P Prop := do pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ B.key ≠ none ∧ a.1 ∉ B.signed)
/-- The whole game as a caller of the boards. -/
def outer (A : Player R (Bytes × Sig)) : Caller R Prop := do
  let key ← sample (ideal Stock.key)
  let r ← A.serve (σ := State R) (fun | .inl z, s => pure (g z, s) | .inr x, s => s.move g C Cs Q key x) {}
  sample (fixed (V := fun _ => Out) g (won key r.1 r.2.book))

/-! ## One board at a time -/
variable {σ τ α : Type}
abbrev TossBoard (R : Rings p) (σ : Type) := (x : Toss.Post R) → σ → OnCells R (x.Reply × σ)
abbrev SumBoard (R : Rings p) (τ : Type) := (x : Sum.Post R) → τ → OnCells R (x.Reply × τ)
def both (a : TossBoard R σ) (b : SumBoard R τ) : (x : Toss.Post R ⊕ Sum.Post R) → σ × τ → OnCells R (Two Toss.Post.Reply Sum.Post.Reply x × σ × τ)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> a x s.1
  | .inr x, s => (fun r => (r.1, s.1, r.2)) <$> b x s.2
/-- The caller with the board for sums inside. -/
def toToss (b : SumBoard R τ) (t : τ) (E : Caller R α) : Prog (Toss.Post R) Toss.Post.Reply α := Prod.fst <$> E.serve (fun
  | .inl x, t => (·, t) <$> call (R := Toss.Post.Reply) x | .inr x, t => (b x t).via fun z => call (R := Toss.Post.Reply) (.other z)) t
/-- The caller with the board for coins inside. -/
def toSum (a : TossBoard R σ) (s : σ) (E : Caller R α) : Prog (Sum.Post R) Sum.Post.Reply α := Prod.fst <$> E.serve (fun
  | .inl x, s => (a x s).via fun z => call (R := Sum.Post.Reply) (.other z) | .inr x, s => (·, s) <$> call (R := Sum.Post.Reply) x) s

/-! ## The parts -/
def PartReal : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig)) g, Fine R C Cs C' →
  fixed (V := fun _ => Out) g (game C C' Cs Q A) True ≤ win (both (Toss.real C Cs) (Sum.real C C' Cs)) ({}, {}) (outer g C Cs Q A)
def PartRelay : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig)) g, Fine R C Cs C' →
  win (both (Toss.lean C Cs) (Sum.lean C Cs)) ({}, {}) (outer g C Cs Q A) ≤ fixed (V := fun _ => Out) g (LargeFew.game C Cs Q (translate C Cs A)) True
def PartToss : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig)) g h g' m u k,
  Fine R C Cs C' → A.Calls h g' m u k → let D := toToss (Sum.real C C' Cs) {} (outer g C Cs Q A); Toss.Just C Cs D {} ∧ Toss.Calls D g' u
def PartSum : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig)) g h g' m u k,
  Fine R C Cs C' → A.Calls h g' m u k → let D := toSum (Toss.lean C Cs) {} (outer g C Cs Q A); Sum.Just C Cs k D {} ∧ Sum.Calls D g' u
/-- At most 16 Q kits have a complete Mask. -/
def PartKits : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Helper) (Cs : Finset p.Signer) (Q : ℕ) (A : Player R (Bytes × Sig)) g h g' m u k,
  Fine R C Cs C' → A.Calls h g' m u k → Sum.Just C Cs (min k (16 * Q)) (toSum (Toss.lean C Cs) {} (outer g C Cs Q A)) {}

end LargeFew.Wire
