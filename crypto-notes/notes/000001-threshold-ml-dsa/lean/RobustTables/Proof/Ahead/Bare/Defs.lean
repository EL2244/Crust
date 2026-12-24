import RobustTables.Statement.Claims
import MoulinTables.Proof.Wire.Locks.Both

/-! # Revealed items: one caller and two stores

Both games of the step are one caller of a store, which answers the hash, the calls of the vault and reveals. A reveal reads the vault, or a table
apart. The store has a second form on cells, in which the hidden values of an item are drawn when a call first reads them. -/
noncomputable section
namespace RobustTables.Bare
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {α β : Type}

/-! ## The store -/
/-- The hash and the vault, a reveal, and a read of the table apart whose value is dropped. -/
inductive Op (p : Profile) | low (z : Bytes ⊕ Ask p) | reveal (y : Item) | touch (y : Item)
abbrev Op.Val : Op p → Type | low z => Two (fun _ => Out) Ask.Reply z | reveal y => Hidden y | touch _ => Unit
abbrev Ops (p : Profile) := Prog (Op p) Op.Val
def op (x : Op p) : Ops p x.Val := call (R := Op.Val) x
/-- Code for the hash and the vault, as a caller of the store. -/
def emb (c : Code p α) : Ops p α := c.via fun z => op (.low z)
abbrev Hashes := Bytes → Option Out
abbrev hashes := ro (V := fun _ : Bytes => Out) fun _ => unif Out
/-- The vault beside the hash. -/
def below (key : Key) : (z : Bytes ⊕ Ask p) → Vault p × Hashes → PMF (Two (fun _ => Out) Ask.Reply z × Vault p × Hashes)
  | .inl z, s => (hashes z s.2).map fun r => (r.1, s.1, r.2)
  | .inr x, s => (Vault.answer key x s.1).map fun r => (r.1, r.2, s.2)
/-- The store on values. A reveal reads the table apart if `apart` holds, and the vault if not. -/
def real (key : Key) (apart : Bool) : (x : Op p) → (Vault p × Hashes) × Tab Hidden → PMF (x.Val × (Vault p × Hashes) × Tab Hidden)
  | .low z, s => (below key z s.1).map fun r => (r.1, r.2, s.2)
  | .reveal y, s => if apart then (ro Hidden.law y s.2).map fun r => (r.1, s.1, r.2) else .pure (hidden s.1.1 y, s)
  | .touch y, s => if apart then (ro Hidden.law y s.2).map fun r => ((), s.1, r.2) else .pure ((), s)

/-! ## The store on cells -/
/-- The cell of an item in the vault (`false`) and in the table apart. -/
abbrev Cell := Bool × Item
abbrev Cell.Val (c : Cell) : Type := Hidden c.2
def Cell.law (c : Cell) : PMF c.Val := Hidden.law c.2
abbrev Reader := Prog Cell Cell.Val
def cell (c : Cell) : Reader c.Val := call (R := Cell.Val) c
/-- The nonce with the shown part of `n` and the hidden values `v`. -/
def fillNonce {m : ℕ} (key : Key) (n : Nonce m) (v : Pair × Vec 5 Fq) : Nonce m :=
  ⟨n.toCover, v.1, (fun i => (product v.1 key.2 i : Short)) - ∑ U, n.known U - n.reply, v.2⟩
def fillKit {m : ℕ} (n : Kit m) (v : (Fp × Fp) × ℕ × ℕ) : Kit m := ⟨n.toFace, v.1, v.2⟩
/-- The vault with the hidden values of one attempt, or of one kit, read from its cell. -/
def readNonce (key : Key) (a : Name) (V : Vault p) : Reader (Vault p) :=
  (fun v => { V with nonces := update V.nonces a (fillNonce key (V.nonces a) v) }) <$> cell (false, .attempt a)
def readKit (κ : Name) (V : Vault p) : Reader (Vault p) :=
  (fun v => { V with kits := update V.kits κ (fillKit (V.kits κ) v) }) <$> cell (false, .kit κ)
/-- A read whose value is dropped. -/
def early (eager : Bool) (c : Cell) (k : Reader α) : Reader α := if eager then cell c >>= fun _ => k else k
/-- The calls of the vault on cells. The vault keeps the shown parts of nonces and kits alone. -/
def answer (key : Key) (eager : Bool) : (x : Ask p) → Vault p → Reader (x.Reply × Vault p)
  | .nonce a known, V => early eager (false, .attempt a) <|
      (fun e => (e, { V with nonces := update V.nonces a ⟨⟨known, e⟩, 0, 0, 0⟩ })) <$> sample (unif (Fin 256 → Short))
  | .kit κ known, V => early eager (false, .kit κ) do
      let υ ← sample (unif (Fin p.seeds → Fp)); let e ← sample (unif Dial)
      pure ((υ, e), { V with kits := update V.kits κ ⟨⟨fun U => (known U, υ U), e⟩, 0, 0⟩ })
  | .commit a C s, V => do let W ← readNonce key a V; (fun r => (r.1, V)) <$> sample (Vault.answer key (.commit a C s) W)
  | .mask a κ c, V => do let W ← readNonce key a V; let W ← readKit κ W; (fun r => (r.1, V)) <$> sample (Vault.answer key (.mask a κ c) W)
  | .verdict a κ c D, V => do let W ← readNonce key a V; let W ← readKit κ W; (fun r => (r.1, V)) <$> sample (Vault.answer key (.verdict a κ c D) W)
  | x, V => sample (Vault.answer key x V)
def onCells (key : Key) (eager apart : Bool) : (x : Op p) → Vault p × Hashes → Reader (x.Val × Vault p × Hashes)
  | .low (.inl z), s => (fun r => (r.1, s.1, r.2)) <$> sample (hashes z s.2)
  | .low (.inr x), s => (fun r => (r.1, r.2, s.2)) <$> answer key eager x s.1
  | .reveal y, s => (·, s) <$> cell (apart, y)
  | .touch y, s => early (eager && apart) (true, y) (pure ((), s))
abbrev cells (key : Key) (eager apart : Bool) := under (ro Cell.law) (onCells (p := p) key eager apart)
def winReal (key : Key) (apart : Bool) (E : Ops p Prop) : ℝ≥0∞ :=
  mean (lawWith (real key apart) E (({}, fun _ => none), fun _ => none)) fun r => ind r.1
def winCells (key : Key) (eager apart : Bool) (E : Ops p Prop) : ℝ≥0∞ :=
  mean (lawWith (cells key eager apart) E (({}, fun _ => none), fun _ => none)) fun r => ind r.1

/-! ## The rule of use -/
/-- The nonces and kits that were made, those that a call of the vault has read, and those that were revealed. -/
structure Log where (made used shown : Set Item := ∅)
/-- An item is made once and before all else. A call of the vault reads no revealed item, and an item that it has read is not revealed. -/
def Log.Allows (d : Log) : Op p → Prop
  | .low (.inr (.nonce a _)) => .attempt a ∉ d.made
  | .low (.inr (.kit κ _)) => .kit κ ∉ d.made
  | .low (.inr (.commit a ..)) => .attempt a ∈ d.made ∧ .attempt a ∉ d.shown
  | .low (.inr (.mask a κ _)) | .low (.inr (.verdict a κ ..)) =>
    (.attempt a ∈ d.made ∧ .attempt a ∉ d.shown) ∧ .kit κ ∈ d.made ∧ .kit κ ∉ d.shown
  | .reveal y => y ∈ d.made ∧ y ∉ d.used
  | _ => True
def Log.note (d : Log) : Op p → Log
  | .low (.inr (.nonce a _)) => { d with made := insert (.attempt a) d.made }
  | .low (.inr (.kit κ _)) => { d with made := insert (.kit κ) d.made }
  | .low (.inr (.commit a ..)) => { d with used := insert (.attempt a) d.used }
  | .low (.inr (.mask a κ _)) | .low (.inr (.verdict a κ ..)) => { d with used := insert (.kit κ) (insert (.attempt a) d.used) }
  | .reveal y => { d with shown := insert y d.shown }
  | _ => d
/-- Each call on each path keeps the rule, and the end meets `post`. -/
def Ruled (post : α → Log → Prop) : Ops p α → Log → Prop
  | .ret a, d => post a d
  | .draw _ k, d => ∀ b, Ruled post (k b) d
  | .ask x k, d => d.Allows x ∧ ∀ r, Ruled post (k r) (d.note x)

/-! ## The caller -/
abbrev Kept := Spare × (Name → Option (Vec 5 Fq))
variable (C C' : Finset p.Party) (Q : ℕ)
def front : (x : Bytes ⊕ Base p) → Kept × Book p → Ops p (Two (fun _ => Out) Base.Reply x × Kept × Book p)
  | .inl z, s => (·, s) <$> op (.low (.inl z))
  | .inr (.call x), ((U, said), B) => if U.Lets x then
      (fun r => (r.1, (U.after x, recorded said x r.1), r.2)) <$> emb (Book.step C C' Q x B) else pure (x.refuse, (U, said), B)
  | .inr (.reveal y), ((U, said), B) => if y ∈ B.made ∧ y ∉ U.used ∧ ∀ n, y ≠ .coin n then
      (fun v => (some v, ({ U with shown := insert y U.shown }, said), B)) <$> op (.reveal y)
    else (fun _ => (none, (U, said), B)) <$> op (.touch y)
  | .inr (.again n), s => pure (s.1.2 n, s)
def caller (key : Key) (A : BasePlayer p (Bytes × Sig)) : Ops p Prop := do
  let r ← A.serve (front C C' Q) (({}, fun _ => none), {})
  emb ((Firm.forged key r.2.2 r.1).via MoulinTables.hash)

/-! ## The steps -/
/-- On values and on cells that are drawn at the making, a caller that keeps the rule wins alike. -/
def Eager : Prop := ∀ (p : Profile) (key : Key) (apart : Bool) (E : Ops p Prop), Ruled (fun _ _ => True) E {} →
  winReal key apart E = winCells key true apart E
/-- Once cells are drawn late, a reveal may read the cell apart. -/
def Moves : Prop := ∀ (p : Profile) (key : Key) (E : Ops p Prop), Ruled (fun _ _ => True) E {} →
  winCells key false false E ≤ winCells key false true E
def Keeps : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (A : BasePlayer p (Bytes × Sig)),
  Ruled (fun _ _ => True) (caller C C' Q key A) {}
def Left : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (A : BasePlayer p (Bytes × Sig)),
  Pr (do let r ← baseRun C C' Q key A; Firm.forged key r.2.2.1 r.1) ≤ (winReal key false (caller C C' Q key A)).toReal
def Right : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (A : BasePlayer p (Bytes × Sig)),
  (winReal key true (caller C C' Q key A)).toReal ≤ Pr (do let r ← (around C C' Q (bare A)).serve (keeper key) {}; Firm.forged key r.1.2 r.1.1)
def Counts : Prop := ∀ (p : Profile) (α : Type) (A : BasePlayer p α) (h m : ℕ), Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m → (bare A).Calls h m

/-- A coupling of two stores on the calls that the rule allows carries over to a run. -/
theorem Ruled.run {σ τ : Type} {h : (x : Op p) → σ → PMF (x.Val × σ)} {h' : (x : Op p) → τ → PMF (x.Val × τ)} {Rel : Log → σ → τ → Prop}
    (step : ∀ x d s t, d.Allows x → Rel d s t → Coupled (fun r r' => r.1 = r'.1 ∧ Rel (d.note x) r.2 r'.2) 1 0 (h x s) (h' x t))
    {E : Ops p Prop} {post d s t} (e : Ruled post E d) (hs : Rel d s t) :
    mean (lawWith h E s) (fun r => ind r.1) ≤ mean (lawWith h' E t) fun r => ind r.1 := by
  induction E generalizing d s t with
  | ret a => simp only [lawWith, mean_pure]; exact le_rfl
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b (e b) hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    simpa using step x d s t e.1 hs _ _ (fun _ => mean_ind_le_one _ _) fun r r' c => by rw [← c.1]; exact ih r.1 (e.2 _) c.2
theorem late (key : Key) (apart : Bool) (E : Ops p Prop) : winCells key true apart E = winCells key false apart E := by
  have drop {α : Type} (b : Bool) (c : Cell) (k : Reader α) : MoulinCores.Blur Cell.law (early b c k) (early false c k) := by
    cases b
    · exact MoulinCores.Blur.refl _
    · exact MoulinCores.Blur.drop _ _
  have step (x : Op p) (s) : MoulinCores.Blur Cell.law (onCells key true apart x s) (onCells key false apart x s) := by
    rcases x with (z | x) | y | y
    · exact MoulinCores.Blur.refl _
    · refine MoulinCores.Blur.left (p := answer key true x s.1) (p' := answer key false x s.1) ?_ fun r => pure (r.1, r.2, s.2)
      cases x <;> first | exact MoulinCores.Blur.refl _ | exact drop _ _ _
    · exact MoulinCores.Blur.refl _
    · exact drop _ _ _
  exact le_antisymm (MoulinCores.Blur.run step _ _ _ E ind ind_le_one) (MoulinCores.Blur.run (fun x s => (step x s).symm) _ _ _ E ind ind_le_one)
theorem bareStep_of (a : Eager) (b : Moves) (c : Keeps) (l : Left) (r : Right) (n : Counts) : BareStep := fun p C C' Q key A _ _ _ => by
  refine ⟨(l p C C' Q key A).trans (le_trans ?_ (r p C C' Q key A)), n p _ A⟩
  refine ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_
  have k := c p C C' Q key A
  rw [a p key false _ k, a p key true _ k, late, late]
  exact b p key _ k

end RobustTables.Bare
