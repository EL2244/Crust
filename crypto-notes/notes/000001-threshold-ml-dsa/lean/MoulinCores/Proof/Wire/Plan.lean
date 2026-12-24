import MoulinCores.Statement.Wire.Translator

/-! # Messages apart from the signer: the board, its three forms and the steps between them -/
noncomputable section
namespace MoulinCores.Wire
open Common Common.KeyOnly Common.Negacyclic SeedEngine Finset Function Classical
variable {p : Profile} (R : Rings p)

/-- What stands from the rounding of an attempt on. -/
structure Fixed where (arc lead : High) (point : Vec 6 Fq) (key : Pair)
/-- All that the terms under a label read. -/
structure Job where
  (setting : Setting R) (fixed : Fixed) (product : Fin 256 → Fp) (mask : Fp) (cell : Fin 64) (noise : p.Party → Vec 5 Fq)
/-- The calls of the board. -/
inductive Post | fix (a : Name) (x : Fixed) | hash (z : Hash R) | send (j : p.Party) (l : Label) (job : Job R)
variable {R} in
abbrev Post.Reply : Post R → Type | fix .. => Unit | hash z => Option z.Val | send _ l _ => l.Msg R
/-- The record of the board. -/
structure Board extends Notes R where
  fixed : Name → Option Fixed := fun _ => none
  jobs : Label → Option (Job R) := fun _ => none
/-- A caller of `H` and the board. -/
abbrev Caller := Prog (Bytes ⊕ Post R) (Two (fun _ => Out) Post.Reply)
abbrev Host := (x : Post R) → Board R → With (R := R) Bytes (fun _ => Out) (x.Reply × Board R)

variable {R} (C C' : Finset p.Party)
namespace Job
variable (J : Job R)
def values : R.Values where
  top e := R.upTop (R.digitsOf J.fixed.lead J.fixed.arc e)
  point i := R.upLow (J.fixed.point i)
  s₁ i := R.upLow (J.fixed.key.1 i)
  s₂ i := R.upLow (J.fixed.key.2 i)
  product i := R.upMask (J.product i)
  gamma i := R.upMask (cross J.fixed.key.1 J.fixed.key.1 i)
  mask := R.upMask J.mask
  cells c := if c = J.cell then 1 else 0
/-- `ψ'`, `D`, the truth of a view, and the verdict with the response. -/
def low (c : Chal) : Vec 6 Fq := J.fixed.point - 16 * scale c (modq J.fixed.key.2)
def masked (c : Chal) : Fp :=
  ∑ i, c i * J.product i + gain p.k * (∑ i, mul c (conj c) i * cross J.fixed.key.1 J.fixed.key.1 i : ℤ) + J.mask
def True (v : View) : Prop := v.top = J.fixed.arc ∧ v.low = J.low v.chal ∧ v.mask = J.masked v.chal
def verdict (v : View) : Option (Vec 5 Fq) := if (J.cell.val - firstCell p.k v.mask) % 64 ≤ 32 then
  some (∑ j ∈ p.signers J.setting.crew \ C, J.noise j + scale v.chal (modq J.fixed.key.1)) else none
/-- The notes with the true values of the attempt under the challenge of the label. -/
def notes (M : Notes R) : Label → Notes R
  | .top a _ => { M with arc := update M.arc a J.fixed.arc }
  | .stage a _ v | .release a v =>
    { M with arc := update M.arc a J.fixed.arc, low := update M.low a (J.low v.chal), mask := update M.mask a (J.masked v.chal) }
/-- The sum of all terms under a label. -/
def total (sχ : R.Secrets × R.Weights) : (l : Label) → l.Msg R
  | .top .. => R.digitsOf J.fixed.lead J.fixed.arc
  | .stage _ _ v => (J.low v.chal, J.masked v.chal)
  | .release _ v => (fun t n => R.keys C' J.setting.crew sχ.1 J.setting.marks n t + (sχ.1 t n).2 * R.wires sχ.2 J.fixed.lead v J.values 1 t,
      ∑ j ∈ p.signers J.setting.crew \ C, J.noise j + scale v.chal (modq J.fixed.key.1))
end Job

/-- Each honest signer sends once under a label, all on one job, and after the rounding. -/
def Board.Allows (B : Board R) : Post R → Prop
  | .fix a _ => B.fixed a = none
  | .hash (.weights a _) => B.fixed a ≠ none
  | .hash _ => True
  | .send j l J => j ∈ p.signers J.setting.crew \ C ∧ j ∉ B.who l ∧ B.fixed l.attempt = some J.fixed ∧ J.setting.lead = J.fixed.lead ∧
      (B.jobs l = none ∨ B.jobs l = some J)
def Post.refuse : (x : Post R) → x.Reply | fix .. => () | hash _ => none | send .. => 0
/-- A board from its rule for messages, which gives the message and the new notes. -/
def board (f : (j : p.Party) → (l : Label) → Job R → Notes R → With (R := R) Bytes (fun _ => Out) (l.Msg R × Notes R)) : Host R :=
  fun x B => if B.Allows C x then match x with
    | .fix a y => pure ((), { B with fixed := update B.fixed a (some y) })
    | .hash z => (fun y => (some y, B)) <$> (B.set z).elim (look (.hash z)) pure
    | .send j l J => (fun r => (r.1, { B with toNotes := r.2, jobs := update B.jobs l (some J) })) <$> f j l J B.toNotes
  else pure (x.refuse, B)
/-- The messages of the protocol. -/
def realBoard : Host R := board C fun j l J M =>
  (·, { M with who := update M.who l (insert j (M.who l)) }) <$> send C C' J.setting J.values (J.noise j) j l
/-- Pads are gone. An entry is uniform, or completes its sum. All keepers wrap and lock. -/
def padBoard : Host R := board C fun j l J M => do
  let sχ ← secretsOf l
  let u : l.Msg R ← sample (match l with | .top .. | .stage .. | .release .. => unif _)
  let m := l.gather J.setting.crew j fun O => if (O \ C).erase j ⊆ M.who l then
    J.total C C' sχ l - ∑ i ∈ O ∩ C, term C' J.setting 0 0 sχ i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
  pure (← cover C' J.setting sχ.1 j l m, { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) })
/-- The messages of the translator, on the true values. -/
def lockBoard : Host R := board C fun j l J M => do
  let (m, M, sχ) ← fake C C' J.setting (J.notes M l) j l
  pure (m, match l with
    | .release a v => if p.signers J.setting.crew \ C ⊆ M.who l ∧ J.True v then M.unlock C C' J.setting sχ a v (J.verdict C v) else M
    | _ => M)
/-- The run of a caller beside a board. -/
def run (h : Host R) (D : Caller R Prop) : P Prop := Prod.fst <$> aside Table.law (D.serve (σ := Board R)
  (fun | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, B => h x B) {})
/-- At most `h'` calls of `Hash` and `m` messages. -/
def Caller.Calls (D : Caller R Prop) (h' m : ℕ) : Prop :=
  Law.Calls (fun | .inr (.hash _) => true | _ => false) D h' ∧ Law.Calls (fun | .inr (.send ..) => true | _ => false) D m

/-! ## The signer as a caller of the board -/
def post (x : Bytes ⊕ Post R) : Caller R (Two (fun _ => Out) Post.Reply x) := call (R := Two (fun _ => Out) Post.Reply) x
/-- The label reads a kit. -/
def Label.Masks : Label → Prop | .top .. => False | .stage _ s _ => s = p.last | .release .. => True
/-- The job of a label. Where no kit is read, its entries are left at zero. -/
def jobOf (key : Key) (W : Desk R) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) (r : Request p) (l : Label) : Job R :=
  let σ := W.setting r l; let a := l.attempt
  { setting := if l.Masks (p := p) then σ else { σ with holds := { σ.holds with mask := default, cells := default } }
    fixed := ⟨(V.tries a).arc, W.lead a, (V.tries a).point, key.2⟩
    product := (V.nonces (V.tries a).plan.nonce).product
    mask := if l.Masks (p := p) then (V.kits l.kit).mask else 0
    cell := if l.Masks (p := p) then Fin.ofNat 64 (V.kits l.kit).cell else 0
    noise := y a }
variable (N : Counts)
/-- `move`, with its messages left to the board. -/
def outerMove (key : Key) : (x : Move R) → State (R := R) → Caller R (x.Reply × State (R := R))
  | .hash z, s => (·, s) <$> post (.inr (.hash z))
  | .call x named marks, (W, V, y) => if W.Admits N x then do
      let ((r, B), V') ← (Book.step C N x W.book).serve (σ := Vault p) (fun
        | .inl z, V => (·, V) <$> post (.inl z)
        | .inr z, V => if Ask.Ahead z then sample (Vault.answer key z V) else pure (z.refuse, V)) V
      let y := match x with
        | .act n (.enter i j ..) => update y (n, i) (update (y (n, i)) j (y (n, i) j + modq ((V'.tries (n, i)).noise.1 - (V.tries (n, i)).noise.1)))
        | _ => y
      let (W, sends) := W.note named marks B x r
      match x, r with
      | .act n (.round i ..), some _ => post (.inr (.fix (n, i) ⟨(V'.tries (n, i)).arc, W.lead (n, i), (V'.tries (n, i)).point, key.2⟩))
      | _, _ => pure ()
      match sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·) with
      | some ((j, l), req) => (fun m => ((r, some ⟨l, m⟩), W, V', y)) <$> post (.inr (.send j l (jobOf key W V' y req l)))
      | none => pure ((r, none), W, V', y)
    else pure ((Call.refuse x, none), W, V, y)
/-- The whole game as a caller of the board. -/
def outer (A : Player R (Bytes × Sig)) : Caller R Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← A.serve (σ := State) (fun | .inl z, s => (·, s) <$> post (.inl z) | .inr x, s => outerMove C N key x s) ({}, {}, 0)
  pure ((← accepts (fun z => post (.inl z)) 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)

/-- The game is this caller beside the real board, with the counts of the adversary. -/
def StepOuter : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (A : Player R (Bytes × Sig)), p.Ok → #C ≤ p.f →
  Pr (game C C' N A) ≤ Pr (run (realBoard C C') (outer C N A)) ∧ ∀ h h' m, A.Calls h h' m → (outer C N A).Calls h' m
/-- Pads, and the sums of weighted points. It is exact. -/
def StepPads : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop), p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f →
  Pr (run (realBoard C C') D) ≤ Pr (run (padBoard C C') D)
/-- Weights, wraps and locks. -/
def StepLocks : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop) (h' m : ℕ), p.Ok → R.Ok ε →
  C ⊆ C' → #C' = p.f → D.Calls h' m → Pr (run (padBoard C C') D) ≤ Pr (run (lockBoard C C') D) + (h' + m) * ε
/-- The last board reads only what the ideal steps show. -/
def StepRelay : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (N : Counts) (A : Player R (Bytes × Sig)), p.Ok → #C ≤ p.f →
  Pr (run (lockBoard C C') (outer C N A)) ≤ Pr (MoulinCores.game C N (translate C C' N A))

end MoulinCores.Wire
