import MoulinTables.Proof.Wire.Plan
import MoulinCores.Proof.Wire.Locks.Tools

/-! # Boards between pads and locks

Both boards are written as callers of one family of operations. The operations have two hosts. The first reads the tables. The second holds each
key, blind and stream of a party outside `C⁺` in a cell of its own, answers a call that holds a key that is not open from a table apart, and
logs the guess. -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-! ## Keys, spots and cells -/
/-- The keys `ξ`, `σ⁰`, `σ¹` and `ξ'`, by item and owner. -/
inductive Key (p : Profile) | gate (n : Name) (l : p.Party) | rej (κ : Name) (l : p.Party) | acc (κ : Name) (l : p.Party) | guard (κ : Name) (l : p.Party)
abbrev Key.Val : Key p → Type | gate .. | rej .. | acc .. => R.K | guard .. => R.L
/-- A key with a value. -/
abbrev Guess := (c : Key p) × c.Val R
/-- The place of a stream or of a lock. -/
inductive Spot (p : Profile) | body (v : View p) (i : Fin 16) (j : p.Party) | lock (v : View p) (i : Fin 16) (j : p.Party)
abbrev Spot.Val : Spot p → Type | body .. => (p.Party → R.K) × Vec 5 Fq | lock .. => Vec 5 Fq
def Spot.view : Spot p → View p | body v .. | lock v .. => v
inductive Cell (p : Profile)
  | key (c : Key p) | blind (n : Name) (l : p.Party) | shade (κ : Name) (l : p.Party) | spot (y : Spot p) | inner (v : View p)
abbrev Cell.Val : Cell p → Type
  | key c => c.Val R | blind .. => R.K × R.K | shade .. => R.L | spot y => y.Val R | inner _ => Fin 16 → p.Party → R.K
def Cell.law : (c : Cell p) → PMF (c.Val R)
  | key (.gate ..) | key (.rej ..) | key (.acc ..) | key (.guard ..) | blind .. | shade .. | spot (.body ..) | spot (.lock ..) | inner _ => unif _
abbrev Code := Prog (Cell p) (Cell.Val R)
abbrev Cells := Tab (Cell.Val R)
abbrev Tbl := Tab (Table.Val (R := R))
variable {R}
def cell (c : Cell p) : Code R (c.Val R) := call (R := Cell.Val R) c
/-- The kit at a position, as `secretsOf` reads it. -/
def kitOf (v : View p) (n : ℕ) : Name := (position v (Fin.ofNat 16 n)).kit
/-- The first positions of the groups that were released up to this view. -/
def firsts (v : View p) : List ℕ := starts 0 (v.steps.dropLast.map (·.2))
/-- The chain of a party outside `C⁺`. -/
def chainOf (s : Secrets R) (v : View p) (i : Fin 16) (j : p.Party) : Chain R := ((s.1 j).1,
  if j ∈ keepers v.list.signers then (firsts v).map fun n => (s.2 (.ofNat 16 n) j).2.1 else [], (List.range i).map fun n => (s.2 (.ofNat 16 n) j).1.1)
/-- The point of `Hash` that an honest party outside `C⁺` calls at a spot. -/
def Spot.point (s : Secrets R) : Spot p → Hash R
  | .body v i j => .body v i j (chainOf s v i j)
  | .lock v i j => .lock v i j ((s.2 i j).1.1 + (s.2 i j).1.2)
def Spot.cast (s : Secrets R) : (y : Spot p) → (y.point s).Val → y.Val R | .body .., x | .lock .., x => x
def spotOf : Hash R → Spot p | .body v i j _ => .body v i j | .lock v i j _ => .lock v i j
def uncast : (z : Hash R) → (spotOf z).Val R → z.Val | .body .., x | .lock .., x => x
def owner : Hash R → p.Party | .body _ _ j _ | .lock _ _ j _ => j
/-- The lists in a call have the lengths of the true chain. -/
def Shaped : Hash R → Prop
  | .body v i j k => k.2.1.length = (if j ∈ keepers v.list.signers then (firsts v).length else 0) ∧ k.2.2.length = i
  | .lock .. => True
/-- The keys that a call holds, with its values for them. -/
def guesses : Hash R → List (Guess R)
  | .body v i j k => ⟨.gate v.list.coin j, k.1⟩ :: (((firsts v).zip k.2.1).map (fun x => ⟨.guard (kitOf v x.1) j, x.2⟩) ++
      ((List.range i).zip k.2.2).map fun x => ⟨.rej (kitOf v x.1) j, x.2⟩)
  | .lock v i j k => [⟨.acc (position v i).kit j, k⟩]
/-- The key belongs to the coin or to a kit of the view. -/
def Key.In (v : View p) : Key p → Prop
  | gate n _ => n = v.list.coin | rej κ _ | acc κ _ | guard κ _ => ∃ i : Fin 16, (position v i).kit = κ

/-! ## The operations and their two hosts -/
variable (R) in
inductive Op
  | secrets (v : View p) | own (y : Spot p) | hash (z : Hash R) | «open» (v : View p) (U : Set (Key p)) | test (κ : Name) (j : p.Party) (k : R.K)
  | kit (κ : Name)
abbrev Op.Val : Op R → Type
  | secrets _ => Secrets R | own y => y.Val R | hash z => z.Val | «open» .. => Unit | test .. => Prop | kit _ => KitKeys R
variable (R) in
abbrev Ops := Prog (Op R) Op.Val
def op (x : Op R) : Ops R x.Val := call (R := Op.Val) x
/-- The operations on the tables. -/
def onTables : (x : Op R) → Code' R x.Val
  | .secrets v => secretsOf (.step v)
  | .own y => do let s ← secretsOf (.step y.view); y.cast s <$> look (.hash (y.point s))
  | .hash z => look (.hash z)
  | .open v _ => (fun _ => ()) <$> secretsOf (.step v)
  | .test κ j k => (fun s : KitKeys R => k = (s j).1.1 + (s j).1.2) <$> look (.kitKeys κ)
  | .kit κ => look (.kitKeys κ)
/-- The table answers its calls. No operation calls `H`. -/
def tab : (x : Bytes ⊕ Table R) → Tbl R → PMF (Two (fun _ => Out) Table.Val x × Tbl R)
  | .inl _, T => pure (0, T)
  | .inr z, T => ro Table.law z T
def first (x : Op R) (T : Tbl R) : PMF (x.Val × Tbl R) := lawWith tab (onTables x) T

def coinCells (n : Name) : Code R (CoinKeys R) := each p.N fun l => do pure (← cell (.key (.gate n l)), ← cell (.blind n l))
def kitCells (κ : Name) : Code R (KitKeys R) := each p.N fun l => do
  let a : R.K ← cell (.key (.rej κ l)); let b : R.K ← cell (.key (.acc κ l))
  pure ((a, b - a), ← cell (.key (.guard κ l)), ← cell (.shade κ l))
def secretCells (v : View p) : Code R (Secrets R) := do pure (← coinCells v.list.coin, ← each 16 fun i => kitCells (position v i).kit)
variable (R) in
/-- The open keys, the guesses at keys that were not open, and the table apart. -/
structure Side where
  opened : Set (Key p) := ∅
  log : List (Guess R) := []
  T : Tab (Hash.Val (R := R)) := fun _ => none
def hashLaw (z : Hash R) : PMF z.Val := Table.law (.hash z)
/-- All guesses are true. -/
def allTrue : List (Guess R) → Code R Prop
  | [] => pure True
  | g :: l => do let x ← cell (.key g.1); let b ← allTrue l; pure (x = g.2 ∧ b)
/-- Some guess is true. -/
def anyTrue : List (Guess R) → Code R Prop
  | [] => pure False
  | g :: l => do let a ← (· = g.2) <$> cell (.key g.1); let b ← anyTrue l; pure (a ∨ b)
variable (C C' : Finset p.Party)
def apartCall (z : Hash R) (S : Side R) : Code R (z.Val × Side R) := (fun r => (r.1, { S with T := r.2 })) <$> sample (ro hashLaw z S.T)
/-- The operations on cells. If `eager` holds, each one also reads the cells that the first host draws with it. -/
def onCells (eager : Bool) : (x : Op R) → Side R → Code R (x.Val × Side R)
  | .secrets v, S => (·, S) <$> secretCells v
  | .own y, S => do
    if eager then let _ ← secretCells y.view
    (·, S) <$> cell (.spot y)
  | .hash z, S => if owner z ∈ C' ∨ ¬ Shaped z then apartCall z S else
      match (guesses z).find? fun g => decide (g.1 ∉ S.opened) with
      | some g => apartCall z { S with log := g :: S.log }
      | none => do if ← allTrue (guesses z) then (fun x => (uncast z x, S)) <$> cell (.spot (spotOf z)) else apartCall z S
  | .open v U, S => do
    if eager then let _ ← secretCells v
    pure ((), { S with opened := S.opened ∪ {c ∈ U | c.In v} })
  | .test κ j k, S => do
    if eager then let _ ← kitCells κ
    if .acc κ j ∈ S.opened then (fun x : R.K => (k = x, S)) <$> cell (.key (.acc κ j)) else pure (False, { S with log := ⟨.acc κ j, k⟩ :: S.log })
  | .kit κ, S => (·, S) <$> kitCells κ
abbrev second (eager : Bool) := under (ro (Cell.law R)) (onCells (R := R) C' eager)
/-- The chance that a guess in the log is true. -/
def risk (s : Side R × Cells R) : ℝ≥0∞ := lazy (Cell.law R) (anyTrue s.1.log) s.2 True
def win₁ (E : Ops R Prop) : ℝ≥0∞ := mean (lawWith first E fun _ => none) fun r => ind r.1
def win₂ (eager : Bool) (E : Ops R Prop) : ℝ≥0∞ := mean (lawWith (second C' eager) E ({}, fun _ => none)) fun r => ind r.1
def lose₂ (eager : Bool) (E : Ops R Prop) : ℝ≥0∞ := mean (lawWith (second C' eager) E ({}, fun _ => none)) fun r => risk r.2
/-- The caller asks for own points of parties outside `C⁺` alone. -/
def Owned : Op R → Prop | .own (.body _ _ j) | .own (.lock _ _ j) => j ∉ C' | _ => True

/-! ## The boards as callers -/
def secretsO : Label p → Ops R (Secrets R) | .step v => op (.secrets v) | _ => pure 0
def lockedO (σ : Setting R) (o : Values R) (s : Secrets R) (j : p.Party) : Label p → Ops R (Fin 16 → Vec 5 Fq)
  | .step v => each 16 fun i => if Released v i then (σ.response C' v o i j + ·) <$>
      (if j ∈ C' then op (.hash (.lock v i j ((σ.kit v i).accept C' (s.2 i) j))) else op (.own (.lock v i j))) else pure 0
  | _ => pure 0
def streamsO (σ : Setting R) (s : Secrets R) (j : p.Party) : (l : Label p) → Ops R (l.Msg R × (Fin 16 → Vec 5 Fq))
  | .step v => (fun b => (Label.gather j (.step v) fun _ => (0, 0, 0, fun i => (b i).1), fun i => (b i).2)) <$>
      each 16 fun i => if Released v i then
        (if j ∈ C' then op (.hash (.body v i j (σ.chain C' v s i j))) else op (.own (.body v i j))) else pure 0
  | _ => pure 0
/-- The keys that a complete view shows. -/
def shows (J : Job R) (v : View p) : Set (Key p) := let S := v.list.signers
  {c | match c with
    | .gate n l => n = v.list.coin ∧ l ∈ S ∧ sent v = 0 ∧ 0 < done v ∧ v.toss = J.coin
    | .guard κ l => κ = (position v (sent v)).kit ∧ l ∈ keepers S ∧ sent v < done v ∧ ∀ i, Released v i → reported v i = J.number v i
    | .rej κ l => l ∈ S ∧ ∃ i, Released v i ∧ (position v i).kit = κ ∧ J.Live v i ∧ ¬ J.Passes v i
    | .acc κ l => l ∈ S ∧ ∃ i, Released v i ∧ (position v i).kit = κ ∧ J.Live v i ∧ J.Passes v i}
/-- After the last honest message on a view, its keys are open. -/
def opening (J : Job R) (M : Notes R) : Label p → Ops R Unit
  | .step v => if v.list.signers \ C ⊆ M.who (.step v) then op (.open v (shows J v)) else pure ()
  | _ => pure ()
def uniform (l : Label p) : PMF (l.Msg R) := match l with | .commit _ | .list _ | .step _ => unif _
def padSend (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) : Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let s ← secretsO l; let u ← sample (uniform l)
  let m := l.gather j fun O => if (O \ C).erase j ⊆ M.who l then
    J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
  let z ← lockedO C' J.setting J.values s j l; let b ← streamsO C' J.setting s j l
  let M := { M with who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m) }
  opening C J M l
  pure ((m, z) + b, M)
def fakeO (σ : Setting R) (M : Notes R) (j : p.Party) (l : Label p) : Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let s ← secretsO l; let u ← sample (uniform l); let w ← sample (unif (Fin 16 → Vec 5 Fq))
  let m := l.gather j fun O => l.hide (if (O \ C).erase j ⊆ M.who l then
    M.total C' σ s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
  let z ← match l with
    | .step v => if j ∈ C' then lockedO C' σ {} s j l else pure fun i : Fin 16 => if Released v i then w i else 0
    | _ => pure 0
  let b ← streamsO C' σ s j l
  pure ((if ∃ v, l = .step v ∧ Apart C' v.list.signers j then m else m + b.1, z + b.2), { M with
    who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) })
def unlockO (σ : Setting R) (v : View p) (i : Fin 16) (z : Option (Vec 5 Fq)) (M : Notes R) : Ops R (Notes R) := do
  let l := Label.step v; let S := v.list.signers; let s ← secretsO l; let n := σ.kit v i
  let total (g : p.Party) := if z.isSome then n.accept C' (s.2 i) g else (n.seeds C' (s.2 i) g).1
  let M ← {g ∈ S | Apart C' S g}.toList.foldlM (fun (M : Notes R) g => do
    let y := Hash.body v i g (σ.chain C' v s i g)
    let rest : Terms R := ∑ k ∈ S ∩ C, term C' σ {} 0 s k l S + ∑ k ∈ (S \ C).erase g, M.sent l k
    let b : y.Val ← op (.own (.body v i g))
    pure { M with set := update M.set y (some (fun k => if k ∈ S then (M.sent l g).2.2.2 i k - (total k - rest.2.2.2 i k) else b.1 k, b.2)) }) M
  pure (z.elim M fun z => { M with
    passed := insert (v.list, i.val) M.passed
    set := (S \ C').toList.foldl (fun set j => update set (.lock v i j (n.accept C' (s.2 i) j))
      (some (M.points l j i - σ.response C' v { μ := fun _ => z } i j))) M.set })
def lockSend (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) : Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let (u, M) ← fakeO C C' J.setting (J.notes C M l) j l
  let ask (v : View p) (M : Notes R) (i : Fin 16) : Ops R (Notes R) :=
    if Released v i ∧ v.list.signers \ C ⊆ M.who l ∧ J.Live v i then unlockO C C' J.setting v i (J.answer v i) M else pure M
  let M ← match l with | .step v => (List.finRange 16).foldlM (ask v) M | _ => pure M
  opening C J M l
  pure (u, M)
/-- A board as a caller of the operations. -/
def boardO (f : (j : p.Party) → (l : Label p) → Job R → Notes R → Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R))
    (g : Notes R → p.Party → View p → ℕ → Prop) (x : Post R) (B : Board R) : Ops R (x.Reply × Board R) :=
  if B.Allows C x then match x with
    | .hash z => (·, B) <$> (B.set z).elim (op (.hash z)) pure
    | .send j l J => (fun r => (r.1, B.note r.2 j l J)) <$> f j l J B.toNotes
    | .show j v i k => if j ∈ C' then
        (fun s : KitKeys R => (k = ((B.jobs (.step v)).elim {} (·.setting.kit v i)).accept C' s j ∧ g B.toNotes j v i, B)) <$> op (.kit (position v i).kit)
      else (fun t : Prop => (t ∧ g B.toNotes j v i, B)) <$> op (.test (position v i).kit j k)
  else pure (x.refuse, B)
def padO := boardO (R := R) C C' (padSend C C') fun _ _ _ _ => True
def lockO := boardO (R := R) C C' (lockSend C C') fun M j v i => j ∈ C' ∨ (v.list, i) ∈ M.passed
variable (R) in
abbrev Env := Prog (Post R) Post.Reply Prop
/-- An environment with a board around the operations. -/
def around (h : (x : Post R) → Board R → Ops R (x.Reply × Board R)) (D : Env R) : Ops R Prop := Prod.fst <$> D.serve h {}
/-- The caller with `H` as its own draws. -/
def absorb (D : Caller R Prop) : Env R := Prod.fst <$> D.serve (σ := Bytes → Option Out)
  (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) fun _ => none
/-- Calls of `Hash` and showings. -/
def counted : Post R → Bool | .send .. => false | _ => true
structure Fine (ε : ℝ) : Prop where (ok : p.Ok) (rings : R.Ok ε) (sub : C ⊆ C') (card : #C' = p.f)

/-! ## The steps -/
/-- The two hosts agree until a guess is true. -/
def Swap : Prop := ∀ (p : Profile) (R : Rings p) (C' : Finset p.Party) (E : Ops R Prop), Only (Owned C') E →
  win₁ E ≤ win₂ C' true E + lose₂ C' true E ∧ win₂ C' true E ≤ win₁ E + lose₂ C' true E
/-- Both boards are callers of the first host. -/
def Forms : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (D : Caller R Prop),
  Pr (run (padBoard C C') D) = (win₁ (around (padO C C') (absorb D))).toReal ∧
  Pr (run (lockBoard C C') D) = (win₁ (around (lockO C C') (absorb D))).toReal ∧
  (∀ D : Env R, Only (Owned C') (around (padO C C') D) ∧ Only (Owned C') (around (lockO C C') D)) ∧
  ∀ h' m, D.Calls h' m → Law.Calls counted (absorb D) (h' + m)
/-- On cells, the completing role moves to the keeper apart, and the locks are set late. -/
def Moves : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Env R), Fine (R := R) C C' ε →
  win₂ C' false (around (padO C C') D) ≤ win₂ C' false (around (lockO C C') D) ∧
  lose₂ C' false (around (padO C C') D) ≤ lose₂ C' false (around (lockO C C') D)
/-- Each call of `Hash` and each showing adds at most `ε`. -/
def Rare : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Env R) (n : ℕ), Fine (R := R) C C' ε →
  Law.Calls counted D n → lose₂ C' false (around (lockO C C') D) ≤ n * .ofReal ε

end MoulinTables.Wire.Locks
