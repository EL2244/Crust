import MoulinTables.Proof.Two.Wire.Plan
import MoulinCores.Proof.Wire.Locks.Tools

/-! # Boards between pads and locks, in two rounds

All boards are callers of one family of operations, which has two hosts. Both read the hidden keys from *kept* tables, and all else from cells. The
first host answers `Hash` from one cell for each point. The second holds the stream of each *spot* in a cell of its own, answers a call that holds a
key that is not open from the cell of its point, and logs the guess. Most steps hold for each function `ω` in place of the kept tables. -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-! ## Keys, spots and cells -/
/-- The keys that can be shut: `ξ`, a seed `σ^b`, the value `ρ^b` of the garbler apart toward `j`, a label `K + x Δ`, the key of a row of the last table,
and `k_g[t]`. -/
inductive Key (p : Profile)
  | gate (n : Name) (j : p.Party) | seed (a : Name) (g : p.Party) (b : Bool) | tie (a : Name) (j : p.Party) (b : Bool)
  | label (a : Name) (g : p.Party) (i : Fin 5) (x : Res p i) | exit (a : Name) (g : p.Party) (d : ZMod p.digit) | turn (a : Name) (g : p.Party) (t : Cell p)
abbrev Key.Val : Key p → Type | label _ _ i _ => Fin (R.len i) → Res p i | exit .. => Exit R | _ => R.K
/-- A key with a value. -/
abbrev Guess := (c : Key p) × c.Val R
/-- The place of a stream. -/
inductive Spot (p : Profile)
  | body (v : View p) (i : Fin 16) (j : p.Party) | lock (v : View p) (i : Fin 16) (j : p.Party)
  | first (a : Name) (g : p.Party) (i : Fin 5) (x : Res p i) | last (a : Name) (g : p.Party) (d : ZMod p.digit)
  | row (a : Name) (g : p.Party) (t : Cell p) (k : p.Party) | bundle (a : Name) (g : p.Party) (b : Bool)
abbrev Spot.Val : Spot p → Type
  | body .. => Body R × Vec 5 Fq | lock .. => Vec 5 Fq | first .. => Exit R | last .. | row .. => R.K | bundle .. => Bunch R
/-- The cells: a point of `Hash`, a spot (of which a body reads `terms` and `point` instead), and what the translator draws ahead for a garbler. -/
inductive Slot
  | plain (z : Hash R) | spot (y : Spot p) | terms (v : View p) (i : Fin 16) (j : p.Party) | point (v : View p) (i : Fin 16) (j : p.Party)
  | rows (a : Name) (g : p.Party) | tables (a : Name) (g : p.Party)
variable {R} in
abbrev Slot.Val : Slot R → Type
  | plain z => z.Val | spot y => y.Val R | terms .. => Body R | point .. => Vec 5 Fq | rows .. => Rows R | tables .. => Garbled R
variable {R} in
def Slot.law : (c : Slot R) → PMF c.Val
  | plain z => Table.law (.hash z)
  | spot (.body ..) | spot (.lock ..) | spot (.first ..) | spot (.last ..) | spot (.row ..) | spot (.bundle ..) | terms .. | point .. | rows ..
  | tables .. => unif _
/-- Code on cells, and code on cells and kept tables. -/
abbrev Code := Prog (Slot R) Slot.Val
abbrev Cells := Tab (Slot.Val (R := R))
abbrev Wide := With R (Slot R) Slot.Val
abbrev Kept := (z : Table R) → z.Val
variable {R}
def wideLaw : (z : Slot R ⊕ Table R) → PMF (Two Slot.Val Table.Val z) | .inl c => c.law | .inr z => z.law
def slot (c : Slot R) : Wide R c.Val := call (R := Two Slot.Val Table.Val) (.inl c)
/-- The code with the function `ω` in place of the kept tables. -/
def fix (ω : Kept R) {α : Type} (x : Wide R α) : Code R α := x.via fun | .inl c => call c | .inr z => pure (ω z)
/-- The stream of a spot. -/
def readSpot : (y : Spot p) → Wide R (y.Val R)
  | .body v i j => do pure (← slot (.terms v i j), ← slot (.point v i j))
  | y => slot (.spot y)

variable (C C' : Finset p.Party)
variable (R) in
/-- The garbler apart, or `d` if there is none. -/
def star (a : Name) (d : p.Party) : p.Party := if h : ∃ g, Apart C' (R.garblers a) g then h.choose else d
variable (R) in
/-- The key that the garbler apart puts into `k_j^b`. -/
def tieKey (a : Name) (j : p.Party) (b : Bool) : Key p := if Apart C' (R.garblers a) j then .seed a j b else .tie a j b
def tieGuess (a : Name) (j : p.Party) (b : Bool) (k : Bunch R) : Guess R :=
  if Apart C' (R.garblers a) j then ⟨.seed a j b, k j⟩ else ⟨.tie a j b, k (star R C' a j)⟩
/-- The true value of a key. -/
def Key.read : (c : Key p) → Wide R (c.Val R)
  | gate n j => (fun s : CoinKeys R => (s j).1) <$> look (.coinKeys n)
  | seed a g b => (fun s : Keys R => (s g).1.1 + if b then (s g).1.2 else 0) <$> look (.keys a)
  | tie a j b => (fun s : Keys R => (s (star R C' a j)).2.2.1 j b) <$> look (.keys a)
  | label a g i x => (fun s : Hidden R => fun e => (s.1 g).2.1 i e + x * s.2 g i e) <$> hidden a
  | exit a g d => (fun s : Keys R => (s g).2.2.2.exit d) <$> look (.keys a)
  | turn a g t => (fun s : Keys R => (s g).2.2.2.2.2 t) <$> look (.keys a)
def spotOf : Hash R → Spot p
  | .body v i j _ => .body v i j | .lock v i j _ => .lock v i j | .first a g i x _ => .first a g i x | .last a g d _ => .last a g d
  | .row a g t k _ => .row a g t k | .bundle a g b _ => .bundle a g b
def uncast : (z : Hash R) → (spotOf z).Val R → z.Val
  | .body .., x | .lock .., x | .first .., x | .last .., x | .row .., x | .bundle .., x => x
variable (R) in
/-- The spots that have a cell. -/
def Spot.Mine : Spot p → Prop
  | body _ _ j | lock _ _ j => j ∉ C' | first a g .. | last a g _ | bundle a g _ => g ∈ R.garblers a \ C' | row a g .. => Apart C' (R.garblers a) g
/-- The list in a call has the length of the true chain. -/
def Shaped : Hash R → Prop | .body _ i _ k => k.2.length = i | _ => True
/-- The keys that a call holds, with its values for them. -/
def guesses : Hash R → List (Guess R)
  | .body v i j k => ⟨.gate v.list.coin j, k.1⟩ :: ((List.range i).zip k.2).map fun x => tieGuess C' (attemptAt v x.1) j false x.2
  | .lock v i j k => [tieGuess C' (attemptAt v i) j true k]
  | .first a g i x k => [⟨.label a g i x, k⟩] | .last a g d k => [⟨.exit a g d, k⟩] | .row a g t _ k => [⟨.turn a g t, k⟩]
  | .bundle a g b k => [⟨.seed a g b, k⟩]

/-! ## The operations and their two hosts -/
variable (R) in
/-- What was named for attempts, the open keys, and the guesses at keys that were not open. -/
structure Side where
  named : Name → Option (Named R) := fun _ => none
  opened : Set (Key p) := ∅
  log : List (Guess R) := []
namespace Side
variable (S : Side R)
/-- The attempts that the point of a spot reads were named. -/
def Ready : Spot p → Prop | .body v i _ => ∀ n < i.val, S.named (attemptAt v n) ≠ none | .lock v i _ => S.named (attemptAt v i) ≠ none | _ => True
def Knows : Key p → Prop | .gate .. => True | .seed a .. | .tie a .. | .label a .. | .exit a .. | .turn a .. => S.named a ≠ none
def bunch (a : Name) (j : p.Party) (b : Bool) : Wide R (Bunch R) := (fun s => ((S.named a).getD {}).bunch C C' s a j b) <$> hidden a
/-- The point of `Hash` that the owner of a spot calls, with the change of type. -/
def point : (y : Spot p) → Wide R ((z : Hash R) × (z.Val → y.Val R))
  | .body v i j => do
    let k ← (Key.gate v.list.coin j).read C'; let l ← (List.range i).mapM fun n => S.bunch C C' (attemptAt v n) j false
    pure ⟨.body v i j (k, l), id⟩
  | .lock v i j => (⟨.lock v i j ·, id⟩) <$> S.bunch C C' (attemptAt v i) j true
  | .first a g i x => (⟨.first a g i x ·, id⟩) <$> (Key.label a g i x).read C'
  | .last a g d => (⟨.last a g d ·, id⟩) <$> (Key.exit a g d).read C'
  | .row a g t k => (⟨.row a g t k ·, id⟩) <$> (Key.turn a g t).read C'
  | .bundle a g b => (⟨.bundle a g b ·, id⟩) <$> (Key.seed a g b).read C'
end Side
def Spot.zero : (y : Spot p) → y.Val R | body .. | lock .. | first .. | last .. | row .. | bundle .. => 0
variable (R) in
inductive Op
  | kept (z : Table R) | rows (a : Name) (g : p.Party) | tables (a : Name) (g : p.Party) | name (a : Name) (m : Named R) | «open» (U : Set (Key p))
  | own (y : Spot p) | hash (z : Hash R) | test (a : Name) (j : p.Party) (k : Bunch R)
abbrev Op.Val : Op R → Type
  | kept z => z.Val | rows .. => Rows R | tables .. => Garbled R | name .. | «open» _ => Unit | own y => y.Val R | hash z => z.Val | test .. => Prop
variable (R) in
abbrev Ops := Prog (Op R) Op.Val
def op (x : Op R) : Ops R x.Val := call (R := Op.Val) x
/-- The two hosts. If `apart` holds, spots have cells of their own and guesses are logged. -/
def host (apart : Bool) : (x : Op R) → Side R → Wide R (x.Val × Side R)
  | .kept z, S => (·, S) <$> look z
  | .rows a g, S => (·, S) <$> slot (.rows a g)
  | .tables a g, S => (·, S) <$> slot (.tables a g)
  | .name a m, S => pure ((), { S with named := update S.named a (some ((S.named a).getD m)) })
  | .open U, S => pure ((), { S with opened := S.opened ∪ {c ∈ U | S.Knows c} })
  | .own y, S => (·, S) <$> if S.Ready y then
      (if apart then readSpot y else do let z ← S.point C C' y; z.2 <$> slot (.plain z.1)) else pure y.zero
  | .hash z, S => if apart ∧ (spotOf z).Mine R C' ∧ Shaped z then
      match (guesses C' z).find? fun g => decide (g.1 ∉ S.opened) with
      | some g => (·, { S with log := g :: S.log }) <$> slot (.plain z)
      | none => do
        let y ← S.point C C' (spotOf z)
        (·, S) <$> if y.1 = z then uncast z <$> readSpot (spotOf z) else slot (.plain z)
    else (·, S) <$> slot (.plain z)
  | .test a j k, S => if apart ∧ tieKey R C' a j true ∉ S.opened then pure (False, { S with log := tieGuess C' a j true k :: S.log })
    else (fun b => (S.named a ≠ none ∧ k = b, S)) <$> S.bunch C C' a j true
/-- Some guess is true. -/
def anyTrue : List (Guess R) → Wide R Prop
  | [] => pure False
  | g :: l => do let a ← (· = g.2) <$> g.1.read C'; let b ← anyTrue l; pure (a ∨ b)
def winning (apart : Bool) (E : Ops R Prop) : Wide R Prop := Prod.fst <$> E.serve (host C C' apart) {}
def losing (E : Ops R Prop) : Wide R Prop := do let r ← E.serve (host C C' true) {}; anyTrue C' r.2.log
/-- The chance under the function `ω`, and with the kept tables drawn too. -/
def odds (ω : Kept R) (x : Wide R Prop) : ℝ≥0∞ := lazy Slot.law (fix ω x) (fun _ => none) True
def Odds (x : Wide R Prop) : ℝ≥0∞ := lazy wideLaw x (fun _ => none) True
/-- The caller asks for its own spots and showings of parties outside `C⁺` alone. -/
def Owned : Op R → Prop | .own y => y.Mine R C' | .test _ j _ => j ∉ C' | _ => True

/-! ## The boards as callers -/
/-- A call of a table as an operation. -/
def toOp : (z : Table R) → Ops R z.Val
  | .hash z => op (.hash z)
  | .rows a g => if Apart C' (R.garblers a) g then op (.rows a g) else op (.kept (.rows a g))
  | .tables a g => op (.tables a g)
  | z => op (.kept z)
/-- Code on tables alone as a caller. -/
def lift {α : Type} (x : With R Empty Nothing α) : Ops R α := x.via fun | .inl e => e.elim | .inr z => toOp C' z
def every {ι β : Type} [Fintype ι] (f : ι → Ops R β) : Ops R (ι → β) :=
  (fun y x => y (Fintype.equivFin ι x)) <$> each _ fun n => f ((Fintype.equivFin ι).symm n)
def names (J : Job R) : Label p → Ops R Unit
  | .commit a => op (.name a (J.setting.named (.attempt a)))
  | .list l => l.positions.forM fun x => op (.name x.attempt (J.setting.named (.attempt x.attempt)))
  | .step v => v.list.positions.forM fun x => op (.name x.attempt (J.setting.named (.attempt x.attempt)))
/-- The tables and bundles of a garbler outside `C⁺`. -/
def garbleO (m : Named R) (s : Hidden R) (a : Name) (g : p.Party) : Ops R (Garbled R) := do
  let o := (s.1 g).2.2.2
  let first ← every fun y : (i : Fin 5) × Res p i => (o.step y.1 y.2 + ·) <$> op (.own (.first a g y.1 y.2))
  let last ← every fun d : R.Digit => (o.2.2 (cellAt R d) + ·) <$> op (.own (.last a g d))
  let bundles ← every fun b => ((m.rho C C' s g · b) + ·) <$> op (.own (.bundle a g b))
  pure (fun i x => first ⟨i, x⟩, last, bundles)
def streamsO (σ : Setting R) (s : Secrets R) (j : p.Party) : (l : Label p) → Ops R (l.Msg R × Bare R)
  | .commit a => if Apart C' (R.garblers a) j then (fun h => (Label.gather j (.commit a) fun _ => (0, 0, fun t g => h (t, g)), 0)) <$>
      every fun y : Cell p × p.Party => op (.own (.row a j y.1 y.2)) else lift C' (streams C C' σ s j (.commit a))
  | .list _ => pure 0
  | .step v => if j ∈ C' then lift C' (streams C C' σ s j (.step v)) else
      (fun b => (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0)) <$>
        each 16 fun i => if Released v i then op (.own (.body v i j)) else pure 0
/-- The three changes from pads to locks: tables, bundles and rows are drawn ahead and set late; bodies with no answer are uniform; locks are set late. -/
structure Stage where (garbled dead late : Bool)
variable (g : Stage)
/-- From the terms `m` to the message, and the locked points. -/
def dress (J : Job R) (s : Secrets R) (w : Fin 16 → Vec 5 Fq) (j : p.Party) : (l : Label p) → l.Msg R → Ops R ((l.Msg R × Bare R) × (Fin 16 → Vec 5 Fq))
  | .commit a, m => let σ := J.setting; let l := Label.commit a; let O := R.panel a
    if g.garbled then do
      let z : Bare R ← (if j ∈ C' then lift C' (bare C C' σ {} s j l) else pure 0)
      let y ← toOp C' (.rows a j); let b ← (if Apart C' (R.garblers a) j then pure 0 else streamsO C C' σ s j l)
      let z ← (if j ∈ R.garblers a \ C' then (0, ·) <$> op (.tables a j) else pure z)
      pure ((l.gather j (fun _ => (m.1, m.2.1, y)) + b.1, z), 0)
    else do
      let y ← every fun n => toOp C' (.rows a n)
      let rest : l.Msg R := J.total C C' s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O
      let z : Bare R ← (if j ∈ R.garblers a \ C' then (0, ·) <$> garbleO C C' (σ.named (.attempt a)) (s.2 0) a j else lift C' (bare C C' σ {} s j l))
      let b ← streamsO C C' σ s j l
      pure ((l.gather j fun _ => (m.1, m.2.1, if Apart C' (R.garblers a) j then rest.2.2 - ∑ i ∈ (O \ C).erase j, y i else y j), z) + b, 0)
  | .list _, m => pure ((m, 0), 0)
  | .step v, m => do
    let z : Bare R ← (if j ∈ C' then lift C' (bare C C' J.setting {} s j (.step v)) else if g.late then pure (fun i => if Released v i then w i else 0, 0)
      else (·, 0) <$> each 16 fun i => if Released v i then (J.setting.response C' v J.values i j + ·) <$> op (.own (.lock v i j)) else pure 0)
    let b ← streamsO C C' J.setting s j (.step v)
    pure ((m, z) + b, z.1)
def unlockO (σ : Setting R) (v : View p) (i : Fin 16) (x : Fm p.seeds) (z : Option (Vec 5 Fq)) (M : Notes R) : Ops R (Notes R) := do
  let l := Label.step v; let S := v.list.signers; let s ← lift C' (secretsOf l)
  let a := attemptAt v i; let m := σ.attempt v i; let h := s.2 i; let x := residues x; let t := cellAt R (∑ n, stride R n (x n))
  let M ← (if g.garbled then do
      let rows ← every fun n => toOp C' (.rows a n); let tables ← every fun n => op (.tables a n)
      let M := (R.garblers a \ C').toList.foldl (fun M g => M.path C C' m h a x z.isSome g (tables g)) M
      let known : (Label.commit a).Msg R := ∑ n ∈ R.panel a ∩ C, term C' σ {} 0 (0, fun _ => h) n (.commit a) (R.panel a)
      pure (({g ∈ R.garblers a | Apart C' (R.garblers a) g} ×ˢ R.garblers a).toList.foldl (fun (M : Notes R) (g, k) =>
        M.put (.row a g t k ((h.1 g).2.2.2.2.2 t)) (∑ n ∈ R.panel a \ C, rows n t k + known.2.2 t k - m.seedAt C' h k z.isSome)) M)
    else pure M)
  pure (z.elim M fun z => let M' := { M with passed := insert a M.passed }
    if g.late then (S \ C').toList.foldl (fun M j => M.put (.lock v i j (σ.bunch C C' v s i j true))
      (M.points l j i - σ.response C' v { μ := fun _ => z } i j)) M' else M')
/-- The keys that an answer shows. -/
def Key.Shown (a : Name) (x : Residues p) (b : Bool) : Key p → Prop := let d := ∑ n, stride R n (x n); fun
  | gate .. => False | seed a' _ b' | tie a' _ b' => a' = a ∧ b' = b | label a' _ i y => a' = a ∧ y = x i | exit a' _ d' => a' = a ∧ d' = d
  | turn a' _ t => a' = a ∧ t = cellAt R d
/-- The keys that the last honest message on a view shows. -/
def shows (J : Job R) (M : Notes R) (v : View p) : Set (Key p) :=
  {c | (∃ l ∈ v.list.signers, c = .gate v.list.coin l ∧ v.steps.length = 1 ∧ v.toss = J.coin) ∨
    ∃ i, ∃ y ∈ M.answers v i, c.Shown (R := R) (attemptAt v i) (residues y.1) y.2.isSome}
def uniform (l : Label p) : PMF (l.Msg R) := match l with | .commit _ | .list _ | .step _ => unif _
def mixSend (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) : Ops R ((l.Msg R × Bare R) × Notes R) := do
  names J l
  let M := J.answered C (J.notes C M l) j l; let σ := J.setting
  let s ← lift C' (secretsOf l); let u ← sample (uniform l); let w ← sample (unif (Fin 16 → Vec 5 Fq))
  let rest (O : Finset p.Party) := ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O
  let m := l.gather j fun O => if g.dead then M.hide l (if (O \ C).erase j ⊆ M.who l then
      M.total C' σ s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
    else if (O \ C).erase j ⊆ M.who l then J.total C C' s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
  let (out, z) ← dress C C' g J s w j l m
  let M := { M with
    who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) }
  match l with
  | .step v => do
    let M ← (List.finRange 16).foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlockO C C' g σ v i z.1 z.2 M) M
    if v.list.signers \ C ⊆ M.who (.step v) then op (.open (shows J M v))
    pure (out, M)
  | _ => pure (out, M)
/-- A board as a caller of the operations. -/
def mix (x : Post R) (B : Board R) : Ops R (x.Reply × Board R) :=
  if B.Allows C x ∧ ¬ B.broken then match x with
    | .hash z => (·, B) <$> (B.set z).elim (op (.hash z)) pure
    | .send j l J => (fun r => (r.1, B.note C r.2 j l J)) <$> mixSend C C' g j l J B.toNotes
    | .show j a k => if j ∈ C' then (fun s => (k = ((B.fixed a).elim {} (·.1)).bunch C C' s a j true, B)) <$> lift C' (hidden a)
      else (fun t : Prop => (t ∧ (g.late → a ∈ B.passed), B)) <$> op (.test a j k)
  else pure (x.refuse, { B with broken := True })
variable (R) in
abbrev Env := Prog (Post R) Post.Reply Prop
/-- An environment with a board around the operations. A broken board wins. -/
def around (D : Env R) : Ops R Prop := (fun r => r.1 ∨ r.2.broken) <$> D.serve (mix C C' g) {}
/-- The caller with `H` as its own draws. -/
def absorb (D : Caller R Prop) : Env R := Prod.fst <$> D.serve (σ := Bytes → Option Out)
  (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) fun _ => none
/-- Calls of `Hash` and showings. -/
def counted : Post R → Bool | .send .. => false | _ => true
structure Fine (ε : ℝ) : Prop where (ok : p.Ok) (rings : R.Ok ε) (sub : C ⊆ C') (card : #C' = p.f)

/-! ## The steps -/
/-- The two hosts agree until a guess is true. -/
def Swap : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (ω : Kept R) (E : Ops R Prop), Fine (R := R) C C' ε →
  Only (Owned C') E → odds ω (winning C C' false E) ≤ odds ω (winning C C' true E) + odds ω (losing C C' E) ∧
    odds ω (winning C C' true E) ≤ odds ω (winning C C' false E) + odds ω (losing C C' E)
/-- Both boards are callers of the first host. -/
def Forms : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop), Fine (R := R) C C' ε →
  Pr (run (padBoard C C') D) ≤ (Odds (winning C C' false (around C C' ⟨false, false, false⟩ (absorb D)))).toReal ∧
  (Odds (winning C C' false (around C C' ⟨true, true, true⟩ (absorb D)))).toReal ≤ Pr (run (lockBoard C C') D) ∧
  (∀ g (D : Env R), Only (Owned C') (around C C' g D)) ∧ ∀ h' m, D.Calls h' m → Law.Calls counted (absorb D) (h' + m)
/-- A bound under each function holds with the kept tables drawn. -/
def Lifts : Prop := ∀ (p : Profile) (R : Rings p) (x y z : Wide R Prop), (∀ ω, odds ω x ≤ odds ω y + 2 * odds ω z) → Odds x ≤ Odds y + 2 * Odds z
/-- One change, on the second host. -/
def Moves (g g' : Stage) : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (ω : Kept R) (D : Env R), Fine (R := R) C C' ε →
  odds ω (winning C C' true (around C C' g D)) ≤ odds ω (winning C C' true (around C C' g' D)) ∧
  odds ω (losing C C' (around C C' g D)) ≤ odds ω (losing C C' (around C C' g' D))
/-- Each call of `Hash` and each showing adds at most `ε`. -/
def Rare : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (ε : ℝ) (D : Env R) (n : ℕ), Fine (R := R) C C' ε →
  Law.Calls counted D n → Odds (losing C C' (around C C' ⟨true, true, true⟩ D)) ≤ n * .ofReal ε

theorem stepLocks_of (a : Swap) (b : Forms) (l : Lifts) (c₁ : Moves ⟨false, false, false⟩ ⟨true, false, false⟩)
    (c₂ : Moves ⟨true, false, false⟩ ⟨true, true, false⟩) (c₃ : Moves ⟨true, true, false⟩ ⟨true, true, true⟩) (d : Rare) : StepLocks :=
  fun p R C C' ε D h' m ok rings sub card hD => by
    have F : Fine (R := R) C C' ε := ⟨ok, rings, sub, card⟩
    have pos : 0 ≤ ε := le_trans (by positivity) rings.large.1
    obtain ⟨e₁, e₂, o, calls⟩ := b p R C C' ε D F
    have r := d p R C C' ε _ _ F (calls h' m hD)
    have key := l p R (winning C C' false (around C C' ⟨false, false, false⟩ (absorb D))) (winning C C' false (around C C' ⟨true, true, true⟩ (absorb D)))
      (losing C C' (around C C' ⟨true, true, true⟩ (absorb D))) fun ω => by
        obtain ⟨w₁, l₁⟩ := c₁ p R C C' ε ω (absorb D) F
        obtain ⟨w₂, l₂⟩ := c₂ p R C C' ε ω (absorb D) F
        obtain ⟨w₃, l₃⟩ := c₃ p R C C' ε ω (absorb D) F
        rw [two_mul, ← add_assoc]
        exact (a p R C C' ε ω _ F (o _ _)).1.trans (add_le_add ((w₁.trans (w₂.trans w₃)).trans (a p R C C' ε ω _ F (o _ _)).2) (l₁.trans (l₂.trans l₃)))
    refine e₁.trans (le_trans ?_ (add_le_add e₂ le_rfl))
    refine toReal_le_add_ofReal (e := 2 * (h' + m) * ε) (PMF.apply_ne_top _ _) (by positivity) (key.trans (add_le_add le_rfl ?_))
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← Nat.cast_add, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    exact mul_le_mul_right r _

end MoulinTables.Two.Wire.Locks
