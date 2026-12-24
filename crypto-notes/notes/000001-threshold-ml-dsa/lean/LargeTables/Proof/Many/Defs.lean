import LargeTables.Statement.Programs.Many
import LargeTables.Proof.Join.Normal.Left

/-! # Many runs and one run, on one family of oracles -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable (F k) in
abbrev U := Z F ⊕ F.Tagged k
variable (F k) in
abbrev UV : U F k → Type := Two (ZV F) Tagged.Val
variable (F k) in
abbrev PU := Prog (U F k) (UV F k)
def lawU : (z : U F k) → PMF (UV F k z) | .inl z => law z | .inr z => z.law
def up (x : O F α) : PU F k α := x.via fun z => call (R := UV F k) (.inl z)
def mine (z : F.Tagged k) : PU F k z.Val := call (R := UV F k) (.inr z)
def route : (z : F.Tagged k) → PU F k z.Val
  | .inl (none, .weights g) => up (onKeys (.weights g))
  | .inl (some r, .mac l a b y) => if r = i then up (onKeys (.mac l a b y)) else mine (.inl (some r, .mac l a b y))
  | .inr (r, z) => if r = i then up (onWire z) else mine (.inr (r, z))
  | z => mine z
def codeL : (c : (F.setting.Both ⊕ Bytes) ⊕ F.Tagged k) → F.setting.Func → PU F k (Two (Two (Both.Ans _) fun _ => Out) Tagged.Val c × F.setting.Func)
  | .inl (.inl c), f => up (engineL C C' X c f)
  | .inl (.inr z), f => (·, f) <$> up (onHash z)
  | .inr z, f => (·, f) <$> route i z
variable (F k) in
abbrev Act := Bytes ⊕ Fin k × F.Turn F.setting.Adv
abbrev Act.Ans : Act F k → Type := Two (fun _ => Out) fun x => x.2.Reply ℕ (Adv.Ans _)
def hostL (M : Fin k → Mat) : (c : Act F k) → F.Homes k × F.setting.Func → PU F k (c.Ans × F.Homes k × F.setting.Func)
  | .inl z, s => (·, s) <$> up (onHash z)
  | .inr x, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (s.1.move (within C C' N F.runPorts ν (M x.1) x.1) x.1 x.2).serve (codeL C C' X i) s.2
def outer (key : KeyOnly.Key) : (c : (Bytes ⊕ F.Turn F.setting.Adv) ⊕ F.Tagged k) → F.Home × F.setting.Func →
    PU F k (Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val c × F.Home × F.setting.Func)
  | .inl (.inl z), s => (·, s) <$> up (onHash z)
  | .inl (.inr x), s => up (left C C' N X ν false key x s)
  | .inr z, s => (·, s) <$> mine z
/-- The requests of run i. -/
def Ours (s : F.Homes k) (z : F.setting.Name) : Prop := ∃ y, z = .inl y ∧ s.owner y = some i
/-- The code of a run, in the adversary against run i. -/
def runR (M : Fin k → Mat) (r : Fin k) (y : F.Turn F.setting.Adv) (h : F.Home) : F.Codes k F.Inner Inner.Ans (y.Reply ℕ (Adv.Ans _) × F.Home) :=
  if r = i ∧ y.Local then (·, h) <$> call (R := Two (Two Inner.Ans fun _ => Out) Tagged.Val) (.inl (.inl (.inr y)))
  else within C C' N F.innerPorts ν (M r) r y h
def relay (M : Fin k → Mat) : (c : Act F k) → F.Homes k × F.setting.Func → F.Outer k (c.Ans × F.Homes k × F.setting.Func)
  | .inl z, s => (·, s) <$> call (R := Two (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _))) Tagged.Val) (.inl (.inl z))
  | .inr x, s => (fun o => (o.1.1, o.1.2, o.2)) <$> (s.1.move (runR C C' N ν i M x.1) x.1 x.2).serve (shadow C C' X (Ours i s.1)) s.2
variable (F k) in
abbrev Right := (F.Homes k × F.setting.Func) × F.Home × F.setting.Func
def hostR (M : Fin k → Mat) (key : KeyOnly.Key) (c : Act F k) (s : Right F k) : PU F k (c.Ans × Right F k) :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> (relay C C' N X ν i M c s.1).serve (outer C C' N X ν key) s.2
/-- The chance of an event from the table T on. -/
def val (x : PU F k Prop) (T : Tab (UV F k)) : ℝ≥0∞ := mean (lawWith (ro lawU) x T) fun r => ind r.1
/-- The test of the game of many runs. -/
def endsL (m : Fin k × Bytes × Sig) (s : F.Homes k) : O F Prop := do
  let forged ← (s.home m.1).desk.book.key.elim (pure False) fun key => do
    pure ((← accepts onHash 55 key.pk m.2.1 m.2.2) ∧ m.2.1 ∉ (s.home m.1).desk.book.signed)
  pure (forged ∨ ∃ r, (s.home r).desk.book.key ≠ none ∧ (s.home r).split)
def gameAt (M : Fin k → Mat) (P : F.Runners k) : PU F k Prop := P.serve (hostL C C' N X ν i M) ({}, {}) >>= fun r => up (winsL r.1.2 (r.2.1.home i))
def gameOne (M : Fin k → Mat) (key : KeyOnly.Key) (P : F.Runners k) : PU F k Prop :=
  P.serve (hostR C C' N X ν i M key) (({}, {}), {}, {}) >>= fun r => up (winsL r.1.2 r.2.2.1)

/-! ## The relation -/
section Rel
variable (s : F.Homes k) (f : F.setting.Func)
/-- The digest was made by a batch of run r. -/
def Owned (r : Fin k) (g : F.Dg) : Prop := ∃ rid B y, f.records rid = some B ∧ B.x = .inl y ∧ s.owner y = some r ∧ B.first = some g
/-- The run n of j belongs to run r. -/
def Runs (r : Fin k) (j : p.Party) (n : ℕ) : Prop := ∃ rid B y, f.joined j n = some rid ∧ f.records rid = some B ∧ B.x = .inl y ∧ s.owner y = some r
/-- The digest that a request carries from. -/
def source : F.Order → Option F.Dg | .attempts kid _ => kid | .second g _ => some g | _ => none
/-- The digest that a holder keeps. -/
def kept : F.Stage → Option F.Dg | .listed l .. | .opened l .. | .second l _ => some l.first | .stored kid => kid | _ => none
structure Inv : Prop where
  store : f.store = fun _ _ => none
  count : f.salts.count = s.salts
  record : ∀ rid B, f.records rid = some B → ∃ y r, B.x = .inl y ∧ s.owner y = some r ∧ X.program y.1 = some B.prog ∧
    (∀ g ∈ source y.1, Owned s f r g) ∧ ∀ g ∈ B.first, f.made g ≠ none ∧ ∀ rid' B', f.records rid' = some B' → B'.first = some g → rid' = rid
  made : ∀ g, f.made g ≠ none → ∃ rid B, f.records rid = some B ∧ B.first = some g
  joined : ∀ j n rid, f.joined j n = some rid → f.records rid ≠ none ∧ n ≤ s.salts j ∧ (j ∈ s.ready → n < s.salts j)
  passed : ∀ j n g, f.passed j n = some g → ∃ rid B, f.joined j n = some rid ∧ f.records rid = some B ∧ B.first = some g
  runs : ∀ r j n, (s.home r).runs j n ≠ none → Runs s f r j n
  stage : ∀ r j, ∀ g ∈ kept ((s.home r).stage j), Owned s f r g
/-- Two records with one public part. -/
def Alike (B B' : F.setting.Record) : Prop := B.x = B'.x ∧ B.prog = B'.prog ∧ B.first = B'.first ∧ ∀ j, (B.priv j).isSome = (B'.priv j).isSome
/-- The copy t agrees with f on public parts, and on all parts of other runs. -/
structure Copy (t : F.setting.Func) : Prop where
  ready : t.ready ↔ f.ready
  store : t.store = f.store
  count : t.salts.count = f.salts.count
  newest : ∀ j ∈ s.ready, t.salts.newest j = f.salts.newest j
  joined : t.joined = f.joined
  passed : t.passed = f.passed
  records : ∀ rid, Option.Rel (fun B B' => Alike B B' ∧ (¬ Ours i s B.x → B = B')) (t.records rid) (f.records rid)
  made : ∀ g, ((t.made g).map fun o j ρ x => (o j ρ x).map (·.1)) = ((f.made g).map fun o j ρ x => (o j ρ x).map (·.1)) ∧ (¬ Owned s f i g → t.made g = f.made g)
/-- The functionality u of the one run holds the parts of run i. -/
structure Part (u : F.setting.Func) : Prop where
  ready : u.ready ↔ f.ready
  store : u.store = f.store
  count : u.salts.count = f.salts.count
  newest : ∀ j ∈ s.ready, u.salts.newest j = f.salts.newest j
  joined : ∀ j n, u.joined j n = if Runs s f i j n then f.joined j n else none
  passed : ∀ j n, u.passed j n = if Runs s f i j n then f.passed j n else none
  records : ∀ rid, u.records rid = (f.records rid).filter fun B => Ours i s B.x
  made : ∀ g, u.made g = if Owned s f i g then f.made g else none
end Rel
structure Rel (l : F.Homes k × F.setting.Func) (r : Right F k) : Prop where
  inv : Inv X l.1 l.2
  homes : ∀ a, a ≠ i → r.1.1.home a = l.1.home a
  salts : r.1.1.salts = l.1.salts
  ready : r.1.1.ready = l.1.ready
  owner : r.1.1.owner = l.1.owner
  home : r.2.1 = { l.1.home i with salts := l.1.salts }
  copy : Copy i l.1 l.2 r.1.2
  part : Part i l.1 l.2 r.2.2
/-- The left code is below the right code for all ends that are so on related states. -/
def Below {A : Type} (x : PU F k (A × F.Homes k × F.setting.Func)) (y : PU F k (A × Right F k)) : Prop :=
  ∀ (K : A × F.Homes k × F.setting.Func → PU F k Prop) (K' : A × Right F k → PU F k Prop),
    (∀ a l r, Rel X i l r → ∀ T, val (K (a, l)) T ≤ val (K' (a, r)) T) → ∀ T, val (x >>= K) T ≤ val (y >>= K') T
/-- Each call keeps the relation. -/
def Step : Prop := ∀ (p : Profile) (F : Frame p) (k : ℕ) (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) (M : Fin k → Mat)
  (key : KeyOnly.Key) (l : F.Homes k × F.setting.Func) (r : Right F k), Rel X i l r → ∀ c,
  Below X i (hostL C C' N X ν i (update M i key.1.2) c l) (hostR C C' N X ν i M key c r)

end LargeTables.Run.Many
