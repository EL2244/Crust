import RobustTables.Statement.Batches.Translator
import RobustTables.Proof.Batches.Leaves.Salted

/-! # Leaves set late: the game as one caller on salted leaves, and the steps -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open RobustTools (Extra)
open Firm
open scoped ENNReal

/-! ## The batches as a host -/
section Engine
variable {G : SeedEngine.Setting} [G.Chosen] (E : Extra G) (X : G.Profile)
/-- The memory of the parties of batches, and the tables of their hashes. -/
abbrev World := (E.Mem × E.Held) × (E.beside G.oracle).σ
/-- The parties, as code that calls their hashes. -/
def parties (c : E.Call) (s : E.Mem × E.Held) : Prog (G.Hash ⊕ E.Hash) (Two (Setting.Hash.Ans G) fun _ => G.Dg) (Extra.Call.Ans E c × E.Mem × E.Held) :=
  let hash (z : G.Hash) := call (R := Two (Setting.Hash.Ans G) fun _ : E.Hash => G.Dg) (.inl z)
  Extra.front X hash (fun z => call (R := Two (Setting.Hash.Ans G) fun _ => G.Dg) (.inr z)) (Extra.parties X hash) False c s
def engine (c : E.Call) (w : World E) : PMF (Extra.Call.Ans E c × World E) := under (E.beside G.oracle).answer (parties E X) c w
/-- The first state. -/
def first : PMF (World E) := (unif (G.Table × E.Marks)).bind fun t => (E.beside G.oracle).start.map fun u =>
  ((.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩), u)
variable {E}
/-- The points of a run. -/
def peeked (w : World E) (j : G.H) (n : ℕ) : Option G.Result := (w.1.2.runs j n).map fun L => L.result (w.1.2.table L.req.prog) j
def Runs (w : World E) (j : G.H) (n : ℕ) : Prop := w.1.1.runs j n ≠ none
/-- The run has locked. -/
def Shut (w : World E) (j : G.H) (n : ℕ) : Prop := ∃ u ∈ w.1.1.runs j n, u.phase = .locked ∨ u.phase = .ready
/-- Runs stay, and a run that has locked keeps its points. -/
structure Kept (w w' : World E) : Prop where
  runs : ∀ j n, Runs w j n → Runs w' j n
  shut : ∀ j n, Shut w j n → Shut w' j n ∧ peeked w' j n = peeked w j n
/-- What an answer tells of the state. -/
structure Says (a : E.Ask) (w : World E) (y : E.Answer) (w' : World E) : Prop where
  drawn : ∀ j, a = .draw j → w'.1.2.count = match y with | .salt (some _) => update w.1.2.count j (w.1.2.count j + 1) | _ => w.1.2.count
  still : (∀ j, a ≠ .draw j) → w'.1.2.count = w.1.2.count
  started : ∀ j x priv rid h, a = .start j x priv → y = .started rid h → ¬ Runs w j (w.1.2.count j) ∧ Runs w' j (w.1.2.count j)
  locked : ∀ k, y = .locked k → ∃ j n l, a = .list j n l ∧ Shut w' j n
  result : ∀ j n out, a = .result j n → y = .result (some out) → peeked w j n = some out
end Engine
/-- The run of a party does not change between its lock and the taking of its result. -/
def Steady : Prop := ∀ (G : SeedEngine.Setting) [G.Chosen] (E : Extra G) (X : G.Profile), ∃ Sound : World E → Prop,
  (∀ w ∈ (first E).support, Sound w ∧ w.1.2.count = 0) ∧
  (∀ z w, Sound w → ∀ r ∈ (engine E X (.inl z) w).support, Sound r.2 ∧ r.2.1 = w.1) ∧
  ∀ a w, Sound w → ∀ r ∈ (engine E X (.inr a) w).support, Sound r.2 ∧ Kept w r.2 ∧ Says a w r.1 r.2

/-! ## The caller -/
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
variable (F) in
/-- An index is a party with an attempt. A Commit is formed from the matrix and the points of the party. -/
abbrev Act := Op (p.Party × Name) Salt Sent (Mat × Named F.R)
variable (Y) in
abbrev Ops := Code Y (Act F) (Op.Val Dig)
abbrev Stock (p : Profile) := Store (p.Party × Name) Salt Sent Dig
def op (x : Act F) : Ops Y (x.Val Dig) := call (R := Two (Op.Val Dig) Inner.Val) (.inl x)
variable (Y) in
/-- The Commit of a member. -/
def code (i : p.Party × Name) (y : Mat × Named F.R) : Prog (Inner Y) Inner.Val Sent :=
  (do remake early y.1 i.2 i.1 (← (claimed {i.1} y.2 i.2 0 0 · i.1) <$> keysOf i.2) : Y.firm.Whole Sent).via fun z => call (R := Inner.Val) (.inl z)
def empty (p : Profile) : Stock p := { formed := 0, leaf := 0 }
variable (X : Rules F C C') (N : ℕ) (key : Key)
/-- Batches answer by draws. -/
def feed : (x : E.Call ⊕ Inner Y) → World E → Ops Y (Two (Extra.Call.Ans E) Inner.Val x × World E)
  | .inl c, w => sample (engine E X.profile c w)
  | .inr z, w => (·, w) <$> own (V := Inner.Val) z
/-- The moves of the holders. Salts, Commits and leaves lie with the host of the acts. -/
def moving : (x : Y.firm.Move) → Home Y → Ops Y (Option x.Reply × Home Y)
  | .ask (.leaf a j t m), s => (fun d : Dig => (some d, s)) <$> op (.ask ((j, a), t, m))
  | .ask z, s => (fun y => (some y, s)) <$> party (early z)
  | .commit j a, s => let D := s.held.desk; let B := D.book
    if s.front.MayHold j (.attempt a) ∧ D.Waits j a ∧ (a ∈ B.committed ∨ B.tries < N) then
      let B := if a ∈ B.committed then B else { B with committed := insert a B.committed, tries := B.tries + 1 }
      let s := { s with held := { s.held with desk := { D with book := B, committed := insert (j, a) D.committed } } }
      if j ∈ members a then (fun y : Salt × Sent => (some (some (some y)), s)) <$> op (.send (j, a)) else pure (some (some none), s)
    else pure (some none, s)
  | .audit j a, s => if s.front.Audits j a ∧ j ∈ members a then do
      let c ← party (claims (s.mine j) a j); let y : Salt × Sent ← op (.send (j, a))
      pure (some (some (y.1, c)), s)
    else pure (some none, s)
  | x, s => moved (C := C) (C' := C') N false key x s
/-- The lock: the Commits are noted on the points of the run, and the root is read over the leaves. -/
def locking (s : Home Y) (w : World E) (j : p.Party) (n : ℕ) (rid : F.Dg) (o : Request F) : Ops Y (Dig × Home Y) := do
  let b := Y.lot rid o.crew; let l := o.leaves Y rid j
  let m := (peeked w j n).elim (s.mine j) (learn Y (s.mine j) rid o.crew)
  l.forM fun a => op (.note (j, a) (key.1.2, m (some (.attempt a))))
  let leaves : List Dig ← l.mapM fun a => op (.leaf (j, a))
  let r : Dig ← party (early (.root b j leaves))
  pure (r, { s with front := s.front.move j b .locked, under := update s.under j (update (s.under j) b n) })
/-- One move. -/
def turning (υ : F.Dg → Finset p.Party → F.Rounds) : (x : Turn Y E) → Home Y × World E → Ops Y (x.Reply × Home Y × World E)
  | .post j n z, (s, w) => do
    let r : E.Answer × World E ← sample (engine E X.profile (.inr (z.ask j n)) w)
    match r.1, s.runs j n with
    | .locked y, some (rid, o) =>
      if s.front.stage j (Y.lot rid o.crew) = .fresh then (fun u => ((.locked y, some u.1), u.2, r.2)) <$> locking key s r.2 j n rid o
      else pure ((.locked y, none), s, r.2)
    | g, _ => pure ((g, none), s, r.2)
  | .collect j n, (s, w) => (s.runs j n).elim (pure (False, s, w)) fun (rid, o) => let b := Y.lot rid o.crew
    if s.front.stage j b = .locked ∧ s.under j b = n then do
      let r : E.Answer × World E ← sample (engine E X.profile (.inr (.result j n)) w)
      match r.1 with
      | .result (some out) => do
        let m := learn Y (s.mine j) rid o.crew out
        (o.leaves Y rid j).forM fun a => op (.take (j, a) (key.1.2, m (some (.attempt a))))
        pure (True, { s with
          front := s.front.move j b .ready, mine := update s.mine j m, has := update s.has j (s.has j ∪ {y | o.Makes Y rid y})
          takers := update s.takers b (insert j (s.takers b)) }, r.2)
      | _ => pure (False, s, r.2)
    else pure (False, s, w)
  | .move x, (s, w) => if Stays x then (fun r => (r.1, r.2, w)) <$> moving (C := C) (C' := C') N key x s else pure (none, s, w)
  | x, (s, w) => (fun r => (r.1.1, r.1.2, r.2)) <$> (turn X N false ⟨call, fun _ _ => pure none⟩ key υ x s).serve (feed X) w
/-- The host beside the hash. -/
def beside (υ : F.Dg → Finset p.Party → F.Rounds) : (x : Bytes ⊕ Turn Y E) → Home Y × World E → Ops Y (Two (fun _ => Out) Turn.Reply x × Home Y × World E)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => turning X N key υ x s
/-- The whole game. -/
def caller (P : KeyShown → Player Y E (Bytes × Sig)) : Ops Y Prop := do
  let w₀ ← sample (first E)
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let r ← (P w).serve (beside X N key υ) ({}, w₀)
  (forged key r.2.1.held.desk.book r.1).via hashed

/-! ## The steps -/
/-- A claim on all settings. -/
def Each (T : ∀ {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}, Rules F C C' → ℕ →
    (Shares → PMF Pair) → (KeyShown → Player Y E (Bytes × Sig)) → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C') (N : ℕ)
    (ν : Shares → PMF Pair) (P : KeyShown → Player Y E (Bytes × Sig)) (ε : ℝ), Joined Y E X ε → T X N ν P
/-- The game on messages is the caller against the early host. -/
def EarlySplit : Prop := Each fun {p F Y C C' E} X N ν P =>
  withPeeks E X.profile (play X N ν false ⟨fun c => lift (call c), fun j n => own (V := fun _ => Option (F.setting C C').Result) (j, n)⟩ P) True ≤
    win (Inner.law ν) (code Y) (empty p) (caller X N P) false
/-- The game with late leaves is the caller against the late host. -/
def LateSplit : Prop := Each fun {p _ Y _ _ E} X N ν P => win (Inner.law ν) (code Y) (empty p) (caller X N P) true ≤ E.real X.profile (lately X N ν P) True
/-- The caller acts in order. -/
def Ordered : Prop := Each fun X N _ P => Orderly (caller X N P) (fun _ => .fresh) fun _ _ => True

end RobustTables.Batch.Leaves
