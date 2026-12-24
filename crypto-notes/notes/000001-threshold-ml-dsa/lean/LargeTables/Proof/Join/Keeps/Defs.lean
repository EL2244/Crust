import LargeTables.Proof.Join.Steps
import LargeTables.Proof.Rings.Fill

/-! # What a turn does to the memory of holders and to the functionality, and what stays true -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules)

/-- The mode of the left game. -/
def plain (dealer : Bool) (key : KeyOnly.Key) : Mode F :=
  ⟨if dealer then some key else none, key.1.2, fun _ => masks, fun f _ => f, fun _ o j => fourthList o key.1.2 j⟩
/-- A change of a first batch writes new slots on its outputs, and nothing else. -/
def Rewrites (change : F.setting.Func → F.Dg → F.setting.Func) : Prop :=
  ∀ f g, ∃ new, change f g = { f with made := update f.made g (some (refill C' f g new)) } ∨ change f g = f
/-- The points of all holders on the given wires of a program. -/
def givenOf (f : F.setting.Func) (P : F.setting.Program) : F.setting.Vectors := fun ρ x j => (P.given j f.store (f.outs j) ρ x).getD 0
/-- The values of a first pass. -/
def valuesOf (f : F.setting.Func) (B : F.setting.Record) (piece shift : F.setting.Vals) : F.setting.Vals :=
  B.prog.run (B.prog.start C' (givenOf f B.prog) (fun j => (B.priv j).getD 0) piece shift) B.prog.depth
/-- The functionality after a join, and after a first pass. -/
def joinedAt (f : F.setting.Func) (j : p.Party) (rid : F.Dg) (B : F.setting.Record) (priv : F.setting.Priv) : F.setting.Func :=
  { f with
    salts := f.salts.spend j, joined := put f.joined j (f.salts.count j) (some rid)
    records := update f.records rid (some { B with priv := update B.priv j (some priv) }) }
def firstAt (f : F.setting.Func) (i : p.Party) (n : ℕ) (rid g : F.Dg) (B : F.setting.Record) (o : p.Party → F.setting.Outs) : F.setting.Func :=
  { f with passed := put f.passed i n (some g), records := update f.records rid (some { B with first := some g }), made := update f.made g (some o) }
/-- The memory after a collected batch of items, and after a stored key. -/
def collected (s : F.Home) (j : p.Party) (n : ℕ) (o : F.Order) (g : F.Dg) (out : F.setting.Outs) : F.Home :=
  { s with
    runs := put (G := F.setting) s.runs j n none
    desk := { s.desk with
      book := (o.items g).foldl (fun B y => still C N B (.hold j y)) s.desk.book, mine := update s.desk.mine j (learn (s.desk.mine j) g out o) } }
def storedAt (s : F.Home) (j : p.Party) (g : F.Dg) (k : Public) (y : Wire.KeyPoints F.rings) : F.Home :=
  { s.at j (.stored (some g)) with
    split := s.split ∨ ∃ k' ∈ s.desk.book.key, k' ≠ k
    desk := { s.desk with book := { s.desk.book with key := some (s.desk.book.key.getD k) }, mine := update s.desk.mine j { s.desk.mine j with key := y } } }
/-- The label of the next list. -/
def nextLabel (l : F.Label) (v : F.σ → F.Entries) : F.Label := { l with number := l.number + 1, shown := l.shown ++ [v] }

variable (M : Mode F) (k₀ : Option Public)
/-- **One turn,** on the memory and the functionality. The value k₀ is the public key that a dealer shows. -/
inductive Moves : F.Home × F.setting.Func → F.Home × F.setting.Func → Prop
  | same (s) : Moves s s
  | key (s f) : M.dealt.isSome → Moves (s, f) ({ s with desk := { s.desk with book := { s.desk.book with key := k₀ } } }, f)
  | share (s f key) (y : p.Party → Wire.KeyPoints F.rings) (ring : Entry → p.Party → F.short.P) (f' : F.setting.Func) : M.dealt = some key → s.desk.book.key ≠ none →
      (∀ j kid, s.stage j ≠ .stored kid) → f' = { f with store := (univ : Finset Entry).toList.foldl (fun t e =>
        t.put .short e (F.short.fill univ C' (fun _ => (coefficient key.2 e : ℤ)) (ring e))) f.store } →
      Moves (s, f) ({ s with stage := fun _ => .stored none, desk := { s.desk with mine := fun j => { s.desk.mine j with key := keyPoints C' key.2 y j } } }, f')
  | draw (s f j a) : j ∉ C → f.ready → Moves (s, f) ({ s with salts := update s.salts j (s.salts j + 1) }, { f with salts := f.salts.draw j a })
  | spend (s f j) : Moves (s, f) (s, { f with salts := f.salts.spend j })
  | start (s f j) (x : F.Order × (p.Party → F.Dg)) (next y rid priv) (B : F.setting.Record) : (s.stage j).next x.1 = some next →
      ¬ (M.dealt.isSome ∧ x.1 = .first) → (if x.1 = .first then priv ∈ (M.own j).support else priv = 0) → X.profile (.inl x) = some y →
      f.salts.newest j = some (y.salt j) → (∀ ρ w, (y.prog.given j f.store (f.held j) ρ w).isSome) →
      B = (f.records rid).getD { x := .inl x, prog := y.prog } → B.x = .inl x → B.priv j = none →
      Moves (s, f) ({ s.at j next with runs := put (G := F.setting) s.runs j (s.salts j) (some x.1) }, joinedAt f j rid B priv)
  | first (s f j n g) : s.runs j n = some .first → s.stage j = .joined → f.passed j n = some g →
      Moves (s, f) (s.at j (.listed { number := 1, first := g } (f.outs j g) (fun _ _ => none) (firstList (f.outs j g))), f)
  | second (s f j n g g₁ o l o₁ c) : s.runs j n = some (.second g₁ o) → s.stage j = .second l o₁ → f.passed j n = some g →
      Moves (s, f) (s.at j (.listed { l with number := 2, second := some g } o₁ (f.outs j g) (secondList o₁ (f.outs j g) c)), f)
  | collect (s f j n o g kid out) : s.runs j n = some o → s.stage j = .stored kid → f.passed j n = some g → Moves (s, f) (collected C N s j n o g out, f)
  | stop (s f j l o₁ o₂ own) : s.stage j = .listed l o₁ o₂ own → Moves (s, f) (s.at j .stopped, f)
  | opens (s f j l o₁ o₂ own) (y : p.Party → F.Entries) : s.stage j = .listed l o₁ o₂ own → l.number = 1 → Entries.at y (.inl j) = own →
      (∀ i, (opened fun a => Entries.at y (.inr a)).number i ≠ 2 ^ 64 - 1) →
      Moves (s, f) (s.at j (.opened (nextLabel l fun a => Entries.at y (.inr a)) o₁ (opened fun a => Entries.at y (.inr a))), f)
  | seeds (s f j l o₁ o₂ own) (y : p.Party → F.Entries) : s.stage j = .listed l o₁ o₂ own → l.number = 2 → Entries.at y (.inl j) = own →
      Passes (fun a => Entries.at y (.inr a)) (opened (l.shown.headD fun a => Entries.at y (.inr a))) →
      Moves (s, f) ({ s with seeded := True }.at j (.listed (nextLabel l fun a => Entries.at y (.inr a)) o₁ o₂ (thirdList o₁)), f)
  | images (s f j l o₁ o₂ own) (y : p.Party → F.Entries) : s.stage j = .listed l o₁ o₂ own → l.number = 3 → Entries.at y (.inl j) = own →
      Moves (s, f) (s.at j (.listed (nextLabel l fun a => Entries.at y (.inr a)) o₁ o₂ (M.last (s, f) o₂ j)), f)
  | stores (s f j l o₁ o₂ own) (y : p.Party → F.Entries) : s.stage j = .listed l o₁ o₂ own → l.number ≠ 1 → l.number ≠ 2 → l.number ≠ 3 →
      Entries.at y (.inl j) = own → Moves (s, f) (storedAt s j l.first ((seedOf (l.shown.getLastD fun a => Entries.at y (.inr a)), M.matrix),
        imageOf fun a => Entries.at y (.inr a)) (keyOf o₁ o₂), f)
  | desk (s f W) : W.mine = s.desk.mine → W.book.key = s.desk.book.key → Moves (s, f) ({ s with desk := W }, f)
  | ready (s f) : Moves (s, f) (s, { f with ready := True })
  | again (s f i n rid g) (B : F.setting.Record) : f.joined i n = some rid → f.records rid = some B → f.passed i n = none → B.first = some g →
      Moves (s, f) (s, { f with passed := put f.passed i n (some g) })
  | pass (s f i n rid g shift y piece) (B : F.setting.Record) : f.joined i n = some rid → f.records rid = some B → f.passed i n = none →
      (∀ j ∉ C, (B.priv j).isSome) → B.first = none → f.made g = none → B.prog.Within shift → piece ∈ B.prog.pieces.support →
      Moves (s, f) (s, let f' := firstAt f i n rid g B (B.prog.outs C' (valuesOf C' f B piece shift) y)
        if orderOf f i n = some .first then M.change f' g else f')

/-- The outputs under the digest g come from a first pass on the record B. -/
def Came (f : F.setting.Func) (g : F.Dg) (B : F.setting.Record) : Prop := ∃ piece shift y, B.prog.Within shift ∧ piece ∈ B.prog.pieces.support ∧
  let o := B.prog.outs C' (valuesOf C' f B piece shift) y
  if ∃ x, B.x = .inl (.first, x) then ∃ f₀ : F.setting.Func, f₀.made g = some o ∧ f.made g = (M.change f₀ g).made g else f.made g = some o
/-- What holds of the functionality. -/
structure Tidy (f : F.setting.Func) : Prop where
  fresh : ∀ i n, f.salts.count i < n ∨ (n = f.salts.count i ∧ (f.salts.newest i).isSome) → f.joined i n = none
  honest : ∀ i, (f.salts.newest i).isSome → i ∉ C
  joined : ∀ i n rid, f.joined i n = some rid → i ∉ C ∧ ∃ B, f.records rid = some B ∧ (B.priv i).isSome
  once : ∀ i n n' rid, f.joined i n = some rid → f.joined i n' = some rid → n = n'
  record : ∀ rid B, f.records rid = some B → (∃ x, B.x = .inl x ∧ X.program x.1 = some B.prog) ∧ (∃ i, (B.priv i).isSome) ∧
    ∀ i, (B.priv i).isSome → (∃ n, f.joined i n = some rid) ∧ ∀ ρ w, (B.prog.given i f.store (f.held i) ρ w).isSome
  passed : ∀ i n g, f.passed i n = some g → ∃ rid B, f.joined i n = some rid ∧ f.records rid = some B ∧ B.first = some g
  first : ∀ rid B g, f.records rid = some B → B.first = some g → (∀ j ∉ C, (B.priv j).isSome) ∧ Came C' M f g B
  alone : ∀ rid rid' B B' g, f.records rid = some B → f.records rid' = some B' → B.first = some g → B'.first = some g → rid = rid'
  made : ∀ g, (f.made g).isSome → ∃ rid B, f.records rid = some B ∧ B.first = some g
/-- Holder j has passed the batch on this order with the digest g. -/
def Holds (f : F.setting.Func) (j : p.Party) (o : F.Order) (g : F.Dg) : Prop := ∃ n, orderOf f j n = some o ∧ f.passed j n = some g
/-- The data of a stage are true. -/
def StageOk (s : F.Home) (f : F.setting.Func) (j : p.Party) : F.Stage → Prop
  | .idle => ∀ n, f.joined j n = none
  | .joined => M.dealt = none ∧ ∀ n o, orderOf f j n = some o → o = .first
  | .listed l o₁ o₂ y => M.dealt = none ∧ Holds f j .first l.first ∧ o₁ = f.outs j l.first ∧ l.shown.length + 1 = l.number ∧ l.number ≤ 4 ∧
      if l.number = 1 then l.second = none ∧ y = firstList o₁ ∧ ∀ n o, orderOf f j n = some o → o = .first
      else ∃ g v, l.second = some g ∧ l.shown.head? = some v ∧ Holds f j (.second l.first (opened v)) g ∧ o₂ = f.outs j g ∧
        (∀ n o, orderOf f j n = some o → size? o = none) ∧ (l.number = 2 → ∃ c, y = secondList o₁ o₂ c) ∧ (l.number = 3 → y = thirdList o₁) ∧
        (3 ≤ l.number → s.seeded) ∧ (l.number = 4 → ∃ s₀ : F.Home × F.setting.Func, y = M.last s₀ o₂ j ∧ s₀.2.made g = f.made g ∧
          ∃ l₀ y₀, s₀.1.stage j = .listed l₀ o₁ o₂ y₀ ∧ l₀.second = some g)
  | .opened l o₁ o => M.dealt = none ∧ Holds f j .first l.first ∧ o₁ = f.outs j l.first ∧ l.number = 2 ∧ l.second = none ∧ (∃ v, l.shown = [v] ∧ o = opened v) ∧
      ∀ n o, orderOf f j n = some o → o = .first
  | .second l o₁ => M.dealt = none ∧ Holds f j .first l.first ∧ o₁ = f.outs j l.first ∧ l.number = 2 ∧ l.second = none ∧
      (∃ v, l.shown = [v] ∧ ∃ n, orderOf f j n = some (.second l.first (opened v))) ∧ ∀ n o, orderOf f j n = some o → size? o = none
  | .stopped => M.dealt = none ∧ ∀ n o, orderOf f j n = some o → size? o = none
  | .stored kid => s.desk.book.key ≠ none ∨ M.dealt.isSome
/-- What holds of the memory. -/
structure Kept (s : F.Home) (f : F.setting.Func) : Prop where
  salts : ∀ j, s.salts j = f.salts.count j
  runs : ∀ j n o, s.runs j n = some o → orderOf f j n = some o
  stage : ∀ j, StageOk M s f j (s.stage j)
  firsts : ∀ j n n', orderOf f j n = some .first → orderOf f j n' = some .first → n = n'
  seconds : ∀ j n n' g o g' o', orderOf f j n = some (.second g o) → orderOf f j n' = some (.second g' o') → n = n'
  carries : ∀ j n g o, orderOf f j n = some (.second g o) → Holds f j .first g
  items : ∀ j n kid m, orderOf f j n = some (.attempts kid m) ∨ orderOf f j n = some (.kits kid m) → s.stage j = .stored kid
  seeded : s.seeded → ∃ j g o g₂, Holds f j (.second g o) g₂
  made : M.dealt = none → (∀ ρ l, f.store ρ l = none) ∧ ((s.desk.book.key ≠ none ∨ s.split) → ∃ j g, s.stage j = .stored (some g)) ∧
    ∀ j kid, s.stage j = .stored kid → s.seeded ∧ ∃ g o g₂, kid = some g ∧ Holds f j .first g ∧ Holds f j (.second g o) g₂ ∧
      (s.desk.mine j).key = keyOf (f.outs j g) (f.outs j g₂)
  dealt : ∀ key, M.dealt = some key → ¬ s.seeded ∧ ¬ s.split ∧ (s.desk.book.key = none ∨ s.desk.book.key = k₀) ∧ (∀ j n o, orderOf f j n = some o → (size? o).isSome) ∧
    ((∀ j, s.stage j = .idle) ∧ (∀ ρ l, f.store ρ l = none) ∨ (∀ j, s.stage j = .stored none) ∧
      (∃ y, ∀ j, (s.desk.mine j).key = keyPoints C' key.2 y j) ∧
      ∃ ring : Entry → p.Party → F.short.P, ∀ e, f.store .short e = some (F.short.fill univ C' (fun _ => (coefficient key.2 e : ℤ)) (ring e)))
/-- The invariant. -/
def Reach (s : F.Home × F.setting.Func) : Prop := Tidy C C' X M s.2 ∧ Kept C' M k₀ s.1 s.2
/-- What a turn leaves in place. -/
structure Grows (s s' : F.Home × F.setting.Func) : Prop where
  records : ∀ rid B, s.2.records rid = some B → ∃ B', s'.2.records rid = some B' ∧ B'.x = B.x ∧ B'.prog = B.prog ∧
    (∀ j a, B.priv j = some a → B'.priv j = some a) ∧ (∀ g, B.first = some g → B' = B)
  joined : ∀ i n rid, s.2.joined i n = some rid → s'.2.joined i n = some rid
  passed : ∀ i n g, s.2.passed i n = some g → s'.2.passed i n = some g
  made : ∀ g o, s.2.made g = some o → s'.2.made g = some o
  store : ∀ ρ l y, s.2.store ρ l = some y → s'.2.store ρ l = some y
  stored : ∀ j kid, s.1.stage j = .stored kid → s'.1.stage j = .stored kid ∧ (s'.1.desk.mine j).key = (s.1.desk.mine j).key
  flags : (s.1.seeded → s'.1.seeded) ∧ (s.1.split → s'.1.split)
  key : M.dealt = none → ∀ k, s.1.desk.book.key = some k → s'.1.desk.book.key = some k

end LargeTables.Run.Over
