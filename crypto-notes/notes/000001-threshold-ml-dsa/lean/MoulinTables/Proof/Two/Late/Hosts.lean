import MoulinTables.Proof.Two.Late.Laws
import MoulinTables.Proof.Late.Cells
import MoulinTables.Proof.Late.Sound

/-! # The late host, the vault on cells, and the maps between them -/
noncomputable section
namespace MoulinTables.Two.Late
open Common Common.KeyOnly Finset Function Classical MoulinTables.Late
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} (N : Counts) (ball : Seed → Out) (key : Key)

local instance (priority := high) : DecidableEq (Name ⊕ Name) := fun a b => propDecidable (a = b)
/-- A cell holds an attempt or a coin. -/
abbrev Cell (p : Profile) := Attempt p.row p.seeds × Toss
abbrev Cells (p : Profile) := Name ⊕ Name → Cell p
def blank : Attempt p.row p.seeds := ⟨⟨0, 0, 0⟩, 0, 0, 0, 0, 0⟩
instance : Inhabited (Cell p) := ⟨(blank, 0)⟩
/-- A reply that writes nothing. -/
def plain (s : Seen₂ p) (x : Ask p) (r : x.Reply) : x.Shown × Option (Seen₂ p) := ((r, []), some (noteBoth s x r []))
/-- The end of a list that is complete under the coin `κ`. -/
def completed (s : Seen₂ p) (l : Listing p) (κ : Toss) : PMF ((Ask.complete l).Shown × Option (Seen₂ p)) :=
  if s.Guessed κ l then pure ((κ, []), none) else
    (fun w => ((κ, w.1), some (s.note (.complete l) κ w.2))) <$> openAll ball key.1.2 l l.positions
/-- The late host, on allowed calls. -/
def late₂ : (x : Ask p) → Seen₂ p → PMF (x.Shown × Option (Seen₂ p))
  | .key, s => pure (plain s .key (some key.pub))
  | .attempt a v, s => plain s (.attempt a v) <$> unif _
  | .coin n, s => pure (plain s (.coin n) ())
  | .commit a C v, s => plain s (.commit a C v) <$> do let e ← unif (Vec 5 Fq); let Ω ← unif (Vec 6 Fq); pure (e, Ω - key.1.2.app e)
  | .plus κ l i, s => plain s (.plus κ l i) <$> s.plus κ l i
  | .complete l, s => unif Toss >>= completed ball key s l
  | .answer a c, s => do
    let v ← unif (Fm p.seeds); let z ← keyed p.form key.2 (s.cover a) () c v (s.commit a).1
    (fun z => plain s (.answer a c) (v, z)) <$> s.finish key.pub a c z

/-- On an allowed call the late game gives the same. -/
theorem through_late {x : Ask p} {s : Seen₂ p} (h : Admits s N x) :
    through (late N ball key.pub (keyed _ key.2)) x (some s) = late₂ ball key x s := by
  have one : s.calls < N.calls := by have := h.2; omega
  cases x with
  | key => rw [through, Ask.prog, lawWith_call, late, guarded, if_pos ⟨trivial, one⟩]; exact PMF.pure_map ..
  | coin n => rw [through, Ask.prog, lawWith_call, late, guarded, if_pos ⟨h.1, one⟩]; exact PMF.pure_map ..
  | commit a C v => rw [through, Ask.prog, lawWith_call, late, guarded, if_pos ⟨h.1, one⟩]; rfl
  | plus κ l i => rw [through, Ask.prog, lawWith_call, late, guarded, if_pos ⟨trivial, one⟩]; rfl
  | complete l => rw [through, Ask.prog, lawWith_call, late, guarded, if_pos ⟨h.1, one⟩]; rfl
  | attempt a v =>
    have two (φ) : (s.note (.nonce a v) φ).Allows N (.kit a ()) := ⟨h.1.2, h.2⟩
    refine ext_mean fun g => ?_
    simp only [through, Ask.prog, lawWith_call_seq, late, guarded, if_pos (show s.Allows N (.nonce a v) from ⟨h.1.1, one⟩), lateAnswer, mean_bind,
      mean_map', if_pos (two _), mean_pure', late₂]
    exact mean_congr _ fun y _ => mean_pure ..
  | answer a c =>
    obtain ⟨⟨fit, free, e, t, rest⟩, more⟩ := h
    have two (v) : (s.note (.mask a a c) v).Allows N (.verdict a a c v) := ⟨⟨update_self .., e, t, rest⟩, more⟩
    refine ext_mean fun g => ?_
    simp only [through, Ask.prog, lawWith_call_seq, late, guarded, if_pos (show s.Allows N (.mask a a c) from ⟨⟨fit, free, e, _, t⟩, one⟩),
      lateAnswer, mean_bind, mean_map', if_pos (two _), late₂, mean_bind']
    exact mean_congr _ fun v _ => mean_congr _ fun z _ => mean_congr _ fun w _ => mean_pure ..
/-- The late host under the rules of this form wins no more than the late game. -/
theorem val_through (D : Prog (Ask p) Ask.Shown Prop) (s : Seen₂ p) :
    val (guarded (fun x s => Admits s N x) (fun x => (x.refuse, [])) (late₂ ball key)) D (some s) ≤
      val (through (late N ball key.pub (keyed _ key.2))) D (some s) := by
  induction D generalizing s with
  | ret a => simp [MoulinTables.Late.val, lawWith]
  | draw d k ih => simp only [val_draw]; exact mean_mono _ fun b _ => ih b s
  | ask x k ih =>
    by_cases n : Admits s N x
    · rw [val_allowed k n, val_ask, through_late N ball key n]
      refine mean_mono _ fun r _ => ?_
      rcases r with ⟨r, _ | t⟩
      · simp only [val_none, zero_le]
      · exact ih r t
    · rw [val_refused k n]; exact zero_le

/-- What a call does to the one cell that it reads. -/
def act : (x : Ask p) → Seen₂ p → Cell p → PMF (x.Shown × Option (Seen₂ p × Cell p))
  | .attempt a v, s, _ => (fun r => ((r.1, []), some (noteBoth s (.attempt a v) r.1 [], r.2.attempts a, 0))) <$> Vault.answer key (.attempt a v) {}
  | .coin n, s, _ => (fun κ => (((), []), some (noteBoth s (.coin n) () [], blank, κ))) <$> unif Toss
  | .commit a C split, s, t => do
    let e ← unif (Vec 5 Fq); let Ω ← unif (Vec 6 Fq); let y ← onCoset key p.row (split.moves C a) t.1.x Ω
    let r := (e, Ω - key.1.2.app e)
    pure ((r, []), some (noteBoth s (.commit a C split) r [], { t.1 with mask := modq y.1 - e }, 0))
  | .complete l, s, t => (fun r => (r.1, r.2.map (·, t))) <$> completed ball key s l t.2
  | .answer a c, s, t => let v := t.1.value c
    let r := (v, if t.1.Passes (arc p.row p.digit v) then some (t.1.mask + modq (scale c key.2.1)) else none)
    pure ((r, []), some (noteBoth s (.answer a c) r [], t))
  | x, s, t => (fun r => (r.1, r.2.map (·, t))) <$> late₂ ball key x s
def cellOf : Ask p → Name ⊕ Name
  | .attempt a _ | .commit a .. | .answer a _ => .inl a | .coin n => .inr n | .complete l => .inr l.coin | _ => .inr 0
/-- The vault on cells. -/
def onCells (x : Ask p) (t : Seen₂ p × Cells p) : PMF (x.Shown × Option (Seen₂ p × Cells p)) :=
  (act ball key x t.1 (t.2 (cellOf x))).map fun r => (r.1, r.2.map fun u => (u.1, update t.2 (cellOf x) u.2))
def cells (V : Vault p) : Cells p := Sum.elim (fun a => (V.attempts a, 0)) fun n => (blank, V.coins n)
theorem cells_attempt (V : Vault p) (a t T) : cells { V with attempts := update V.attempts a t, shifts := T } = update (cells V) (.inl a) (t, 0) :=
  funext fun | .inl b => by by_cases h : b = a <;> simp [cells, h] | .inr n => by simp [cells]
theorem cells_coin (V : Vault p) (n κ T) : cells { V with coins := update V.coins n κ, shifts := T } = update (cells V) (.inr n) (blank, κ) :=
  funext fun | .inr b => by by_cases h : b = n <;> simp [cells, h] | .inl n => by simp [cells]

theorem vault_cells (test : KeyTest key.2) (x : Ask p) (t : Seen₂ p × Vault p) :
    (vaultAnswer ball key.1.2 (flatAnswer key) x t).map (fun r => (r.1, r.2.map fun u => (u.1, cells u.2))) =
      onCells ball key x (t.1, cells t.2) := by
  obtain ⟨s, V⟩ := t
  refine ext_mean fun g => ?_
  cases x with
  | key =>
    simp only [vaultAnswer, flatAnswer, plainAnswer, Vault.answer, if_pos test, onCells, act, late₂, plain, mean_map, mean_map', mean_pure',
      Option.map_some, update_eq_self]; rfl
  | attempt a v =>
    simp only [vaultAnswer, flatAnswer, plainAnswer, Vault.answer, onCells, act, mean_map, mean_map', mean_pure', mean_bind', Option.map_some,
      update_self, cells_attempt, cellOf]
  | coin n =>
    simp only [vaultAnswer, flatAnswer, plainAnswer, Vault.answer, onCells, act, mean_map, mean_map', mean_pure', mean_bind', Option.map_some,
      cells_coin, cellOf]
  | commit a C v =>
    simp only [vaultAnswer, flatAnswer, onCells, act, onCoset, mean_map, mean_map', mean_pure', mean_bind', mean_bind, Option.map_some, cellOf,
      ← cells_attempt V a _ V.shifts]; rfl
  | plus κ l i =>
    simp only [vaultAnswer, flatAnswer, plainAnswer, Vault.answer, onCells, act, late₂, plain, mean_map, mean_map', Option.map_some, update_eq_self,
      lookUp, Seen.plus]
    cases s.shifts (κ, l, i) <;> simp only [Option.elim_none, Option.elim_some, mean_map', mean_pure'] <;> rfl
  | complete l =>
    have e : (cells V (.inr l.coin)).2 = V.coins l.coin := rfl
    simp only [vaultAnswer, onCells, act, completed, cellOf, e, mean_map, mean_map']
    split_ifs <;> simp only [mean_map', mean_pure', Option.map_some, Option.map_none, update_eq_self]
  | answer a c =>
    simp only [vaultAnswer, flatAnswer, plainAnswer, Vault.answer, onCells, act, mean_map, mean_map', mean_pure', Option.map_some, update_eq_self,
      cellOf]; rfl

end MoulinTables.Two.Late
