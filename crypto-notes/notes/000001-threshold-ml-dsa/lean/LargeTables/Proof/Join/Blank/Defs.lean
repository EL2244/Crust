import LargeTables.Proof.Join.Keeps.Defs
import LargeTables.Proof.Join.Values

/-! # True values against blank ones: the relation, families over the hidden masks m, and the weights -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares KeyTest gram)
open MoulinCores (sideSquares)
open MoulinCores.Circuits (Bit number)
open scoped ENNReal
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party)

/-! ## Masks -/
variable (F) in
/-- The first dealer of a row outside C'. -/
def Leads (row : F.Keys ⊕ Fin 12) (j : p.Party) : Prop := (F.dealers row \ C').min = some j
abbrev Sums := Fin 12 → ℕ
abbrev Narrow := Fin 12 → Fin (2 ^ 56)
abbrev Wide := Fin 12 → Fin (2 ^ 56 + 2 ^ 38)
/-- The masks m of the rows that j leads, set to μ. -/
def setSums (j : p.Party) (μ : Sums) (x : F.setting.Priv) : F.setting.Priv :=
  ((x.1.1, fun k => if Leads F C' (.inr k) j then μ k else x.1.2 k), (x.2.1, fun k => if Leads F C' (.inr k) j then μ k else x.2.2 k))
/-- s + 4 at a place of the key, and zero at other places. -/
def lifted (s : Pair) (i : F.Keys × F.σ × F.bits.Lane) : ℤ := if h : ∃ e, F.keyAt e = i then coefficient s h.choose + 4 else 0
/-- The masks of j on both sides: r moves by s + 4 where j leads, and the masks m are μ and b there. -/
def Masked (s : Pair) (j : p.Party) (μ b : Sums) (x y : F.setting.Priv) : Prop :=
  (∀ i, y.1.1 i = x.1.1 i + (if Leads F C' (.inl i.1) j then lifted s i else 0 : ℤ) ∧ y.2.1 i = x.2.1 i + (if Leads F C' (.inl i.1) j then lifted s i else 0 : ℤ)) ∧
  ∀ k, if Leads F C' (.inr k) j then x.1.2 k = μ k ∧ x.2.2 k = μ k ∧ y.1.2 k = b k ∧ y.2.2 k = b k else x.1.2 k = y.1.2 k ∧ x.2.2 k = y.2.2 k
/-- ⟨c_k, s + 4⟩. -/
def tie (s : Pair) (c : Frame.Weights) (k : Fin 12) : ℤ := ∑ e, (c k e).val * (coefficient s e + 4)
variable (F) in
/-- The weight of the masks r of j, and of all masks m. -/
def rate (j : p.Party) : ℝ≥0∞ := (1 + 8 / 2 ^ 33) ^ #{e : Entry | Leads F C' (.inl (F.keyAt e).1) j}
def rateSums : ℝ≥0∞ := (1 + 1 / 2 ^ 18) ^ 12

/-! ## The relation -/
/-- A stage without its outputs. -/
def bare : F.Stage → F.Stage
  | .listed l _ _ y => .listed l (fun _ _ => none) (fun _ _ => none) y | .opened l _ o => .opened l (fun _ _ => none) o
  | .second l _ => .second l (fun _ _ => none) | x => x
structure Homes (h h' : F.Home) : Prop where
  (salts : h.salts = h'.salts) (runs : h.runs = h'.runs) (seeded : h.seeded = h'.seeded) (split : h.split = h'.split)
  (book : h.desk.book = h'.desk.book) (desk : h.desk.book.key = none → h.desk = h'.desk) (stage : ∀ j, bare (h.stage j) = bare (h'.stage j))
/-- A record without the private values of parties outside C'. -/
def veiled (B : F.setting.Record) : F.setting.Record := { B with priv := fun j => (B.priv j).map fun x => if j ∈ C' then x else 0 }
structure Funcs (f f' : F.setting.Func) : Prop where
  (ready : f.ready = f'.ready) (salts : f.salts = f'.salts) (joined : f.joined = f'.joined) (passed : f.passed = f'.passed)
  records : ∀ rid, (f.records rid).map (veiled C') = (f'.records rid).map (veiled C')
  store : ∀ ρ l, (f.store ρ l).map (fun y j => if j ∈ C' then y j else 0) = (f'.store ρ l).map fun y j => if j ∈ C' then y j else 0
  made : ∀ g, (f.made g).isSome = (f'.made g).isSome
  used : ∀ j g ρ x, (f.outs j g ρ x).map (·.1) = (f'.outs j g ρ x).map (·.1)
  known : ∀ l ∈ C', ∀ g, f.outs l g = f'.outs l g
variable (s : Pair)
/-- Γ₀ and Y₂. -/
def tested (i : Bool) : ℤ := if i then sideSquares (gram s) else gram s 0
/-- R in a slot and lane, from the bits that a first batch gave. -/
def maskIn (f : F.setting.Func) (g : F.Dg) (a : Spot F) : ℕ := number fun k => ((F.bits.out (slotsAt f g .bit (.maskBit k) a.1) a.2).val : Bit)
/-- The outputs of the first batch. -/
structure Firsts (f f' : F.setting.Func) (g : F.Dg) : Prop where
  first : ∀ j, firstList (f.outs j g) = firstList (f'.outs j g)
  third : ∀ j, thirdList (f.outs j g) = thirdList (f'.outs j g)
  r : ∀ t b a, F.toQ (slotsAt f' g .res (.r t b) a) = F.toQ (slotsAt f g .res (.r t b) a) + lifted s (t, a, b)
  bits : ∀ k a, (∃ x, slotsAt f g .bit (.maskBit k) a = F.bits.inn x) ∧ ∃ x, slotsAt f' g .bit (.maskBit k) a = F.bits.inn x
  mask : ∀ i, maskIn f' g (F.maskAt i) = (trueOpened f g).number i ∧ ((maskIn f g (F.maskAt i) + tested s i) % 2 ^ 64 : ℤ) = (trueOpened f g).number i
  equal : ∀ e a, slotsAt f g .long (.equal e) a = (coefficient s e + 4 : ℤ) ∧ slotsAt f' g .long (.equal e) a = 0
/-- The rows m of the first batch differ by μ - b. -/
def Rows (μ b : Sums) (f f' : F.setting.Func) (g : F.Dg) : Prop := ∀ k a,
  slotsAt f g .long (.m k) a - μ k = slotsAt f' g .long (.m k) a - b k ∧ F.toQ (slotsAt f g .res (.m k) a) - μ k = F.toQ (slotsAt f' g .res (.m k) a) - b k
/-- The outputs of the second batch. -/
structure Seconds (f f' : F.setting.Func) (g : F.Dg) (o : F.Opened) (g₂ : F.Dg) : Prop where
  copy : ∀ e a, F.toQ (slotsAt f g₂ .res (.copy e) a) = F.toQ (slotsAt f' g₂ .res (.copy e) a) + (coefficient s e + 4 : ℤ)
  less : o = trueOpened f g → ∀ j c, (secondList (f.outs j g) (f.outs j g₂) c).less = (secondList (f'.outs j g) (f'.outs j g₂) c).less
/-- What is named for an item, with the points off C' struck. -/
def trim : Wire.Named F.rings → Wire.Named F.rings
  | .attempt a t x₁ x₂ u y => .attempt a t x₁ x₂ u fun l => if l ∈ C' then y l else {}
  | .kit k l r y => .kit k l r fun i => if i ∈ C' then y i else {}
  | .coin k y => .coin k fun l => if l ∈ C' then y l else 0
/-- Two copies with their homes. -/
structure Alike (μ b : Sums) (u v : F.Home × F.setting.Func) : Prop where
  homes : Homes u.1 v.1
  funcs : Funcs C' u.2 v.2
  masks : ∀ rid B B' x j a a', u.2.records rid = some B → v.2.records rid = some B' → B.x = .inl (.first, x) → B.priv j = some a → B'.priv j = some a' →
    Masked C' s j μ b a a'
  firsts : ∀ g, Passed u.2 .first g → Firsts s u.2 v.2 g ∧ Rows μ b u.2 v.2 g
  seconds : ∀ g o g₂, Passed u.2 (.second g o) g₂ → Seconds s u.2 v.2 g o g₂
  items : ∀ o g n, Passed u.2 o g → size? o = some n → ∀ a z, trim C' (namedFor u.2 g o n a z) = trim C' (namedFor v.2 g o n a z)
/-- No honest holder has sent list 2. -/
def Early (h : F.Home) : Prop := ¬ h.seeded ∧ ∀ j, (∀ l o₁ o₂ y, h.stage j = .listed l o₁ o₂ y → l.second = none) ∧ ∀ k, h.stage j ≠ .stored (some k)
/-- The masks m are tied by the weights of the second batch. -/
def Tied (W : F.Dg → Frame.Weights) (μ b : Sums) (f : F.setting.Func) : Prop := ∀ g o g₂, Passed f (.second g o) g₂ → ∀ k, (b k : ℤ) = μ k + tie s (W g₂) k

end LargeTables.Run.Blank
