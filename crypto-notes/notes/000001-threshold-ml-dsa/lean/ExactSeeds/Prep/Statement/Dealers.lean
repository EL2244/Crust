import ExactSeeds.Prep.Statement.Program
/-! # The dealers of a design, and the claims on the batch as a program

The streams of all sets but `C⁺` are known. They give each column, each `μ` and each number of a leader a known part. The stream
of `C⁺` adds a hidden piece where the dealer or leader is outside `C⁺`. This file writes that stream as a function of the
residues of lines, of spare summands and of a rest, and it names the numbers and ties of the dealers in `C⁺`. -/
noncomputable section
namespace ExactSeeds.Prep.Design
open Classical Finset Function Batch Lines Matrix
open Common hiding shown
open SeedEngine (Setting)
open scoped BigOperators

variable {N : ℕ} (D : Design N)

/-! ## The dealing -/

/-- The columns with a dealer in `C⁺`, the known part of each column, and the known summands of gates. -/
structure Pieces where
  inside : D.ι → Prop
  column : (c : Col D.n D.ι) → D.base.Res (D.mod c.1)
  gates : Known D.base.f
/-- Residues for rows out of use, and a stream. -/
abbrev Rest := ((s : Stock) → Fin D.n → ZMod D.M → D.base.Res (D.mod s)) × D.setting.Stream
/-- The residue of line `l` of a stock. -/
def residue (ξ : Residues) : (s : Stock) → ℕ → D.base.Res (D.mod s)
  | .nonce, l => D.toQ (ξ.nonce l)
  | .round, l => D.toQ (ξ.round (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)
  | .digit u, l => D.toP (ξ.digit u l)
  | .mask P, l => D.toP (ξ.mask (l / (D.lay P).slots) P (l % (D.lay P).slots))
def code (s : Stock) : Matrix (ZMod D.M) D.ι (D.base.Res (D.mod s)) := D.E.map (↑)
variable {D}
/-- A right inverse of the code that is zero on the columns of dealers in `C⁺`. -/
def Pieces.Inverts (p : D.Pieces) (s : Stock) (B : Matrix D.ι (ZMod D.M) (D.base.Res (D.mod s))) : Prop :=
  D.code s * B = 1 ∧ ∀ d, p.inside d → B d = 0
/-- One such inverse, by choice. It reads the code and the columns of `C⁺` alone, which are public, and linear algebra finds one. -/
def Pieces.inverse (p : D.Pieces) (s : Stock) := epsilon (p.Inverts s)
/-- The value of a column with the hidden pieces `z`. -/
def Pieces.value (p : D.Pieces) (z : (c : Col D.n D.ι) → D.base.Res (D.mod c.1)) (c : Col D.n D.ι) : D.base.Res (D.mod c.1) :=
  p.column c + if p.inside c.2.2 then 0 else z c
/-- The hidden pieces: those of the rest, moved so that the rows in use are the residues `ξ`. -/
def Pieces.hidden (p : D.Pieces) (r : BatchReq N) (ξ : Residues) (κ : D.Rest) (c : Col D.n D.ι) : D.base.Res (D.mod c.1) :=
  κ.2.1.1 c + (p.inverse c.1 *ᵥ ((fun i : ZMod D.M => if D.M * c.2.1 + i.val < D.count r c.1 then
    D.residue ξ c.1 (D.M * c.2.1 + i.val) else κ.1 c.1 c.2.1 i) - D.code c.1 *ᵥ fun d => p.value κ.2.1.1 (c.1, c.2.1, d))) c.2.2
/-- The number that a column must meet modulo its prime, with the hidden pieces `z` and the differences `δ`. -/
def Pieces.due (p : D.Pieces) (z : (c : Col D.n D.ι) → D.base.Res (D.mod c.1)) (δ : ℕ → Vec 6 Fq) (c : Col D.n D.ι) :
    D.base.Res (D.mod c.1) := sign c.1 * p.value z c + shift { Opened.blank with diff := δ } c
/-- The code has such inverses, the request fits, and the bits `v` of dealers in `C⁺` meet the ties of the family. The first two
parts are premises on the code and the request, which each order with `Order.Ok` meets. -/
def Tie (r : BatchReq N) (p : D.Pieces) (F : Family) (v : In D.n D.ι → Bit) (δ : ℕ → Vec 6 Fq) : Prop :=
  (∀ s, ∃ B, p.Inverts s B) ∧ (∀ s, D.count r s + D.M ≤ D.n) ∧
  ∀ c : Col D.n D.ι, c.1.family = F → D.Used r c → p.inside c.2.2 → (bits c.1.width fun i => v (c, i) : ℕ) = p.due 0 δ c
/-- All entered bits: the named ones, and those of the values of the other dealers. -/
def entered (r : BatchReq N) (p : D.Pieces) (κ : D.Rest) (ξ : Residues) (e : Family → Option (In D.n D.ι → Bit))
    (δ : ℕ → Vec 6 Fq) (x : In D.n D.ι) : Bit :=
  if p.inside x.1.2.2 then (e x.1.1.family).getD 0 x else bit (p.due (p.hidden r ξ κ) δ x.1).val x.2
variable (D)
/-- True ties give true lines. -/
def Sound : Prop := ∀ r p κ ξ e δ F v, e F = some v → Tie r p F v (if F = .round then δ else 0) →
  (D.entries (entered r p κ ξ e δ)).True r ξ δ F
variable {D}
def dealing (h : D.Sound) : Dealing D.batch where
  Pieces := D.Pieces
  Rest := D.Rest
  Named := In D.n D.ι → Bit
  rest _ := unif D.Rest
  known p := p.gates
  Tie := Tie
  entries r p κ ξ e δ := D.entries (entered r p κ ξ e δ)
  sound := h

/-! ## The link to streams and replies -/

section Link
variable (y : D.Order) (t : D.setting.Sets → Option D.setting.Stream)
/-- The sum of the known pieces over the sets without `j`. -/
def part {α : Type} [AddCommMonoid α] (j : Option D.base.H) (g : D.setting.Stream → α) : α :=
  ∑ U : D.setting.Sets with ∀ i ∈ j, i ∉ U.1, ((t U).map g).getD 0
/-- The summand of a place of a gate that counts as hidden: that of a leader outside `C⁺`, or else that of the set. -/
def lacks (l : Fin D.n) : Option (Fin D.base.f) := if h : ∃ d, y.leader l d ∉ D.base.plus.1 then some h.choose else none
/-- The pieces of the leaders' bits in the hidden stream. -/
abbrev Spare (D : Design N) := Fin D.n → Fin D.base.f → Fin 10 → Bit
def summand (ε : D.Spare) (l : Fin D.n) : Option (Fin D.base.f) → Fin 1024
  | some d => .ofNat _ (bits 10 fun i =>
    part t (y.leader l d) (·.1.2.2.1 l d i) + if y.leader l d ∈ D.base.plus.1 then 0 else ε l d i)
  | none => ((t ⟨univ.map (y.leader l), by simp⟩).map (·.1.2.2.2 l)).getD 0
def pieces (ε : D.Spare) : D.Pieces where
  inside d := y.dealer d ∈ D.base.plus.1
  column c := part t (y.dealer c.2.2) (·.1.1 c)
  gates := ⟨fun g k => if h : 1536 * g + k < D.n then lacks y ⟨_, h⟩ else none, fun g k => D.at' (summand y t ε) (1536 * g + k)⟩
/-- The stream of `C⁺`. -/
def build (ε : D.Spare) (ξ : Residues) (κ : D.Rest) : D.setting.Stream :=
  let here {α : Type} (x : ℕ → Vec 6 α) (l : Fin D.n) : α := x (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩
  (((pieces y t ε).hidden y.r ξ κ,
    fun l => if l < 1536 * y.r.gates then here ξ.drawn l - part t none (·.1.2.1 l) else κ.2.1.2.1 l,
    fun l d i => if l < 1536 * y.r.gates ∧ lacks y l = some d then
      bit (here ξ.hidden l).val i - part t (y.leader l d) (·.1.2.2.1 l d i) else ε l d i,
    fun l => if l < 1536 * y.r.gates ∧ lacks y l = none then here ξ.hidden l else κ.2.1.2.2.2 l), κ.2.2)
/-- The bits of a family that dealers in `C⁺` enter: the reply plus the mask. -/
def named (e : D.setting.Replies) (F : Family) (x : In D.n D.ι) : Bit :=
  if x.1.1.family = F then e (.enter x) + part t (y.dealer x.1.2.2) (·.2 (.enter x)) else 0
/-- The values of open places, and the sums of gates less the numbers of corrupt leaders. -/
def read (p : D.Pieces) (o : Opened) : D.setting.Replies
  | .opens x => D.opened o x
  | .diff l => D.toQ (o.diff (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)
  | .sum l => D.toQ (o.sum (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩ - ∑ d with y.leader l d ∈ D.base.corrupt,
    ((p.gates.summand (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩ (some d)).val : Fq))
  | .enter _ | .node _ | .power .. => 0
end Link
/-- Programs with no order get empty data. -/
def Picker.link (π : D.Picker) (h : D.Sound) : Link D.setting (dealing h) where
  Spare := D.Spare
  spare _ := unif D.Spare
  pieces P t ε := (π.get P).elim ⟨fun _ => False, 0, fun _ _ => none, 0⟩ (pieces · t ε)
  build P t ε ξ κ := (π.get P).elim κ.2 (build · t ε ξ κ)
  enters _ := D.times.enter
  named P t e F := (π.get P).elim (fun _ => 0) (named · t e F)
  read P p o := (π.get P).elim 0 (read · p o)
  Exact P _ o e := ∀ y ∈ π.get P, ∀ l : Fin D.n, l < 1536 * y.r.gates →
    e (.sum l) = D.toQ (o.sum (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩)

/-! ## The claims -/

/-- **True ties of the dealers in `C⁺` give true lines,** if the code has right inverses that are zero on their columns and the
request fits the bound on indices. These two premises stand in `Tie`. -/
def Deals : Prop := ∀ (N : ℕ) (D : Design N), D.Ok → D.Sound
/-- **The program computes a batch,** for each straight-line program that meets `Computes`, which is a part of `Ok`, each order with `Order.Ok` and each frame
with the sizes and layouts that the engine asks for. -/
def Computed : Prop := ∀ (N : ℕ) (D : Design N) (h : D.Sound) (π : D.Picker), D.Ok →
  ∀ (X : D.setting.Profile) (P : D.setting.Program), π.get P ≠ none → P.Shape X → Prepares (π.link h) π.reading D.A P
end ExactSeeds.Prep.Design
