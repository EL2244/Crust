import RobustTables.Statement.Coded.Codes

/-! # Robust Frazil with accounts, signatures and pair keys, on finite data: calls and statements

The calls of `Sworn/Game` as finite data, the oracles on this data, and the four statements of honest provers as lists. `Game` has the game and its limits. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Common.Negacyclic (mul conj)
open Cost (Data Val)
open Cost.Data (code)
namespace Coded.Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] (Y : X.Ledger) [Y.Letters] (C : Finset p.Party)
set_option synthInstance.maxSize 2048

/-! ## Calls as data -/
abbrev Statement := (c : Ring) → Sheet (X.WireOf c) (Y.carrier c)
abbrev Said := Talk (Y.accounting C).toChecks
abbrev Label := Coded.Spot (Y.accounting C)
/-- A summary. The value of a free wire is a sum of rules with coefficients. -/
structure Brief where
  (prover : p.Party) (sources : X.Sources) (st : Y.Dg) (claim : Statement Y) (talk : Said Y C)
  more : (c : Ring) → List (Y.carrier c × p.Party × Y.Dg × Mask)
  free : (c : Ring) → List (Y.carrier c × Rule (Cell X)) × (p.Party → Y.carrier c)
/-- The inputs of the digests and of pads. -/
inductive More
  | name (j : p.Party) (c : X.Fore ⊕ X.Aft) | step (r : ℕ) (g : Y.Dg) (e : Part (Y.accounting C).toChecks) | summary (s : Brief Y C)
  | sketch (e : Sym2 p.Party) (d : X.Dispute) | pad (l : Wire.Label p) (e : Sym2 p.Party) (k : X.R.K)
/-- What the adversary names once: points of pair keys, points of masks for all disputes and for listed ones, and known streams under listed labels. -/
structure Names where
  (pair : Sym2 p.Party → p.Party → X.R.K) (mask : Sym2 p.Party → Option p.Party → p.Party → X.Both)
  listed : List (X.Dispute × (Sym2 p.Party → Option p.Party → p.Party → X.Both))
  (masks : List ((p.Party × Y.Dg) × Pieces (Y.accounting C))) (veils : List ((p.Party × Y.Sm) × Veil (Y.accounting C)))
/-- The moves of `Sworn/Game` on data. `known` reads the table of known streams. -/
inductive Deed
  | move (x : X.Move) (bare : Bare x) | ask (z : More Y C) | known (z : Label Y C) | pairs | keys | secret (j : p.Party) | fix (n : Names Y C)
  | prove (j : p.Party) (c : X.Fore ⊕ X.Aft) | answer (l : p.Party) (s : Brief Y C) (σ : Y.Γ.Sig)
  | sign (j l : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both)
  | point (g j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) (σ σ' : Y.Γ.Sig)
variable {Y C}
scoped instance : Data (Brief Y C) := ⟨fun s => code (s.prover, s.sources, s.st, s.claim, s.talk, s.more, s.free)⟩
scoped instance : Data (More Y C) := ⟨fun
  | .name j c => code (0, j, c) | .step r g e => code (1, r, g, e) | .summary s => code (2, s) | .sketch e d => code (3, e, d) | .pad l e k => code (4, l, e, k)⟩
scoped instance : Data (Names Y C) := ⟨fun n => code (n.pair, n.mask, n.listed, n.masks, n.veils)⟩
scoped instance : Data (Deed Y C) := ⟨fun
  | .move x _ => code (0, x) | .ask z => code (1, z) | .known z => code (2, z) | .pairs => code (3, ()) | .keys => code (4, ()) | .secret j => code (5, j)
  | .fix n => code (6, n) | .prove j c => code (7, j, c) | .answer l s σ => code (8, l, s, σ) | .sign j l d mine ψ => code (9, j, l, d, mine, ψ)
  | .point g j l d ψ ψ' σ σ' => code (10, g, j, l, d, ψ, ψ', σ, σ')⟩
abbrev More.Val : More Y C → Type
  | name .. | sketch .. => Y.Dg | step .. => Y.Dg × (Y.accounting C).Coins | summary _ => Y.Sm | pad l .. => l.Msg X.R
abbrev Deed.Reply : Deed Y C → Type
  | move x _ => Option x.Reply | ask z => z.Val | known z => z.Val | pairs => Sym2 p.Party → X.R.K | keys => p.Party → Y.Γ.PK | secret _ => Option Y.Γ.SK
  | fix _ => Unit | prove .. => Option (Said Y C × Option Y.Γ.Sig) | answer .. => Option ((c : Ring) → Y.carrier c) | sign .. => Option Y.Γ.Sig
  | point .. => Option (X.R.K × X.Both)
variable (Y C) in
abbrev Player := Prog (Bytes ⊕ Deed Y C) (Two (fun _ => Out) Deed.Reply)
variable (Y C) in
abbrev Extra := More Y C ⊕ Unit
abbrev Extra.Val : Extra Y C → Type := Two More.Val fun _ => Sym2 p.Party → X.R.K
def Extra.law : (z : Extra Y C) → PMF z.Val
  | .inl (.name ..) | .inl (.step ..) | .inl (.summary _) | .inl (.sketch ..) | .inl (.pad (.commit _) ..) | .inl (.pad (.list _) ..)
  | .inl (.pad (.step _) ..) | .inr _ => unif _
variable (Y C) in
abbrev Oracle := (((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) ⊕ Extra Y C
abbrev Oracle.Val : Oracle Y C → Type := Two (Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val) Extra.Val
variable (Y C) in
def oraclesBy (η : Bytes → PMF Out) (ν : Shares → PMF Pair) : Env (Oracle Y C) Oracle.Val := Env.random fun
  | .inl (.inl (.inl (.inl z))) => η z | .inl (.inl (.inl (.inr z))) => z.law | .inl (.inl (.inr z)) => z.law | .inl (.inr z) => z.law ν | .inr z => z.law

/-! ## The four statements as lists -/
/-- A statement with no input, from its rows. -/
def rows (c : Ring) (l : List (Row (X.WireOf c) (Y.carrier c))) : Sheet (X.WireOf c) (Y.carrier c) := let n := (l.map (·.prods.length)).sum
  ⟨[], 0, l.map (·.each (Lin.rename .inl)), if n = 0 then [] else Y.blocks n⟩
def plain (c : Ring) (l : List (Lin (X.WireOf c) (Y.carrier c))) : Sheet (X.WireOf c) (Y.carrier c) := rows c (l.map (⟨[], ·⟩))
def onSums (a : Name) (w : X.Blend) (y : X.Sums) : Statement Y
  | .word => plain .word ((List.ofFn fun t => ⟨-Y.in₁ (y.1 t), List.ofFn fun i => (((w.1 t i).val : Y.Λ), .first a i)⟩) ++
      List.ofFn fun t => ⟨-Y.in₂ (y.2.1 t), List.ofFn fun i => (((w.2.1 t i).val : Y.Λ), .second a i)⟩)
  | .lane => plain .lane [⟨-y.2.2.1, List.ofFn fun i => (w.2.2.1 i, .zero a i)⟩]
  | .key => plain .key [⟨-y.2.2.2, univ.toList.map fun o => (w.2.2.2 o, .owner a o)⟩]
  | .wide => plain .wide []
def onKeys (a : Name) (y : X.Keys) : Statement Y
  | .key => plain .key (univ.toList.map fun o => ⟨-y o, [(1, .owner a o)]⟩)
  | c => plain c []
def onLanes (a : Name) (c : Chal) (χ : Vec 5 X.F) (y : Fin (p.T - p.f) → X.F) : Statement Y
  | .lane => plain .lane (List.ofFn fun s => ⟨-y s, ((List.finRange (5 * 256)).filter (·.val % (p.T - p.f) = s.val)).flatMap fun i =>
      let k := χ ⟨i.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt i.2⟩
      (k, .lane a i) :: List.ofFn fun e : Fin 256 =>
        (k * if e ≤ i.modNat then (c (i.modNat - e) : X.F) else -(c (i.modNat - e) : X.F), .key s (finProdFinEquiv (i.divNat, e)))⟩)
  | c => plain c []
def onRow (slot : Name → X.R.Slot) (j : p.Party) (d : X.Dispute) (ω : X.Weights) (mine : X.Opens) (ψ : p.Party → X.Both) : Statement Y :=
  let v := d.view; let S := v.list.signers; let n := v.list.coin; let κ (i : Fin 16) := (position v i).kit
  let told := dot ω (below d.height mine)
  let sent' := (List.finRange 16).filter fun i => decide (i.val < done v)
  let along {W K : Type} (T : Finset p.Party) (k : K) (g : p.Party → K × W) : Lin W K := ⟨k, T.toList.map g⟩
  fun
  | .key => let L := X.R.ptsK.weight 0 S j; let L' (i : Fin 16) := X.R.ptsK.weight (X.R.slotK (slot (κ i))) S j
    let opened := sent'.filter fun i => decide (i.val < d.height)
    let gate (b : Bool) (e : X.R.K) : Lin X.KeyWire X.R.K × Lin X.KeyWire X.R.K := (along S 0 fun g => (L * ω.2.1 g, .blind n g b), ⟨-e, [(1, .toss n b)]⟩)
    rows .key [⟨(if 0 < done v then [gate false (X.R.enc v.toss).1, gate true (X.R.enc v.toss).2] else []) ++
        opened.map fun i => (along S 0 fun g => (L' i * ω.2.2.2.2 i g, .seed (κ i) g true), .wire (.bit (κ i) (cellOf p (reported v i)))),
      .total ([⟨-told.1, [(L * ω.1.1, .toss n false), (L * ω.1.2, .toss n true)]⟩, along (if 0 < done v then S else ∅) 0 fun g => (L * ω.2.1 g, .gate n g),
        along (S.erase j) (∑ l ∈ S.erase j, signed j l (ψ l).1) fun l => (signed j l 1, .mask d s(j, l) (some j))] ++
        opened.map fun i => along S 0 fun g => (L' i * ω.2.2.2.2 i g, .seed (κ i) g false))⟩]
  | .wide => let L := X.R.ptsL.weight 0 S j
    let masked (i : Fin 16) : Lin X.WideWire X.R.L := let c := d.chals.getD i 0
      ⟨0, (List.ofFn fun l => ((c l : X.R.L), .second (position v i).attempt l)) ++ (List.ofFn fun l => (((mul c (conj c) l : ℤ) : X.R.L), .gram l)) ++ [(1, .sum (κ i))]⟩
    let first (i : Fin 16) : Fin 16 := .ofNat 16 (sent (bodyView v i))
    rows .wide [⟨sent'.map fun i => (along (keepers S) 0 fun g => (L * ω.2.2.2.1 (first i) g, .shade (κ i) g), (masked i).add (.num (-X.R.up (reported v i)))),
      .total (along (S.erase j) (∑ l ∈ S.erase j, signed j l (ψ l).2 - told.2) (fun l => (signed j l 1, .mask d s(j, l) (some j))) ::
        (((List.finRange 16).filter (·.val < (v.steps.map (·.2)).sum)).map fun i => (masked i).times (L * ω.2.2.1 i)) ++
        (sent'.filter fun i => first i = i).map fun i => along (keepers S) 0 fun g => (L * ω.2.2.2.1 i g, .guard (κ i) g))⟩]
  | c => plain c []
def Statement.tidy (S : Statement Y) : Statement Y := fun c => (S c).tidy rank
def Statement.read (S : Statement Y) : Y.Statement := fun c => (S c).read id
/-- The statement for a claim, in its tidy form. -/
def statement {Q : Type} {A : Q → Type} (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (F : X.Front) (j : p.Party) :
    X.Fore ⊕ X.Aft → Prog Q A (Statement Y)
  | .inl (.sums a K s y) => (onSums a · y |>.tidy) <$> early (.blend a K s)
  | .inl (.keys a y) => pure (onKeys a y).tidy
  | .inr (.lanes v i c s y) => (onLanes (position v i).attempt c · y |>.tidy) <$> late (.lanes v i s)
  | .inr (.row d mine ψ) => (onRow (fun κ => (F.at' (some (.kit κ))).slot) j d · mine ψ |>.tidy) <$> late (.weights d)

end Coded.Sworn
open Coded Firm

/-- **Honest statements are data.** The four lists have the rows of `Sworn/Wires`. -/
def CodedHonest : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger),
  (∀ a w y, (Coded.Sworn.onSums (Y := Y) a w y).read = Ledger.onSums a w y) ∧ (∀ a y, (Coded.Sworn.onKeys (Y := Y) a y).read = Ledger.onKeys a y) ∧
  (∀ a c χ y, (Coded.Sworn.onLanes (Y := Y) a c χ y).read = Ledger.onLanes a c χ y) ∧
  ∀ slot j d ω mine ψ, (Coded.Sworn.onRow (Y := Y) slot j d ω mine ψ).read = Ledger.onRow slot j d ω mine ψ

end RobustTables
