import Refine.Frazil.Statement.Batch
import Refine.Frazil.Statement.Tables
import Refine.SeedEngine.Statement.Spread
/-! # The values of the circuits, and the builder of the crate

Values says what the circuits of section 4 of specs/frazil.md give on each gate set that computes, as long as it has room. AtBuilder says
that the builder of a batch is such a gate set, also at fixed signers. Values there are those of a record in the clear. No claim says
that the shared values of a run form such a record, that the engine accepts the program (Joined.Accepts does so under the eleven rows), or
what a place that is kept under a lift replies. -/
noncomputable section
namespace Refine.Frazil.Tables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil
open frazil.tables (Gates Value Terms Table)
open _root_.MoulinCores.Circuits (Bit bitAt)

/-! ## Gates that compute -/
section
variable {C B : Type} (G : Gates C B) (N : ℕ) (used : C → ℕ → Prop) (holds : C → B → Bit → Prop)
/-- All values of c stand in c'. -/
def Stays (c c' : C) : Prop := ∀ b x, holds c b x → holds c' b x
/-- The products and the linear part hold bits on which their sum is z. -/
def Summed (c : C) (p : List (B × B)) (x : Option B) (z : Bit) : Prop := ∃ (v : List (Bit × Bit)) (y : Option Bit),
  List.Forall₂ (fun a b => holds c a.1 b.1 ∧ holds c a.2 b.2) p v ∧ Option.Rel (holds c) x y ∧ z = (v.map fun a => a.1 * a.2).sum + y.getD 0
/-- holds c b v says that wire b holds the bit v in the state c, and used c m that c has used m units at most of a room of N. A sum of 1 to
400 wires takes one unit, and a kept place with a product or a linear part takes four and one for each product. If there is room, the
call returns, gives the value of its form and keeps all earlier values. -/
structure Computes : Prop where
  room : N < 2 ^ 31 ∧ ∀ c m m', used c m → m ≤ m' → used c m'
  sum : ∀ c m (l : Slice B) v one, used c m → m + 1 ≤ N → l.val ≠ [] → l.val.length ≤ 400 → List.Forall₂ (holds c) l.val v →
    G.sum c l one ⦃ r => used r.2 (m + 1) ∧ holds r.2 r.1 (v.sum + bit one) ∧ Stays holds c r.2 ⦄
  keep : ∀ c m (p : alloc.vec.Vec (B × B)) x z, used c m → m + (p.val.length + 4) ≤ N → (p.val ≠ [] ∨ x.isSome) → Summed holds c p.val x z →
    G.keep c p x ⦃ r => used r.2 (m + (p.val.length + 4)) ∧ holds r.2 r.1 z ∧ Stays holds c r.2 ⦄
/-- gives c l v says that the wires l, which the calls of last have returned so far, stand for the bits v. Sums and kept places keep this.
The call last on a form with a product takes six units and one for each product, and adds the value of its form. -/
structure Lasts (gives : C → List B → List Bit → Prop) : Prop where
  stays : ∀ l v, Computes G N (fun c m => used c m ∧ gives c l v) holds
  last : ∀ c m (p : alloc.vec.Vec (B × B)) x z l v, used c m → gives c l v → m + (p.val.length + 6) ≤ N → p.val ≠ [] → Summed holds c p.val x z →
    G.last c p x ⦃ r => used r.2 (m + (p.val.length + 6)) ∧ gives r.2 (l ++ [r.1]) (v ++ [z]) ∧ Stays holds c r.2 ⦄
end
/-- The form of each verdict bit has a product: k₀ leaves a step, some threshold has a bit set, and cell 0 has another alias or is that of
another cell. -/
def Varied (T : Table) (w k₀ : ℕ) : Prop := k₀ + 1 < 2 ^ w ∧ (∃ j < 2 ^ w, ∃ b < T.bits.val, (threshold T j).testBit b) ∧
  ∃ j < 2 ^ w, (j = 0 ↔ other T j ≠ 0)

/-- **The outputs have the values of section 4,** on each gate set that computes. Each circuit returns if the stated room is left. Entry a of
products from 1 on holds the product of the bits that a names, and factors gives whether the cell is i, for each i, and whether the
drawn value reaches i, from 1 to before 2^w - k₀. An entry of factors may be a constant. The results of verdicts stand for the verdict
bits in the reading of last. -/
def Values : Prop := ∀ (C B : Type) [Inhabited B] (G : Gates C B) N used holds, Computes G N used holds →
  ∀ (c : C) m (index fair : Slice B) j d, used c m → List.Forall₂ (holds c) index.val j → List.Forall₂ (holds c) fair.val d →
  let w := j.length
  let Keeps (n : ℕ) (c' : C) := used c' (m + n) ∧ Stays holds c c'
  (∀ (t : Terms B) x y v, t.linear.val.length ≤ 300 → (t.one = true → t.products.val ≠ [] ∨ t.linear.val ≠ [] ∨ x ≠ none) →
    Worth (holds c) t v → Option.Rel (holds c) x y → m + 1 ≤ N → Terms.form G.coremarkerCopyInst G t c x ⦃ r =>
      Keeps 1 r.2 ∧ Summed holds r.2 r.1.1.val r.1.2 (v + y.getD 0) ⦄) ∧
  (1 ≤ w → w ≤ 7 → m + 5 * 2 ^ w ≤ N → tables.products G c index ⦃ r => Keeps (5 * 2 ^ w) r.2 ∧ r.1.val.length = 2 ^ w ∧
    ∀ a, 1 ≤ a → a < 2 ^ w → holds r.2 r.1.val[a]! ((factors a).map (j[·]!)).prod ⦄) ∧
  (∀ table : Slice U8, FitRows table.val w d.length → let n := 13 * 2 ^ w + 6 * d.length; m + n ≤ N →
    tables.rows G c table index fair ⦃ r => Keeps n r.2 ∧ (∀ t ∈ r.1.val, t.linear.val.length ≤ 300) ∧
      List.Forall₂ (Worth (holds r.2)) r.1.val ((List.range (w + 1)).map (bitAt (atRow (nats table.val) j d))) ⦄) ∧
  ∀ T, Fit T w → d.length = T.bits.val →
    (∀ functions : Slice U128, let n := 5 * 2 ^ w + 1000 + 2 * functions.val.length; m + n ≤ N →
      tables.alias G c T functions index fair ⦃ r => Keeps n r.2 ∧ (∀ t ∈ r.1.val, t.linear.val.length ≤ 300) ∧
        List.Forall₂ (Worth (holds r.2)) r.1.val (functions.val.map fun φ => bitAt φ.val (drawn T j d)) ⦄) ∧
    ∀ (k₀ : Usize) (cell : Slice B) x, List.Forall₂ (holds c) cell.val x → x.length = w → k₀.val < 2 ^ w →
      (m + 3500 ≤ N → tables.factors G c T k₀ cell (index, fair) ⦃ r => Keeps 3500 r.2 ∧ ∃ hot above, r.1.val.map (·.val) = [hot, above] ∧
        List.Forall₂ (Has (holds r.2)) hot ((List.range (2 ^ w)).map fun i => bit (number x = i)) ∧
        List.Forall₂ (Has (holds r.2)) above ((List.range' 1 (2 ^ w - k₀.val - 1)).map fun i => bit (i ≤ drawn T j d)) ⦄) ∧
      ∀ gives, Lasts G N used holds gives → gives c [] [] → Varied T w k₀.val → m + 21000 ≤ N →
        tables.verdicts G c T k₀ cell (index, fair) ⦃ r => Keeps 21000 r.2 ∧ gives r.2 r.1.val
          ((List.range (2 ^ w)).map fun i : ℕ => bit (Passes (2 ^ w) k₀.val (number x) (drawn T j d) i)) ⦄

/-! ## The builder -/
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program (Plan Wire Public)
open frazil.batch (Builder)
/-- The calls of the engine's builder have made the program, on all sets or on a covering and whole or in parts, at a size of s at most. -/
def Room (b : Builder) (s : ℕ) : Prop := (∃ r ≤ s, Spread.Built b.program r) ∧ b.opened.val.length ≤ s
section
variable (k : ℕ)
/-- A record of one lane in the clear, for vectors of k bits: x names a bit for each wire and u one for each public vector. Each sum
is true, and so is each row: its form is its wire plus its public vector. -/
structure Clear (P : Plan) (x u : ℕ → Bit) : Prop where
  sums : ∀ w l one, IsWire P w .Bit k → (node P w).op = .Sum l one → x w = (l.val.map (x ·.val)).sum + bit one
  rows : ∀ L ∈ P.lines.val, L.ring = .Bit → L.count.val = k → L.form.star = none → L.dot = none → L.parts.val = [] → L.slot.isSome →
    (L.form.products.val.map fun a => x a.1.val * x a.2.val).sum + L.form.linear.elim 0 (x ·.val) =
      L.wire.elim 0 (x ·.val) + L.public.elim 0 (u ·.val)
variable (x u : ℕ → Bit) (b : Builder)
/-- w is a wire of k bits that a call has returned, and it has the value v if the record is true of the program. -/
def Holds (w : Wire) (v : Bit) : Prop := Build.Has b.program w.val ∧ IsWire b.program.plan w.val .Bit k ∧ (Clear k b.program.plan x u → x w.val = v)
/-- With fixed signers the wires l are distinct given wires from number a on, and the public vector that has opened at the same position holds the bit plus
this mask. Else the wires hold the bits. -/
def Gives (a : ℕ) (l : List Wire) (v : List Bit) : Prop :=
  if b.fixed then l.Nodup ∧ (∀ w ∈ l, a ≤ w.val) ∧ l.length = b.opened.val.length ∧ List.Forall₂ (fun (e : Wire × Public) y =>
    IsWire b.program.plan e.1.val .Bit k ∧ (node b.program.plan e.1.val).op = .Given ∧ (Clear k b.program.plan x u → u e.2.val = y + x e.1.val))
    (l.zip b.opened.val) v
  else List.Forall₂ (Holds k x u b) l v
end
/-- b has the flag and the senders of b₀, and its program extends that of b₀. At each width k the wires keep their values, and a record
that is true of b is true of b₀. Each true record of b₀ goes on to a true record of b, in which the new wires that are no sum and come from
no place have any values z. -/
def Continues (b₀ b : Builder) : Prop := let (P₀, P) := (b₀.program.plan, b.program.plan)
  b.fixed = b₀.fixed ∧ b.all = b₀.all ∧ Build.Extends b₀.program b.program ∧ ∀ (k : ℕ) (x u : ℕ → Bit),
    Stays (Holds k x u) b₀ b ∧ (Clear k P x u → Clear k P₀ x u) ∧
    ∀ z : ℕ → Bit, Clear k P₀ x u → ∃ x' u', Clear k P x' u' ∧ (∀ w < P₀.nodes.val.length, x' w = x w) ∧
      (∀ p < P₀.publics.val.length, u' p = u p) ∧ ∀ w, P₀.nodes.val.length ≤ w → w < P.nodes.val.length →
        (node P w).op ≠ .Shown → (∀ l one, (node P w).op ≠ .Sum l one) → x' w = z w
/-- The calls on a program that the layout of a batch makes, beside new, on_covering, in_parts and finish. -/
def Lays : Build.Call → Prop
  | .turnTo .. | .output .. | .source .. | .given .. | .and .. | .concat .. | .keep .. | .open .. | .sumOf .. | .checkRing .. | .low ..
  | .keepUnder .. | .guard .. => True
  | _ => False
variable [frazil.Ext]
/-- **The builder computes,** on wires of k lanes and from the size n on, where a unit is k + 512 and n with the room N stays under 2^31. This also holds
of programs that are marked as refused. -/
def BuilderComputes : Prop := ∀ b₀ k n N x u, n + N * (k + 512) < 2 ^ 31 →
  let used (b : Builder) (m : ℕ) := Room b (n + m * (k + 512)) ∧ Continues b₀ b
  Computes Builder.Insts.FrazilTablesGatesWire N used (Holds k x u) ∧
    Lasts Builder.Insts.FrazilTablesGatesWire N used (Holds k x u) fun b => Gives k x u b b₀.program.plan.nodes.val.length
/-- **The states around the circuits.** The written top tables are varied, the empty program of each profile has room, and fair bits are
new wires that hold the bits of the record. -/
def BuilderStarts : Prop :=
  (∀ row, tables.constants row ⦃ κ => Varied κ.top (Nat.log 2 (model row).cells) (model row).k₀ ⦄) ∧
  (∀ p t a all fixed, Valid t → profile.Profile.program p t a ⦃ c => let b : Builder := ⟨c, all, fixed, vector []⟩
    Room b 0 ∧ ∀ k x u, Clear k c.plan x u ⦄) ∧
  ∀ b s (count k : Usize), let s' := s + count.val * (2 * k.val + 4); Room b s → s' < 2 ^ 31 →
    Builder.bits b count k ⦃ r => Room r.2 s' ∧ r.2.opened = b.opened ∧ Continues b r.2 ∧
      r.1.val.length = count.val ∧ r.1.val.Nodup ∧
      ∀ w ∈ r.1.val, b.program.plan.nodes.val.length ≤ w.val ∧ (∃ g i, (node r.2.program.plan w.val).op = .Drawn g i) ∧
        ∀ x u, Holds k.val x u r.2 w (x w.val) ⦄
/-- **Each call of a layout keeps these states,** read on the functions that Refine.SeedEngine.Batch.Spread.Calls gives for the calls. Low bits
are wires that hold the bits of the record, no result of last stands while no vector is listed as opened, and a record that is true of the
plan is true of the program. No claim here adds up the sizes of a layout, or says that the forms which it keeps under lifts name a wire.
Joined.Plans shows under the eleven rows that the layout returns. -/
def BuilderKeeps : Prop := ∀ b s, Room b s →
  (∀ y, Lays y → y.Ok b.program → s + y.cost b.program < 2 ^ 31 → let b' := { b with program := y.next b.program }
    Room b' (s + y.cost b.program) ∧ Continues b b' ∧
    ∀ a, y = .low a → let w := (Build.low a b.program).1; ∀ x u, Holds (Build.wire b.program a).count.val x u b' w (x w.val)) ∧
  (Room { b with program := Spread.inParts b.program } s ∧ (Spread.inParts b.program).plan = b.program.plan) ∧
  (Room { b with opened := vector [] } s ∧ ∀ k x u a, Gives k x u { b with opened := vector [] } a [] []) ∧
  ∀ P ∈ Spread.finish b.program, ∀ k x u, Clear k P x u → Clear k b.program.plan x u
def AtBuilder : Prop := Words64 → BuilderComputes ∧ BuilderStarts ∧ BuilderKeeps

end Refine.Frazil.Tables
