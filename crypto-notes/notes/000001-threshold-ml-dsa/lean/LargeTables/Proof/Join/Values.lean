import LargeTables.Proof.Join.Values.Items
import LargeTables.Proof.Join.Values.First
import LargeTables.Proof.Join.Values.Second
import LargeTables.Proof.Join.Values.Small
import LargeTables.Proof.Join.Rules

/-! # What the four programs compute -/
noncomputable section
namespace LargeTables.Run.Over
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (product gram)
open MoulinCores (sideSquares)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {L : F.Layout} {w : F.setting.Vals}

/-- The start of the functionality is a start in this sense. -/
theorem begins_start {G : Setting} {P : G.Program} (hP : P.Sane) (C' : Finset G.H) (given priv) {piece shift : G.Vals}
    (hp : piece ∈ P.pieces.support) (hs : P.Within shift) : P.Begins (P.start C' given priv piece shift) := Program.begins_start' hP C' given priv hp hs
theorem sane_sketch (ok : F.Ok) {o : F.Order} {s : F.Sketch} (hs : F.sketch o = some s) (L : F.Layout) : (s.program L).Sane := sane_sketch' ok hs L
/-- A source or a given wire keeps its value, and each wire that took a slice ends in its domain. -/
theorem last_source {G : Setting} {P : G.Program} {w : G.Vals} {ρ x} (h : ∀ r, P.role ρ x ≠ .kept r) (h' : ∀ ρ' l e, P.role ρ x ≠ .parity ρ' l e) :
    (P.last w).1 ρ x = w.1 ρ x := Program.run_source h h' _
theorem last_mem {G : Setting} {P : G.Program} (hP : P.Sane) {w : G.Vals} (hw : P.Begins w) {ρ x} (h : P.slice (.prog x) ≠ 0) :
    (P.last w).1 ρ x ∈ (P.shape ρ x).domain := Program.last_mem' hP hw h

theorem sane_attempts (ok : F.Ok) (kid : Option F.Dg) (n : ℕ) (L : F.Layout) : ((F.attempts kid n).program L).Sane := Rules.sane_attempts ok kid n L
theorem sane_kits (ok : F.Ok) (n : ℕ) (L : F.Layout) : ((F.kits n).program L).Sane := Rules.sane_kits ok n L

section Attempts
variable (ok : F.Ok) {kid : Option F.Dg} {n : ℕ} (hw : ((F.attempts kid n).program L).Begins w)
include ok hw
theorem attempts_x {i} (hi : Has n i) (e : Entry) : (((F.attempts kid n).program L).last w).1 .short (.x i e) =
    fun s => F.short.inn fun b => (doubled (nonceAt w i (s, F.downS.lane b)) e : ℤ) := attempts_x' ok (sane_attempts ok ..) hw hi e
theorem attempts_u {s : Pair} (hk : ∀ e, w.1 .short (.key e) = fun _ => ((coefficient s e + if kid.isSome then 4 else 0 : ℤ) : F.short.P)) (k) :
    (((F.attempts kid n).program L).last w).1 .short (.u k) = Pi.single F.base (mixed (ρ := .short)
      (fun z : F.Index × Fin 256 => z.1.val < n ∧ (F.uAt z).1 = k) (fun z => pos .short (F.base, (F.uAt z).2))
      (fun z => product (nonceAt w (F.spot z.1).1 (F.spot z.1).2) s z.2) (w.1 .short (.u k)) F.base) := attempts_u' ok (sane_attempts ok ..) hw hk k
omit hw in
/-- A lane that serves no item keeps its start, whatever the key wires hold. -/
theorem attempts_u_free (k) {b : F.short.Lane} (hb : ¬ ∃ z : F.Index × Fin 256, (z.1.val < n ∧ (F.uAt z).1 = k) ∧ pos .short (F.base, (F.uAt z).2) = (F.base, b)) :
    F.short.out ((((F.attempts kid n).program L).last w).1 .short (.u k) F.base) b = F.short.out (w.1 .short (.u k) F.base) b :=
  attempts_u_free' (sane_attempts ok ..) k hb
theorem attempts_u_form (k) : ∃ m, (((F.attempts kid n).program L).last w).1 .short (.u k) = Pi.single F.base (F.short.inn m) :=
  attempts_u_form' ok (sane_attempts ok ..) hw k
end Attempts

section Kits
variable (ok : F.Ok) {n : ℕ} (hw : ((F.kits n).program L).Begins w)
include ok hw
theorem kits_rho (k) : (((F.kits n).program L).last w).1 .long (.rho k) = Pi.single F.base (mixed (ρ := .long)
      (fun a : F.Index => a.val < n ∧ (F.rhoAt a).1 = k) (fun a => pos .long (F.base, (F.rhoAt a).2))
      (fun a => (kitAt w (F.spot a).1 (F.spot a).2).mask.val) (w.1 .long (.rho k)) F.base) := kits_rho' ok (sane_kits ok ..) hw k
theorem kits_verdict {a : F.Index} (ha : a.val < n) (j) : (((F.kits n).program L).last w).1 .bit (.verdict a j) =
    Pi.single F.base (if (kitAt w (F.spot a).1 (F.spot a).2).Passes j.val then 1 else 0) := kits_verdict' ok (sane_kits ok ..) hw ha j
end Kits

section First
variable (ok : F.Ok) (hw : (F.firstBatch.program L).Begins w)
include ok hw
theorem first_packed (t) : ((F.firstBatch.program L).last w).1 .long (.packed t) = fun s => F.long.inn fun b => (drawnAt w t (s, F.downL.lane b) : ℕ) :=
  first_packed' ok (Rules.sane_first ok L) hw t
theorem first_equal (e) : ((F.firstBatch.program L).last w).1 .long (.equal e) = fun _ => ((coefficient (secretOf w) e + 4 : ℤ) : F.long.P) :=
  first_equal' ok (Rules.sane_first ok L) hw e
theorem first_gram (k) : ((F.firstBatch.program L).last w).1 .long (.gram k) = Pi.single F.base ((gram (secretOf w) k : ℤ) : F.long.P) :=
  first_gram' ok (Rules.sane_first ok L) hw k
theorem first_squares : ((F.firstBatch.program L).last w).1 .long .squares = Pi.single F.base ((sideSquares (gram (secretOf w)) : ℤ) : F.long.P) :=
  first_squares' ok (Rules.sane_first ok L) hw 
theorem first_masks : ((F.firstBatch.program L).last w).1 .long .masks = Pi.single F.base (mixed (ρ := .long) (fun _ : Bool => True)
      (fun i => pos .long (F.base, F.maskLane i)) (fun i => (maskOf w (F.maskAt i) : ℕ)) (w.1 .long .masks) F.base) :=
  first_masks' ok (Rules.sane_first ok L) hw 
theorem first_maskBit (b) : ((F.firstBatch.program L).last w).1 .bit (.maskBit b) = fun s => F.bits.inn (w.2 .long (.mask b) s) :=
  first_maskBit' (Rules.sane_first ok L) b
end First

section Second
variable (ok : F.Ok) {g : F.Dg} {o : F.Opened} (hw : ((F.secondBatch g o).program L).Begins w)
include ok hw
theorem second_copy (e) : (((F.secondBatch g o).program L).last w).1 .res (.copy e) = fun _ => F.toQ.symm (copyOf w o e) :=
  second_copy' ok (Rules.sane_second ok g o L) hw e
theorem second_turn (ς : Fin F.κz) {i : Fin (5 * 256)} (hi : F.κz ∣ i.val) : (((F.secondBatch g o).program L).last w).1 .res (.turn ς i) =
    fun z => F.toQ.symm (Wire.bundle (R := F.rings) (rot (ς.val : ZMod 512) fun k => copyOf w o (.inl k)) i z) :=
  second_turn' ok (Rules.sane_second ok g o L) hw ς hi
/-- The comparisons, if the carried bits of R lie in lanes. -/
theorem second_less (hb : ∀ b s, ∃ x, w.1 .bit (.maskBit b) s = F.bits.inn x) (s : F.σ) :
    (lin (fun x => wire (.compareGate x)) F.compare.out).at (fun x => (((F.secondBatch g o).program L).last w).1 .bit x s) =
      F.bits.inn fun b => ∑ i with F.maskAt i = (s, b), ((compared o i (number fun k => bitAt w (.maskBit k) (s, b))).val : F.bits.A) :=
  second_less' ok (Rules.sane_second ok g o L) hw hb s
end Second

/-- The test on Y from the masked number D = R + Y. -/
theorem compare_le {R Y y D : ℕ} (hR : R < 2 ^ 64) (hY : Y < 2 ^ 63) (hy : y < 2 ^ 63) (h0 : 0 < y) (hD : D = (R + Y) % 2 ^ 64) (top : D ≠ 2 ^ 64 - 1) :
    ((if R < (D + 1) % 2 ^ 64 then 1 else 0) + (if R < (D + 2 ^ 64 - y) % 2 ^ 64 then 1 else 0) + if D < y then 1 else 0 : Bit) = if Y ≤ y then 1 else 0 :=
  compare_le' hR hY hy h0 hD top
theorem modq_rot {n : ℕ} (g : ZMod 512) (v : Vec n ℤ) : modq (rot g v) = rot g (modq v) :=
  modq_rot' g v
/-- Residues have one lane, which toQ reads. -/
theorem toQ_out (ok : F.Ok) (y : F.res.P) : F.toQ y = (F.res.out y F.only).val :=
  toQ_out' ok y

end LargeTables.Run.Over
