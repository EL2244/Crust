import Refine.GlazeLasting.Statement.SetupEngine
import Refine.GlazeLasting.Statement.SetupParty
/-! # The program of a set-up on the engine (section 5 of specs/glaze-lasting.md, Layout and Program) -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Aeneas Aeneas.Std Result Rust glaze_lasting Finset
open Moulin (Fp coords)
open MoulinUnaided (Holder psi)
open MoulinUnaided.Wire (Box Engine Wide)
open _root_.Moulin.Engine (Form one)

/-- The entries of tr, by rows. -/
def triangle : List (ℕ × ℕ) := (List.range 32).flatMap fun u => (List.range' u (32 - u)).map (u, ·)
/-- The place of source i, of the square mask for value i of entry (u, v), and of slot x of ciphertext c. -/
def source (i : ℕ) : ℕ := 16384 * 4 + i
def cover (u v i : ℕ) : ℕ := source (16384 + 256 * Ring.place 32 u v + i)
namespace Ask
variable (a : Ask)
/-- The formula that is the slot at place w. -/
def slot (w : ℕ) : Form :=
  one (if w < 16384 * a.ciphertexts then .inl (.ofNat 176 (w / 16384), .ofNat 16384 w) else .inr (.ofNat 192 (w / 16384 - a.ciphertexts), .ofNat 16384 w))
/-- The place of the product of the slots at x and y. -/
def product (x y : ℕ) : ℕ := 16384 * (a.ciphertexts + a.pairs.idxOf (x / 16384, y / 16384)) + x % 16384
/-- The place, on ciphertext c of its group, of slot s of the pair of j and h. -/
def grouped (j h s c : ℕ) : ℕ :=
  let x := 54 * (∑ i ∈ range (min j h), (a.N - 1 - i) + (max j h - min j h - 1)) + s; 16384 * (14 + 9 * (x / 16384) + c) + x % 16384
/-- The places whose shares step 1 hands to h. -/
def handOver (h : ℕ) : List ℕ := (a.others h).flatMap fun j =>
  if Grows h j then (List.range 270).map fun x => a.grouped h j (x / 5) (4 + x % 5)
  else (List.range 216).map (fun t => a.grouped h j (t / 4) (t % 4)) ++
    (List.range 1080).map fun x => a.product (a.grouped h j (x / 5 / 4) (x / 5 % 4)) (a.grouped h j (x / 5 / 4) (4 + x % 5))

variable (o : List Fp)
/-- The sign of source i, from its opened square, and the key with its transform. -/
def sign (i : ℕ) : Form := (_root_.MoulinUnaided.Box.root o[i]!)⁻¹ • a.slot (source i)
def sk (i : ℕ) : Form := (2 : Fp)⁻¹ • (a.sign o i + a.sign o (8192 + i))
def hat (u i : ℕ) : Form := ∑ t ∈ range 256, psi ^ ((2 * i + 1) * t) • a.sk o (256 * u + t)
/-- The openings of round 4. -/
def opens : List Form := (List.range 8192).map (fun i => a.sk o i - a.slot (16384 * 3 + i)) ++
  (List.range (3 * 8203)).map (fun x => a.slot (16384 * (x % 3)) - a.slot (16384 * (x % 3) + (x / 3 + 1))) ++
  triangle.flatMap fun (u, v) => (List.range 256).map fun i => (if u = v then a.hat o u i else a.hat o u i + a.hat o v i) - a.slot (cover u v i)
/-- The square of what value i of entry (u, v) opened, on the sums y. -/
def square (y : List Fp) (u v i : ℕ) : Form := let d := y[8192 + 3 * 8203 + 256 * Ring.place 32 u v + i]!
  d ^ 2 • (1 : Form) + (2 * d) • a.slot (cover u v i) + a.slot (a.product (cover u v i) (cover u v i))
/-- What a party keeps, where x gives its share of a formula. -/
def kept (x : Form → Fp) (y : List Fp) : Kept where
  v := (List.range 8192).map (fun i => x (a.sk o i)) ++ triangle.flatMap fun (u, v) => Ring.unslot ((List.range 256).map fun i =>
    if u = v then x (a.square y u u i) else (x (a.square y u v i) - x (a.square y u u i) - x (a.square y v v i)) * 2⁻¹)
  row := { key := fun _ => coords.symm fun l => x (a.slot (16384 * l))
           mask := fun _ k => x (a.slot (16384 * 3 + k))
           tie := fun _ k => if k.val < 8192 then y[k.val]! else 0
           mac := fun _ k => coords.symm fun l => x (a.slot (a.product (16384 * l + k) (16384 * 3 + k))) +
             (if k.val = 0 then 0 else y[8192 + 3 * (k.val - 1) + l]!) * x (a.slot (16384 * 3 + k)) }
  handed := (List.range a.N).map fun h => (a.handOver h).map fun w => x (a.slot w)
/-- C7 on the opened squares, the openings, and then what is kept and all that was opened. -/
def plan {ω : Type} (read : List (Form × Fp) → ω) : Plan ω := fun fresh products least o => do
  need (∀ i < 16384, IsSquare o[i]! ∧ o[i]! ≠ 0) .Square
  let x := (Holder.party (fun v => if a.Inside v then (fresh ++ products).getD (a.placeOf v) 0 else 0) least).share
  pure ((a.opens o).map x, fun y => (a.kept o x y, read ((a.shown.map a.slot ++ a.opens o).zip (o ++ y))))
end Ask

/-- **The calls of setup/program.rs follow this plan**, for any engine that reads the final check's combination from what Weighs gives. -/
def Staged : Prop := ∀ [Ext], Wide → ∀ s a L, ShapeIs s a → s.layout = ok L →
  ∀ (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) σ read (B : Box I L En σ),
    (∀ p seen, Weighs a p seen → B.Weighed p (read seen)) → Stages B s a (a.plan read)
end Refine.GlazeLasting.Setup
