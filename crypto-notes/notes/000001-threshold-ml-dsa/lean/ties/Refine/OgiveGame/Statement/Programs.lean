import Refine.OgiveGame.Statement.Bytes
import Ogive.Statement.Circuit
/-! # The programs of the text are those of the model

The model states the laws of its samplers on uniform bytes. These claims say that the text computes the same functions of the bytes that it reads. -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common
open Rust (le fix)
open Refine.Mldsa (read)
open _root_.Ogive (Alias lowMasses shiftOf)
open _root_.Ogive.Wires (Store circuit outputs)

/-- Value number m of n bytes in a stream. -/
def cell (x : Stream) (n m : ℕ) : Rime.B n := fix n (read x (n * m) n)
/-- **Rows.** The tables are equal, and so are the key check of three signers and the count. -/
def Rows : Prop := rows.map model = _root_.Ogive.rows ∧ ∀ ρ ∈ rows, ρ.n ≠ 0 →
  (∀ x, ρ.Passes x ↔ (model ρ).Passes x) ∧ ∀ y c X (e : Noise), ρ.count y c X e = (model ρ).count (e.g1, e.g2, e.k) y c X
/-- **Draws.** A piece, a nonce with its value, and a noise are the model's functions of the bytes read. -/
def Draws : Prop := ∀ φ, ∀ ρ ∈ rows,
  (∀ (τ : Terms) seed sid U, τ.row = ρ → piece φ τ seed sid U = (model ρ).dist.draw fun i =>
    φ.block (φ.H τ.form "piece/key" [seed, sid, le 2 U] 32) PIECE i (φ.H τ.form "piece" [sid, le 2 U, [0]])) ∧
  ∀ A (G : Link) toss j, let x (tag : String) (more : List Bytes) := G.flow φ tag ([toss, le 2 j] ++ more)
    (nonce φ ρ A G toss j).map (fun y => (y.y, fun p : Fin (6 * 256) => y.w p)) =
      (if ρ.L = 0 then Rime.gaussianSample (32 * ρ.V, 1) (ρ.V, 1) (cell (x "nonce" []) 136 ·) else (model ρ).gridNonce A fun r =>
        ((cell (x "first" [le 2 r]) 8 ·), fun p => cell (x "round" [le 2 r, le 1 (p / 256)]) 14 (p % 256))).map
        (fun y => (y, fun p => ((model ρ).value (image A y) p).val)) ∧
    noise φ G toss j = (_root_.Ogive.noise (cell (x "score-pad" []) 8 ·) (cell (x "dither" []) 8 0)).map fun e => ⟨e.1, e.2.1, e.2.2⟩
/-- **Pads, the shift and masks.** -/
def Covers : Prop := (∀ ρ ∈ rows, ∀ b : Bytes, b.length = ρ.padBytes → ρ.pad b =
    (if ρ.Even then some ((model ρ).plainPad ρ.w (fix _ b)) else (model ρ).digitPad (fix _ b, fix _ (b.drop 384))).map vals) ∧
  (∀ φ (g : Group) coin d k, lateShift φ g coin d k = shiftOf (cell (φ.flow g.τ.form "shift" [coin, d, le 2 k]) 1536 0)) ∧
  ∀ x, mask x = vals fun i : Fin 640 => ((Rime.le (cell x 10 i) : ℕ) : ZMod Ogive.p')
/-- **The circuit of a kit.** On rows 1 to 12, which have two of the four shapes, both texts have one table, the same random wires, gates and layers, and at
each group, store and kit the factors of each gate, the masks and the verdict bits have the same pieces. -/
def Kits : Prop := ∀ ρ ∈ rows, ρ.n ≠ 0 → let c := ρ.program; let C := circuit (model ρ)
  aliasTable ρ.g = ((Alias.of (lowMasses ρ.g)).thr, (Alias.of (lowMasses ρ.g)).alias) ∧ c.rands = C.rands ∧ c.gates.length = C.size ∧
  (∀ t < C.size, c.layer[c.gates[t]!]! = C.layer t) ∧ ∀ J (e : Fin 3) (s : Store J) n,
    let same (x : ℕ) (w : _root_.Ogive.Wires.Wire) := (c.bits e (s.bit · n = 1) (s.z · n = 1))[x]! ↔ w.piece e s n = 1
    (∀ t < C.size, List.Forall₂ (fun y p => same y.1 p.1 ∧ same y.2 p.2) (c.products t) (C.gates.getD t [])) ∧
    List.Forall₂ (fun x r => same x (.rand r)) c.masks (outputs (model ρ)).r ∧ List.Forall₂ same c.verdicts (outputs (model ρ)).b
end Refine.Ogive.Play
