import Graupel.Statement.Circuit.Program
open Common
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Classical Finset Graupel.Proof.Rows
open Graupel (Spot maskSpot)

structure Run where (E : Env) (fits : E.C.Fits) (w : Fin 3 → Parts) (s : Pair) (vs : ℕ → RingSk)
variable (r : Run)
def Run.Holds (n : ℕ) (P : List Line) : Prop := ∀ i : Fin P.length, (P[i].step r.E).Clear r.w r.s r.vs (r.vs (n + i))
def Gives {β : Type} (m : Build β) (post : β → Prop) : Prop := ∀ n, r.Holds n (m n).2 → post (m n).1
def Run.val (c : Ct) : Values := c.factor⁻¹ • slots (r.vs c.wire)
structure Has (c : Ct) (l : ℕ) (f : U) (e : ℕ) (v : Values) : Prop where
  (level : c.level = l) (factor : c.factor = f) (power : c.e = e) (near : Near e (r.val c) v)
def whole (n : Slot → ℤ) : Values := fun s => n s
def alike (σ : Spot → ℤ) : Values := whole fun s => σ s.2
def Signed (σ : Spot → ℤ) : Prop := ∀ s, σ s = 1 ∨ σ s = -1
def signFactor : U := unitOf 16 / (gone 14 2 * gone 14 2 * gone 12 2)
def xFactor : U := signFactor / gone 9 2

def Run.phase (i : Fin 8) (s : Slot) : ZP := entry (residues (seedOf (0, r.w)) r.E.α) s.1 s.2 i
def Inputs : Prop := ∀ r, Gives r inputs fun φ => ∀ i, ∃ f, Has r (φ i) 28 f 1 (whole fun s => (r.phase i s).val)
def Looked : Prop := ∀ r x l f (φ : Slot → ZP), Has r x l f 1 (whole fun s => (φ s).val) →
  (∀ t, Gives r (cellWire t x) (Has r · 18 1 1 (whole fun s => signed t (φ s)))) ∧
  Gives r (quarter x) (Has r · 18 1 1 (whole fun s => 707 ^ (Graupel.quarter (φ s)).toNat))
def Lifted : Prop := ∀ r t y (n : Slot → ℤ), (∀ s, |n s| ≤ 15) → Has r y 18 1 1 (whole n) →
  Gives r (liftTable t y) (Has r · 9 1 4 (whole fun s => height t (n s)))
def Paired : Prop := ∀ r u (c : Slot → ℤ), (∀ s, 0 ≤ c s ∧ c s < 4) → Has r u 18 1 1 (whole fun s => 707 ^ (c s).toNat) →
  Gives r (signPair u) fun x => Has r x.1 14 1 1 (alike fun s => ∏ z, (1 - 2 * (c (z, s) / 2))) ∧
    Has r x.2 14 1 1 (alike fun s => ∏ z, (1 - 2 * (c (z, s) % 2)))
def Raised : Prop := ∀ r x σ, Signed σ → Has r x 14 1 1 (alike σ) → Gives r (liftSign x) (Has r · 10 signFactor 4 (alike σ))
def indexOf (σ : Spot → ℤ) (k : Fin 7) : ℕ :=
  ∑ i : Fin 12, ((1 - σ (maskSpot k i false) * σ (maskSpot k i true)) / 2).toNat * 2 ^ (11 - i.val)
def hotAt (σ : Spot → ℤ) (s : Slot) : ℤ := if ∃ k, OnRow k s ∧ s.2.2.val = indexOf σ k / 128 then 1 else 0
def HotFactor (f : U) : Prop := (769 : ZMod P4) ∣ f - 259 * 7 ^ 3 * xFactor
def Hot : Prop := ∀ r x σ, Signed σ → Has r x 14 1 1 (alike σ) →
  Gives r (onehot x) fun c => ∃ f, HotFactor f ∧ Has r c 7 f 1 (whole (hotAt σ))
def wired (n : Fin 6 → Slot → ℤ) (j : Fin 5) (s : Slot) : ℤ :=
  let pv (i : Fin 3) (d : Fin 3) := n (i.castAdd 3) (s.1 + d, s.2) + n (i.natAdd 3) (s.1 + d, s.2)
  ![pv 0 0 + pv 0 1, pv 0 2 + pv 1 0, pv 1 1 + pv 1 2, pv 2 0 + pv 2 1, pv 2 2] j
def Wired : Prop := ∀ r T n, (∀ i, Has r (T i) 9 1 4 (whole (n i))) →
  Gives r (wires T) fun t => ∀ j, Has r (t j) 9 1 4 (whole (wired n j))
def Mixed : Prop := ∀ r t sign (n : Fin 5 → Slot → ℤ) (σ : Fin 4 → Spot → ℤ), (∀ j, Has r (t j) 9 1 4 (whole (n j))) →
  (∀ w, Has r (sign w) 10 signFactor 4 (alike (σ w))) → Gives r (nonce t sign) fun x => ∀ w, Has r (x w) 7 xFactor 4
    (whole fun s => if Used w s then Graupel.mix (fun j q => n j.castSucc (s.1, q)) w s.2 * σ w s.2 else 0)
def Spelt : Prop := ∀ r z f v, Has r z 7 f 4 v →
  Gives r (toCoefficients z) (Has r · 7 f 4 fun s => spell (fun a => v (s.1, s.2.1, a)) s.2.2)
def Headed : Prop := ∀ r x sign (u : Slot → ℤ) σ, Signed σ → Has r x 9 1 4 (whole u) → Has r sign 10 signFactor 4 (alike σ) →
  Gives r (heads x sign) fun h => ∀ k, Shows (headWeights k) Q (r.vs (h k).wire) {0}
    fun _ => noiseOf (fun i => u (0, noiseSpot k i)) + mask (indexOf σ k) - K0
def Finished : Prop := ∀ r x hot (n : Fin 4 → Slot → ℤ) (o : Slot → ℤ) f, HotFactor f →
  (∀ w, Has r (x w) 7 xFactor 4 (whole (n w))) → Has r hot 7 f 1 (whole o) → (∀ s, if Used 3 s then o s = 0 else n 3 s = 0) →
  Gives r (finish x hot) fun e => ∀ k : Fin 7,
    let v (j : Fin 11) (a : Fin 256) := n (noncePlace k j).1 (0, (noncePlace k j).2, a)
    (∀ j, Shows (xWeights k j) Q (r.vs (e.x (.ofNat 2 (nonceSource k j).1)).wire) .univ
      fun i => (32876 * if j.val < 5 then 6 else 1) * v j i) ∧
    Shows 1 Q (r.vs (e.u k).wire) .univ (fun i => 40 * correlation 1 6
      (fun i => v (i.divNat.castAdd 6) i.modNat, fun i => v (i.divNat.natAdd 5) i.modNat) r.s i) ∧
    Shows (hotWeights k) Q (r.vs e.holder.wire) .univ fun i => 769 ^ 3 * o (.ofNat 3 (k / 3), (maskSpot k 0 false).1, i)
def Pieces : Prop := Inputs ∧ Looked ∧ Lifted ∧ Paired ∧ Raised ∧ Hot ∧ Wired ∧ Mixed ∧ Spelt ∧ Headed ∧ Finished

def Planned : Prop := ∀ K (Z : Rejection.Band K) dS (C : Short), C.Fits → Computes Z dS (program C) outputs
end Graupel.Proof.Noise.Slots
