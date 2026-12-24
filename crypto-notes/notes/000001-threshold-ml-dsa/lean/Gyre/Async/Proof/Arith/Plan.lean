import Gyre.Async.Statement.Circuit.Base
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset
open scoped ENNReal

variable {α β : Type} {n : ℕ}

abbrev Table := Bytes → Option Out
def prob (p : Coin.P Bool) (T : Table) : ℝ≥0∞ := Coin.law p T true
def Eqv (p p' : Coin.P α) : Prop := ∀ (k : α → Coin.P Bool) (T : Table), Coin.law (p >>= k) T = Coin.law (p' >>= k) T

def whole (H : Bytes → Coin.P Out) : Circ Fq α → Coin.P (List (List Fq) × α)
  | .ret a => pure ([], a)
  | .coin n k => .coin n fun i => whole H (k i)
  | .ask (.fresh n) k => Coin.unif (Fin n → Fq) >>= fun v => whole H (k v)
  | .ask (.hash x) k => H x >>= fun o => whole H (k o)
  | .ask (.reveal _ v) k => (fun r => (List.ofFn v :: r.1, r.2)) <$> whole H (k v)
  | .ask (.multiply _ x y l) k => (fun r => (List.ofFn (x * y - l) :: r.1, r.2)) <$> whole H (k (x * y - l))

def setup (A : Mat) : Coin.P (List (List Fq) × Option (Vec 5 Fq × Vec 6 Fq)) := do
  let (squares, c) ← next Coin.call (keygen A); let (cubes, c) ← next Coin.call c; let (_, c) ← next Coin.call c
  pure ([squares, cubes], match c with | .ret key => key | _ => none)

def yOf (xi : Vec 5 Fq) : Vec 5 Fq := fun i => ((xi i).val / 8 : ℕ) - 523776
def digits (d : Vec 6 Fq) (w1 : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k => ((w1 k + (d k).val - 1).val : Fq)

def AppScale : Prop := ∀ (A : Mat) (c : Fin 256 → Fq) (v : Vec 5 Fq), A.app (scale c v) = scale c (A.app v)
def ScaleShort : Prop := ∀ (n : ℕ) (o : Out) (s : Vec n Fq) (η : ℕ), infNorm s ≤ η →
  infNorm (scale (sampleInBall o) s) ≤ 49 * η

def bitOf (a : Fq) : Fq := 2⁻¹ * (1 + (root (a * a))⁻¹ * a)
def BitDist : Prop := ∀ n m : ℕ,
  Eqv (do let a ← Coin.unif (Fin n → Fq)
          pure (a * a, (passing m fun i => (a * a) i ≠ 0).map fun place (i : Fin m) => bitOf (nth a (place i))))
      (do let a ← Coin.unif (Fin n → Fq); let β ← Coin.unif (Fin m → Fin 2)
          pure (a * a, (passing m fun i => (a * a) i ≠ 0).map fun _ (i : Fin m) => ((β i).val : Fq)))
def slotX (β : Fin 23 → Fin 2) : Fq :=
  let top : ℕ := ∑ i ∈ range 10, (nth β (13 + i)).val
  (296 + top : Fq) * (941781 + top + (13 - (∑ i ∈ range 13, (nth β i).val : ℕ)))
def SlotDist : Prop :=
  Eqv (do let β ← Coin.unif (Fin 2830 → Fin 23 → Fin 2); let a ← Coin.unif (Fin 2830 → Fq)
          let test := fun s => a s ^ 2 * slotX (β s)
          pure (test, (passing 2816 fun s => ¬ IsSquare (test s)).map fun slot (c : Fin 2816) => nth β (slot c)))
      (do let β ← Coin.unif (Fin 2830 → Fin 23 → Fin 2); let a ← Coin.unif (Fin 2830 → Fq); let V ← Coin.unif (Fin 2816 → Fq)
          let test := fun s => a s ^ 2 * slotX (β s)
          pure (test, (passing 2816 fun s => ¬ IsSquare (test s)).map fun _ (c : Fin 2816) (i : Fin 23) =>
            Fin.ofNat 2 ((V c).val / 2 ^ i.val)))
def KeyDist : Prop := ∀ A : Mat, Eqv (setup A) (setup A >>= fun r => r.2.elim (pure (r.1, none)) fun _ => do
  let s1 ← box 5 (-4) 8; let s2 ← box 6 (-4) 8; pure (r.1, some (s1, A.app s1 + s2)))

end Gyre.Async.Arith
