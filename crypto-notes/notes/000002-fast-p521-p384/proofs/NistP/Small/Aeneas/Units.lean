import NistP.Small.Aeneas.Basic
import NistP.Small.Words.Format
/-! # What the portable machine takes of a field's arithmetic, and of a modulus -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp

structure Arith {E : Type} {L : Usize} {p : ℕ} (inst : words.Element E L) (X : Format p) : Prop where
  rises : X.Rises
  zero : X.rep 0 (.replicate L.val 0) 0
  mul : ∀ a b u v, X.rep 7 (wl a.val) u → X.rep 7 (wl b.val) v → inst.mul a b ⦃ z => X.rep 1 (wl z.val) (u * v) ⦄
  sqr : ∀ a u, X.rep 7 (wl a.val) u → inst.sqr a ⦃ z => X.rep 1 (wl z.val) (u * u) ⦄
  add : ∀ a b c d u v, 1 ≤ c → 1 ≤ d → c + d ≤ 14 → X.rep c (wl a.val) u → X.rep d (wl b.val) v → inst.add a b ⦃ z => X.rep (c + d) (wl z.val) (u + v) ⦄
  sub : ∀ a b u v, X.rep 14 (wl a.val) u → X.rep 7 (wl b.val) v → inst.sub a b ⦃ z => X.rep 1 (wl z.val) (u - v) ⦄
  set : ∀ w, num w.val < p → inst.set w ⦃ z => X.rep 0 (wl z.val) (num w.val) ⦄
  get : ∀ a u, X.rep 7 (wl a.val) u → inst.get a ⦃ w => num w.val = u.val ⦄
  negate : ∀ a (mask : U64) u, mask.val = 0 ∨ mask.val = ones → X.rep 0 (wl a.val) u → inst.EntryInst.negate a mask ⦃ z => X.rep 0 (wl z.val) (if mask.val = 0 then u else -u) ⦄
  canonical : ∀ a u, X.rep 7 (wl a.val) u → inst.EntryInst.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄

def limbs60 (v : ℕ) : List ℕ := (List.range 9).map fun i => v / 2 ^ (60 * i) % 2 ^ 60
/-- The four slots of the odd number m (modulus.rs), of which s holds the words. -/
def Slots (m scale count : ℕ) (s : List ℕ) : Prop :=
  s.take 9 = (List.range 9).map (fun i => m / 2 ^ (64 * i) % 2 ^ 64) ∧ (s.getD 9 0 * m + 1) % 2 ^ 64 = 0 ∧ (s.drop 10).take 9 = limbs60 m ∧
  (s.drop 20).take 9 = (List.range 9).map (fun i => if i < count then (2 ^ (60 * count + 4) - m) / 2 ^ (60 * i) % 2 ^ (if i + 1 = count then 64 else 60) else 0) ∧
  (s.drop 30).take 9 = limbs60 (2 ^ (scale + 6) % m)
instance (m scale count s) : Decidable (Slots m scale count s) := by unfold Slots; infer_instance

end NistP.Small.Aeneas
