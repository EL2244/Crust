import Refine.OgiveGame.Proof.Holds
/-! # Responses and coded halves as values modulo p' -/
noncomputable section
namespace Refine.Ogive.Play.Release
open Classical Function Common
open _root_.Ogive (p' Resp)

theorem vals_at {m n : ℕ} (x : Fin n → ZMod m) {i : ℕ} (h : i < n) : (vals x)[i]! = (x ⟨i, h⟩).val := by
  simp [vals, h]
theorem vals_upTo {m n : ℕ} (x : Fin n → ZMod m) (f : ℕ → ℕ) (h : ∀ i : Fin n, f i = (x i).val) : upTo n f = vals x :=
  List.ext_getElem (by simp [vals, upTo]) fun i a b => by simpa [vals, upTo] using h ⟨i, by simpa [upTo] using a⟩
theorem add_val (a b : ZMod p') : (a.val + b.val) % P = (a + b).val := (ZMod.val_add a b).symm
theorem sub_val (a b : ZMod p') : subMod a.val b.val P = (a - b).val := by
  have hb : b.val < p' := b.val_lt
  have : ((a.val + P - b.val : ℕ) : ZMod p') = a - b := by
    rw [Nat.cast_sub (by show b.val ≤ a.val + p'; omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      show ((P : ℕ) : ZMod p') = 0 from ZMod.natCast_self p', add_zero]
  rw [← this, ZMod.val_natCast]; rfl
theorem plus_vals {n : ℕ} (x y : Fin n → ZMod p') : plus P (vals x) (vals y) = vals (x + y) :=
  List.ext_getElem (by simp [plus, vals]) fun i _ _ => by simpa [plus, vals] using add_val _ _
theorem respond_vals (y W : Pair) (u : ℤ) : respond y W u = vals fun e : Fin (5 * 256) => ((y.1 e + u * W.1 e : ℤ) : ZMod p') := by
  refine congrArg List.ofFn (funext fun e => ?_)
  have := ZMod.val_intCast (n := p') (y.1 e + u * W.1 e)
  show ((y.1 e + u * W.1 e) % (p' : ℕ)).toNat = _
  rw [← this]; rfl
theorem coded_vals (φ : Fns) (a : Pool) (l : Listing) (k : ℕ) (lb : Bytes) (p : Fin 3) (z : Fin 3 → Vec 5 (ZMod p')) (R : Resp) (hp : a.p = p)
    (h0 : respond ((l.attempts[l.stage.places[k]!]!).drawn[0]!).y (AllLive.shift (l.stage.picks[k]!).c a.shares[0]!) 699049 = vals (z p))
    (h1 : respond ((l.attempts[l.stage.places[k]!]!).drawn[1]!).y (AllLive.shift (l.stage.picks[k]!).c a.shares[1]!) 699049 =
      vals (z (p + 2))) (hR : mask (φ.flow .three "blind" [a.common, lb]) = vals R) :
    coded φ a l k lb = vals (Ogive.Three.coded p z R) := by
  unfold coded
  refine vals_upTo _ _ fun i => ?_
  have lo : i.val < 5 * 256 := by omega
  have hi : i.val + 640 < 5 * 256 := by omega
  simp only [h0, h1, hR, hp, vals_at _ lo, vals_at _ hi, vals_at _ i.2, add_val, sub_val]
  fin_cases p <;> simp [Ogive.Three.coded, _root_.Ogive.Form.part, sub_eq_add_neg] <;> rfl
theorem part_vals (p : Fin 4) (z : Vec 5 ℤ) :
    Fips204.part (vals fun e : Fin (5 * 256) => ((z e : ℤ) : ZMod p')) (640 * (p.val % 2)) 640 = vals (Ogive.Pairs.partOf p z) := by
  have : p.val % 2 = 0 ∨ p.val % 2 = 1 := by omega
  refine List.ext_getElem (by simp only [Fips204.part, vals, List.length_take, List.length_drop, List.length_ofFn]; omega) fun i a b => ?_
  simp only [Fips204.part, vals, List.getElem_take, List.getElem_drop, List.getElem_ofFn, Ogive.Pairs.partOf, _root_.Ogive.half]
  congr 3
  rcases this with e | e <;> simp [e, Nat.add_comm]
end Refine.Ogive.Play.Release
