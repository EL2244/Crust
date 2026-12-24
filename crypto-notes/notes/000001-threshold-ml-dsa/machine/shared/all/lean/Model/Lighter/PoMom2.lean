import Model.Lighter.PoMom
import Model.Lighter.Part
import Model.Lighter.PoChk2
/-! The moments from one packed number. -/
namespace Lighter.Po
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.Num Rej.Num.NumSAux Rej.PiecesAux
def gs (u : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + u * gs u n
theorem gs_eq (v : Nat) : ∀ n, v * gs (v + 1) n + 1 = (v + 1) ^ n
  | 0 => rfl
  | n + 1 => by rw [gs, Nat.pow_succ, ← gs_eq v n]; grind
theorem gs_div {u : Nat} (h : 2 ≤ u) (n : Nat) : Nat.div (Nat.pred (Nat.pow u n)) (Nat.pred u) = gs u n := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  show ((v + 1) ^ n).pred / v = _
  rw [← gs_eq]
  exact Nat.mul_div_cancel_left _ (by omega)
theorem pack_add (B y : Nat) (l : List Nat) : ∀ c, pack B (addPow y l c) = pack B l + c * gs (y * B) l.length := by
  induction l with
  | nil => intro c; rfl
  | cons a l ih => intro c; rw [addPow_cons, pack, pack, ih, List.length_cons, gs]; grind
theorem innerP_eq {den B H : Nat} (hB : 2 ≤ B) (hH : 1 ≤ H) (w : List Int) : ∀ x acc, acc.length = H →
    innerP den B H w x (pack B acc) = pack B (inner den w x acc) := by
  induction w with
  | nil =>
    intro x acc h
    have e : inner den [] x acc = addPow ((x / den).natAbs * (x / den).natAbs) acc 1 := by
      show force (x / den).natAbs (fun z => force (Nat.mul z z) fun y => normL (addPow y acc 1)) = _
      rw [force_eq, force_eq, normL_eq]; rfl
    show force (x / den).natAbs (fun z => if z = 0 then pack B acc + 1 else
      force (Nat.mul (Nat.mul z z) B) fun u => Nat.add (pack B acc) (Nat.div (Nat.pred (Nat.pow u H)) (Nat.pred u))) = _
    rw [e, pack_add, force_eq, h, Nat.one_mul]
    generalize (x / den).natAbs = z
    split
    · obtain ⟨n, rfl⟩ : ∃ n, H = n + 1 := ⟨H - 1, by omega⟩
      subst z; rw [gs]; simp
    · have : 1 * 1 * 2 ≤ z * z * B := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hB
      rw [force_eq]; exact congrArg (pack B acc + ·) (gs_div this H)
  | cons a w ih =>
    intro x acc h
    have e : inner den (a :: w) x acc = inner den w (x + a) (inner den w (x - a) acc) := by
      show forceI (x + a) (fun u => forceI (x - a) fun v => inner den w u (inner den w v acc)) = _
      rw [forceI_eq, forceI_eq]
    show forceI (x + a) (fun u => forceI (x - a) fun v => force (innerP den B H w v (pack B acc)) fun acc' => innerP den B H w u acc') = _
    rw [forceI_eq, forceI_eq, force_eq, ih _ _ h, ih _ _ ((inner_spec den w _ acc).1.trans h), e]
theorem outerP_eq {den B H : Nat} (hB : 2 ≤ B) (hH : 1 ≤ H) (rows : List (List Int)) : ∀ w acc, acc.length = H →
    outerP den B H rows w (pack B acc) = pack B (outer den rows w acc) := by
  induction rows with
  | nil => intro w acc h; exact innerP_eq hB hH w 0 acc h
  | cons r rows ih =>
    intro w acc h
    show force (outerP den B H rows (normI (List.zipWith (· - ·) w r) id) (pack B acc))
      (fun acc' => outerP den B H rows (normI (List.zipWith (· + ·) w r) id) acc') = _
    rw [force_eq, ih _ _ h, ih _ _ ((outer_len den rows _ acc).trans h)]; rfl
theorem pack_zero (B : Nat) : ∀ n, pack B (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, pack, pack_zero B n]; rfl
theorem pack_inj {B : Nat} : ∀ l m : List Nat, l.length = m.length → (∀ j, j < l.length → l.getD j 0 < B) → (∀ a ∈ m, a < B) →
    pack B l = pack B m → l = m
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, h, _, _, _ => absurd h (by simp)
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | a :: l, b :: m, h, h1, h2, e => by
    have a1 : a < B := h1 0 (by simp)
    have b1 : b < B := h2 b List.mem_cons_self
    rw [pack, pack] at e
    have e1 := congrArg (· % B) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1] at e1
    subst e1
    rw [pack_inj l m (by simpa using h) (fun j hj => h1 (j + 1) (by simpa using hj)) (fun c hc => h2 c (List.mem_cons_of_mem _ hc))
      (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e))]
theorem mom_le {p : Part} {L : Rat} (h : p.Ok L) {H j : Nat} (hj : j < H) : (mom p H).getD j 0 ≤ 2 ^ p.signs * (p.zb + 1) ^ (2 * H) := by
  have a := mom_spec h hj
  have b := Part.En_mono h (F := fun e => (e : ℝ) ^ (2 * j)) (G := fun _ => (((p.zb + 1) ^ (2 * H) : Nat) : ℝ)) fun e he => by
    rw [Noise.pow_mul', Semiring.pow_two, ← ChiAux.natAbs_sq, ← cast_pow]
    apply Noise.cast_le
    calc (e.natAbs * e.natAbs) ^ j ≤ ((p.zb + 1) * (p.zb + 1)) ^ j := Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) j
      _ = (p.zb + 1) ^ (2 * j) := by rw [Nat.pow_mul, Nat.pow_two]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [(Part.mean_En p).const] at b
  have c := mul_le_right (Std.le_of_lt (two_pos' p.signs)) b
  rw [a, at', ← two_pow_cast, ← Noise.cast_mul, Nat.mul_comm] at c
  exact Nat.le_of_not_lt fun x => by have := Noise.cast_lt (K := ℝ) x; grind
theorem mom_of {p : Part} {L : Rat} (h : p.Ok L) {K : Nat} {m : List Nat} (ok : momOk' p p.zb K m = true) : mom p m.length = m := by
  simp only [momOk', force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨h1, h3⟩, h4⟩, h5⟩ := ok
  have B2 : 2 ≤ 2 ^ K + 1 := Nat.succ_le_succ (Nat.two_pow_pos K)
  have a := outerP_eq (den := p.den) B2 h1 p.rows p.a (List.replicate m.length 0) List.length_replicate
  rw [pack_zero, Nat.eq_of_beq_eq_true h5] at a
  exact pack_inj _ _ (mom_length p _) (fun j hj => Nat.lt_of_le_of_lt (mom_le h (by rwa [mom_length] at hj)) h3) h4 a.symm
theorem mom_at {p : Part} {L : Rat} (h : p.Ok L) {z K H : Nat} {m : List Nat} (ok : momOk' p z K m = true) (e : p.zb = z ∧ m.length = H) :
    mom p H = m := by rw [← e.2]; exact mom_of h (e.1 ▸ ok)
end Lighter.Po
