import MoulinCores.Proof.Engine.Wired.Truth
import MoulinCores.Proof.Circuits.Lifts
import SeedEngine.Statement.Promise

/-! # The values of gates and outputs on true runs -/
noncomputable section
namespace MoulinCores.Run.Honest.Point
open Common Finset Function Classical SeedEngine SeedEngine.Setting Circuits Frame Frame.Order Wired

/-- Bits that meet all gate equations are the gates. -/
theorem wires_of {Pub I : Type} {c : Circuit Pub I} (hc : c.Layered) (π : Pub) (z : I ⊕ c.Gate → Bit)
    (hz : ∀ y, z (.inr y) = (c.form y).value π z) : z = c.wires π fun i => z (.inl i) := by
  have (r : ℕ) : ∀ y, c.layer y ≤ r → c.upTo π (fun i => z (.inl i)) r y = z (.inr y) := by
    induction r with
    | zero => exact fun y h => absurd ((hc y).1.trans h) (by simp)
    | succ r ih =>
      intro y h
      rw [Circuit.upTo]
      dsimp only
      split_ifs with e
      · rw [hz y]
        exact Quad.value_congr (hc y).2.2 π fun | .inl _, _ => rfl | .inr y', h' => ih y' (by change _ < _ at h'; omega)
      · exact ih y (by omega)
  funext v
  rcases v with i | y
  exacts [rfl, (this _ y (hc y).2.1).symm]

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}
  {h : (F.setting C C').Hand} {x : p.Party → F.Index → Vec 6 Fq} {e : F.Values} (T : (o.program' L).TrueRun h x e) {a : F.Index}
theorem keptAt_prior {y y' : F.Spot} (hx : Uses o y') (hr : o.round y' < o.round y) :
    keptAt h.t (prior o L y e) y' = keptAt h.t e y' := congrArg (_ + ·) (before_uses hx hr e)
theorem kept_of {y : F.Spot} {v : (F.kind y.sort).V} (hv : e y = v - tot h.t (·.2 y)) : keptAt h.t e y = v := by
  rw [keptAt, hv, add_sub_cancel]
include T

theorem gate_eq (ok : F.nonce.gates.Layered) (hx : o.Has .nonces a) (i) :
    gateBits h.t e a i = F.nonce.gates.wires () fun v => gateBits h.t e a i (.inl v) :=
  wires_of ok () _ fun y => (kept_of ((T.2.1 _ (.inl ⟨_, _, role_gate hx⟩)).trans (truth_gate h x e hx))).trans
    (Quad.value_congr (ok y).2.2 () fun
      | .inl none, _ | .inl (some _), _ => rfl
      | .inr y', h' => keptAt_prior (y := .gate a i y) (y' := .gate a i y') hx h')
theorem toss_eq (ok : F.kit.toss.Layered) (hx : o.Has .kits a) : tossBits h.t e a = F.kit.toss.wires () fun b => tot h.t (·.1.coin a b) :=
  wires_of ok () _ fun y => (kept_of ((T.2.1 _ (.inl ⟨_, _, role_toss hx⟩)).trans (truth_toss h x e hx))).trans
    (Quad.value_congr (ok y).2.2 () fun
      | .inl _, _ => rfl
      | .inr y', h' => keptAt_prior (y := .toss a y) (y' := .toss a y') hx h')
theorem add_eq (ok : F.kit.toss.Layered) (ok' : F.kit.add.Layered) (hx : o.Has .kits a) : addBits h.t e a = F.kit.add.wires (e (.difference a))
    (Sum.elim (fun b => parity (tot h.t (·.1.beta a b))) (F.kit.coinBits fun b => tot h.t (·.1.coin a b))) := by
  refine (wires_of ok' (e (.difference a)) _ fun y => ?_).trans (congrArg _ (funext fun | .inl _ => rfl | .inr b => ?_))
  · refine (kept_of ((T.2.1 _ (.inl ⟨_, _, role_add hx⟩)).trans (truth_add h x e hx))).trans ?_
    have := (ok' y).1
    rw [show prior o L (.add a y) e (.difference a) = e (.difference a) from
      before_uses (x := .difference a) hx (by simp only [Order.round]; omega) e]
    refine Quad.value_congr (ok' y).2.2 _ fun
      | .inl (.inl _), _ => rfl
      | .inl (.inr b), _ => congrArg ((F.kit.coinBit b).value ()) (funext fun
        | .inl _ => rfl
        | .inr y' => keptAt_prior (y := .add a y) (y' := .toss a y') hx (by have := (ok y').2.1; simp only [Order.round]; omega))
      | .inr y', h' => keptAt_prior (y := .add a y) (y' := .add a y') hx (Nat.add_lt_add_left h' _)
  · exact congrArg ((F.kit.coinBit b).value ()) (toss_eq T ok hx)
theorem input_eq (pre : ∀ t a g d, F.dealer o.crew t a g d ∈ F.preparers o.crew) (hC : C = ∅) {c : F.Column} (hx : o.New c.1 (F.home c.2.1)) (i) :
    inputBit o h.t e c i = spell (larger (part h.t (o.dealer c) (·.1.xi c))) i := by
  rw [inputBit, (T.2.2.1 _ (pre _ _ _ _) (by simp [hC])).2 _ _ (role_input hx), truth_inputAt h x e hx, add_sub_cancel]
theorem make_eq (pre : ∀ t a g d, F.dealer o.crew t a g d ∈ F.preparers o.crew) (hC : C = ∅) (ok : F.core.make.Layered) {g} (hx : o.New a (F.home g)) :
    makeBits o h.t e a g = F.core.make.wires () fun y => spell (larger (part h.t (o.dealer (a, g, y.1)) (·.1.xi (a, g, y.1)))) y.2 := by
  refine (wires_of ok () _ fun y => ?_).trans (congrArg _ (funext fun y => input_eq T pre hC (c := (a, g, y.1)) hx y.2))
  refine (kept_of ((T.2.1 _ (.inl ⟨_, _, role_make hx⟩)).trans (truth_make h x e hx))).trans (Quad.value_congr (ok y).2.2 () fun
    | .inl v, _ => congrArg (_ + ·) (before_uses (x := .input (a, g, v.1) v.2) hx (by have := (ok y).1; show 1 < 1 + _; omega) e)
    | .inr y', h' => keptAt_prior (y := .make a g y) (y' := .make a g y') hx (Nat.add_lt_add_left h' _))
theorem carry_eq (ok : F.core.make.Layered) (ok' : F.core.carry.Layered) (home : ∀ i, p.slot i = F.home (F.e.seat i).1)
    (hx : o.Has .attempts a) (i) :
    carryBits o h.t e h.car a i = F.core.carry.wires (reply a e i) fun v => carryBits o h.t e h.car a i (.inl v) := by
  refine wires_of ok' _ _ fun y => ?_
  refine (kept_of ((T.2.1 _ (.inl ⟨_, _, role_carry hx⟩)).trans (truth_carry h x e (fun c => (T.1.1 .bit c).1) hx))).trans ?_
  have := (ok' y).1
  have s : o.sends ≤ o.ready := le_max_right _ _
  have s' (new : o.New a (p.slot i)) : F.core.make.depth + 1 ≤ o.ready := le_max_of_le_left (if_pos ⟨_, _, new⟩).ge
  rw [show reply a (prior o L (.carry a i y) e) i = reply a e i from
    congrArg (fun d : Vec 6 Fq => (d i).val) (before_uses (x := .terms a) hx (by simp only [Order.round]; omega) e)]
  refine Quad.value_congr (ok' y).2.2 _ fun
    | .inl (.inr _), _ => rfl
    | .inr y', h' => keptAt_prior (y := .carry a i y) (y' := .carry a i y') hx (Nat.add_lt_add_left h' _)
    | .inl (.inl n), _ => if_ctx_congr Iff.rfl (fun new => congrArg _ (funext fun
      | .inl v => congrArg (_ + ·) (before_uses (x := .input (a, _, v.1) v.2) (home i ▸ new :) (by have := s' new; simp only [Order.round]; omega) e)
      | .inr y' => keptAt_prior (y := .carry a i y) (y' := .make a _ y') (home i ▸ new :)
        (by have := (ok y').2.1; have := s' new; simp only [Order.round]; omega))) fun _ => rfl

/-- The nonce, modulo `2^17`. -/
theorem nonce_eq (ok : F.nonce.gates.Layered) (hx : o.Has .nonces a) (i) :
    nonceValue h.t e a i = (F.nonce.value fun v => gateBits h.t e a i (.inl v) : ℤ) := by
  have sq (b) : e (.square a i b) = square (tot h.t (·.1.roots a i b)) :=
    (T.2.1 _ (.inr ⟨_, _, _, role_square hx⟩)).trans (truth_square x e T.1 hx)
  have sg : e (.sign a i) = square (tot h.t (·.1.sign a i)) := (T.2.1 _ (.inr ⟨_, _, _, role_sign hx⟩)).trans (truth_sign x e T.1 hx)
  have lf (b) : e (.lifted a i b) = (F.nonce.out b).value () (gateBits h.t e a i) + parity (tot h.t (·.1.roots a i b)) := by
    refine ((T.2.1 _ (.inr ⟨_, _, _, role_lifted hx⟩)).trans (truth_lifted h x e hx)).trans (congrArg (· + _) (congrArg _ (funext fun
      | .inl none | .inl (some _) => rfl
      | .inr y => keptAt_prior (y := .lifted a i b) (y' := .gate a i y) hx (by have := (ok y).2.1; simp only [Order.round]; omega))))
  have bit {n : ℕ} (u v : Bit) : ((ZMod.val (n := 2) (u + v) : ZMod (2 ^ (n + 1))) +
      (1 - 2 * (ZMod.val (n := 2) (u + v) : ZMod (2 ^ (n + 1)))) * (v.val : ℕ)) = (u.val : ℕ) := by
    have two : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases two u with rfl | rfl <;> rcases two v with rfl | rfl <;>
      simp [show ZMod.val (n := 2) (1 + 1) = 0 from rfl, show ZMod.val (n := 2) 1 = 1 from rfl] <;> ring
  rw [nonceValue, sg, lifted_true]
  simp only [sq, lf, lifted_true, bit, weighed_bits]
  rw [NonceCircuit.value, ← gate_eq T ok hx]
  push_cast; rfl
theorem cover_eq (ok : F.nonce.gates.Layered) (hx : o.Has .nonces a) (c) :
    e (.cover a c) = twisted (nonceValue h.t e a) (keyAt h (F.nonceSlot a)) c - tot h.t (·.1.r a c) := by
  refine ((T.2.1 _ (.inr ⟨_, _, _, role_cover hx⟩)).trans (truth_cover x e T.1 hx)).trans (congrArg (twisted · _ c - _) (funext fun i => ?_))
  have b (y) (hy : Uses o y) (hr : o.round y < F.nonce.gates.depth + 2) : prior o L (.cover a c) e y = e y := before_uses hy hr e
  simp only [nonceValue, b (.lifted a i _) hx (Nat.lt_succ_self _), b (.square a i _) hx (show 1 < _ by omega),
    b (.sign a i) hx (show 1 < _ by omega)]
theorem difference_eq (hx : o.Has .kits a) : e (.difference a) =
    (tot h.t fun y => (down (y.1.mask a) : ZMod (2 ^ 41))) - (number fun b => parity (tot h.t (·.1.beta a b)) : ℕ) := by
  have sq (b) : e (.root a b) = square (tot h.t (·.1.beta a b)) := (T.2.1 _ (.inr ⟨_, _, _, role_root hx⟩)).trans (truth_root x e T.1 hx)
  refine ((T.2.1 _ (.inr ⟨_, _, _, role_difference hx⟩)).trans (truth_difference x e T.1 hx)).trans ?_
  simp only [Circuits.difference, sq, lifted_true, weighed_bits]

end MoulinCores.Run.Honest.Point
