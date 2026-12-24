import MoulinUnaided.Proof.Box.WitMoreBall
import MoulinUnaided.Proof.EngineWitness.PathForm
import MoulinUnaided.Proof.EngineWitness.PathPlan
import MoulinUnaided.Proof.EngineWitness.PathSign
open Common
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Box.Wit MoulinUnaided.Box.More
open Shared.Games
open Common (fixed)
variable {G : Setup}

def Near (N : ℕ) (x : Fq) : Prop := ∃ n : ℤ, |n| ≤ N ∧ x = n
theorem Near.add {N M x y} (h : Near N x) (h' : Near M y) : Near (N + M) (x + y) :=
  let ⟨n, a, b⟩ := h; let ⟨m, c, d⟩ := h'
  ⟨n + m, (abs_add_le _ _).trans (by push_cast; omega), by rw [b, d, Int.cast_add]⟩
theorem Sgn.near {x} (h : Sgn x) : Near 1 x := h.elim (fun e => ⟨1, by simp, by simp [e]⟩) fun e => ⟨-1, by simp, by simp [e]⟩
theorem near_sum {ι : Type} (s : Finset ι) {f : ι → Fq} (h : ∀ i, Near 1 (f i)) : Near #s (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih => rw [sum_insert ha, card_insert_of_notMem ha, add_comm (#s)]; exact (h a).add ih
theorem near_hint {x} (h : Near 258 x) : useHint false x = 0 := by
  obtain ⟨n, a, rfl⟩ := h
  have := (by decide +kernel : ∀ i : Fin 517, useHint false (((i.val : ℤ) - 258 : ℤ) : Fq) = 0) ⟨(n + 258).toNat, by
    have := abs_le.1 a; omega⟩
  rwa [show (((n + 258).toNat : ℕ) : ℤ) - 258 = n by have := abs_le.1 a; omega] at this
theorem near_size {x} (h : Near 3 x) : x.valMinAbs.natAbs ≤ 3 := by
  obtain ⟨n, a, rfl⟩ := h
  have := abs_le.1 a
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  all_goals decide +kernel
theorem near49 (i) : Near 1 (scale c49 (modq key1.1) i) ∧ (i.divNat ≠ 0 → scale c49 (modq key1.1) i = 0) := by
  simp only [scale, show modq key1.1 = fun i => (key1.1 i : Fq) from rfl, ring_one]
  refine ⟨?_, fun e => if_neg e⟩
  split_ifs
  · exact ⟨_, by unfold c49; split_ifs <;> simp, rfl⟩
  · exact ⟨0, by simp, by simp⟩
theorem signed49 {O : Table} {key : StoredShare} {m tie W} {z : Vec 5 Fp} (hA : O (.a key.rho) = ones) (hH : ∀ j,
      O (.h (take 48 (O (.h (points (G.cls key.home).row ones (O.mu (key.pk ones) m) 0 j))))) = ball49) (hT : key.T = fun _ => 1) (hw : wTilde (G.cls key.home).row ones tie W = 0)
    (hz : (fun i => ((z i).val : Fq)) + modq (residue (G.cls key.home).row (nonce tie) 0).1 = scale c49 (modq key1.1)) :
    Signed (G := G) O key m tie W z ∧ ∃ p, O.pick (G.cls key.home).row ones (O.mu (key.pk ones) m) 0 = some p ∧ p.c = c49 := by
  have pk : (O.pick (G.cls key.home).row ones (O.mu (key.pk ones) m) 0).map (·.c) = some c49 := by
    simp [Table.pick, hH, ball_c49, first, List.finRange_succ, filter49]
  obtain ⟨p, hp⟩ : ∃ p, O.pick (G.cls key.home).row ones (O.mu (key.pk ones) m) 0 = some p :=
    Option.isSome_iff_exists.1 (Option.isSome_map.symm.trans (by rw [pk]; rfl))
  have pc : p.c = c49 := Option.some.inj ((congrArg _ hp).symm.trans pk)
  refine ⟨?_, p, hp, pc⟩
  have mv (k) : bucket (moved ones 0 k) = 0 := by
    rw [moved, enc_sgn (w := rot _ (column ones 0)) (rot_one _), enc_sgn (w := rot _ (column ones 1)) (rot_one _)]
    exact funext fun _ => by rw [bucket]; simp only [add_zero, Pi.zero_apply]; decide +kernel
  obtain ⟨ct, ball⟩ : p.ct = take 48 (O (.h (O.mu (key.pk ones) m ++ w1Encode 0))) ∧
      O (.h (take 48 (O (.h (O.mu (key.pk ones) m ++ w1Encode 0))))) = ball49 := by
    obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    have := hH j
    rw [points, mv] at this
    exact ⟨by dsimp only; rw [points, mv], this⟩
  obtain ⟨a, ε, h1, e1⟩ := rot_unit (p.k.val : ZMod 512) 0
  obtain ⟨b, ε', h2, e2⟩ := rot_unit (p.k.val / 512 : ℕ) 1
  have sh : shiftOf p.k = Pi.single (finProdFinEquiv (0, a)) ε + Pi.single (finProdFinEquiv (1, b)) ε' := by rw [← e1, ← e2]; rfl
  have t1 : (fun i => (((key.pk ones).t1 i).val * 2 ^ 13 : Fq)) = 0 := funext fun i => by
    rw [StoredShare.pk, hT]; dsimp only; rw [show high (fun _ => 1) i = 0 by rw [high_form]; decide +kernel]; simp
  have hb (c) : useHint false ((ones.app (scale c49 (modq key1.1) + shiftOf p.k) - scale c49 0 : Vec 6 Fq) c) = 0 := by
    have one : Near 256 (ones.app (scale c49 (modq key1.1)) c) := by
      rw [Mat.app, sum_eq_single (f := fun j => ringMul (ones c.divNat j) (scale c49 (modq key1.1)) j c.modNat) 0
        (fun j _ ne => (sum_eq_zero fun e _ => by
        rw [(near49 _).2 (by rwa [show (finProdFinEquiv (j, e)).divNat = j from
          congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, e))]), mul_zero] :
          ringMul (ones c.divNat j) (scale c49 (modq key1.1)) j c.modNat = 0)) (fun h => absurd (mem_univ _) h), ringMul]
      refine (card_fin 256 ▸ near_sum univ fun e => ?_ :)
      obtain ⟨n, l, q⟩ := (near49 (finProdFinEquiv (0, e))).1
      rw [q]
      split_ifs
      exacts [⟨n, l, one_mul _⟩, ⟨-n, by rwa [abs_neg], by simp [ones]⟩]
    rw [show scale c49 (0 : Vec 6 Fq) = 0 from funext fun _ => by simp [scale, ringMul], sub_zero, sh, app_add, app_add,
      Pi.add_apply, Pi.add_apply]
    exact near_hint (one.add ((ones_unit 0 a h1 c).near.add (ones_unit 1 b h2 c).near))
  refine ⟨_, p, by rw [hA]; exact fixed_digest .., by rw [hA, hw, fixed_steer, hp], ?_⟩
  rw [hA, hw, add_right_comm, hz, pc, t1, mv]
  simp only [hb, Pi.zero_apply, ne_eq, not_true, decide_false, Bool.false_eq_true, filter_false, card_empty, Nat.zero_le, true_and]
  simp only [verify, recompute, fixed_bind, fixed_digest, fixed_hash, fixed_pure, PMF.pure_bind, ct, ball, ball_c49, t1, hb]
  refine congrArg _ (eq_true ⟨lt_of_le_of_lt (Finset.sup_le (a := 3) fun (i : Fin (5 * 256)) _ => ?_) (by norm_num), by
    rw [show (key.pk ones).A = ones from rfl, funext hb]; rfl⟩)
  have s (n : Fin (5 * 256)) {e : Fq} (h : Sgn e) : Near 1 (Pi.single (M := fun _ => Fq) n e i) := by
    rw [Pi.single_apply]; split_ifs; exacts [h.near, ⟨0, by simp, by simp⟩]
  show ((scale c49 (modq key1.1) + shiftOf p.k) i : Fq).valMinAbs.natAbs ≤ 3
  rw [sh, Pi.add_apply, Pi.add_apply]
  exact near_size ((near49 i).1.add ((s _ h1).add (s _ h2)))
theorem lone_nonce {a b : Party G} {y : Party G → Attempt Fp} {tie row m gn mw n} (S : SharedTry {a, b} y tie row m 0 gn 0 mw n) (ne : a ≠ b)
    (lone : ∀ i, (y b).test.mask (.inl i) = 0) : nonce (y b).test.mask = 0 ∧ nonce (y a).test.mask = -nonce tie ∧ residue row 0 0 = 0 := by
  refine ⟨by simp [nonce, lone, intts, intt, poly, Prod.ext_iff, funext_iff], ?_, by simp [residue, Prod.ext_iff, funext_iff]⟩
  have e := S.gate.mask
  rw [sum_pair ne] at e
  have mk0 (i) : (y a).test.mask (.inl i) = -tie (.inl i) := by
    have := congrFun e (.inl i)
    rw [Pi.add_apply, lone, add_zero, Pi.sub_apply] at this
    rw [this]
    rcases i with i | i
    · rw [gateOn_low]; simp [modP, ntts, ntt, poly]
    · rw [gateOn_high]; simp [modP, ntts, ntt, poly]
  simp [nonce, mk0, intts, intt, poly, Prod.ext_iff, funext_iff]
theorem accepts_at49 (c : Class) : Accepts c.row ((logRatio c.row 0 key1 c49 : ℤ) + (coin True).gn + (0 : Fp)) 0 := by
  have : (coin True).gn = 2 ^ 41 := by simp only [coin, true_and]; decide +kernel
  rw [tilt49, this]
  cases c <;> simp only [Accepts, Admitted, Class.row] <;> decide +kernel
end Moulin.Proof.Wit
