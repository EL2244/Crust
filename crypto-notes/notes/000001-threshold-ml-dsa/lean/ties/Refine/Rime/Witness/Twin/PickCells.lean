import Refine.Rime.Witness.Twin.PickBall
/-! # The candidates after the offset -/
namespace RimeTwin.Pick
open Common Finset Function Fips204.Twin ShortLived.Packed
open Fips204 (integerToBytes real)
open Rime (turn nearest Cells phases)

theorem turnN_eq (a e : ℕ) (p : Fin (6 * 256)) : turn (rests (2 ^ 16) 6 16 a) e p = (turnN a e p : ℕ) := by
  have i : (finProdFinEquiv (p.divNat, p.modNat - .ofNat 256 e)).val = p.val - p.val % 256 + (p.val % 256 + 256 - e % 256) % 256 := by
    rw [finProdFinEquiv_apply_val]
    simp only [Fin.val_sub, Fin.coe_modNat, Fin.coe_divNat, Fin.val_ofNat]
    omega
  have b : (decide (p.modNat.val < e % 256) != decide (256 ≤ e)) = (Nat.blt (p.val % 256) (e % 256) != Nat.ble 256 e) := by
    rw [Fin.coe_modNat]; congr 1 <;> exact Bool.eq_iff_iff.2 (by simp)
  simp only [turn, turnN, now_eq, rests, i, b, Bool.cond_eq_ite, Nat.sub_eq, show Nat.mod p.val 256 = p.val % 256 from rfl]
  split_ifs
  · rw [Nat.cast_sub (show _ ≤ 65536 from (dig_below 16 ..).le), show ((65536 : ℕ) : ZMod (2 ^ 16)) = 0 from ZMod.natCast_self _, zero_sub]
  · rfl
theorem placeN_eq (w a0 a1 : ℕ) (κ : Fin 4096) (p : Fin (6 * 256)) :
    ((phasesOf w a0 a1).a κ p + (phasesOf w a0 a1).b κ p + 2048).val = placeN w a0 a1 κ p := by
  simp only [Rime.Phases.a, Rime.Phases.b, phasesOf, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, turnN_eq]
  rw [rests, show (2048 : ZMod (2 ^ 16)) = ((2048 : ℕ) : ZMod (2 ^ 16)) from rfl, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast]
  rfl

/-! ## The places nearest to an edge -/
/-- The distances from the middles of the buckets. -/
def offOf (V : ℕ) : Vec 6 ℤ := fun p => 8 * ((dig 16 V p % 4096 : ℕ) - 2048)
theorem head_least {α : Type} {r : α → ℕ} {L : List α} {a : α} (s : L.Pairwise fun x y => r x ≤ r y) (m : a ∈ L)
    (h : ∀ x ∈ L, x = a ∨ r a < r x) : ∃ t, L = a :: t := by
  obtain _ | ⟨x, t⟩ := L
  · cases m
  rcases h x List.mem_cons_self with rfl | l
  · exact ⟨t, rfl⟩
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨t, rfl⟩
    · exact absurd ((List.pairwise_cons.1 s).1 a m) (not_le.2 l)
theorem nearN_spec {V : ℕ} {a b c : Fin (6 * 256)} (h : nearN V a b c = true) : nearest (offOf V) = [a, b, c] := by
  have le (p p' : Fin (6 * 256)) : (16384 - |offOf V p| < 16384 - |offOf V p'| ∨ 16384 - |offOf V p| = 16384 - |offOf V p'| ∧ p ≤ p') ↔
      rankN V p ≤ rankN V p' := by
    have := p.isLt; have := p'.isLt
    simp only [offOf, rankN, now_eq, Bool.cond_eq_ite, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Fin.le_def, abs_eq_max_neg,
      show ∀ x y, Nat.mod x y = x % y from fun _ _ => rfl]
    split_ifs <;> omega
  simp only [nearN, now_eq, Bool.and_eq_true, Bool.or_eq_true, allN_iff, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨ab, bc⟩, all⟩ := h
  replace all (p : Fin (6 * 256)) : p = a ∨ p = b ∨ p = c ∨ rankN V c < rankN V p := by
    have := all p p.isLt; simp only [Fin.ext_iff]; omega
  simp only [nearest, le]
  have s := List.pairwise_mergeSort (le := fun p p' : Fin (6 * 256) => decide (rankN V p ≤ rankN V p'))
    (fun _ _ _ x y => decide_eq_true ((of_decide_eq_true x).trans (of_decide_eq_true y))) (fun _ _ => by simpa using le_total _ _)
    (List.finRange _)
  have q := List.mergeSort_perm (List.finRange (6 * 256)) fun p p' => decide (rankN V p ≤ rankN V p')
  have n := q.nodup_iff.2 (List.nodup_finRange _)
  have m (p) := q.mem_iff.2 (List.mem_finRange p)
  generalize List.mergeSort _ _ = L at s n m
  replace s : L.Pairwise fun x y : Fin (6 * 256) => rankN V x ≤ rankN V y := s.imp of_decide_eq_true
  have ne {x y : Fin (6 * 256)} (l : rankN V x < rankN V y) : y ≠ x := fun e => by subst e; exact lt_irrefl _ l
  obtain ⟨L, rfl⟩ := head_least s (m a) fun x _ => by rcases all x with e | rfl | rfl | e <;> omega
  have na (x) (hx : x ∈ L) : x ≠ a := fun e => (List.nodup_cons.1 n).1 (e ▸ hx)
  obtain ⟨L, rfl⟩ := head_least s.of_cons ((List.mem_cons.1 (m b)).resolve_left (ne ab)) fun x hx => by
    have := na x hx; rcases all x with e | rfl | rfl | e <;> omega
  have nb (x) (hx : x ∈ L) : x ≠ b := fun e => (List.nodup_cons.1 n.of_cons).1 (e ▸ hx)
  obtain ⟨L, rfl⟩ := head_least s.of_cons.of_cons
    ((List.mem_cons.1 ((List.mem_cons.1 (m c)).resolve_left (ne (ab.trans bc)))).resolve_left (ne bc)) fun x hx => by
    have := na x (List.mem_cons_of_mem _ hx); have := nb x hx; rcases all x with e | rfl | rfl | e <;> omega
  rfl

/-! ## The eight candidates -/
/-- The bits of m name the place p among a, b and c. -/
def Hit (m a b c p : ℕ) : Prop := m.testBit 0 ∧ p = a ∨ m.testBit 1 ∧ p = b ∨ m.testBit 2 ∧ p = c
instance (m a b c p) : Decidable (Hit m a b c p) := by unfold Hit; infer_instance
theorem flip_eq (a b c p : Fin (6 * 256)) (off : Vec 6 ℤ) (m : Fin 8) :
    Rime.flip [a, b, c] off m p = if Hit m a b c p then (if 0 ≤ off p then 1 else -1) else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [Hit, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false, ← Fin.ext_iff, eq_comm (a := p), ← Option.some.injEq _ p]
  rfl
theorem dig_moved {w : ℕ} {g : ℕ → ℕ} (hg : ∀ p, g p < 2 ^ w) (N m a b c p : ℕ) :
    dig w (moved w N m a b c g) p = if Hit m a b c p then g p else dig w N p := by
  have one (x : Bool) (N j) : dig w (cond x (put w N j (g j)) N) p = if x = true ∧ p = j then g p else dig w N p := by
    cases x
    · simp
    · rw [cond_true, dig_put (hg _)]; split_ifs <;> simp_all
  rw [moved, now_eq, now_eq, one, one, one]
  split_ifs <;> first | rfl | (unfold Hit at *; tauto)
/-- The candidates for the offset κ, the shifted phases V and the places a, b and c. -/
def candidatesOf (κ : Fin 4096) (V : ℕ) (a b c : Fin (6 * 256)) : Cells :=
  ⟨κ, fun m p => (dig 16 V p / 4096 : ℕ) + Rime.flip [a, b, c] (offOf V) m p, fun m p => offOf V p - 32768 * Rime.flip [a, b, c] (offOf V) m p⟩
theorem cells_eq {A W w a0 a1 hid} {κ : Fin 4096} {a b c : Fin (6 * 256)} (hP : phases A W = phasesOf w a0 a1)
    (hκ : (phasesOf w a0 a1).best hid = κ) (h : nearN (mk 16 (placeN w a0 a1 κ) 1536) a b c = true) :
    Rime.cells A hid W = candidatesOf κ (mk 16 (placeN w a0 a1 κ) 1536) a b c := by
  have v (p : Fin (6 * 256)) := (placeN_eq w a0 a1 κ p).trans
    (dig_made (w := 16) (n := 1536) (f := placeN w a0 a1 κ) (fun _ _ => Nat.mod_lt _ (by decide)) p.isLt).symm
  rw [candidatesOf, ← nearN_spec h]
  generalize mk 16 _ 1536 = V at v
  simp only [Rime.cells, hP, hκ, Fin.getElem_fin, Vector.getElem_ofFn, v]
  rfl
theorem high_eq (κ V) (a b c : Fin (6 * 256)) (m : Fin 8) : (candidatesOf κ V a b c).w1 m =
    rests 16 6 4 (moved 4 (mk 4 (fun p => Nat.div (dig 16 V p) 4096) 1536) m a b c fun p => overN (dig 16 V p)) := funext fun p => by
  rw [rests, dig_moved (g := fun p => overN (dig 16 V p)) fun _ => Nat.mod_lt _ (by decide), dig_made (fun i _ => by
    have := dig_below 16 V i; show dig 16 V i / 4096 < _; omega) p.isLt]
  simp only [candidatesOf, flip_eq, overN, Bool.cond_eq_ite, Nat.ble_eq]
  by_cases h : Hit m a b c p
  swap; · rw [if_neg h, if_neg h, Int.cast_zero, add_zero]; rfl
  rw [if_pos h, if_pos h, ZMod.natCast_mod, Nat.cast_add]
  by_cases c : 2048 ≤ dig 16 V p % 4096
  · rw [if_pos c, if_pos (by rw [offOf]; omega)]; rfl
  · rw [if_neg c, if_neg (by rw [offOf]; omega)]; rfl
theorem off_eq (κ V) (a b c p : Fin (6 * 256)) (m : Fin 8) :
    (dig 16 (moved 16 (mk 16 (fun p => offN 16384 (dig 16 V p)) 1536) m a b c fun p => offN 49152 (dig 16 V p)) p : ℤ) % 65536 =
      ((candidatesOf κ V a b c).o m p + 32768) % 65536 := by
  rw [dig_moved (g := fun p => offN 49152 (dig 16 V p)) fun _ => Nat.mod_lt _ (by decide),
    dig_made (f := fun p => offN 16384 (dig 16 V p)) (fun i _ => Nat.mod_lt _ (by decide)) p.isLt]
  simp only [candidatesOf, flip_eq, offOf, offN, Nat.add_eq, Nat.mul_eq, show ∀ x y, Nat.mod x y = x % y from fun _ _ => rfl]
  split_ifs <;> omega
theorem encode_rests (H : ℕ) : w1Encode (rests 16 6 4 H) = integerToBytes H 768 := by
  rewrite [w1Encode_form]
  refine (Fips204.Pack.eq_bitPack _ (fun i => H / 2 ^ (4 * i) % 2 ^ 4) (fun i => ?_) _ (by simp [integerToBytes]) ?_).symm
  · rw [rests, ZMod.val_cast_of_lt (dig_below 4 ..), dig_eq]
  · rw [integerToBytes, Fips204.number_digits, Fips204.joined_digits, Fips204.Pack.pow256]
end RimeTwin.Pick
