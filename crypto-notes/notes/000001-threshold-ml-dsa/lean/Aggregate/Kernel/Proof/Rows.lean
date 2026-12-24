import Aggregate.Kernel.Proof.RowsClaims
import Aggregate.Kernel.Proof.RowsHit
import Aggregate.Kernel.Proof.RowsTwin

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fields Aggregate.Iop.Placement Aggregate.Iop.Fidelity.Tie

theorem same_of_tot {a b : List (ℕ × Q)} (z : Q) (h : ∀ y, tot emb a y = tot emb b y) :
    same z a b = true :=
  List.all_eq_true.2 fun t _ => decide_eq_true (emb_injective (by
    rw [map_sumAt emb emb_add, map_sumAt emb emb_add, h]))

theorem grpGo_rows {D : Dat} {mul : ℕ → ℕ → ℕ} {R k r : ℕ} {l : List (Lc Q × Lc Q)}
    {c : Lc Q} (h : grpGo D mul R k (16 * r) l c = true) : l.length ≤ k ∧ ∀ i < k,
      rowFits D mul R 1 (16 * (r + i)) (l.getD i ([], [])).1 = true ∧
      rowFits D mul R 5 (16 * (r + i)) (l.getD i ([], [])).2 = true ∧
      rowFits D mul R 9 (16 * (r + i)) (if i = 0 then c else []) = true := by
  induction k generalizing r l c with
  | zero => rw [List.isEmpty_iff.1 h]; simp
  | succ k ih =>
    simp only [grpGo, lit_at, Bool.cond_eq_ite, Nat.add_eq, Bool.if_false_right, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    obtain ⟨hl, hr⟩ := ih (r := r + 1) h3
    refine ⟨by rw [List.length_tail] at hl; omega, fun i hi => ?_⟩
    cases i with
    | zero => cases l <;> exact ⟨h0, h1, h2⟩
    | succ i =>
      have := hr i (by omega)
      rw [show r + 1 + i = r + (i + 1) by omega, ite_self] at this
      cases l <;> simpa using this

theorem rows_sound : RowsStmt := by
  intro D mul L s hm hok ha hs hp
  rw [chkK_eq] at hs
  simp only [Dat.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk, hd⟩, h0⟩, w⟩, u⟩, a⟩, mr⟩, mg⟩, ml⟩, su⟩, sa⟩, sl⟩, sn⟩, s0⟩, top⟩ := hok
  simp only [Dat.agrees, Bool.and_eq_true, decide_eq_true_eq] at ha
  have hr : Room D := ⟨w, u, a, sl, sn, s0, top⟩
  have st : ∀ (j : Fin 4) (R r g sh : ℕ) (l : Lc Q), R < 2 ^ D.ly.mi → r < 32 → sh ≤ 240 →
      256 * g + sh = 16 * (64 * j + r) → rowFits D mul R g sh l = true →
      stands valQ D.ly D.cert (table valQ L (D.ly.mi + 5)) j (32 * R + r) l = true := by
    intro j R r g sh l hR h32 hs' hg hf
    obtain ⟨b, e⟩ := fits_sum mul hr hs' hf
    rw [hg] at e
    simp only [stands, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun t ht => ?_, same_of_tot _ fun y => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
      exact b x hx
    · rw [← e, ← mats_eq emb emb_mul valQ (fun _ => emb_of4 _ _ _ _) L _ j (by rw [pow_add]; omega),
        mats_hits hm h0 (hd ▸ hk) ha.2 j (hd ▸ hR) h32]
  have a31 : ∀ n : ℕ, n &&& 31 = n % 32 := fun n => Nat.and_two_pow_sub_one_eq_mod n 5
  have a15 : ∀ n : ℕ, n &&& 15 = n % 16 := fun n => Nat.and_two_pow_sub_one_eq_mod n 4
  have cut : ∀ x, x < 2 ^ (D.ly.mi + 5) → x / 2 ^ 5 < 2 ^ D.ly.mi ∧ 32 * (x / 2 ^ 5) + x % 32 = x :=
    fun x hx => by rw [pow_add] at hx; omega
  have hn : s.nand ≤ D.and.size := by
    by_contra h
    have := hs.and D.and.size (by omega)
    simp [Dat.chk, andT, lit_at, Nat.ble_eq_true_of_le (le_refl D.and.size)] at this
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha.1.1, ha.1.2⟩, hs.bad⟩, hp⟩, fun r h => ?_⟩, fun g h => ?_⟩, fun r h => ?_⟩,
    fun x h => ?_⟩, hn.trans sa⟩, sl⟩, hs.ands⟩, fun n h => ?_⟩
  · have t := hs.plain r h
    simp only [Dat.chk, plainT, lit_at, Bool.cond_eq_ite, Nat.ble_eq, Nat.land_eq, Nat.shiftRight_eq,
      Nat.shiftRight_eq_div_pow, Nat.mul_eq, a31] at t
    have hx := (at_le D.row r.1).trans_lt mr
    obtain ⟨c1, c2⟩ := cut _ hx
    simp only [plainOk, Dat.cert, getD_array, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    split_ifs at t with t0 t1 t2
    have q0 := st 0 _ (D.row.at r.1 % 32) _ _ _ c1 (by omega) (by omega) (by simp) t1
    have q1 := st 1 _ (D.row.at r.1 % 32) _ _ _ c1 (by omega) (by omega) (by simp; omega) t2
    have q2 := st 2 _ (D.row.at r.1 % 32) _ _ _ c1 (by omega) (by omega) (by simp; omega) t
    rw [c2] at q0 q1 q2
    refine ⟨⟨⟨⟨hx, ?_⟩, q0⟩, q1⟩, q2⟩
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega
  · obtain ⟨hl, t⟩ := grpGo_rows (r := 0) (hs.grp g h)
    have hx := (at_le D.group g.1).trans_lt mg
    simp only [groupOk, Dat.cert, getD_array, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨hl, hx⟩, fun i hi => ?_⟩
    rw [show i + 16 + 32 * D.group.at g.1 = 32 * D.group.at g.1 + (16 + i) by omega]
    exact ⟨⟨st 0 _ _ _ _ _ hx (by omega) (by omega) (by simp; omega) (t i hi).1,
      st 1 _ _ _ _ _ hx (by omega) (by omega) (by simp; omega) (t i hi).2.1⟩,
      st 2 _ _ _ _ _ hx (by omega) (by omega) (by simp; omega) (t i hi).2.2⟩
  · have t := hs.lin r h
    simp only [Dat.chk, linT, lit_at, Nat.land_eq, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow,
      Nat.mul_eq, Nat.add_eq, a15, Nat.and_one_is_mod] at t
    have hx := (at_le D.lin r.1).trans_lt ml
    obtain ⟨c1, c2⟩ := cut _ hx
    have q := st 3 _ (D.lin.at r.1 % 32) _ _ _ c1 (by omega) (by omega)
      (by show _ = 16 * (64 * 3 + _); omega) t
    rw [c2] at q
    simp only [linOk, Dat.cert, getD_array, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hx, q⟩
  · have t := hs.unit x h
    simp only [Dat.chk, unitT, unitB, lit_at, Bool.cond_eq_ite, Nat.ble_eq,
      Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow] at t
    simp only [unitOk, Dat.cert, getD_array, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs at t with t0 t1
    exact ⟨⟨by omega, t1⟩, by simpa using t⟩
  · have t := hs.and n (List.mem_range.1 h)
    simp only [Dat.chk, andT, andAt, lit_at, Bool.cond_eq_ite, Nat.ble_eq,
      Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.add_eq] at t
    simp only [andOk, Dat.cert, getD_array, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs at t with t0 t1
    exact ⟨t1, by simpa using t⟩

end Aggregate.Iop.Fidelity.Kernel
