import Honest.PRet
/-! The coordinator opens the true values. -/
namespace E2E.Hon.P
open Lean.Grind MM Fields Classical E2E.PP
open MM.Index (rank cdiv)
open MM.Packed (outPoly Layout)
open MM.Packed.Lay
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Par} {A : Mat} {ω : Om} {key : Id → Vec} {sd : Side} (H : Hyp R sd)
include H
omit H in
theorem map_take (j : Id) (r : Nat) : ((tr R A ω key sd j).take r).map (·.com) = (cs R A ω key sd).take r := by
  rw [List.map_take, ((lens R A ω key sd).2.2 j).2]
omit H in
theorem tr_len (j : Id) {r : Nat} (hr : r ≤ 17) : ((tr R A ω key sd j).take r).length = r := by
  rw [List.length_take, ((lens R A ω key sd).2.2 j).1]; omega
omit H in
theorem mask_take (c : List Common) {r j : Nat} (h1 : 1 ≤ r) :
    R.task.maskNo (R.live (c.take r)) (r + 2) j = R.task.maskNo (R.live c) (r + 2) j := by
  by_cases c6 : r + 2 = 6
  · rw [live_take R c (by omega)]
  · simp only [Index.Task.maskNo, c6, false_and, if_false]
/-- What place i gives in round r + 2. -/
theorem give_at {r j : Nat} (h1 : 1 ≤ r) (h9 : r ≤ 9) (hj : j < R.task.cnt (r + 2)) {i : Id} (hi : i ∈ R.places) :
    ((hs R A ω key sd).getD r .nil i).give.p.getD j 0 = R.opening (r + 2) j (atS R ω (st R A ω key sd) i) -
      R.zAt (vw ω i) i (R.task.maskNo (R.live (cs R A ω key sd)) (r + 2) j) := by
  have l := tr_len (R := R) (A := A) (ω := ω) (key := key) (sd := sd) i (r := r) (by omega)
  rw [msg_at H (by omega), if_pos hi, send_give, l, if_neg (by omega), if_pos h9]
  unfold Par.gives
  simp only [l]
  rw [Snd.tab_getD _ _ hj, map_take, mask_take _ h1, (openSpec H.ok H.pk).take _ _ _ _ _ h1 hj, atS_eq H]
theorem opened_true {n j g : Nat} (h3 : 3 ≤ n) (h11 : n ≤ 11) (hj : j < R.task.cnt n) (hg : g < R.kap) :
    op R A ω key sd n j g = R.opening n j (fun m => aS R A ω key sd m g) - tgt R ω (R.task.maskNo (R.live (cs R A ω key sd)) n j) g := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  have O := openSpec H.ok H.pk
  have ex : ∀ m, ∃ G : FP → FP, m < nS R.task → IsPoly (R.task.fb + 1) G ∧
      (∀ i ∈ R.places, atS R ω (st R A ω key sd) i m = G (ptP i)) ∧ ∀ h, h < R.kap → aS R A ω key sd m h = G (slP h) := fun m => by
    by_cases c : m < nS R.task
    · obtain ⟨G, hG⟩ := consS (A := A) (ω := ω) (key := key) H (Nat.lt_add_right 12 c); exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => 0, fun x => absurd x c⟩
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice ex
  obtain ⟨Z, z1, z2, z3⟩ := mask (A := A) (ω := ω) (key := key) H
    (μ := R.task.maskNo (R.live (cs R A ω key sd)) (r + 2) j) (R.task.maskNo_lt (live_ok R _).1 hj)
  have fb := fb_eq H.ok H.pk
  have p1 : IsPoly R.places.length fun x => R.opening (r + 2) j (G · x) - Z x :=
    ((O.poly _ _ _ G hj fun m hm => (hG m hm).1).mono (by omega)).sub z1
  have e : ∀ i ∈ R.places, ((hs R A ω key sd).getD r .nil i).give.p.getD j 0 =
      (fun x => R.opening (r + 2) j (G · x) - Z x) (ptP i) := fun i hi => by
    rw [give_at H (by omega) (by omega) hj hi, ← z2 i hi, O.congr _ _ _ (G · (ptP i)) hj fun m hm => (hG m hm).2.1 i hi]
  have s : R.opening (r + 2) j (fun m => aS R A ω key sd m g) = R.opening (r + 2) j (G · (slP g)) :=
    O.congr _ _ _ _ hj fun m hm => (hG m hm).2.2 g hg
  have i1 := interp_poly (sepP H.ok H.pk).party p1 (Nat.le_refl _) (slP g)
  show interp ptP R.places (fun i => ((hs R A ω key sd).getD (r + 2 - 2) .nil i).give.p.getD j 0) (slP g) + off R (hs R A ω key sd) _ g = _
  rw [Nat.add_sub_cancel, interp_congr e, i1, s, z3 g hg]
  generalize R.opening (r + 2) j (G · (slP g)) = a
  generalize tgt R ω _ g = b
  generalize off R _ _ g = c
  grind
theorem word_true {j g : Nat} (hj : j < 248 * R.task.G) (hg : g < R.kap) : R.opened (cs R A ω key sd) j g = op R A ω key sd 11 j g := by
  have lt : R.kap * j + g < 248 * R.task.G * R.kap := by
    have := Nat.mul_le_mul_left R.kap (show j + 1 ≤ 248 * R.task.G from hj)
    rw [Nat.mul_comm _ R.kap]; rw [Nat.mul_add, Nat.mul_one] at this; omega
  have k0 : 0 < R.kap := by omega
  have w : ((cs R A ω key sd).getD 9 .nil).word = .vals (tab (248 * R.task.G * R.kap) fun x => op R A ω key sd 11 (x / R.kap) (x % R.kap)) := by
    rw [com_at R A ω key sd (r := 9) (by omega)]
    simp only [com, (last_take R A ω key sd (r := 9) (by omega)).1]
    rw [if_neg (fun x => x H.pk), if_neg (by omega), if_neg (by omega), if_pos trivial,
      opened_take R _ _ (r := 9) (n := 11) (by omega) (by omega)]
  unfold Par.opened
  rw [w]
  show (tab _ _).getD _ 0 = _
  rw [Snd.tab_getD _ _ lt, Nat.mul_add_div k0, Nat.div_eq_of_lt hg, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
omit H in
theorem addPad_getD {F : Type} [Field F] (s : Lab → Id → Id → Nat → F) (l G i) {n k : Nat} (g : Nat → F) (hk : k < n) :
    (addPad s l G i (tab n g)).getD k 0 = g k + padAt s l G i k := by
  simp [addPad, tab, List.getD_eq_getElem?_getD, hk]
omit H in
theorem pad_vw (l : Lab) (G : List Id) (i : Id) (n : Nat) :
    padAt (vw ω i).s.p l G i n = pad Fin.val G (fun a b => sP ω l a b n) i := by
  unfold padAt pad
  refine lsum_congr fun j _ => ?_
  simp [vw_p]
/-- What a dealer adds to the Sum of round 7. -/
theorem sum_at {t : Nat} (ht : t < 648 * R.task.K) {i : Id} (hi : i ∈ R.places) :
    ((hs R A ω key sd).getD 5 .nil i).sum.p.getD t 0 = if i ∈ R.D then lag ptP R.D i 0 *
      ((R.lay (cs R A ω key sd)).C.uval t (fun n _ => atW R ω (st R A ω key sd) i n) 0 - atW R ω (st R A ω key sd) i (oU R.task + t)) +
        pad Fin.val R.D (fun a b => sP ω (.show 7) a b t) i else 0 := by
  have l := tr_len (R := R) (A := A) (ω := ω) (key := key) (sd := sd) i (r := 5) (by omega)
  rw [msg_at H (by omega), if_pos hi, send_sum, l]
  by_cases d : i ∈ R.D
  · rw [if_pos (.inl ⟨rfl, d⟩), if_pos d]
    unfold terms grp
    simp only [if_true]
    rw [addPad_getD _ _ _ _ _ ht, pad_vw, map_take, uval_take R _ (by omega), onW_take R _ _ _ (Nat.le_refl 5), atW_eq H]
    unfold Par.wt
    rw [if_pos d]
  · rw [if_neg (fun x => by rcases x with x | x | x; exact d x.2; omega; omega), if_neg d]; rfl
theorem uSum_true {t : Nat} (ht : t < 648 * R.task.K) :
    Val.uV (layG R (cs R A ω key sd)) (bW R A ω key sd) t = bW R A ω key sd (oU R.task + t) + Par.uSum (cs R A ω key sd) t := by
  have O := openSpec H.ok H.pk
  have ex : ∀ m, ∃ G : FP → FP, m < nW R.task → IsPoly (R.f + 1) G ∧
      (∀ i ∈ R.S, atW R ω (st R A ω key sd) i m = G (ptP i)) ∧ G 0 = bW R A ω key sd m := fun m => by
    by_cases c : m < nW R.task
    · obtain ⟨G, hG⟩ := consW (A := A) (ω := ω) (key := key) H (Nat.lt_add_right 12 c); exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => 0, fun x => absurd x c⟩
  obtain ⟨G, hG⟩ := Classical.axiomOfChoice ex
  have pl := Val.places R.task
  have lt : oU R.task + t < nW R.task := by omega
  have DS : R.D ⊆ R.S := D_subS H.pk
  have Dn : R.D.Nodup := by
    rw [D_eq H.ok H.pk]; exact ((pl_nodup H.ok H.pk).sublist (List.sublist_append_left _ _)).sublist (List.take_sublist _ _)
  have Dl : R.f + R.f + 1 ≤ R.D.length := by
    have := H.ok.S_len
    rw [D_eq H.ok H.pk, List.length_take]; omega
  have Dd : Distinct ptP R.D := (sepP H.ok H.pk).party.subset Dn fun i hi => S_sub (DS hi)
  have p1 : IsPoly (R.f + R.f + 1) fun y => (R.lay (cs R A ω key sd)).C.uval t (fun n _ => G n y) 0 - G (oU R.task + t) y :=
    (O.upoly _ _ _ G fun m hm => (hG m hm).1).sub ((hG _ lt).1.mono (by omega))
  have i1 := interp_poly Dd p1 Dl 0
  have u : Par.uSum (cs R A ω key sd) t = lsum R.places fun i => ((hs R A ω key sd).getD 5 .nil i).sum.p.getD t 0 := by
    unfold Par.uSum
    rw [com_at R A ω key sd (r := 5) (by omega)]
    simp only [com, (last_take R A ω key sd (r := 5) (by omega)).1, (last_take R A ω key sd (r := 5) (by omega)).2, sumV, Par.sumLen]
    rw [if_neg (not_reshare H.pk), if_pos H.pk]
    simp only [if_true]
    exact Snd.tab_getD _ _ ht
  have v : Val.uV (layG R (cs R A ω key sd)) (bW R A ω key sd) t = (R.lay (cs R A ω key sd)).C.uval t (fun n _ => G n 0) 0 :=
    O.ucongr (cs R A ω key sd) t _ _ fun m hm => (hG m hm).2.2.symm
  rw [u, lsum_congr fun i hi => sum_at H ht hi,
    lsum_subset (pl_nodup H.ok H.pk) Dn (fun i hi => S_sub (DS hi)) fun i _ d => if_neg d,
    lsum_congr fun i d => if_pos d, lsum_add, pad_sum,
    lsum_congr (g := fun i => lag ptP R.D i 0 * ((R.lay (cs R A ω key sd)).C.uval t (fun n _ => G n (ptP i)) 0 - G (oU R.task + t) (ptP i)))
      fun i d => by rw [O.ucongr _ t _ (G · (ptP i)) fun m hm => (hG m hm).2.1 i (DS d), (hG _ lt).2.1 i (DS d)], v, ← (hG _ lt).2.2]
  unfold interp at i1
  rw [i1]
  generalize (R.lay (cs R A ω key sd)).C.uval t (fun n _ => G n 0) 0 = a
  grind
end E2E.Hon.P
