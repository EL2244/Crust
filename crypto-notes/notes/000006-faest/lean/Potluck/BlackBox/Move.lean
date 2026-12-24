import Potluck.BlackBox.Final
import Potluck.BlackBox.Exhaust
/-! The black-box theorem for an abstract context. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig play epsIv)
variable {C : Ctx} {α : Type} {N : Nat} [NeZero N] {A : C.PreForger} {q : Tag → Nat} {qs qp : Nat}

omit [NeZero N] in
theorem play_random (hA : C.PreBounded A q qs qp) (hN : qs + qp ≤ N) (strong pk t) (ht : isRandom t = true) :
    (play C (Fin N) strong A pk).AtMost (SignerQ.isRO t) (q t + if t = .H20 then N + 1 else if t = .H23 then 1 else 0) :=
  (Single.play_ro hA strong pk t).mono (by
    cases t <;> simp [isRandom, Single.Count.costPlay, Single.Count.costVerify, Ctx.costRec, Ctx.tg] at ht ⊢ <;> omega)

private theorem four (w e t c : Prop) : ind w ≤ ind (w ∧ ¬ (e ∨ t) ∧ ¬ c) + ind e + ind t + ind c :=
  Rat.le_trans (ind_mono (q := (((w ∧ ¬ (e ∨ t) ∧ ¬ c) ∨ e) ∨ t) ∨ c) (by grind)) <|
    Rat.le_trans (ind_or_le _ _) <| Rat.add_le_add_right.2 <| Rat.le_trans (ind_or_le _ _) <| Rat.add_le_add_right.2 (ind_or_le _ _)

theorem split_le (hA : C.PreBounded A q qs qp) (hN : qs + qp ≤ N) (H₀ strong k pk) (v : Fin N → Seeds C) :
    ex (pooled H₀ strong A k pk v) (fun r => ind (Wins k r.1)) ≤
      (avg fun u => ex (pooled H₀ strong A k pk v) fun r => ind (Good k pk (fun j => presigOf H₀ k pk (v j)) u r))
      + ex (pooled H₀ strong A k pk v) (fun r => ind (Early (fun j => (presigOf H₀ k pk (v j)).a) r.2.2))
      + (N * (q .H20 + q .H23 + q .H3 + q .H7 + N + 2) : Nat) * unit C
      + ((q .H20 + (N + 1)) * (q .H20 + (N + 1)) : Nat) * unit C := by
  have h1 : ex (pooled H₀ strong A k pk v) _ ≤ _ := collides_le H₀ _ (n := q .H20 + (N + 1))
    (play_random hA hN strong pk .H20 rfl) (Single.play_fin hA strong pk)
  have c t ht : All _ (pooled H₀ strong A k pk v) := pool_asks (play_random hA hN strong pk t ht) _ _ _
  have h2 := ((c .H20 rfl).and (c .H23 rfl)).and ((c .H3 rfl).and (c .H7 rfl))
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 h1)
  clear h1 c
  generalize pooled H₀ strong A k pk v = p at h2
  unfold ex
  rw [← wp_avg_comm, ← wp_const p [] (_ * unit C), ← wp_add, ← wp_add, ← wp_add]
  refine wp_mono_on (h2.simulate _ _) fun r hr => ?_
  have h3 := Rat.le_trans (touch_le (k := k) (pk := pk) r.1.2.2) (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2
    (Nat.mul_le_mul_left N (m := q .H20 + q .H23 + q .H3 + q .H7 + N + 2) (by simp at hr; unfold randomAsks; omega))) unit_nonneg)
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 (Rat.add_le_add_left.2 h3))
  have := le_avg fun u : Fin N → C.Mu × C.Mu => four (Wins k r.1.1) (Early (fun j => (presigOf H₀ k pk (v j)).a) r.1.2.2)
    (Touch (Hidden k pk u) r.1.2.2) (Collides r.1.2.2)
  simpa only [avg_add, avg_const, Good] using this

theorem good_le (hP : Ctx.ParamsOK C.P) (H₀ strong det k pk) :
    (avg fun v : Fin N → Seeds C => avg fun u => ex (pooled H₀ strong A k pk v) fun r =>
      ind (Good k pk (fun j => presigOf H₀ k pk (v j)) u r)) ≤ ex (moved N H₀ strong det A k pk) ind + (N * N : Nat) * unit C := by
  have b (f : (Fin N → Seeds C) → (Fin N → C.Mu × C.Mu) → Rat) :
      (avg fun v => avg fun u => f v u) = avg fun w : Vector (Dummy C) N => f (w[·].2) (w[·].1) :=
    ((avg_bij (fun w : Vector (Dummy C) N => ((fun j : Fin N => w[j].2), fun j : Fin N => w[j].1))
      (fun a b e => Vector.ext fun i hi => Prod.ext (congrFun (Prod.mk.inj e).2 ⟨i, hi⟩) (congrFun (Prod.mk.inj e).1 ⟨i, hi⟩))
      (fun x => ⟨Vector.ofFn fun j => (x.2 j, x.1 j), by simp⟩) fun x => f x.1 x.2).trans (avg_prod _)).symm
  rw [b]
  simp only [ex, moved, wp_bind, wp_pure, pooled]
  refine draw_le (k := k) (pk := pk) hP det N (fun _ => wp_le _ _ fun _ => ind_le_one _) (fun _ => wp_nonneg _ _ fun _ => ind_nonneg _)
    fun w d hd => ?_
  simp only [hd.1, true_and]
  refine swap (Hid := Hidden k pk (w[·].1)) H₀ (fun j ctr => ⟨j, .h23 _ _ _ rfl⟩) (fun _ h => h.2.1) _ _ _ _
    ⟨id, fun x hx => (lookup_eq_none_iff'.2 fun a ha => ?_).symm, fun x hx _ => ⟨rfl, lookup_eq_none_iff'.2 fun a ha => (hd.2 _ ha).1 hx⟩⟩
  obtain ⟨y, hy, h⟩ := (hd.2 _ ha).2
  obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem (Vector.mem_toList_iff.1 hy)
  exact hx rfl ⟨⟨j, hj⟩, h⟩

theorem numbers {a b c d s n : Nat} (h : s ≤ n) :
    s * (d + s) + n * (a + b + c + d + n + 2) + (a + (n + 1)) * (a + (n + 1)) + n * n + 1 ≤ 4 * (a + b + c + d + n + 1) ^ 2 := by
  generalize hQ : a + b + c + d + n = Q
  have h1 : s * (d + s) ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
  have h2 : n * (Q + 2) ≤ Q * (Q + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (a + (n + 1)) * (a + (n + 1)) ≤ (Q + 1) * (Q + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : n * n ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.pow_two]
  have e : (Q + 1) * (Q + 1) = Q * Q + 2 * Q + 1 := by simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [Nat.mul_add Q] at h2
  omega

private theorem sum {a w i g e t c p m n r x u z : Rat} (_ : a ≤ w + i) (_ : w ≤ g + e + t + c) (_ : e ≤ p) (_ : g ≤ m + n)
    (_ : m ≤ r + x) (_ : x ≤ u) (_ : i + t + c + n + (1 : Nat) * u ≤ z) : a ≤ r + p + z := by grind

theorem move_abstract (hC : C.OK) (hx : (2 ^ (14 * C.P.lam + 64) : Nat) * (1 - C.padm) ^ 2 ^ 32 ≤ 1)
    (hA : C.PreBounded A q qs qp) (hN : qs + qp ≤ N) (H₀ strong det) :
    probMixed H₀ (C.preGame strong A) ≤ probMixed H₀ (rmaGame C strong det N (forger C N strong A))
      + probMixed H₀ (predGame C N (predictor C N strong A)) + epsMove C q N := by
  obtain ⟨F, x, m, x1, x2⟩ := exhaust hx
  clear hx
  rw [preGame_eq, rmaGame_eq, predGame_eq, probMixed_keyGen, probMixed_keyGen, probMixed_keyGen,
    ← expect_const (C.keyGen (S := Sig.empty)) (epsMove C q N), ← expect_add, ← expect_add]
  refine expect_mono_on Ctx.keyGen_valid fun ⟨k, pk⟩ hk => ?_
  dsimp only at hk ⊢
  have h2 := avg_mono (split_le hA hN H₀ strong k pk)
  rw [avg_add, avg_add, avg_add, avg_const, avg_const] at h2
  have h5 := (mean_ex (moved N H₀ strong det A k pk) ind).le
    ((mean_mixed H₀ (rmaBody strong det (forger C N strong A) k pk) fun b => ind (b = true)).add m) fun H => by
      refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (x2 H))
      by_cases g : Grindable H
      · rw [ind_false (not_not_intro g), Rat.add_zero]; exact moved_le hC hk g ..
      · rw [ind_true g]
        exact Rat.le_trans (expect_le _ fun _ => by rw [Rat.zero_add]; exact ind_le_one _)
          (Rat.add_le_add_right.2 (expect_nonneg _ fun _ => ind_nonneg _))
  have h6 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2
    (numbers (a := q .H20) (b := q .H23) (c := q .H3) (d := q .H7) (show qs ≤ N by omega))) (unit_nonneg (C := C))
  have e : ((qs * (q .H7 + qs) : Nat) : Rat) * unit C = epsIv C q qs := by simp [epsIv, div_unit]
  simp only [Rat.natCast_add, Rat.add_mul, e] at h6
  rw [epsMove, div_unit]
  exact sum (start hC hA hN H₀ strong k pk) h2 (early_le hA hN H₀ strong k pk) (good_le hC.params H₀ strong det k pk) h5 x1 h6

end Faest.BlackBox
