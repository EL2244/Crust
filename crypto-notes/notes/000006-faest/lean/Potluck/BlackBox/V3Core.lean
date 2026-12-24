import Potluck.BlackBox.V3Early
import Potluck.BlackBox.V3Gather
/-! From game G₁ to the routed game, for each of the `M` intervals. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single (SignerQ SignerSig play epsIv)
variable {C : Ctx} {N : Nat} {A : C.PreForger} {q : Tag → Nat} {H₀ : Hash C.P.M} {k : C.Key} {pk : PK C.P} {g : Rat}

abbrev Out (C : Ctx) (N : Nat) := Single.Outcome C × Nat × Log C N

def Fine (P : Fin N → C.Presig) (l : Log C N) : Prop := Apart P ∧ Ok P l ∧ ¬ Collides l

theorem ex_le_one {m α} (p : Prog (RO m) α) (W : α → Prop) : ex p (fun r => ind (W r)) ≤ 1 := wp_le _ _ fun _ => ind_le_one _
theorem ex_nonneg {m α} (p : Prog (RO m) α) (W : α → Prop) : 0 ≤ ex p fun r => ind (W r) := wp_nonneg _ _ fun _ => ind_nonneg _

private theorem three {a b c d : Prop} (h : a → ¬ c → ¬ d → b) : ind a ≤ ind b + (ind c + ind d) :=
  Rat.le_trans (ind_mono (q := b ∨ c ∨ d) (by grind)) (Rat.le_trans (ind_or_le _ _) (add_le Rat.le_refl (ind_or_le _ _)))

variable [NeZero N]

noncomputable def directWin (H₀ : Hash C.P.M) (A : C.PreForger) (pk : PK C.P) (W : Out C N → Prop) (P : Fin N → C.Presig) : Rat :=
  ex ((play C (Fin N) true A pk).simulate (direct H₀ P) (0, [])) fun r => ind (Fine P r.2.2 ∧ W r)

theorem to_direct (hA : C.PreBounded A q N 0) (hg : ∀ st, avg (fun x => ind (stem C (presigOf H₀ k pk x) = st)) ≤ g) (W : Out C N → Prop) :
    (avg fun v : Fin N → Seeds C => ex (pooled H₀ true A k pk v) fun r => ind (W r ∧ ¬ Collides r.2.2)) ≤
      (avg fun v : Fin N → Seeds C => directWin H₀ A pk W fun j => presigOf H₀ k pk (v j)) + (N * (q .H23 + N) : Nat) * g + epsFail C := by
  refine assume_found (pt := fun i => point C (presigOf H₀ k pk i.2.2).pub.ch2 (presigOf H₀ k pk i.2.2).a i.2.1)
    (fun _ _ _ e => (point_inj e).2.2.2) (Mean.avg fun _ => mean_ex _ _) ((Mean.avg fun _ => mean_ex _ _).add (.const _))
    (fun _ => avg_le fun _ => expect_le _ fun _ => ind_le_one _)
    (fun _ => Rat.add_nonneg (avg_nonneg fun _ => expect_nonneg _ fun _ => ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg (g_nonneg hg)))
    fun H found => ?_
  simp only [val_pooled]
  generalize presigOf H₀ k pk = Pf at hg found
  let F (x : Seeds C) (mu : C.Mu) := ((Pf x).a, (ev H (short C (point C (Pf x).pub.ch2 (Pf x).a mu))).map fun y => mask C mu (bare (Pf x) y))
  have e x mu : finAt (merge H₀ H) (Pf x) mu mu = F x mu := by
    obtain ⟨y, hy⟩ := found (0, mu, x)
    dsimp only [F] at hy ⊢
    rw [finAt, challenge_merge, Ctx.challenge, grind'_eq, (short_some hy fun _ => rfl).1, hy]
  have s := soon_le (N := N) hg (merge H₀ H) F (q .H23 + 1) (prompt_play hA true pk) 0 N _ [] id (Single.play_pre hA true pk)
    (play_random hA (Nat.le_refl N) true pk .H23 rfl) (by omega) (by simp [asks]) fun _ _ _ => rfl
  simp only [Soon, ind_false not_false, avg_zero, Rat.zero_add, id] at s
  have n : N * (q .H23 + N) = N * (q .H23 + 1) + N * (N - 1) := by
    have := NeZero.ne N; rw [← Nat.mul_add]; congr 1; omega
  rw [n, Rat.natCast_add, Rat.add_mul]
  refine Rat.le_trans ?_ (add_le Rat.le_refl (add_le s (apart_le hg)))
  rw [← avg_add, ← avg_add]
  refine avg_mono fun v => ?_
  simp only [realPure, e]
  rw [val, fix_short H₀ H _ _ (fun _ _ => rfl) fun _ _ _ _ => rfl]
  dsimp only [F]
  generalize (fun (j : Fin N) (mu : C.Mu) => ((Pf (v j)).a, (ev H (short C (point C (Pf (v j)).pub.ch2 (Pf (v j)).a mu))).map
    fun y => mask C mu (bare (Pf (v j)) y))) = fin
  refine Rat.le_trans (expect_mono_on ((play_inv (fun _ _ _ => rfl) true A pk).and (pool_next (Single.play_pre hA true pk) _ _ _))
    fun r h => three (b := Fine (fun j => Pf (v j)) r.2.2 ∧ W r) (c := Soon (fun j => Pf (v j)) r.2.2) (d := ¬ Apart fun j => Pf (v j))
      fun w a b => ⟨⟨Classical.not_not.1 b, ⟨a, h.1.2.1 h.2⟩, w.2⟩, w.1⟩) ?_
  rw [expect_add, expect_add, expect_const]
  exact Rat.le_refl

def rhoPoint (H₀ : Hash C.P.M) (k : C.Key) (pk : PK C.P) (rho : C.Key) : Query := ⟨.H3, C.zH3 pk.x k (ev H₀ (C.label pk)) rho⟩

def poolOf (Pf : Seeds C → C.Presig) (L : List (Seeds C)) (j : Fin N) : C.Presig := Pf (L.getD j (0, 0))

def after (e w : Nat) (H₀ : Hash C.P.M) (A : C.PreForger) (pk : PK C.P) (W : Out C N → Prop) (P : Fin N → C.Presig) : Prog C.O Prop :=
  ((play C (Fin N) true A pk).simulate (routed e w H₀ P) (0, [])).bind fun r => .pure (Fine P r.2.2 ∧ W r)

/-- Game G₂. -/
def mid (e w : Nat) (H₀ : Hash C.P.M) (A : C.PreForger) (k : C.Key) (pk : PK C.P) (W : Out C N → Prop) : Prog C.O Prop :=
  (gather (rhoPoint H₀ k pk) (fun x => stem C (presigOf H₀ k pk x)) (2 * N) N []).bind fun o =>
    o.elim (.pure False) fun L => after e w H₀ A pk W (poolOf (presigOf H₀ k pk) L)

theorem to_mid (hP : Ctx.ParamsOK C.P) (hN : N ≤ 2 ^ 63) (e w) (W : Out C N → Prop) :
    (avg fun v : Fin N → Seeds C => directWin H₀ A pk W fun j => presigOf H₀ k pk (v j)) ≤ ex (mid e w H₀ A k pk W) ind
      + (N * N : Nat) * unit C * avg fun v : Fin N → Seeds C => directWin H₀ A pk W fun j => presigOf H₀ k pk (v j) := by
  rw [ex, mid, wp_bind]
  generalize presigOf H₀ k pk = Pf
  have zero {P : Fin N → C.Presig} (n : ¬ Apart P) : directWin H₀ A pk W P = 0 := by
    simp only [directWin, ex, Fine, n, false_and, ind_false not_false, wp_const]
  let G (L : List (Seeds C)) : Rat := if (L.map fun x => stem C (Pf x)).Nodup then directWin H₀ A pk W (poolOf Pf L) else 0
  have eq : (avg fun v : Fin N → Seeds C => directWin H₀ A pk W fun j => Pf (v j)) = avg fun v : Vector (Seeds C) N => G ([] ++ v.toList) := by
    rw [← Reg.vecToFun]
    refine avg_congr fun v => ?_
    dsimp only [G, List.nil_append]; split
    · congr 1; funext j; simp [poolOf]
    · next n =>
      refine zero fun ap => n (List.pairwise_iff_getElem.2 fun i j hi hj lt x => ?_)
      simp only [List.length_map, Vector.length_toList] at hi hj
      have := ap ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using x)
      simp at this; omega
  have G0 L : 0 ≤ G L := by dsimp only [G]; split; exact ex_nonneg _ _; exact Rat.le_refl
  rw [eq]
  refine Rat.le_trans (gather_le hP (pt := rhoPoint H₀ k pk) (fun _ _ e => (Ctx.zH3_inj (Query.mk.inj e).2).2.2)
    (st := fun x => stem C (Pf x)) (G := G) N G0 (fun _ n => ite_eq_right n) ?_ ?_ (2 * N) N [] [] [] (by simp) fun _ h => absurd h List.not_mem_nil)
    (add_le Rat.le_refl (Rat.mul_le_mul_of_nonneg_right (repeats_le hP (NeZero.ne N) hN) (avg_nonneg fun _ => G0 _)))
  · exact fun _ => wp_nonneg _ _ fun _ => ind_nonneg _
  intro L d hd
  dsimp only [G]; split
  case isFalse => exact wp_nonneg _ _ fun _ => ind_nonneg _
  by_cases ap : Apart (N := N) (poolOf Pf L)
  case neg => rw [zero ap]; exact wp_nonneg _ _ fun _ => ind_nonneg _
  simp only [Option.elim, after, wp_bind, wp_pure, directWin, ex]
  exact reroute ap H₀ (W := fun r : Out C N => Fine (poolOf Pf L) r.2.2 ∧ W r) (fun _ h => h.1.2.1) _ (0, []) [] d
    ⟨⟨id, List.nodup_nil⟩, fun _ h => h.elim (absurd · List.not_mem_nil) (fun h => Bool.noConfusion h.1), fun _ _ => rfl,
      fun x hx => .inl (have ⟨_, h⟩ := hd x hx; ⟨_, _, _, _, h⟩)⟩

/-- The v3 signer finds a counter below `2^31`. -/
def Found (e : Nat) (H₀ : Hash C.P.M) (pk : PK C.P) (H : Hash C.P.M) : Prop :=
  ∀ i : Start C, ∃ x, ev H (short C (low e (stem C (presigOf (withLabel C H₀ i.2.1) i.1 pk i.2.2)))) = some x

theorem low_inj (e st a b) (h : low e st a = low e st b) : a = b := by
  have := half_ge e; have := a.isLt; have := b.isLt
  exact BitVec.eq_of_toNat_eq (wide_inj (by omega) (by omega) h).2

private theorem total {a b c t s f m z d u i x y : Rat} (_ : a ≤ b + c) (_ : b ≤ m * t + s + f) (h : t ≤ z + f + d * t) (m0 : 0 ≤ m)
    (d0 : 0 ≤ d) (t1 : m * t ≤ 1) (_ : (m + 1) * f ≤ u) (_ : i + x + c + d + (1 : Nat) * u ≤ y) (_ : 0 ≤ x) : a + i ≤ m * z + (s + y) := by
  have := Rat.mul_le_mul_of_nonneg_left h m0
  have := Rat.mul_le_mul_of_nonneg_left t1 d0
  grind

theorem core (hP : Ctx.ParamsOK C.P) (hN : N ≤ 2 ^ 63) (hA : C.PreBounded A q N 0)
    (hg : ∀ st, avg (fun x => ind (stem C (presigOf H₀ k pk x) = st)) ≤ g) {m} (hx : ((m + 1 : Nat) + 1) * epsFail C ≤ unit C)
    (e) (W : Out C N → Prop) (win : Out C N → Fin (m + 1)) (Z : Fin (m + 1) → Prog C.O Bool)
    (hZ : ∀ (w : Fin (m + 1)) H, Found e H₀ pk H → val H (mid e w H₀ A k pk fun r => W r ∧ w = win r) ind ≤ val (merge H₀ H) (Z w) yes) :
    (avg fun v : Fin N → Seeds C => ex (pooled H₀ true A k pk v) fun r => ind (W r)) + epsIv C q N ≤
      (m + 1 : Nat) * (avg fun w => ex (mixed H₀ (Z w)) yes) + ((N * (q .H23 + N) : Nat) * g + epsMove C q N) := by
  have h1 := avg_mono fun v : Fin N → Seeds C => show ex (pooled H₀ true A k pk v) (fun r => ind (W r)) ≤
      ex (pooled H₀ true A k pk v) (fun r => ind (W r ∧ ¬ Collides r.2.2)) + ((q .H20 + (N + 1)) * (q .H20 + (N + 1)) : Nat) * unit C by
    have c : ex (pooled H₀ true A k pk v) _ ≤ _ := collides_le H₀ _ (n := q .H20 + (N + 1))
      (play_random hA (Nat.le_refl N) true pk .H20 rfl) (Single.play_fin hA true pk)
    refine Rat.le_trans ?_ (add_le Rat.le_refl c)
    unfold ex; rw [← wp_add]
    exact wp_mono _ _ fun r => Rat.le_trans (ind_mono fun w => (Classical.em _).symm.imp_left (And.intro w)) (ind_or_le _ _)
  rw [avg_add, avg_const] at h1
  have h2 := to_direct hA hg W
  have t1 : (avg fun v : Fin N → Seeds C => directWin H₀ A pk W fun j => presigOf H₀ k pk (v j)) ≤ 1 := avg_le fun _ => ex_le_one _ _
  have part (P : Fin N → C.Presig) : directWin H₀ A pk W P = (m + 1 : Nat) * avg fun w => directWin H₀ A pk (fun r => W r ∧ w = win r) P := by
    unfold directWin ex
    rw [← wp_avg_comm, ← wp_mul_left]; congr 1; funext r
    simp only [← and_assoc, ind_and _ (_ = _)]
    rw [avg_mul_left, avg_ind_eq, card_fin, Rat.div_def, Rat.one_mul, Rat.mul_comm, Rat.mul_assoc,
      Rat.inv_mul_cancel _ (fun h => Nat.succ_ne_zero m (Rat.natCast_eq_zero_iff.1 h)), Rat.mul_one]
  rw [avg_congr fun v : Fin N → Seeds C => part fun j => presigOf H₀ k pk (v j), avg_mul_left, avg_comm] at h2 t1
  have h3 := avg_mono fun w : Fin (m + 1) => Rat.le_trans (to_mid (H₀ := H₀) (A := A) (k := k) (pk := pk) hP hN e w fun r => W r ∧ w = win r)
    (add_le (assume_found (fun _ => low_inj _ _) (mean_ex _ _) (mean_mixed H₀ (Z w) yes) (fun _ => expect_le _ fun _ => ind_le_one _)
      (fun _ => expect_nonneg _ fun _ => ind_nonneg _) (hZ w)) Rat.le_refl)
  rw [avg_add, avg_add, avg_const, avg_mul_left] at h3
  have h6 := cast_le (numbers (a := q .H20) (b := q .H23) (c := q .H3) (d := q .H7) (Nat.le_refl N)) (unit_nonneg (C := C))
  have iv : ((N * (q .H7 + N) : Nat) : Rat) * unit C = epsIv C q N := by simp [epsIv, div_unit]
  simp only [Rat.natCast_add, Rat.add_mul, iv] at h6
  rw [epsMove, div_unit]
  exact total h1 h2 h3 Rat.natCast_nonneg (Rat.mul_nonneg Rat.natCast_nonneg unit_nonneg) t1 hx h6 (Rat.mul_nonneg Rat.natCast_nonneg unit_nonneg)

end Faest.BlackBox.V3
