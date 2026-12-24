import Model.AM.KDefs
set_option linter.unusedSectionVars false
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

structure LSame (R : Par) (c0 : List Common) (D : Val → FP) (Q : Val → Fq) : Prop where
  coins : ∀ e, e ≤ 2 → R.layout.elt e (fun _ => 0) = R.layout.elt e D
  x : (chkOf R c0).x (fun _ => 0) = (chkOf R c0).x D
  y : (chkOf R c0).y (fun _ => 0) = (chkOf R c0).y D
  z : (chkOf R c0).z (fun _ => 0) = (chkOf R c0).z D
  cw : (chkOf R c0).cw (fun _ => 0) = (chkOf R c0).cw D
  co : (chkOf R c0).co (fun _ => 0) = (chkOf R c0).co D
  coinq : ∀ k, Q (.inl k) = 0
  comb : combQ R c0 Q = combQ R c0 fun _ => 0

variable {R : Par} [Plain R] {c0 : List Common} (D0 : Nat → FP) (g : Nat → EP) (bo : EP)

theorem lay_eq : R.layout.M1 = 972 ∧ R.layout.M2 = R.M2 ∧ R.layout.ex0 = 2 * 972 + 1 ∧ R.layout.ey0 = 2 * 972 + 2 ∧
    R.layout.eblind = 2 * 972 + 2 * R.M2 + 3 ∧ ∀ ε, R.layout.m2 ε = 2 * 972 + 3 + (ε - 1) := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem elt_ext {e : Nat} (he : e ≤ 2 * 972 + 2 * R.M2 + 3) : R.layout.elt e (ext R D0 g bo) = g e := by
  refine (XP.ofCoords_congr fun k hk => ?_).trans (XP.ofCoords_coord _)
  have hk : k < 12 := dimP ▸ hk
  show ext R D0 g bo (.inl (R.nsm + 12 * min e _ + k % 12)) = _
  rw [Nat.min_eq_left he, Nat.mod_eq_of_lt hk]
  simp only [ext, show ¬ R.nsm + 12 * e + k < R.nsm by omega, if_false, show (R.nsm + 12 * e + k - R.nsm) / 12 = e by omega,
    show (R.nsm + 12 * e + k - R.nsm) % 12 = k by omega]
theorem low_ext (g' : Nat → EP) (bo' : EP) {v : Val} (hv : LowP R v) : ext R D0 g bo v = ext R D0 g' bo' v := by
  cases v with
  | inl n => have : n < R.nsm := hv; simp only [ext, this, if_true]
  | inr n => have : n < R.nP := hv; simp only [ext, this, if_true]
theorem elt_zero (e : Nat) : R.layout.elt e (fun _ => (0 : FP)) = 0 := XP.ofCoords_zero

section
variable (G : Prg R c0)
include G
theorem xv_ext : (chkOf R c0).L.xv (chkOf R c0).lg (chkOf R c0).γ (ext R D0 g bo) =
      (chkOf R c0).L.xv (chkOf R c0).lg (chkOf R c0).γ (ext R D0 (fun _ => 0) 0) ∧
    (chkOf R c0).L.yv (chkOf R c0).lg (ext R D0 g bo) = (chkOf R c0).L.yv (chkOf R c0).lg (ext R D0 (fun _ => 0) 0) :=
  (chkOf R c0).xv_congr fun _ _ _ hn => low_ext D0 g bo _ _ (G.log_low hn)
theorem x_ext : (chkOf R c0).x (ext R D0 g bo) =
    (chkOf R c0).x (ext R D0 (fun _ => 0) 0) + R.layout.lam0 (chkOf R c0).γ'' * g R.layout.ex0 := by
  have l := lay_eq (R := R)
  have e1 : (chkOf R c0).L.elt (chkOf R c0).L.ex0 (ext R D0 g bo) = g R.layout.ex0 := elt_ext D0 g bo (by show R.layout.ex0 ≤ _; omega)
  have e2 : (chkOf R c0).L.elt (chkOf R c0).L.ex0 (ext R D0 (fun _ => 0) 0) = 0 := elt_ext D0 _ 0 (by show R.layout.ex0 ≤ _; omega)
  unfold Chk.x Layout.X2
  rw [Layout.fold2_split, Layout.fold2_split (r := (chkOf R c0).L.elt _ (ext R D0 (fun _ => 0) 0)), (xv_ext D0 g bo G).1, e1, e2]
  show R.layout.lam0 _ * _ + _ = R.layout.lam0 _ * _ + _ + _
  grind
theorem y_ext : (chkOf R c0).y (ext R D0 g bo) =
    (chkOf R c0).y (ext R D0 (fun _ => 0) 0) + R.layout.lam0 (chkOf R c0).γ'' * g R.layout.ey0 := by
  have l := lay_eq (R := R)
  have e1 : (chkOf R c0).L.elt (chkOf R c0).L.ey0 (ext R D0 g bo) = g R.layout.ey0 := elt_ext D0 g bo (by show R.layout.ey0 ≤ _; omega)
  have e2 : (chkOf R c0).L.elt (chkOf R c0).L.ey0 (ext R D0 (fun _ => 0) 0) = 0 := elt_ext D0 _ 0 (by show R.layout.ey0 ≤ _; omega)
  unfold Chk.y Layout.Y2
  rw [Layout.fold2_split, Layout.fold2_split (r := (chkOf R c0).L.elt _ (ext R D0 (fun _ => 0) 0)), (xv_ext D0 g bo G).2, e1, e2]
  show R.layout.lam0 _ * _ + _ = R.layout.lam0 _ * _ + _ + _
  grind
theorem z_ext {ε : Nat} (hε : ε = 0 ∨ (R.M2 < ε ∧ ε ≤ 2 * R.M2)) (hM : 0 < R.M2)
    (hg : ∀ e, e ≠ R.layout.ex0 → e ≠ R.layout.ey0 → e ≠ R.layout.m2 ε → e ≠ R.layout.eblind → g e = 0) :
    (chkOf R c0).z (ext R D0 g bo) = (chkOf R c0).z (ext R D0 (fun _ => 0) 0) + wz R c0 ε * g (R.layout.m2 ε) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lay_eq (R := R)
  have m1 : ∀ e, 0 < e → e < 2 * 972 - 1 →
      R.layout.elt (R.layout.m1 e) (ext R D0 g bo) = R.layout.elt (R.layout.m1 e) (ext R D0 (fun _ => 0) 0) := fun e h0 h1 => by
    obtain ⟨-, a, b⟩ := (chkOf R c0).ex_m1 h0 h1
    have a : 3 ≤ R.layout.m1 e := a
    have b : R.layout.m1 e ≤ 2 * 972 := b
    rw [elt_ext D0 g bo (by omega), elt_ext D0 _ 0 (by omega), hg _ (by omega) (by omega) (by rw [l6]; omega) (by omega)]
  have m2 : ∀ e, e ≠ 1 → e ≤ 2 * R.M2 → R.layout.elt (R.layout.m2 e) (ext R D0 g bo) =
      R.layout.elt (R.layout.m2 e) (ext R D0 (fun _ => 0) 0) + if e = ε then g (R.layout.m2 ε) else 0 := fun e h0 h1 => by
    rw [elt_ext D0 g bo (by rw [l6]; omega), elt_ext D0 _ 0 (by rw [l6]; omega)]
    split
    · rename_i c; rw [c]; grind
    · rw [hg _ (by rw [l6]; omega) (by rw [l6]; omega) (by rw [l6, l6]; omega) (by rw [l6]; omega)]; grind
  have z0 : R.layout.z0 (chkOf R c0).lg (chkOf R c0).γ (ext R D0 g bo) =
      R.layout.z0 (chkOf R c0).lg (chkOf R c0).γ (ext R D0 (fun _ => 0) 0) := lsum_congr fun t _ => by
    rw [((chkOf R c0).lg.rel t).lin.eval_congr fun n hn => low_ext D0 g bo (fun _ => 0) 0 (G.log_low (Or.inr hn))]
  have z1 : R.layout.z1 (chkOf R c0).lg (chkOf R c0).γ (chkOf R c0).s2 (chkOf R c0).γ' (ext R D0 g bo) =
      R.layout.z1 (chkOf R c0).lg (chkOf R c0).γ (chkOf R c0).s2 (chkOf R c0).γ' (ext R D0 (fun _ => 0) 0) := by
    unfold Layout.z1
    refine interp_congr (fun e he => ?_) _
    have he : e < 2 * 972 - 1 := List.mem_range.1 he
    unfold Layout.H1; split
    · rw [z0, lsum_congr fun j hj => by rw [m1 _ (by omega) (by have : j < 972 - 1 := List.mem_range.1 hj; omega)]]
    · rw [m1 e (by omega) he]
  show R.layout.z2 _ _ _ _ _ _ _ = R.layout.z2 _ _ _ _ _ _ _ + _
  unfold Layout.z2
  rw [interp_congr (w := fun e => R.layout.H2 (chkOf R c0).lg (chkOf R c0).γ (chkOf R c0).s2 (chkOf R c0).γ' (chkOf R c0).s4
      (ext R D0 (fun _ => 0) 0) e + if e = ε then g (R.layout.m2 ε) else 0) fun e he => ?_, interp_add]
  · refine congrArg (HAdd.hAdd _) ?_
    unfold interp
    rw [lsum_single List.nodup_range (a := ε) (List.mem_range.2 (by omega)) fun b _ hb => by simp only [hb, if_false]; grind]
    simp only [if_true]; rfl
  · have he : e < 2 * R.M2 + 1 := List.mem_range.1 he
    unfold Layout.H2; split
    · rename_i c
      rw [z1, if_neg (by omega), lsum_congr fun j hj => by
        have : j < R.M2 - 1 := List.mem_range.1 hj
        rw [m2 _ (by omega) (by omega), if_neg (by omega), Lean.Grind.Semiring.add_zero]]
      grind
    · rename_i c; rw [m2 e c (by omega)]; grind
end

theorem epz_spec (K : (chkOf R c0).Ok) : (epz R c0 = 0 ∨ (R.M2 < epz R c0 ∧ epz R c0 ≤ 2 * R.M2)) ∧ wz R c0 (epz R c0) ≠ 0 := by
  have ex : ∃ ε ∈ (0 :: tab R.M2 (· + (R.M2 + 1))), wz R c0 ε ≠ 0 := by
    by_cases w0 : wz R c0 0 = 0
    · have : ∃ j, 1 ≤ j ∧ j ≤ 2 * R.M2 ∧ R.coinAt c0 (R.k + 4) = R.layout.q2 j := by
        refine byContradiction fun c => ?_
        refine lprod_ne_zero (fun j hj => ?_) w0
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
        have h1 : R.coinAt c0 (R.k + 4) ≠ R.layout.q2 j := fun e => c ⟨j, by omega, by omega, e⟩
        have h2 : R.layout.q2 0 ≠ R.layout.q2 j := fun e => by
          have := K.ok.p2_inj 0 j (Nat.zero_le _) (by show j ≤ 2 * R.M2; omega) (XP.hom.inj e); omega
        grind
      obtain ⟨j, a, b, e⟩ := this
      have c : R.M2 < j := byContradiction fun c => K.coin j a (by show j ≤ R.M2; omega) e
      refine ⟨j, List.mem_cons_of_mem _ (List.mem_map.2 ⟨j - (R.M2 + 1), List.mem_range.2 (by omega), by omega⟩), ?_⟩
      unfold wz
      have d : Distinct R.layout.q2 (List.range (2 * R.M2 + 1)) := K.ok.q2_range (Nat.le_refl _)
      rw [e, lag_self d (List.mem_range.2 (by omega))]
      grind
    · exact ⟨0, List.mem_cons_self, w0⟩
  unfold epz
  cases e : (0 :: tab R.M2 (· + (R.M2 + 1))).find? fun ε => decide (wz R c0 ε ≠ 0) with
  | none => obtain ⟨ε, a, b⟩ := ex; exact absurd (decide_eq_true b) (List.find?_eq_none.1 e ε a)
  | some ε =>
    have w := List.find?_some e
    refine ⟨?_, of_decide_eq_true w⟩
    rcases List.mem_cons.1 (List.mem_of_find?_eq_some e) with a | a
    · exact .inl a
    · obtain ⟨j, b, rfl⟩ := List.mem_map.1 a
      have := List.mem_range.1 b
      exact .inr (by simp only [Option.getD_some]; omega)

theorem solve1 {E : Type} [Field E] {w : E} (hw : w ≠ 0) (a b : E) : a = b + w * ((a - b) * w⁻¹) := by grind
theorem neg_add1 {E : Type} [Field E] (a : E) : -a + a = 0 := by grind
theorem els_x : els R c0 D0 R.layout.ex0 = ((chkOf R c0).x (fun _ => 0) - (chkOf R c0).x (ext R D0 (fun _ => 0) 0)) *
    (R.layout.lam0 (chkOf R c0).γ'')⁻¹ := by unfold els; simp only [if_true]
theorem els_y : els R c0 D0 R.layout.ey0 = ((chkOf R c0).y (fun _ => 0) - (chkOf R c0).y (ext R D0 (fun _ => 0) 0)) *
    (R.layout.lam0 (chkOf R c0).γ'')⁻¹ := by
  have : R.layout.ey0 ≠ R.layout.ex0 := by have := lay_eq (R := R); omega
  unfold els; simp only [this, if_true, if_false]
theorem els_z : els R c0 D0 (R.layout.m2 (epz R c0)) = ((chkOf R c0).z (fun _ => 0) - (chkOf R c0).z (ext R D0 (fun _ => 0) 0)) *
    (wz R c0 (epz R c0))⁻¹ := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lay_eq (R := R)
  have := l6 (epz R c0)
  exact (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos rfl))
theorem els_0 {e : Nat} (a : e ≠ R.layout.ex0) (b : e ≠ R.layout.ey0) (c : e ≠ R.layout.m2 (epz R c0)) : els R c0 D0 e = 0 :=
  (if_neg a).trans ((if_neg b).trans (if_neg c))
theorem cw_eq : (chkOf R c0).cw (ext R D0 g bo) = g R.layout.eblind + lsum (List.range (R.c1 - 12)) fun t =>
    (chkOf R c0).γ ^ (t + 1) * XP.emb (ext R D0 g bo (.inl t)) := by
  rw [← elt_ext D0 g bo (e := R.layout.eblind) (Nat.le_refl _)]; rfl
theorem cw_sum {g g' : Nat → EP} (bo bo' : EP) (e : ∀ e, e < R.layout.eblind → g e = g' e) :
    lsum (List.range (R.c1 - 12)) (fun t => (chkOf R c0).γ ^ (t + 1) * XP.emb (ext R D0 g bo (.inl t))) =
      lsum (List.range (R.c1 - 12)) fun t => (chkOf R c0).γ ^ (t + 1) * XP.emb (ext R D0 g' bo' (.inl t)) :=
  lsum_congr fun t ht => by
    have : t < R.c1 - 12 := List.mem_range.1 ht
    have l := (lay_eq (R := R)).2.2.2.2.1
    unfold Par.c1 at this
    have : ext R D0 g bo (.inl t) = ext R D0 g' bo' (.inl t) := by
      simp only [ext]; split
      · rfl
      · rw [e _ (by omega)]
    rw [this]
theorem comb_zero {F E : Type} [Field F] [Field E] (X : Ext F E) (bl : Nat → Val) (n : Nat) (vals : Nat → Val) (γ : E) :
    comb X bl n vals γ (fun _ => 0) = 0 := by
  unfold comb
  rw [X.ofCoords_zero, lsum_eq_zero fun t _ => by rw [X.hom.zero]; grind]; grind
theorem co_eq : (chkOf R c0).co (ext R D0 g bo) = bo + lsum (List.range R.nP) fun t => (chkOf R c0).γ ^ (t + 1) * XP.emb (D0 t) := by
  have a : XP.ofCoords (fun k => ext R D0 g bo (.inr (R.nP + k))) = bo :=
    (XP.ofCoords_congr (c' := XP.coord bo) fun k hk => by
      have : k < 12 := dimP ▸ hk
      simp only [ext, show ¬ R.nP + k < R.nP by omega, show R.nP + k < R.nP + 12 by omega, if_true, if_false,
        Nat.add_sub_cancel_left]).trans (XP.ofCoords_coord _)
  have b : lsum (List.range R.nP) (fun t => (chkOf R c0).γ ^ (t + 1) * XP.emb (ext R D0 g bo (.inr t))) =
      lsum (List.range R.nP) fun t => (chkOf R c0).γ ^ (t + 1) * XP.emb (D0 t) := lsum_congr fun t ht => by
    have : t < R.nP := List.mem_range.1 ht
    simp only [ext, this, if_true]
  exact (congrArg (· + _) a).trans (congrArg (bo + ·) b)
theorem combQ_fill (Q0 : Nat → Fq) : combQ R c0 (fillQ R c0 Q0) = 0 := by
  have e1 : XQ.ofCoords (fun k => fillQ R c0 Q0 (.inr (R.nq + k))) =
      - lsum (List.range R.nq) fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (Q0 t) :=
    (XQ.ofCoords_congr fun k hk => by
      have : k < 32 := dimQ ▸ hk
      simp only [fillQ, show ¬ R.nq + k < R.nq by omega, show R.nq + k < R.nq + 32 by omega, if_true, if_false,
        Nat.add_sub_cancel_left]).trans (XQ.ofCoords_coord _)
  have e2 : lsum (List.range R.nq) (fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (fillQ R c0 Q0 (.inr t))) = _ :=
    lsum_congr (g := fun t => R.coinQ c0 ^ (t + 1) * XQ.emb (Q0 t)) fun t ht => by
      simp only [fillQ, List.mem_range.1 ht, if_true]
  show XQ.ofCoords _ + lsum _ _ = _
  rw [e1, e2]
  exact neg_add1 _
theorem neg_add0 {E : Type} [Field E] (a : E) : (0 : E) = -(0 + a) + a := by grind

theorem lsame (h : R.Ok) {t : RunSt} (S : Struct R t c0) (Q0 : Nat → Fq) : LSame R c0 (fillP R c0 D0) (fillQ R c0 Q0) := by
  have G := prg h S
  have K := chk_ok h S
  obtain ⟨ε1, ε2⟩ := epz_spec K
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := lay_eq (R := R)
  have hM : 0 < R.M2 := K.ok.M2_pos
  have lm : R.layout.lam0 (chkOf R c0).γ'' ≠ 0 := Layout.lam0_ne K.ok K.coin
  have me := l6 (epz R c0)
  unfold fillP
  refine ⟨fun e he => ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, (combQ_fill Q0).trans (comb_zero _ _ _ _ _).symm⟩
  · rw [elt_zero, elt_ext _ _ _ (by omega), if_neg (by omega), els_0 D0 (e := e) (by omega) (by omega) (by omega)]
  · rw [x_ext _ _ _ G, if_neg (by omega), els_x]; exact solve1 lm _ _
  · rw [y_ext _ _ _ G, if_neg (by omega), els_y]; exact solve1 lm _ _
  · rw [z_ext _ _ _ G ε1 hM fun e a b c d => (if_neg d).trans (els_0 D0 a b c), if_neg (by omega), els_z]
    exact solve1 ε2 _ _
  · rw [cw_eq, if_pos rfl, cw_eq, els_0 D0 (e := R.layout.eblind) (by omega) (by omega) (by omega),
      cw_sum D0 (g' := els R c0 D0) _ 0 fun e he => if_neg (by omega)]
    exact (comb_zero _ _ _ _ _).trans (neg_add0 _)
  · rw [co_eq, co_eq]
    exact (comb_zero _ _ _ _ _).trans (neg_add0 _)

end E2E.AD.MK
