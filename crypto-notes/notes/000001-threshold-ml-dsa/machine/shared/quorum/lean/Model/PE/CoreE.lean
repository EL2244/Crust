import Model.PE.CoreD
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {t : RunSt} {c0 : List Common}

theorem coords_move {G : (Val → FP) → EP} (hG : ∀ k, k < XP.dim → LocP 1 1 fun s => XP.coord (G s) k) {s a a' : Val → FP}
    (e : G a = G a') (c : FP) : coords XP (G fun v => s v + (a' v - a v) * c) = coords XP (G s) :=
  List.map_congr_left fun k hk => by
    have := affine_of_loc two_ne_zero_L (hG k (List.mem_range.1 hk)) s a a' c
    simp only [e] at this; rw [this]; grind
theorem gate_eq {r : Nat} (hr : R.k + 4 < r) (i : Id) (s : Val → FP) (u : Val → Fq) : R.gate i (c0.take r) s u =
    ⟨coords XP ((chkOf R c0).co s) ++ if i ∈ R.D then coords XP ((chkOf R c0).x s) ++ coords XP ((chkOf R c0).y s) ++
      coords XP ((chkOf R c0).z s) ++ coords XP ((chkOf R c0).cw s) else [], coords XQ (combQ R c0 u)⟩ := by
  have e2 : R.s2 (c0.take r) = R.s2 c0 := by unfold Par.s2; rw [getD_take (by omega)]
  have e4 : R.s4 (c0.take r) = R.s4 c0 := by unfold Par.s4; rw [getD_take (by omega)]
  have eq : R.coinQ (c0.take r) = R.coinQ c0 := by unfold Par.coinQ; rw [getD_take (by omega)]
  unfold Par.gate
  simp only [take_take_k (show R.k ≤ r by omega), coinAt_take (show R.k < r by omega), coinAt_take (show R.k + 2 < r by omega),
    coinAt_take hr, e2, e4, eq]
  rfl
include h in
theorem ent_move (S : Struct R t c0) {a a' s s' : Val → FP} {b b' u u' : Val → Fq} (T : Target R c0 a b a' b') {i : Id}
    {c : FP} {d : Fq} (eo : ∀ n, n < R.nP + 12 → s' (.inr n) = s (.inr n) + (a' (.inr n) - a (.inr n)) * c)
    (ew : i ∈ R.D → ∀ v, InP R v → s' v = s v + (a' v - a v) * c)
    (qo : ∀ n, n < R.nq + 32 → u' (.inr n) = u (.inr n) + (b' (.inr n) - b (.inr n)) * d)
    (qw : i ∈ R.D → ∀ n, n < 32 → u' (.inl n) = u (.inl n) + (b' (.inl n) - b (.inl n)) * d)
    {r : Nat} (hr : r ≤ R.k + 6) : entOf R i (c0.take r) s' u' = entOf R i (c0.take r) s u := by
  have g := prg h S
  have len : (c0.take r).length = r := by rw [List.length_take, S.len]; omega
  have L := fun k hk => (chkOf R c0).locP 1 (k := k) hk
  have el : i ∈ R.D → ∀ e, e ≤ 2 → coords XP (R.layout.elt e s') = coords XP (R.layout.elt e s) := fun hi e he => by
    rw [(agree_in g (ew hi)).2 e]
    exact coords_move (G := (chkOf R c0).L.elt e) (fun k hk => (L k hk).1 e) (T.same.coins e he) c
  unfold entOf; rw [len]
  split
  · rw [gate_eq (by omega), gate_eq (by omega)]
    have e1 : coords XP ((chkOf R c0).co s') = coords XP ((chkOf R c0).co s) := by
      rw [co_in (s' := fun v => s v + (a' v - a v) * c) eo]
      exact coords_move (fun k hk => (L k hk).2.2.2.2.2.2.2) T.same.co c
    have e2 : combQ R c0 u' = combQ R c0 u := by
      have : combQ R c0 u' = combQ R c0 fun v => u v + (b' v - b v) * d :=
        comb_congr _ _ _ _ _ (fun k hk => qo _ (by have : k < 32 := dimQ ▸ hk; omega)) fun t ht => qo _ (by omega)
      have z := T.comb
      rw [this]; unfold combQ at z ⊢; rw [comb_move, z]; grind
    rw [e1, e2]
    split
    · rename_i hi
      have A := same_in h g (ew hi)
      rw [A.x, A.y, A.z, A.cw, coords_move (fun k hk => (L k hk).2.2.2.1) T.same.x c,
        coords_move (fun k hk => (L k hk).2.2.2.2.1) T.same.y c, coords_move (fun k hk => (L k hk).2.2.2.2.2.1) T.same.z c,
        coords_move (fun k hk => (L k hk).2.2.2.2.2.2.1) T.same.cw c]
    · rfl
  split
  · rfl
  rename_i hi
  have hi : i ∈ R.D := byContradiction hi
  rw [el hi 0 (by omega), el hi 1 (by omega), el hi 2 (by omega)]
  have : tab 32 (fun k => u' (.inl k)) = tab 32 fun k => u (.inl k) := List.map_congr_left fun k hk => by
    have hk := List.mem_range.1 hk
    rw [qw hi k hk, T.coin k hk]; grind
  rw [this]
theorem core_sh_take (v : View) (j : Id) (tr : List Reply) {r : Nat} (hr : r ≠ 0) :
    R.shP v j (tr.take r) = R.shP v j tr ∧ R.shQ v j (tr.take r) = R.shQ v j tr := by
  have : (tr.take r).headD .nil = tr.headD .nil := by cases r; omega; cases tr <;> rfl
  constructor <;> funext x <;> cases x <;> simp only [Par.shP, Par.shQ, this]
include h hk in
theorem ndeal_small (kept : Bool) : ndeal (R.cntP kept) R.wd ≤ 2 ^ 22 ∧ ndeal (R.cntQ kept) R.wd ≤ 2 ^ 22 := by
  obtain ⟨-, -, s1, s2, s3, -⟩ := size_facts h
  have w := wd_ge h
  have : ∀ c, c ≤ 2 ^ 22 + 32 → ndeal c R.wd ≤ 2 ^ 22 := fun c hc => by
    unfold ndeal
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by
      have : 2 ^ 22 * 2 ≤ 2 ^ 22 * R.wd := Nat.mul_le_mul_left _ w
      rw [Nat.succ_mul]; omega))
  unfold Par.cntP Par.cntQ
  simp only [hk, if_false]
  constructor <;> apply this <;> split <;> omega
include h hk in
theorem core_peek (a' : Val → FP) (b' : Val → Fq) (ω ω' : Om) (N : Near ω' (core R t c0 a' b' ω)) : SamePeek R ω ω' := fun j J => by
  have hP := (lt_P_q (Nat.le_refl 256)).1; have hQ := (lt_P_q (Nat.le_refl 256)).2
  obtain ⟨u, w⟩ := view_dealJ h hk a' b' N j J
  unfold Par.dealMsg
  simp only [piece_sh h hP (dl_adm h hk _ _ _) u _ (ndeal_small h hk _).1, piece_sh h hQ (dl_adm h hk _ _ _) w _ (ndeal_small h hk _).2]
include h hk in
theorem core_send (S : Struct R t c0) (a' : Val → FP) (b' : Val → Fq) (ω ω' : Om) (g : Good R ω t c0)
    (T : Target R c0 (secP R ω t) (secQ R ω t) a' b') (N : Near ω' (core R t c0 a' b' ω)) :
    ∀ j ∈ R.hon R.S, ∀ r, r ≤ R.k + 6 →
      let m := R.sendKB (R.viewAt ω t j) j ((t.tr j).take r); let m' := R.sendKB (R.viewAt ω' t j) j ((t.tr j).take r)
      m'.sum = m.sum ∧ m'.ent = m.ent ∧ m'.plain = m.plain ∧ m'.kept = m.kept := by
  intro j hj r hr
  have kr := k_range (R := R)
  have cs : ((t.tr j).take r).map (·.com) = c0.take r := by rw [← S.coms j hj, List.take_take, Nat.min_eq_left hr, List.map_take]
  have len : ((t.tr j).take r).length = r := by
    have := congrArg List.length cs; rw [List.length_map, List.length_take (l := c0), S.len] at this; omega
  obtain ⟨x, y⟩ := core_sh h hk a' b' ω ω' N
  have hP := (lt_P_q (Nat.le_refl 256)).1; have hQ := (lt_P_q (Nat.le_refl 256)).2
  have mD : j ∈ R.D → ∀ v, j ∈ rcvH R v := fun hi v => (rcvH_facts h hP v).2.2 (mem_hon.2 ⟨hi, (mem_hon.1 hj).2⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [send_sum, send_sum, cs, len]
    split
    · rename_i hi
      obtain ⟨f1, f2⟩ := forms_ok h S g.rel T.rel T.same hr
      congr 1
      refine addPad_ext _ fun n F hF => ?_
      have r0 : r ≠ 0 := fun e => by subst e; simp [forms] at hF
      have rk : r ≤ R.k + 3 := by
        refine byContradiction fun c => ?_
        have : forms R (c0.take r) = [] := by
          unfold forms; rw [List.length_take, S.len, Nat.min_eq_left hr]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this] at hF; cases hF
      have hn : n < 2 ^ 22 := by have := (List.getElem?_eq_some_iff.1 hF).1; omega
      have FO := f2 F (List.mem_of_getElem? hF)
      have md : Mid (.show (r + 2)) := by
        constructor <;> intro e <;> have := congrArg Fin.val (Sum.inr.inj e) <;> simp only [] at this <;> omega
      rw [padAt_sh (view_core h hk a' b' N j).1 md, (core_sh_take _ _ _ r0).1, (core_sh_take _ _ _ r0).1]
      have e1 : (fun a b => (amt R t c0 a' b' ω).p (.show (r + 2)) a b n) = padAmt R.D (R.hon R.D)
          (showU R (c0.take r) (shAtP R ω t) (dl R (InP R) (secP R ω t) a') n) := by
        funext a b
        simp only [amt, Lab.show, dealD_pad, showD, hn, and_true, Nat.mod_lt _ (show 0 < 32 by omega), if_true,
          show (r + 2) % 32 - 2 = r by omega]; grind
      have e2 : showU R (c0.take r) (shAtP R ω t) (dl R (InP R) (secP R ω t) a') n = fun i => R.wt ptP i *
          (F (shAtP R ω t i) - F fun v => shAtP R ω t i v + dl R (InP R) (secP R ω t) a' v (ptP i)) := by
        funext i; simp only [showU, hF]
      rw [e1, e2, padAmt_spec (H := R.hon R.D) (D_nodup h) ((D_nodup h).filter _) List.filter_sublist.subset (sum_zero h g T.zeroP FO) j
        (mem_hon.2 ⟨hi, (mem_hon.1 hj).2⟩)]
      have e3 : F (R.shP (R.viewAt ω' t j) j (t.tr j)) = F fun v => shAtP R ω t j v + dl R (InP R) (secP R ω t) a' v (ptP j) :=
        FO.reads _ _ fun v hv => (x v hv j (mD hi v)).trans (by rw [dl, if_pos hv])
      rw [e3]; unfold shAtP; grind
    · rfl
  · rw [send_ent, send_ent, cs]
    by_cases r0 : r = 0
    · subst r0; unfold entOf
      simp only [List.take_zero, List.length_nil, show ¬ 0 = R.k + 5 by omega, show ¬ 0 = R.k by omega,
        show ¬ 0 = R.k + 2 by omega, show ¬ 0 = R.k + 4 by omega, if_false]
    · rw [(core_sh_take _ _ _ r0).1, (core_sh_take _ _ _ r0).1, (core_sh_take _ _ _ r0).2, (core_sh_take _ _ _ r0).2]
      exact ent_move h S T (fun n hn => x (.inr n) hn j hj) (fun hi v hv => x v hv j (mD hi v))
        (fun n hn => y (.inr n) hn j hj) (fun hi n hn => y (.inl n) hn j (mD hi _)) hr
  · obtain ⟨u, w⟩ := view_deal h hk a' b' N j
    rw [(send_deal _ _ _).1, (send_deal _ _ _).1, (send_deal _ _ _).2, (send_deal _ _ _).2]
    unfold Par.dealMsg
    simp only [piece_sh h hP (dl_adm h hk _ _ _) u _ (ndeal_small h hk _).1, piece_sh h hQ (dl_adm h hk _ _ _) w _ (ndeal_small h hk _).2]
    exact ⟨trivial, trivial⟩

end E2E.PE
