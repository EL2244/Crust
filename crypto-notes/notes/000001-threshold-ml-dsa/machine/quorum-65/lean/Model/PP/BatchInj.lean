import Model.PP.BatchOut
set_option linter.unusedSectionVars false
namespace E2E.PP.B
open Lean.Grind MM Fields Classical E2E.PE
open MM.Packed.Lay (nS nW baseW isrc iρb oS oU oX oE)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.task Par.lay

variable {R : Par} (h : R.Ok) (hk : R.pk) {t : RunSt} {c0 : List Common} (G : CoreSpec R t c0) (W : ValSpec R c0)
  {ω ω₂ : Om} {φ φ₂ : ΦB R.K R.f} (g : Good R ω t c0) (g₂ : Good R ω₂ t c0) (e1 : mvB ω φ G W = mvB ω₂ φ₂ G W)
  (e2 : free R t c0 ω φ = free R t c0 ω₂ φ₂)
include h hk g g₂ e1 e2
theorem inj_sig {n s : Nat} (hn : n < R.task.R) (hs : s < R.kap) : sigW R t ω n s = sigW R t ω₂ n s := by
  have a1 := sigW_mvB h hk G W g (φ := φ) hn hs
  have a2 := sigW_mvB h hk G W g₂ (φ := φ₂) hn hs
  rw [e1, a2] at a1
  by_cases c : ∃ y, Vs y ∧ npl R y = (n, s)
  · obtain ⟨y, hy, e⟩ := c
    have a := free_sg (R := R) (t := t) (c0 := c0) (ω := ω) (φ := φ) hy
    rw [e2, free_sg hy, e] at a
    exact a.symm
  by_cases d : 4128 * R.task.c ≤ n
  · obtain ⟨ι, u, hu, rfl⟩ : ∃ ι u, u < 356 ∧ n = 4128 * R.task.c + (356 * ι + u) :=
      ⟨(n - 4128 * R.task.c) / 356, (n - 4128 * R.task.c) % 356, by omega, by omega⟩
    have q1 : (R.kap * ι + s) / R.kap = ι := Index.divmod_div ι hs
    have q2 : (R.kap * ι + s) % R.kap = s := Index.divmod_mod ι hs
    show coinOf R (sigW R t ω) ι s u = coinOf R (sigW R t ω₂) ι s u
    by_cases c1 : R.kap * ι + s < 80 ∧ ¬ isM u
    · have := congrArg (fun x : ΦB R.K R.f => x.2.1 ⟨_, c1.1⟩ ⟨u, hu⟩) e2
      simpa only [free_nz, c1.2, if_false, q1, q2] using this
    by_cases c2 : isM u ∧ (R.candP c0 (R.kap * ι + s)).isSome
    · have ha := (cand_spec c2.2).1
      have sd : sideM u < 2 ∧ u - Index.oR (sideM u) < 34 ∧ Index.oR (sideM u) + (u - Index.oR (sideM u)) = u := by
        have := c2.1; unfold isM at this; unfold sideM Index.oR Index.oA; split <;> omega
      have := congrArg (fun x : ΦB R.K R.f => (x.2.2.1 ⟨_, ha⟩ ⟨_, sd.1⟩).val) e2
      simp only [free_r, c2.2, if_true, Fin.val_ofNat, Nat.mod_eq_of_lt (cand_lt h hk W g c2.2 sd.1),
        Nat.mod_eq_of_lt (cand_lt h hk W g₂ c2.2 sd.1)] at this
      have := Sig.Circ.numN_inj this _ sd.2.1
      simp only [Sig.Circ.drop, q1, q2, show (2 * ι + sideM u) / 2 = ι by omega, show (2 * ι + sideM u) % 2 = sideM u by omega, sd.2.2] at this
      exact this
    · have b1 := coin_newSg h hk (t := t) (c0 := c0) (ω := ω) (φ := φ) ι s hu
      have b2 := coin_newSg h hk (t := t) (c0 := c0) (ω := ω₂) (φ := φ₂) ι s hu
      rw [newCoin, if_neg c1, if_neg c2] at b1 b2
      rw [← b1, ← b2]; exact a1.symm
  · unfold newSg at a1
    rw [dif_neg c, if_neg d, dif_neg c, if_neg d] at a1
    exact a1.symm
theorem inj_t : tS ω φ G W = tS ω₂ φ₂ G W ∧ tW ω φ G W = tW ω₂ φ₂ G W ∧ tQ ω φ G W = tQ ω₂ φ₂ G W := by
  have a := mvB_good h hk G W g (φ := φ); have b := mvB_good h hk G W g₂ (φ := φ₂)
  rw [e1] at a
  exact ⟨a.2.1.symm.trans b.2.1, a.2.2.1.symm.trans b.2.2.1, a.2.2.2.symm.trans b.2.2.2⟩
theorem inj_low : (∀ n, LowS R n → secS R ω t n = secS R ω₂ t n) ∧ ∀ n, LowW R n → secW R ω t n = secW R ω₂ t n := by
  obtain ⟨eS, eW, _⟩ := inj_t h hk G W g g₂ e1 e2
  obtain ⟨u1, u2⟩ := W.unique _ _ _ _ g₂.rel g.rel (G.ret ω₂ ω) (fun n s hn hs => inj_sig h hk G W g g₂ e1 e2 hn hs)
    (fun x hx => by
      have := congrArg (fun y : ΦB R.K R.f => y.2.2.2.1.1 ⟨x, hx⟩) e2
      simp only [free] at this
      exact (fp_val _).symm.trans ((congrArg (fun y : Fin 16291530649 => ((y.val : Nat) : FP)) this).trans (fp_val _)))
    (fun n s hn hs => by
      have l : LowS R n := .inl (by have := hn.1; unfold Index.Task.n0; omega)
      rw [← (sol_spec h hk W g (φ := φ)).2.2.2.2.1 n s hn hs, ← (sol_spec h hk W g₂ (φ := φ₂)).2.2.2.2.1 n s hn hs,
        ← G.fillS_low (secS R ω t) (secW R ω t) (solS (t := t) ω φ W) (solW (t := t) ω φ W) n s l hs,
        ← G.fillS_low (secS R ω₂ t) (secW R ω₂ t) (solS (t := t) ω₂ φ₂ W) (solW (t := t) ω₂ φ₂ W) n s l hs]
      exact congrFun (congrFun eS n) s)
    fun n hn => by
      by_cases x : oX R.task ≤ n ∧ n < oE R.task
      · obtain ⟨m, hm, e⟩ := ext_onto h hk x.1 x.2
        rw [e]; clear e
        obtain ⟨a, b⟩ := inX_lt hm
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le a
        rw [Nat.add_sub_cancel_left] at b
        have : (free R t c0 ω φ).2.2.2.1.2 ⟨m, b⟩ = (free R t c0 ω₂ φ₂).2.2.2.1.2 ⟨m, b⟩ := by rw [e2]
        rw [free_ex, free_ex, if_pos hm, if_pos hm] at this
        exact (fp_val _).symm.trans ((congrArg (fun y : Fin 16291530649 => ((y.val : Nat) : FP)) this).trans (fp_val _))
      · rw [← exW_off h hk (φ := φ) x, ← exW_off h hk (φ := φ₂) x, ← tW_free h hk G W g (φ := φ) hn,
          ← tW_free h hk G W g₂ (φ := φ₂) hn, eW]
  refine ⟨fun n hn => funext fun s => ?_, u2⟩
  by_cases c : s < R.kap
  · exact u1 n s hn c
  · unfold secS; rw [if_neg fun x => c x.2, if_neg fun x => c x.2]
theorem inj_blk : ω.2.2 = ω₂.2.2 := by
  funext x
  by_cases c : x.1 ∈ R.H0 ∧ aOf R c0 x.2.1 < R.K
  · obtain ⟨a, b⟩ := of_mem_H0 h c.1
    have := congrArg (fun y : ΦB R.K R.f => y.2.2.2.2.2 ⟨_, c.2⟩ ⟨_, a⟩ x.2.2.1 x.2.2.2) e2
    simp only [free, b, pair_aOf c.2] at this
    rwa [show cF x.2.1.val = x.2.1 from Fin.ext (Nat.mod_eq_of_lt x.2.1.isLt)] at this
  · have : newBk R c0 ω φ x = newBk R c0 ω₂ φ₂ x := congrFun (congrArg (·.2.2) e1) x
    unfold newBk at this; rwa [if_neg c, if_neg c] at this
theorem low_x {n : Nat} (hn : n < 2816 * R.task.Kc) : secW R ω t (R.xAt n) = secW R ω₂ t (R.xAt n) :=
  (inj_low h hk G W g g₂ e1 e2).2 _ (.inl (by have := xAt_lt R hn; have := oS_le R.task; omega))
theorem inj_X {j : Id} (hj : j ∈ R.hon R.D) {n : Nat} (hn : n < 2816 * R.task.Kc) :
    aX R t ω j n = aX R t ω₂ j n ∧ tX ω φ G W j n = tX ω₂ φ₂ G W j n := by
  have eT : ∀ j ∈ R.hon R.D, tX ω φ G W j n = tX ω₂ φ₂ G W j n := fun j hj => by
    rw [← (mvB_X h hk G W g hj hn).1, ← (mvB_X h hk G W g₂ hj hn).1, e1]
  refine ⟨?_, eT j hj⟩
  by_cases c : j ∉ R.H0 ∨ ¬ aOf R c0 (n / 2816) < R.K
  · rw [← (round_stays h hk G W g (φ := φ) hn c).1, ← (round_stays h hk G W g₂ (φ := φ₂) hn c).1, eT j hj]
  have c1 : j ∈ R.H0 := Classical.byContradiction fun x => c (.inl x)
  have c2 : aOf R c0 (n / 2816) < R.K := Classical.byContradiction fun x => c (.inr x)
  have hm : n % 2816 < 2816 := Nat.mod_lt _ (by omega)
  have first : ∀ j ∈ R.H0.take R.f, aX R t ω j n = aX R t ω₂ j n := fun j hj => by
    have := congrArg (fun y : ΦB R.K R.f => y.2.2.2.2.1 ⟨_, c2⟩ ⟨_, of_mem_take h hj⟩ ⟨_, hm⟩) e2
    simp only [free, (of_mem_H0 h ((List.take_sublist _ _).subset hj)).2, pair_aOf c2, Nat.div_add_mod] at this
    exact (fp_val _).symm.trans ((congrArg (fun y : Fin 16291530649 => ((y.val : Nat) : FP)) this).trans (fp_val _))
  by_cases c3 : j ∈ R.H0.take R.f
  · exact first j c3
  have c4 : j = hI R R.f := by
    rw [H0_split h, List.mem_append] at c1; exact List.mem_singleton.1 (c1.resolve_left c3)
  have s1 := (tX_sum h hk G W g (φ := φ) hn).1
  have s2 := (tX_sum h hk G W g₂ (φ := φ₂) hn).1
  rw [lsum_congr (g := fun j => tX ω₂ φ₂ G W j n - aX R t ω j n) fun j hj => by rw [eT j ((H0_facts h).2.2 hj)],
    (inj_t h hk G W g g₂ e1 e2).2.1, low_x h hk G W g g₂ e1 e2 hn] at s1
  rw [H0_split h, lsum_append, lsum_cons, lsum_nil] at s1 s2
  rw [lsum_congr (g := fun j => tX ω₂ φ₂ G W j n - aX R t ω₂ j n) fun j hj => by rw [first j hj]] at s1
  rw [c4]; grind
theorem mvB_inj : ω = ω₂ ∧ φ = φ₂ := by
  have eφ : φ = φ₂ := by rw [← free_mvB h hk G W g (φ := φ), e1, e2, free_mvB h hk G W g₂]
  obtain ⟨eA, eW, eB⟩ := inj_t h hk G W g g₂ e1 e2
  have eb := inj_blk h hk G W g g₂ e1 e2
  have ek : newBk R c0 ω φ = newBk R c0 ω₂ φ₂ := congrArg (·.2.2) e1
  have t1 := t_target h hk G W g (φ := φ); have t2 := t_target h hk G W g₂ (φ := φ₂)
  rw [eA, eW, eB] at t1
  obtain ⟨l1, l2⟩ := inj_low h hk G W g g₂ e1 e2
  obtain ⟨sS, sP, sQ⟩ := G.target_unique _ _ _ _ _ g g₂ t1 t2 l1 l2 fun n hn => by
    have hn : n < 2816 * R.task.Kc := hn
    have a := tQ_low G W (ω := ω) (φ := φ) hn; have b := tQ_low G W (ω := ω₂) (φ := φ₂) hn
    rw [eB, b, tQ0, tQ0, ek, lsum_congr (f := fun j => roundQ n (tX ω φ G W j n) _ - aR R t ω j n)
      (g := fun j => roundQ n (tX ω₂ φ₂ G W j n) (ditherB R t (newBk R c0 ω₂ φ₂) j n) - aR R t ω₂ j n) fun j hj => by
        obtain ⟨x, y⟩ := inj_X h hk G W g g₂ e1 e2 hj hn
        rw [aR_eq, aR_eq, aE_eq, aE_eq, x, y, eb]] at a
    grind
  refine ⟨?_, eφ⟩
  have eX := fun j hj n hn => inj_X h hk G W g g₂ e1 e2 (j := j) hj (n := n) hn
  unfold mvB at e1
  rw [eA, eW, eB, ek] at e1
  exact mkB_inj G g t1 g₂ e1 sS sP sQ eb eX

end E2E.PP.B
