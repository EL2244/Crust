import DealtWrap.Protocol.Witness.Plain
/-! # The honest coordinator in the game: counts, replay and rate -/
noncomputable section
namespace DealtWrap.Protocol.Witness
open Common Finset Classical Function
open Common.Hop (fixed_bind fixed_map fixed_pure)
open LowerBounds.Exact (fixedHash)
open Gyre.Online (masks maskSample)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] check onVec onDig star sampleInBall lock response Test Passes signature

theorem meets : Meets := by
  intro H o i
  obtain ⟨holds, x, y, z⟩ := o
  constructor <;> refine Prog.Calls.map ?_ <;> cases holds <;> repeat first | exact trivial | refine ⟨Nat.le_of_ble_eq_true rfl, fun _ => ?_⟩

/-- Each end under a random oracle is an end under some function with answers in range. -/
theorem fixed_of_tab {S : Setting} {α : Type} (p : Prog (Oracle S) Oracle.Answer α) (T : Table S) (hT : ∀ z v, T z = some v → v ∈ z.law.support)
    (r) (h : r ∈ (lawWith tab p T).support) : ∃ G : (z : Oracle S) → z.Answer, (∀ z, G z ∈ z.law.support) ∧ (∀ z v, T z = some v → G z = v) ∧
      r.1 ∈ (fixed G p).support := by
  induction p generalizing T with
  | ret a =>
    cases (PMF.mem_support_pure_iff ..).1 h
    refine ⟨fun z => (T z).getD z.law.support_nonempty.some, fun z => ?_, fun z v e => by simp only [e, Option.getD_some],
      (PMF.mem_support_pure_iff ..).2 rfl⟩
    rcases e : T z with _ | v
    · simp only [e]; exact z.law.support_nonempty.some_mem
    · simp only [e]; exact hT z v e
  | draw q k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨G, a, a', a''⟩ := ih b T hT h
    exact ⟨G, a, a', (PMF.mem_support_bind_iff ..).2 ⟨b, hb, a''⟩⟩
  | ask z k ih =>
    obtain ⟨y, hy, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    obtain ⟨G, a, a', a''⟩ := ih y.1 y.2 (fun z' v e => by
      rcases c : T z with _ | w
      · rw [tab_none c] at hy
        obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        by_cases q : z' = z
        · subst q; cases (update_self z' (some w) T).symm.trans e; exact hw
        · exact hT z' v ((update_of_ne q ..).symm.trans e)
      · rw [tab_some c] at hy
        cases (PMF.mem_support_pure_iff ..).1 hy; exact hT z' v e) h
    refine ⟨G, a, fun z' v e => a' z' v (tab_grows hy z' v e), ?_⟩
    change _ ∈ (fixed G (k (G z))).support
    rwa [a' z _ (tab_holds hy)]

theorem wins : Wins := by
  refine ⟨fun S H e => ⟨fun i => .ret ([], found H (.of i.1.1 i.1.2)), fun _ => ⟨trivial, trivial⟩, fun strong =>
    chance_one H e strong _ fun _ _ _ _ _ => rfl⟩, fun H e o strong => ?_⟩
  rw [real_eq, mean_congr _ (g' := fun _ => 0) fun rho _ => ?_, mean_const, ENNReal.toReal_zero]
  refine (mean_congr _ (g' := fun _ => 0) fun s hs => (mean_congr _ (g' := fun _ => 0) fun p hp => ?_).trans (mean_const ..)).trans
    (mean_const ..)
  refine (mean_lawWith_serve tab (answer H (rho, e rho) s p) _ _ _ fun r => ending strong ⟨H, (rho, e rho), s, p⟩ r.1.1 r.1.2).symm.trans
    ((mean_congr _ (g' := fun _ => 0) fun r hr => ?_).trans (mean_const ..))
  obtain ⟨G, hG, -, h⟩ := fixed_of_tab _ (fun _ => none) (fun _ _ c => nomatch c) r hr
  let W : World := ⟨G, H, (rho, e rho), s, Stock.key_short hs, p, hp⟩
  rw [← unchanged] at h
  erw [fixed_serve W .none, replay, lawWith_map, ← fixed_serve W .none] at h
  obtain ⟨y, hy, q⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨x, rfl⟩ := (ends W .none o {}).2 y hy
  rw [← q, ending]
  by_cases l : x.v.locked
  · obtain ⟨-, a, b⟩ := honest_at x (.inl rfl) rfl
    obtain ⟨-, sg, -, -, c, -, d⟩ := b (by_contra fun n => absurd ((a n).1.symm.trans l) nofun)
    refine mul_eq_zero_of_right _ (ind_neg ?_)
    cases strong
    · exact not_not.2 sg
    · simp only [if_pos l]
      exact not_not.2 (d ((c.1 l).resolve_left nofun) hG).2
  · refine mul_eq_zero_of_left ?_ _
    simp only [if_neg l]
    refine (congrFun (congrArg DFunLike.coe (Gyre.Online.law_ret _)) True).trans (PMF.pure_apply_of_ne _ _ fun c => ?_)
    have := congrArg List.length (of_eq_true c.symm).1.2
    simp only [Common.take, List.length_take, List.length_ofFn, List.length_nil] at this
    omega

/-! ## The rate -/
theorem law_run (W : World) (o : Side) : fixed W.G ((run W.H W.a₀ W.t (W.points 1) o {}).serve (answer W.H W.a₀ W.s W.points)
    ⟨fun _ => none, fun _ => none, .empty⟩) = (unif (Party five → SetShare)).bind fun sh => (unif (Party five → TryShare)).bind fun sh' =>
      (unif K).bind fun κ => (boxInt 6 (-9) 17).bind fun m' => (unif (Vec 6 (ZMod 16))).bind fun u =>
        let f : Full := ⟨⟨W, .none, o, {}, sh⟩, sh', κ, m', u⟩; lawWith (serve W .none) (rest f) (St f.g f.E f.log) := by
  rw [← unchanged, fixed_serve, run, lawWith_seq, run_setup, PMF.bind_map]
  refine congrArg _ (funext fun sh => (lawWith_seq ..).trans ?_)
  refine (congrArg (PMF.bind · _) (run_entry ⟨W, .none, o, {}, sh⟩ _)).trans ?_
  refine (PMF.bind_bind ..).trans (congrArg _ (funext fun sh' => (PMF.bind_bind ..).trans (congrArg _ (funext fun κ =>
    (PMF.bind_bind ..).trans (congrArg _ (funext fun m' => (PMF.bind_map ..).trans (congrArg _ (funext fun u => ?_))))))))
  rfl
/-- The event that decides the run. -/
def Good (W : World) (o : Side) (r : Vec 5 Fq) (xi : Vec 5 (ZMod M)) (m : Pair) (u : Vec 6 (ZMod 16)) : Prop :=
  (∀ j, 8 ≤ ((modq W.s.1 + 4 + r) j).val) ∧ (tryOut W.H W.A W.s .V (muOf W.H W.a₀ W.t o.msg) m xi u).2 ≠ none
theorem locked_of (f : Full) (hp : f.p = {}) (h : Good f.W f.o f.g.keys.2.2.1 f.tsum.1.2 (f.m, f.m') f.u) :
    ∃ y, lawWith (serve f.W f.ch) (rest f) (St f.g f.E f.log) = .pure y ∧ y.1.locked = true := by
  obtain ⟨y, e, hy⟩ := run_rest f
  have z : f.p.shift = 0 := by rw [hp]
  have ow : f.p.own = none := by rw [hp]
  have ms := same_msg f (by rw [hp])
  have ok : f.Ok := fun j => by rw [f.D_eq, z, add_zero]; exact h.1 j
  refine ⟨y, e, ?_⟩
  rcases hy with ⟨-, rfl⟩ | ⟨n, -⟩
  · have tv := (by rw [Full.told, hp]; rfl : f.told = f.psi f.o.msg f.msg').trans (f.true_view (.inr ok) z (congrArg _ ms))
    have : f.T f.o.msg := .inr ((f.test_iff ow tv).2 (by
      rw [Full.c, f.w1_eq ow]
      by_contra c
      exact h.2 (congrArg Prod.snd (if_neg c))))
    exact f.locked_iff.2 ⟨this, ms ▸ this⟩
  · exact (n ((f.ready_of z).2 (.inr ok))).elim
theorem mean_pair {V X : Type} [AddCommGroup V] [Fintype V] [AddCommGroup X] [Fintype X] (π : V →+ X) (ι : X → V) (h : ∀ x, π (ι x) = x)
    (a : V) (φ : X → ℝ≥0∞) : mean (unif (Party five → V)) (fun s => φ (π (a + ∑ i ∈ honest members, s i))) = mean (unif X) φ := by
  refine (mean_const (unif X) _).symm.trans ?_
  calc _ = mean (unif X) fun x => mean (unif (Party five → V)) fun s => φ (π (a + ∑ i ∈ honest members, s i) + x) := by
        refine congrArg _ (funext fun x => ?_)
        rw [← mean_unif_equiv (Equiv.addRight (Pi.single 2 (ι x)))]
        refine congrArg _ (funext fun s => congrArg φ ?_)
        simp only [Equiv.coe_addRight, sum_honest, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (show (3 : Party five) ≠ 2 by decide),
          map_add, h, add_zero]
        abel
    _ = _ := by
        rw [mean_comm]
        exact (congrArg _ (funext fun s => mean_unif_equiv (Equiv.addLeft _) φ)).trans (mean_const ..)

theorem rate : Rate := by
  intro W o t
  have : ∀ z : Oracle five, Countable z.Answer := fun z => by cases z <;> infer_instance
  let p' : Prog (Oracle five) Oracle.Answer Bool := do
    let sh ← sample (unif (Party five → SetShare)); let sh' ← sample (unif (Party five → TryShare))
    let κ ← sample (unif K); let m' ← sample (boxInt 6 (-9) 17); let u ← sample (unif (Vec 6 (ZMod 16)))
    let m ← call (Oracle.stream slot κ)
    pure (decide (Good W o (o.forSet + ∑ i ∈ honest members, sh i).1.2.2.1 (o.forTry + ∑ i ∈ honest members, sh' i).1.2 (m, m') u))
  let p := (run W.H W.a₀ t (W.points 1) o {}).serve (answer W.H W.a₀ W.s W.points) ⟨fun _ => none, fun _ => none, .empty⟩
  have le := Common.Hop.lazy_le Oracle.law p' ((·.1.locked) <$> p) (pure false) 1 0 fun G => by
    rw [one_mul, add_zero, fixed_pure, PMF.pure_apply_of_ne _ _ (by simp), add_zero, fixed_map, ← mean_ind_eq, ← mean_ind_eq, mean_map]
    erw [law_run { W with G := G } o]
    simp only [mean_bind]
    refine (mean_bind ..).trans_le (mean_mono _ fun sh _ => (mean_bind ..).trans_le (mean_mono _ fun sh' _ => (mean_bind ..).trans_le
      (mean_mono _ fun κ _ => (mean_bind ..).trans_le (mean_mono _ fun m' _ => (mean_bind ..).trans_le (mean_mono _ fun u _ => ?_)))))
    refine (mean_pure ..).trans_le ?_
    by_cases g : Good W o (o.forSet + ∑ i ∈ honest members, sh i).1.2.2.1 (o.forTry + ∑ i ∈ honest members, sh' i).1.2
      (G (.stream slot κ), m') u
    · obtain ⟨y, e, l⟩ := locked_of ⟨⟨{ W with G := G }, .none, o, {}, sh⟩, sh', κ, m', u⟩ rfl g
      erw [e]
      rw [mean_pure, ind_pos l]; exact ind_le_one _
    · exact (ind_neg (by simpa using g)).trans_le zero_le
  rw [one_mul, add_zero, show lazy Oracle.law (pure false : Prog (Oracle five) _ Bool) (fun _ => none) true = 0 from
    PMF.pure_apply_of_ne _ _ (by simp), add_zero] at le
  have right : (Env.random Oracle.law).law ((·.1.locked = true) <$> p) True = lazy Oracle.law ((·.1.locked) <$> p) (fun _ => none) true := by
    rw [← Env.law_random, Env.law_map, Env.law_map, ← mean_ind_true, ← mean_ind_eq, mean_map, mean_map]
  let φ (xi : Vec 5 (ZMod M)) := mean masks fun m => mean (unif (Vec 6 (ZMod 16))) fun u =>
    ind ((tryOut W.H W.A W.s .V (muOf W.H W.a₀ W.t o.msg) m xi u).2 ≠ none)
  have left : lazy Oracle.law p' (fun _ => none) true = mean (unif (Vec 5 Fq)) (fun r => ind (∀ j, 8 ≤ ((modq W.s.1 + 4 + r) j).val)) *
      mean (unif (Vec 5 (ZMod M))) φ := by
    rw [← mean_pair (V := SetShare) ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp
      (AddMonoidHom.fst _ _)))) (fun r => ((0, 0, r, 0, 0), 0)) (fun _ => rfl) o.forSet,
      ← mean_pair (V := TryShare) ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _)) (fun x => ((0, x), 0)) (fun _ => rfl) o.forTry φ,
      ← mean_mul_const, ← mean_ind_eq]
    refine (mean_bind ..).trans (congrArg _ (funext fun sh => ?_))
    rw [← mean_mul]
    refine (mean_bind ..).trans (congrArg _ (funext fun sh' => (mean_bind ..).trans ((congrArg _ (funext fun κ => ?_)).trans (mean_const ..))))
    refine (mean_bind ..).trans ?_
    simp only [φ, masks, bind, pure, mean_bind, mean_pure, ← mean_mul, ← ind_and]
    rw [mean_comm (boxInt 5 (-288) 575)]
    refine congrArg _ (funext fun m' => (mean_bind ..).trans ?_)
    rw [mean_comm (boxInt 5 (-288) 575)]
    refine congrArg _ (funext fun u => (mean_bind ..).trans (congrArg _ (funext fun m => (mean_pure ..).trans (ind_congr ?_))))
    exact decide_eq_true_iff
  have pass : Env.closed.law ((·.2 ≠ none) <$> sign (fixedHash W.H) W.a₀.2 W.s .V (muOf W.H W.a₀ t o.msg)) True =
      mean (unif (Vec 5 (ZMod M))) φ := by
    rw [Env.law_map, ← mean_ind_true, mean_map]
    refine (congrArg (mean · _) (law_sign W.H W.a₀.2 W.s .V (muOf W.H W.a₀ t o.msg))).trans ?_
    simp only [mean_bind, mean_pure]
    exact mean_comm ..
  have ld := loads (modq W.s.1 + 4)
  rw [← mean_ind] at ld
  rw [Env.Pr, Env.Pr, pass, right, show (998 / 1000 : ℝ) = (998 / 1000 : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((mul_le_mul' ld le_rfl).trans (left.symm.trans_le le))
end DealtWrap.Protocol.Witness
