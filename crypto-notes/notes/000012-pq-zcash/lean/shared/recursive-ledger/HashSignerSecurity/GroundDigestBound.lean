import HashSignerSecurity.InsertionRuns
import HashSignerSecurity.BadEventChance
open Finset BigOperators Classical Function
namespace HashSigs.OracleWorlds
variable {t : Ty} {Q : t.U → ℕ} [Nonempty t.Out] [Nonempty t.Dig] (A : AbsDig t) (mk : t.Ad → List t.Val → t.Msg)

theorem psi_inj {ω ω' : Om t Q} (g : Good A ω) (g' : Good A ω') (η : Hist t)
    (h : psi A mk η ω = psi A mk η ω') : ω = ω' := by
  have e1 : ω.seed = ω'.seed := (congrArg Om.seed h :)
  have e11 : ∀ u, (ω.k1 u, ω.k2 u, ω.p u) = (ω'.k1 u, ω'.k2 u, ω'.p u) := fun u => by
    rw [← w11 A mk g η, ← w11 A mk g' η, h, e1]
  have e2 : ω.k1 = ω'.k1 := funext fun u => congrArg (·.1) (e11 u)
  have e3 : ω.k2 = ω'.k2 := funext fun u => congrArg (·.2.1) (e11 u)
  have e4 : ω.p = ω'.p := funext fun u => congrArg (·.2.2) (e11 u)
  have e5 : ω.S = ω'.S := funext fun u => by rw [← wS A mk g η, ← wS A mk g' η, h]
  have e6 : ω.R = ω'.R := funext fun u => by rw [← wR A mk g η, ← wR A mk g' η, h]
  have e7 : ω.V = ω'.V := funext fun u => by rw [← wV A mk g η, ← wV A mk g' η, h]
  have nd : ∀ u, (lst η u).Nodup := by
    intro u
    clear * -
    fun_induction lst η u with
    | case1 => simp
    | case2 => apply ins_nodup; assumption
    | case3 => assumption
    | case4 => assumption
  have ept : ptH A mk ω = ptH A mk ω' := by funext i; simp only [ptH, e4, e5, e7]
  have er : listedAt ω η = listedAt ω' η := by funext i x; simp only [listedAt, e4, e7]
  have h8e : h8 ω η = h8 ω' η := congrArg Om.H8 h
  have hL := congrArg Om.L h
  refine Om.ext e1 ?_ ?_ ?_ ?_ ?_ (congrArg Om.Z8 h :) e2 e3 e4 e5 e6 e7 ?_
  · have a := congrArg Om.B11 h
    simp only [psi, ← e1] at a
    refine ovr_bg a ?_
    rintro u _ rfl
    have a1 := congrFun (congrArg Om.k1 h) u
    have a2 := congrFun (congrArg Om.k2 h) u
    have a3 := congrFun (congrArg Om.p h) u
    simp only [psi, ← e1] at a1 a2 a3
    exact Prod.ext a1 (Prod.ext a2 a3)
  · have a := congrArg Om.B9 h
    simp only [psi, ← e2] at a
    refine ovr_bg a ?_
    rintro u _ rfl
    simpa only [psi, ← e2] using congrFun (congrArg Om.S h) u
  · have a := congrArg Om.B12 h
    simp only [psi, ← e3] at a
    refine ovr_bg a ?_
    rintro u _ rfl
    simpa only [psi, ← e3] using congrFun (congrArg Om.R h) u
  · have a := congrArg Om.H h
    simp only [psi, ← ept] at a
    refine ovr_bg a ?_
    rintro i _ rfl
    simpa only [psi, ← ept] using congrFun (congrFun (congrArg Om.V h) i.1) i.2
  · simp only [h8, ← er] at h8e
    refine ovr_bg h8e ?_
    rintro i x ⟨a, b⟩
    have := congrFun (congrFun hL i.1) i.2
    simpa only [psi, a, ← e4, b] using this
  · funext u j
    have := congrFun (congrFun hL u) j
    cases k : (lst η u)[j.1]? with
    | none => simpa only [psi, k] using this
    | some y =>
      have r : listedAt ω η ⟨u, j⟩ (ω.p u, y) := ⟨k, rfl⟩
      exact (h8_at ω g.2.2.2.1 nd r).symm.trans
        ((congrFun h8e _).trans (h8_at ω' g'.2.2.2.1 nd (er ▸ r)))

theorem no_win {ω : Om t Q} (adv : Hist t → Qry t) (g : Good A ω) (hm : MkInj A mk) {n : ℕ}
    (nb : ¬ Bad A mk adv n ω) :
    ¬ Win A mk (psi A mk (run adv (ideal A mk ω) n) ω).world (run adv (ideal A mk ω) n) := by
  rintro ⟨u, m, hc, hs, h⟩
  simp only [wP A mk g, wS A mk g, wV A mk g] at h
  set w := (psi A mk (run adv (ideal A mk ω) n) ω).world with hw
  have off : ∀ x, (∀ i, ptH A mk ω i ≠ x) → w.H x = ω.H x := fun x hx =>
    ovr_off (Rel := fun i x => ptH A mk ω i = x) (val := fun i => ω.V i.1 i.2) (bg := ω.H) hx
  have key : ∀ T M o, (asked (run adv (ideal A mk ω) n) (.evH (ω.p u, T, mk T M)) ∧ w.H (ω.p u, T, mk T M) = o) →
      A.hit (ω.V u) T o → mk T M = mk T (A.msg (ω.V u) (ω.S u) T) ∧ ∀ c ∈ A.kids T, ¬ hidc A ω u c := by
    rintro T M o ⟨a, b⟩ hit
    obtain ⟨j, hj, q, na⟩ := asked_first a
    have e : mk T M = mk T (A.msg (ω.V u) (ω.S u) T) := by
      by_contra z
      rw [off] at b
      · refine nb ⟨j, hj, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, na, q, g.2.2.2.1, ?_⟩))))))⟩
        by_cases k : T = A.top
        · subst k; exact .inl ⟨rfl, u, b.trans ((A.hit_top _ _).1 hit)⟩
        · exact .inr ⟨k, u, rfl, b ▸ hit⟩
      · rintro ⟨u', T'⟩ k
        simp only [ptH, Prod.mk.injEq] at k
        obtain ⟨k1, rfl, k3⟩ := k
        rw [g.2.2.2.1 k1] at k3; exact z k3.symm
    refine ⟨e, fun c h1 h2 => nb ⟨j, hj, ?_⟩⟩
    rw [q, e]
    exact edge_bad A mk g (fun k => hc (asked_mono hj.le k)) h1 h2
  rcases h with ⟨p, M, hp, a, b⟩ | ⟨r, a, z0, ⟨T, M, o, ev, hit, -, len, ne⟩ | ⟨T, z, o, ev, hit, -, c, h1, h2, h3⟩ | h⟩
  · obtain ⟨j, hj, q, na⟩ := asked_first a
    refine nb ⟨j, hj, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, na, q, g.2.2.2.1, .inl ⟨rfl, u, ?_⟩⟩))))))⟩
    rw [← off, b]
    rintro ⟨u', T'⟩ k
    rw [← k, wH A mk g] at b
    simp only [ptH, Prod.mk.injEq] at k
    obtain ⟨k1, rfl, -⟩ := k
    exact hp (k1.symm.trans (congrArg ω.p (g.2.2.2.2 b)))
  · exact ne (hm T _ _ len (by simp [Graph.msg]) (key T M o ev hit).1)
  · exact (key T _ o ev hit).2 c h1 ⟨h2, fun s e k => h3 s e (covd_F A k)⟩
  · obtain ⟨j, hj, q, na⟩ := asked_first a
    have e : w.H8 (ω.p u, r, m) = ω.H8 (ω.p u, r, m) := by
      refine ovr_off (Rel := listedAt ω (run adv (ideal A mk ω) n)) (val := fun i => ω.L i.1 i.2) (bg := ω.H8) ?_
      rintro i ⟨a, b⟩
      obtain ⟨-, k⟩ := lst_mem_signed A mk ω adv n _ _ (List.mem_of_getElem? a)
      rw [g.2.2.2.1 b] at k; exact hs k
    rw [e] at h
    refine nb ⟨j, hj, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, ⟨na, fun u' k => ?_⟩, q,
      g.2.2.2.1, z0, u, rfl, fun s hs => ?_⟩))))))⟩
    · rw [g.2.2.2.1 k]; exact ⟨fun c => hc (asked_mono hj.le c), fun c => hs (asked_mono hj.le c)⟩
    · obtain ⟨z, o, ev, hit⟩ := h s hs
      have F := A.sel_F _ _ hs
      by_contra k
      exact (key _ _ o ev hit).2 (.inr s) (by simp [A.leaf_kids s F])
        ⟨A.hid_F _ _ F, fun s' e => by injection e with e; exact e ▸ k⟩

theorem count_run {α β : Type} (adv : List (α × β) → α) (ans) (f : α → Bool) (n : ℕ) (b : ℝ) :
    ∑ j ∈ range n, (if f (adv (run adv ans j)) then b else 0) =
      ((run adv ans n).countP (fun e => f e.1) : ℝ) * b := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [sum_range_succ, ih, run, List.countP_cons]
    split_ifs <;> simp [add_mul]

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Fintype t.C] [Fintype t.Dig] [Fintype t.Zs] [Nonempty t.Zs] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
noncomputable def eps1 (t : Ty) [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.O] [Fintype t.R] : ℝ :=
  max (crd t.O / crd t.R) (max (crd t.U / crd t.Seed) (crd t.U / crd t.K))
noncomputable def eps2 (δ : ℝ) (L : (u : t.U) → Fin (Q u) → t.Dig) : ℝ :=
  max (max (2 / crd t.Val) (max δ (crd t.U / crd t.Out))) (pr A.zero * ⨆ u, A.cov (L u))

theorem step_bad (adv : Hist t → Qry t) (j : ℕ) (δ : ℝ) (hm : MkInj A mk)
    (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val)
    (hδ : ∀ V T, T ≠ A.top → pr (A.hit V T) ≤ max (1 / crd t.Val) δ) :
    At A mk adv j (badAt (Q := Q) A mk) ≤ Mn A mk adv j
      fun (ω : Om t Q) q => if q.isEval then eps1 t + eps2 A δ ω.L else 0 := by
  have := (pr_or _ _).trans (add_le_add (b1 (Q := Q) A mk adv j) ((pr_or _ _).trans (add_le_add (b2 A mk adv j)
    ((pr_or _ _).trans (add_le_add (b3 A mk adv j) ((pr_or _ _).trans (add_le_add (b4 A mk adv j)
    ((pr_or _ _).trans (add_le_add (b5 A mk adv j hm ht) ((pr_or _ _).trans (add_le_add (b6 A mk adv j hm)
    ((pr_or _ _).trans (add_le_add (b7 A mk adv j δ ht hδ) (b8 A mk adv j))))))))))))))
  refine le_trans this ?_
  simp only [Mn, ← expect_add_distrib]
  refine expect_le_expect fun ω _ => ?_
  generalize adv _ = q
  have a1 : crd t.O / crd t.R ≤ eps1 t := le_max_left _ _
  have a2 : crd t.U / crd t.Seed ≤ eps1 t := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : crd t.U / crd t.K ≤ eps1 t := (le_max_right _ _).trans (le_max_right _ _)
  have a0 : 0 ≤ eps1 t := le_trans (by positivity) a1
  have c1 : 2 / crd t.Val ≤ eps2 A δ ω.L := (le_max_left _ _).trans (le_max_left _ _)
  have c2 : max δ (crd t.U / crd t.Out) ≤ eps2 A δ ω.L := (le_max_right _ _).trans (le_max_left _ _)
  have c3 : (pr A.zero * ⨆ u, A.cov (ω.L u)) ≤ eps2 A δ ω.L := le_max_right _ _
  have c4 : 0 ≤ 1 / crd t.Val := by positivity
  have c5 : 2 / crd t.Val = 1 / crd t.Val + 1 / crd t.Val := by ring
  have c6 : max (max (1 / crd t.Val) δ) (crd t.U / crd t.Out) ≤ eps2 A δ ω.L := by
    rw [max_assoc]; exact max_le (by linarith) c2
  have ex : ¬ (PHid A ω q ∧ PSec A ω q) := by
    rintro ⟨⟨_, _, _, _, a, b, -⟩, ⟨_, _, _, _, c, d, -⟩⟩
    have := a.symm.trans c
    simp only [Qry.evH.injEq, Prod.mk.injEq] at this
    rw [this.2.1, d] at b; simp at b
  have u1 : crd Unit = 1 := by simp [crd]
  simp only [u1, one_mul, mul_one_div]
  cases q with
  | evH x =>
    by_cases p5 : PHid A ω (.evH x) <;> by_cases p6 : PSec A ω (.evH x) <;>
      simp only [p5, p6, Qry.isEval, reduceCtorEq, exists_false, if_false, if_true, or_true, true_or, or_false,
        exists_apply_eq_apply', zero_add, add_zero] <;> first | exact (ex ⟨‹_›, ‹_›⟩).elim | linarith
  | _ =>
    simp only [PHid, PSec, Qry.isEval, reduceCtorEq, exists_false, if_false, if_true, false_and,
      exists_apply_eq_apply', zero_add, add_zero, Bool.false_eq_true] <;> linarith

set_option synthInstance.maxSize 2000 in
noncomputable instance : Fintype (World t) := Fintype.ofFinite _
/-- The forgery bound at q = 0 with a ground digest: the cover term carries the chance of the zero bits -/
theorem forgery_bound_classical (adv : Hist t → Qry t) (n c : ℕ) (δ : ℝ) (hm : MkInj A mk) (ht : ∀ x, pr (fun o => A.tr o = x) ≤ 1 / crd t.Val)
    (hδ : ∀ V T, T ≠ A.top → pr (A.hit V T) ≤ max (1 / crd t.Val) δ) (hB : Budget adv n c Q) :
    pr (fun w : World t => Win A mk w (run adv (fun _ => real A mk w) n)) ≤ c * (eps1 t + 𝔼 L : (u : t.U) → Fin (Q u) → t.Dig, eps2 A δ L)
      + crd t.U ^ 2 / 2 * (1 / crd t.Seed + 2 / crd t.K + 1 / crd t.P + 1 / crd t.Out) := by
  have h1 : pr (fun ω : Om t Q => Win A mk ω.world (run adv (fun _ => real A mk ω.world) n)) ≤
      pr fun ω : Om t Q => Bad A mk adv n ω ∨ ¬ Good A ω := by
    refine pr_le_of_inj (fun ω => psi A mk (run adv (ideal A mk ω) n) ω) (fun ω h => ?_)
      fun ω ω' h h' e => ?_
    · push Not at h
      rw [same_run A mk adv h.2 hB h.1]
      exact no_win A mk adv h.2 hm h.1
    · push Not at h h'
      have a := same_run A mk adv h.2 hB h.1
      have b := same_run A mk adv h'.2 hB h'.1
      rw [e, b] at a
      rw [a] at e
      exact psi_inj A mk h.2 h'.2 _ e
  have h2 : pr (fun ω : Om t Q => Bad A mk adv n ω) ≤ c * (eps1 t + 𝔼 L : (u : t.U) → Fin (Q u) → t.Dig, eps2 A δ L) := by
    refine le_trans (pr_mono (F := fun ω => ∃ j ∈ range n, badAt A mk ω (run adv (ideal A mk ω) j)
      (adv (run adv (ideal A mk ω) j))) fun ω ⟨j, a, b⟩ => ⟨j, mem_range.2 a, b⟩) ?_
    refine (pr_exists_mem _ _).trans ((sum_le_sum fun j _ => step_bad A mk adv j δ hm ht hδ).trans ?_)
    simp only [Mn]
    rw [← expect_sum_comm, ← (lL (t := t) (Q := Q)).expect_get,
      ← expect_const (univ_nonempty (α := Om t Q)) (eps1 t), ← expect_add_distrib, mul_expect]
    refine expect_le_expect fun ω _ => ?_
    rw [count_run, expect_const univ_nonempty]
    refine mul_le_mul_of_nonneg_right (by exact_mod_cast (hB _).1) (add_nonneg ?_ ?_)
    · exact le_trans (by positivity) (le_max_left _ _)
    · exact le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  have h0 := (lW (t := t) (Q := Q)).expect_get
    (fun w => if Win A mk w (run adv (fun _ => real A mk w) n) then (1 : ℝ) else 0)
  have := h1.trans ((pr_or _ _).trans (add_le_add h2 (partGood A)))
  exact h0.symm.le.trans this
end HashSigs.OracleWorlds
#print axioms HashSigs.OracleWorlds.forgery_bound_classical
