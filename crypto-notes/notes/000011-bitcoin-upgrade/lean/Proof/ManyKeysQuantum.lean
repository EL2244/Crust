import Proof.ManyKeys.QMany
/-! The quantum bound of Appendix G. -/
open ENNReal Sylvanite Sylvanite.Quantum Classical Function
noncomputable section
namespace Upgrade.ManyKeys
open Run Key Key.Cells Scheme
variable {V U α : Type} {K : U → Key V} {G : Reg (Input K)}

theorem qdrawn [Finite U] [Finite V] [Inhabited V] (A : QProg K G α) (F : α → St K → ℝ≥0∞) (ψ) :
    Ex (uniform (Om K)) (fun ω => fin (wk fun u => (ω u).ans₂) F A (fun _ => []) ψ) =
      Ex (uniform (Om K)) fun ω => fin (wk fun u => (ω u).ansD) F A (fun _ => []) ψ := by
  have := qmoved (step := qstep) (uniform (Om K)) (fun ω => orc fun u => (ω u).ans₂) (fun ω => lift fun u => (ω u).ans₂)
    (fun s ω u => eff (s u) (ω u))
    (fun s q ω => update (fun u => eff (s u) (ω u)) q.1 (swap (s q.1) q.2 (eff (s q.1) (ω q.1))))
    (fun s x y => ∀ u, RelA (s u) (x u) (y u))
    (fun s f => ex_inj (f := fun (ω : Om K) u => eff (s u) (ω u)) (fun x y h => funext fun u => eff_inj _ (congrFun h u)) f)
    (fun s q a => funext₂ fun ω u => by
      unfold qstep; split_ifs with k
      · obtain ⟨v, c⟩ := q
        obtain ⟨i, rfl⟩ : ∃ i : (K v).In, c = .query i := k
        exact (congrFun (update_eq_self v fun u => eff (s u) (ω u)) u).symm
      by_cases e : u = q.1
      · subst e; simp only [step, update_self, eff]
      · simp only [step, update_of_ne e])
    (fun s q a x y h => by
      unfold qstep at h; split_ifs at h with k
      · obtain ⟨v, c⟩ := q
        obtain ⟨i, rfl⟩ : ∃ i : (K v).In, c = .query i := k
        exact ⟨h, (h v).query i⟩
      rw [step_all (P := fun u s => RelA s (x u) (y u))] at h
      exact ⟨(all_split q.1).2 ⟨h.1.anti, h.2⟩, h.1.same₂⟩)
    (fun s x y h => funext fun i => (h _).query _)
    (fun s q ω u => by
      by_cases e : u = q.1
      · subst e; simp only [update_self]; exact fresh ..
      · simp only [update_of_ne e]; exact fresh .pub _)
    F A (fun _ => []) ψ (fun _ => 1) fun _ _ _ => rfl
  simp only [one_mul, lift, update_self] at this
  exact this

variable [∀ u, Nonempty (K u).Draw]
abbrev Ox (K : U → Key V) := ∀ u, (K u).Cells × (K u).Alt
/-- The rigged answers, on the states that occur. -/
def last (x : Ox K) : Ans K := fun u s c => if NoQ s then ans₃ (x u) s c else (mix (x u)).1.ansD s c
def bad₃ (x : Ox K) (s : St K) (y : Call K) : Prop := (x y.1).1.Bad₂ (s y.1) y.2

theorem qtail (x : Ox K) (u : U) (c : Comp (K u).In (K u).toScheme.Out α) (s : St K) (n : NoQ (s u)) (d : ¬ Demanded (s u))
    (b : Prop) {F : α × St K × Prop → ℝ≥0∞} (h : ∀ a b', (¬ b' → ¬ b ∧ Good (mix (x u)).1 (s u) c a) → F (a, s, b') = 0) :
    ev (flag qstep (bad₃ x)) (fun p => lift (last x) p.1) (c.subst fun i => Comp.ask (R := Answer K) ⟨u, .query i⟩) (s, b) F
      = 0 := by
  induction c generalizing b with
  | pure a => simp only [Comp.subst, ev_pure]; exact h a b fun k => ⟨k, .pure a⟩
  | sample p k ih =>
    simp only [Comp.subst, ev_sample]
    exact (ex_congr _ fun z _ => ih z b fun a b' y => h a b' fun o => ⟨(y o).1, .sample z (y o).2⟩).trans (ex_const ..)
  | query i k ih =>
    refine (ev_query ..).trans ?_
    simp only [flag, qstep]; rw [ite_eq_left ⟨_, rfl⟩]
    refine ih _ _ fun a b' y => h a b' fun o => ?_
    obtain ⟨nb, g⟩ := y o
    rw [not_or] at nb
    refine ⟨nb.1, .query (fun k => nb.2 ((congrFun bad_mix _).mp ⟨d, i, rfl, k⟩)) ?_⟩
    rwa [show lift (last x) s ⟨u, .query i⟩ = (mix (x u)).1.ansI (s u) (.query i) from (ite_eq_left n).trans
      (ans₃_eq (a := (x u).1.bg i) n (fun k => (dem_cons.1 k).elim nofun d) nb.2)] at g

variable [Inhabited V]
/-- In the last game, a win needs a bad query of the verifier. -/
theorem q_no_win (x : Ox K) (A : QProg K G (Forgery K)) (ψ) :
    fin (world (flag qstep (bad₃ x)) (fun p => orc (last x) p.1) fun p => lift (last x) p.1)
      (fun a p => if Wins (a, p.1) ∧ ¬ p.2 then 1 else 0) (qplay A) (fun _ => [], False) ψ = 0 := by
  have nq : ∀ {u s c}, (∀ i, c ≠ .query i) → ¬ (x u).1.Bad₂ s c := fun n ⟨_, i, e, _⟩ => n i e
  refine (fin_bind ..).trans (le_antisymm ((tot_mono (fun p => ∀ u, NoQ (p.1 u) ∧ Kept (mix (x u)).1 (p.1 u)) (fd' := 0)
    (fq' := 0) (fc' := 0) (fun y p h => qstep_all (P := fun u s => NoQ s ∧ Kept (mix (x u)).1 s)
      (s := p.1) (q := y) (a := lift (last x) p.1 y) h fun n =>
      ⟨noQ_cons (h _).1 n, fun ok d => ?_⟩) ?_ (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _
      (fun u => ⟨fun _ ⟨_, k, _⟩ => (nomatch k), show Kept _ [] from fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ h => False.elim h⟩⟩)
      ψ).trans (fin_zero ..).le) zero_le)
  · have e : lift (last x) p.1 y = (mix (x y.1)).1.ansT (p.1 y.1) y.2 :=
      (ite_eq_left (h _).1).trans ((ans₃_eq (h _).1 d (nq n)).trans (ansT_eq ok d).symm)
    simp only [e] at ok d ⊢
    exact (h _).2.cons _ ok d
  rintro ⟨u, m, σ⟩ ⟨s, b⟩ inv
  refine le_of_eq ?_
  simp only [check, Comp.ask_bind, ev_query, flag, qstep]
  rw [ite_eq_right (by simp), ev_bind]
  by_cases d : Demanded (s u)
  · refine le_antisymm ((ev_congr_inv (G := 0) (fun p => Demanded (p.1 u)) (fun p q h => ?_) (fun o h => ?_) _ _ ?_).trans
      (ex_const ..).le) zero_le
    · simp only [flag, qstep]; split_ifs
      · exact h
      · by_cases e : u = q.1
        · subst e; simp only [step, update_self]; exact dem_cons.2 (.inr h)
        · simpa only [step, update_of_ne e] using h
    · exact ((ev_pure ..).trans (ite_eq_right fun w => w.1.2.1 h)).le
    · simp only [step, update_self]; exact dem_cons.2 (.inr d)
  have d' : ∀ a, ¬ Demanded (⟨.pub, a⟩ :: s u) := fun a k => (dem_cons.1 k).elim nofun d
  refine qtail x u _ _ (by simpa only [step, update_self] using noQ_cons (inv u).1 (by simp))
    (by simpa only [step, update_self] using d' _) _ fun a b' y => (ev_pure ..).trans (ite_eq_right ?_)
  rintro ⟨⟨rfl, -, n⟩, nb⟩
  simp only [step, update_self] at y n
  have g := good_cons (by simp) (y nb).2
  rw [show lift (last x) s ⟨u, .pub⟩ = (mix (x u)).1.roots from (ite_eq_left (inv u).1).trans
    (ans₃_eq (inv u).1 (d' (default, default)) (nq (by simp)))] at g
  exact n ((issued (inv u).2 (ok_of_noQ (inv u).1) d g).imp
    (fun ⟨b, h⟩ => ⟨b, List.mem_cons_of_mem _ h⟩) fun ⟨b, h⟩ => ⟨b, List.mem_cons_of_mem _ h⟩)

variable [Fintype V] [Finite U]
theorem step_three (h : ∀ u, Fintype.card V ≤ Fintype.card (K u).RF ∧ Fintype.card V ≤ Fintype.card (K u).DF)
    (A : QProg K G (Forgery K)) {q : ℕ} (hc : (qplay A).Cost (Quantum.weight 1 cost) q) :
    rt (Ex (uniform (Om K)) fun ω => fin (wk fun u => (ω u).ansD) (fun a s => if Wins (a, s) then 1 else 0) (qplay A)
      (fun _ => []) G.init.1) ≤ 2 * q * rt (eps K) := by
  have pj : ∀ u, Proj fun x : (K u).Cells × (K u).Alt => (mix x).1 := fun u => ⟨_, mix_inv.toPerm, fun _ => rfl⟩
  have pf : ∀ u, Proj fun x : (K u).Cells × (K u).Alt => x.1 := fun u => ⟨_, .refl _, fun _ => rfl⟩
  have three := many_hits (fun u (x : (K u).Cells × (K u).Alt) s c => if NoQ s then ans₃ x s c else (mix x).1.ansD s c)
    (fun u x => x.1.Bad₂) (fun u s x y => Rel₃ s x y ∧ (¬ NoQ s → x = y)) _
    (fun x => max (2 / (Fintype.card V : ℝ≥0∞)) (⨆ u, exposure (x u).1.draw))
    (fun x u => max_le_max_left _ (le_iSup (fun u => exposure (x u).1.draw) u))
    (fun u s x => ⟨(rel₃_eqv s).refl x, fun _ => rfl⟩)
    (fun u s e x y r => ⟨r.1.anti, fun n => r.2 fun k => n fun i j => k i (queried_cons.2 (.inr j))⟩)
    (fun u s x y i r => by
      split_ifs with n
      exacts [r.1.query i, by rw [r.2 n]])
    (fun u s c a x y r => by
      split_ifs with n
      exacts [r.1.same, by rw [r.2 fun k => n fun i j => k i (queried_cons.2 (.inr j))]])
    (fun u s c g n hg => rare₃ (h u).1 (h u).2 n c g fun x y r => hg x y ⟨r, fun k => (k n).elim⟩) hc
  rw [(Proj.pi pf).ex fun ω => max (2 / (Fintype.card V : ℝ≥0∞)) (⨆ u, exposure (ω u).draw),
    (Proj.pi fun u => proj_draw).ex fun D => max (2 / (Fintype.card V : ℝ≥0∞)) (⨆ u, exposure (D u))] at three
  rw [← (Proj.pi pj).ex fun ω => fin (wk fun u => (ω u).ansD) (fun a s => if Wins (a, s) then 1 else 0) (qplay A)
    (fun _ => []) G.init.1]
  refine le_trans (rt_Ex_le _ (g := fun _ => 0) fun x _ => ?_) (add_le_add (b := 0) (by rw [ex_const, rt_zero]) (rt_hits three)
    |>.trans_eq (zero_add _))
  have d := wk_diff (f := fun u => (mix (x u)).1.ansD) (f' := last x) (bad := fun u => (x u).1.Bad₂)
    (fun u s c n => by
      unfold last; split_ifs with k
      exacts [diff₃ k n, rfl]) fun _ _ _ ⟨_, i, e, _⟩ => ⟨i, e⟩
  have := (hybrid_rt (X := world (flag qstep fun _ _ => False) (fun p => orc (fun u => (mix (x u)).1.ansD) p.1)
      fun p => lift (fun u => (mix (x u)).1.ansD) p.1)
    (X' := world (flag qstep (bad₃ x)) (fun p => orc (last x) p.1) fun p => lift (last x) p.1)
    (u := fun a p => if Wins (a, p.1) ∧ ¬ p.2 then 1 else 0) (fq := fun p => chargeQ (fun u => (x u).1.Bad₂) p.1)
    (fc := fun p => chargeC (fun u => (x u).1.Bad₂) p.1) (fun _ _ => by split_ifs <;> simp) (fun p => d.1 p.1)
    (fun p y e => ?_) hc (fun _ => [], False) G.init.1).1
  · rw [q_no_win, show hits _ _ _ _ _ _ = _ from tot_flag (bad₃ x) 0 _ _ _ (_, False) _] at this
    refine le_trans (rt_mono ?_) this
    rw [fin, ← tot_flag (fun _ _ => False) _ _ _ _ (_, False)]
    exact tot_mono (fun p => ¬ p.2) (fun _ _ k => by simpa [world, flag] using k) (fun a p k => by simp [k])
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _ id _
  by_cases b : bad₃ x p.1 y
  · obtain ⟨u, c⟩ := y
    obtain ⟨i, rfl⟩ : ∃ i : (K u).In, c = .query i := b.2.imp fun _ => And.left
    exact ⟨(ite_eq_left b).ge, le_rfl⟩
  · refine d.2 p.1 y fun k => e ?_
    simp only [world, flag, b, show lift (fun u => (mix (x u)).1.ansD) p.1 y = lift (last x) p.1 y from congrArg Prod.fst k]

theorem many_keys_quantum (A : QProg K G (Forgery K)) (q : ℕ) (h : ∀ u, Fintype.card V ≤ Fintype.card (K u).RL ∧
      Fintype.card V ≤ Fintype.card (K u).RF ∧ Fintype.card V ≤ Fintype.card (K u).DF)
    (hc : (qplay A).Cost (Quantum.weight 1 cost) q) :
    Pr (game A.den) Wins ≤ 4 * q ^ 2 * (rt (sigma K) + rt (Fintype.card V : ℝ≥0∞)⁻¹ + rt (eps K)) ^ 2 +
      Pr (game A.den) Abandons := by
  have one := many_hits (fun u (ω : (K u).Cells) => answer ω.world) (fun u => Bad₁) (fun u _ x y => x.world = y.world) _
    (fun _ => sigma K)
    (fun _ u => le_iSup (fun u => ⨆ _ : (∃ d, (K u).Usable d) ∧ ∃ d, ¬ (K u).Usable d, (Fintype.card (K u).RL : ℝ≥0∞)⁻¹) u)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => id) (fun _ _ _ _ _ e => by rw [e]) (fun _ _ _ _ _ _ e => by rw [e])
    (fun u s c g _ hg => rare₁ s c g hg) hc
  have two := many_hits (fun u => ans₂) (fun u => Guess) (fun u => Rel₂) _ (fun _ => (Fintype.card V : ℝ≥0∞)⁻¹)
    (fun _ _ => le_rfl) (fun _ s => (rel₂_eqv s).refl) (fun _ _ _ _ _ => Rel₂.anti) (fun _ _ _ _ i r => r.query i)
    (fun _ _ _ _ _ _ => Rel₂.same) (fun u s c g _ => rare_guess (h u).1 (h u).2.1 s c g) hc
  rw [ex_const] at one two
  have ab : ∀ o : Outcome K, (Wins (o.1, fun u => strip (o.2 u)) ∧ ¬ Abandons (o.1, fun u => strip (o.2 u))) ↔ _ :=
    fun o => and_congr (wins_strip o) (not_congr (abandons_strip o))
  refine le_trans (Privacy.Pr_mono _ (F := fun o => (Wins o ∧ ¬ Abandons o) ∨ Abandons o) fun o _ w => by tauto)
    ((Privacy.Pr_or ..).trans (add_le_add_left (le_trans (le_sq_of_rt_le (y := 2 * q * rt (eps K) +
      2 * q * rt (Fintype.card V : ℝ≥0∞)⁻¹ + 2 * q * rt (sigma K)) ?_) (le_of_eq (by ring))) _))
  rw [game_eq A _ ab]
  refine le_trans (rt_Ex_le _ fun ω _ => ?_) (add_le_add (le_trans (rt_mono (ex_le _ (f := fun ω => fin (wk fun u => (ω u).ans₁)
    (fun a s => if Wins (a, s) ∧ ¬ Abandons (a, s) then 1 else 0) (qplay A) (fun _ => []) G.init.1) fun ω => ?_))
    (le_trans (rt_Ex_le _ (f := fun ω => fin (wk fun u => (ω u).ansN) (fun a s => if Wins (a, s) then 1 else 0) (qplay A)
      (fun _ => []) G.init.1) fun ω _ => ?_) (add_le_add ((congrArg rt (qdrawn ..)).trans_le
      (step_three (fun u => (h u).2) A hc)) (rt_hits two)))) (rt_hits one))
  rotate_left
  · exact fin_until (O := orc fun u => (ω u).ansN) (ans := lift fun u => (ω u).ans₁) (ans' := lift fun u => (ω u).ansN)
      (F := fun a s => if Wins (a, s) ∧ ¬ Abandons (a, s) then 1 else 0) (G := fun a s => if Wins (a, s) then 1 else 0)
      (fun s => ∃ u, Abandoned (s u))
      (fun s y a ⟨u, k⟩ => by
        unfold qstep; split_ifs
        · exact ⟨u, k⟩
        refine ⟨u, ?_⟩
        by_cases e : u = y.1
        · subst e; simp only [step, update_self]; exact k.imp fun _ k => k.imp fun _ => List.mem_cons_of_mem _
        · simpa only [step, update_of_ne e] using k)
      (fun a s d => ite_eq_right fun k => k.2 d) (fun a s => by split_ifs with a b; exacts [le_rfl, (b a.1).elim, zero_le, le_rfl])
      (fun s y n => by
        unfold qstep at n; split_ifs at n with k
        · obtain ⟨v, c⟩ := y
          obtain ⟨i, rfl⟩ : ∃ i : (K v).In, c = .query i := k
          rfl
        · exact until₁ fun k => n ⟨y.1, by simp only [step, update_self]; exact k⟩) (qplay A) (fun _ => []) G.init.1
  · have d := wk_diff (f := fun u => (ω u).ansN) (f' := fun u => (ω u).ans₂) (bad := fun u => (ω u).Guess)
      (fun _ _ _ => diff₂) fun _ _ _ ⟨_, i, e, _⟩ => ⟨i, e⟩
    exact (hybrid_rt (fun _ _ => by split_ifs <;> simp) d.1 d.2 hc _ _).1
  · have d := wk_diff (f := fun u => (ω u).ans₁) (f' := fun u => answer (ω u).world) (bad := fun u => (ω u).Bad₁)
      (fun _ _ _ n => (diff₁ n).symm) fun _ _ _ ⟨_, e, _⟩ => ⟨_, e⟩
    convert (hybrid_rt (u := fun a s => if Wins (a, s) ∧ ¬ Abandons (a, s) then 1 else 0)
      (fun _ _ => by split_ifs <;> simp) d.1 d.2 hc _ _).2
end Upgrade.ManyKeys
