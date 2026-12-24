import Sylvanite.Proof.Math.Quantum.OpenFrame
/-! Opening inputs lazily: on good databases the open list and the revealed points agree. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum.Points
open Open
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {G P α : Type} (X : Points R G P) {rev : List (G × P)} {op : List (Q × P)}
  {ε : ℝ≥0∞} {L : Log Q R}

/-- No two entries of a group give one point, a revealed point comes from an open input only, and
each open input has an entry that gives its recorded point. -/
structure Good (rev : List (G × P)) (op : List (Q × P)) (p : Part R) : Prop where
  inj : ∀ c c' r r', p c = some r → p c' = some r' → X.grp c = X.grp c' → X.pt c r = X.pt c' r' →
    c = c'
  shut : ∀ c r, p c = some r → (X.grp c, X.pt c r) ∈ rev → ∃ a, (c, a) ∈ op
  held : ∀ c a, (c, a) ∈ op → (X.grp c, a) ∈ rev ∧ ∃ r, p c = some r ∧ X.pt c r = a

variable {X} in
theorem Good.vis {p : Part R} (h : X.Good rev op p) (c : Q) : X.vis rev p c = op.lookup c := by
  cases e : op.lookup c with
  | some a =>
    obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨h1, r, h2, rfl⟩ := h.held c a (by simp)
    simp [Points.vis, h2, shown, h1]
  | none =>
    cases e' : p c with
    | none => simp [Points.vis, e']
    | some r =>
      have : (X.grp c, X.pt c r) ∉ rev := fun h' => by
        obtain ⟨a, ha⟩ := h.shut c r e' h'
        simpa using List.lookup_eq_none_iff.1 e _ ha
      simp [Points.vis, e', shown, this]

theorem cap (hε : ∀ c a, Pr (unif R c) (fun r => X.pt c r = a) ≤ ε) (s : ℕ) (c : Q) :
    Cap (X.Good rev op) (fun _ => True) s c ((s + rev.length : ℕ) * ε) := by
  rintro p ⟨F, hF, hp⟩ hc
  have key : ∀ r, ¬ (X.Good rev op (update p c (some r)) ↔ X.Good rev op p) →
      (∃ c' ∈ F.toList, X.pt c r = X.pt c' (p.total c')) ∨ (X.grp c, X.pt c r) ∈ rev := by
    intro r h
    by_contra hn
    simp only [not_or, not_exists, not_and, Finset.mem_toList] at hn
    have old : ∀ c' r', p c' = some r' → update p c (some r) c' = some r' := fun c' r' e => by
      rwa [update_of_ne fun e' => by subst e'; simp [hc] at e]
    have new : ∀ c' r', update p c (some r) c' = some r' →
        (∃ e : c' = c, e ▸ r' = r) ∨ p c' = some r' := fun c' r' e => by
      by_cases e' : c' = c
      · subst e'; exact .inl ⟨rfl, by simpa using e.symm⟩
      · exact .inr (by rwa [update_of_ne e'] at e)
    have far : ∀ c' r', p c' = some r' → X.pt c r ≠ X.pt c' r' := fun c' r' e => by
      simpa [Part.total, e] using hn.1 c' (hp c' trivial (by simp [e]))
    refine h ⟨fun h => ⟨fun a b r r' e e' => h.inj a b r r' (old _ _ e) (old _ _ e'),
      fun a r e => h.shut a r (old _ _ e), fun a x e => ?_⟩, fun h => ⟨?_, ?_, fun a x e => ?_⟩⟩
    · obtain ⟨h1, r', h2, rfl⟩ := h.held a x e
      rcases new _ _ h2 with ⟨rfl, rfl⟩ | h2
      exacts [absurd h1 hn.2, ⟨h1, r', h2, rfl⟩]
    · intro a b x y e e' h1 h2
      rcases new _ _ e with ⟨rfl, rfl⟩ | e₁ <;> rcases new _ _ e' with ⟨h3, h4⟩ | e₂
      · exact h3.symm
      · exact absurd h2 (far _ _ e₂)
      · subst h3; subst h4; exact absurd h2.symm (far _ _ e₁)
      · exact h.inj a b x y e₁ e₂ h1 h2
    · intro a x e h1
      rcases new _ _ e with ⟨rfl, rfl⟩ | e
      exacts [absurd h1 hn.2, h.shut a x e h1]
    · obtain ⟨h1, r', h2, h3⟩ := h.held a x e
      exact ⟨h1, r', old _ _ h2, h3⟩
  refine (Privacy.Pr_mono _ fun r _ => key r).trans ((Privacy.Pr_or ..).trans ?_)
  rw [Nat.cast_add, add_mul]
  refine add_le_add ((pr_list _ (fun c' r => X.pt c r = X.pt c' (p.total c')) _
    fun _ _ => hε ..).trans ?_) (X.pr_rev hε ..)
  rw [Finset.length_toList]; gcongr

variable {X} in
theorem Good.reveal {p : Part R} {s} (hs : Small (fun _ => True) s p) (h : X.Good rev op p) (g a) :
    X.Good ((g, a) :: rev) ((X.find g a p).toList.map (·, a) ++ op) p := by
  refine ⟨h.inj, fun c r e h1 => ?_, fun c x e => ?_⟩
  · rcases List.mem_cons.1 h1 with h1 | h1
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      cases e' : X.find (X.grp c) (X.pt c r) p with
      | none =>
        obtain ⟨F, -, hF⟩ := hs
        have := X.pick_none {c' | X.grp c' = X.grp c ∧ ∃ r', p c' = some r' ∧ X.pt c' r' = X.pt c r}
          (F.finite_toSet.subset fun c' hc' => by
          obtain ⟨_, r', h', _⟩ := (Set.mem_ofPred_eq ..).mp hc'
          exact hF c' trivial (by simp [h'])) e'
        exact (Set.eq_empty_iff_forall_notMem.1 this c ⟨rfl, r, e, rfl⟩).elim
      | some c' =>
        obtain ⟨h2, r', h3, h4⟩ := X.pick_mem _ _ e'
        exact ⟨X.pt c r, by simp [h.inj _ _ _ _ h3 e h2 h4]⟩
    · exact (h.shut c r e h1).imp fun _ h => List.mem_append_right _ h
  · rcases List.mem_append.1 e with e₁ | e₁
    · simp only [List.mem_map, Option.mem_toList, Prod.mk.injEq] at e₁
      obtain ⟨_, e₂, rfl, rfl⟩ := e₁
      obtain ⟨rfl, h3⟩ := X.pick_mem _ _ e₂
      exact ⟨by simp, h3⟩
    · exact (h.held c x e₁).imp_left (List.mem_cons_of_mem _)

/-- The ideal calls on the table, reveals left out. -/
noncomputable def coreI (op : List (Q × P)) :
    ∀ x : GX R M G P, Log Q R → KProg (Bas R M) (GR x × Log Q R)
  | .inl (.inl o), L => co (.inl o) L
  | .inl (.inr q), L => cread q L
  | .inr (.reveal ..), L => .pure ((), L)
  | .inr (.test c), L => (fun o => (op.lookup c, o.2)) <$> cread c L
  | .inr (.query q), L => (·, L) <$> apply (gctrl L q fun _ c => op.lookup c)

/-- The projection on the views in `Gd`. -/
noncomputable def onG (Gd : Part R → Prop) (L : Log Q R) : Lin (Bas R M) :=
  proj fun b => Gd (view L b.2)

noncomputable def projd {β : Type} (Gd : Part R → Prop) (k : KProg (Bas R M) (β × Log Q R)) :
    KProg (Bas R M) (β × Log Q R) := k >>= fun o => (fun _ => o) <$> apply (onG Gd o.2)

theorem wp_projd {β : Type} (Gd) (k : KProg (Bas R M) (β × Log Q R)) (f ψ) :
    wp (projd Gd k) f ψ = wp k (fun o φ => f o (onG Gd o.2 φ)) ψ := by
  simp only [projd, wp_bind, wp_map, wp_apply]

noncomputable def hI : Hd R M G P := mk' X.look fun x s => coreI s.op x s.L
noncomputable def hG : Hd R M G P :=
  mk' X.look fun x s => projd (X.Good s.rev s.op) (coreI s.op x s.L)

theorem coreI_sub (x : GX R M G P) (L) : Sub (coreI op x L) := by
  rcases x with (o | q) | _ | c | q
  exacts [co_sub _ _, cread_sub _ _, .pure _, (cread_sub _ _).map _,
    (Sub.apply fun ψ => (nsq_gctrl ..).le).map _]

theorem hI_sub (x : GX R M G P) (s) : Sub (X.hI x s) :=
  mk'_sub X.look_sub (fun _ _ => coreI_sub ..) x s
theorem hG_sub (x : GX R M G P) (s) : Sub (X.hG x s) :=
  mk'_sub X.look_sub (fun _ _ => (coreI_sub ..).bind fun _ =>
    (Sub.apply fun _ => nsq_proj_le ..).map _) x s

theorem val_hI {g : α → ℝ≥0∞} (c : GateGame R M G P α) (s : St R G P) (ψ) :
    wp ((c.sim X.ideal s.op).sim coX s.L) (out fun o => g o.1.1) ψ = val X.hI c g s ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact congrArg (Ex p) (funext fun b => ih b s ψ)
  | query x k ih =>
    rw [val_query, Comp.sim_query, wp_sim_bind]
    rcases x with (o | q) | ⟨g', a⟩ | c | q
    · simp only [ideal, opX, hI, mk', coreI, wp_map, Comp.sim_map, Comp.sim_ask]
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih o.1 (s.lift o).2 φ)
    · simp only [ideal, opX, hI, mk', coreI, wp_map, Comp.sim_map, Comp.sim_ask]
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih o.1 (s.lift o).2 φ)
    · simp only [ideal, opX, hI, mk', look, coX, wp_map, Comp.sim_map, Comp.sim_ask]
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih () ⟨_, _, _, _⟩ φ)
    · simp only [ideal, opX, hI, mk', coreI, wp_map, Comp.sim_map, Comp.sim_ask]
      exact congrArg (wp _ · ψ) (funext₂ fun o φ => ih _ (s.lift o).2 φ)
    · simp only [ideal, opX, hI, mk', coreI, wp_map, Comp.sim_map, Comp.sim_ask, wp_apply]
      rw [gctrl_const q _ (0 : Fin 1)]
      exact (Fin.sum_univ_one _).trans (ih () s _)

/-! ### One call -/

section
variable {Gd : Part R → Prop} {ψ : Vec (Bas R M)} {m : ℝ≥0∞} {s : ℕ}

theorem sub_onG (φ : Vec (Bas R M)) : nsq (φ - onG Gd L φ) = badW Gd L φ := by
  rw [badW, onG, ← eq_sub_of_add_eq' (proj_add_not (fun b : Bas R M => Gd (view L b.2)) φ)]

theorem onG_of (h : OnGood Gd L ψ) : onG Gd L ψ = ψ := by
  classical
  funext b
  rw [onG, proj_apply]
  split_ifs with e
  exacts [rfl, by_contra fun e' => e (h b (Ne.symm e'))]

theorem onGood_onG (φ : Vec (Bas R M)) : OnGood Gd L (onG Gd L φ) := fun b h => by
  classical
  exact by_contra fun e => h (by rw [onG, proj_apply, if_neg e])

theorem onGood_db {φ : Vec (Bas R M)} (h : OnGood Gd L ψ)
    (e : ∀ b, (∀ w, ψ (w, b.2) = 0) → φ b = 0) : OnGood Gd L φ := fun b hb =>
  by_contra fun h' => hb (e b fun w => by_contra fun h'' => h' (h (w, b.2) h''))

theorem both_projd {β : Type} (k : KProg (Bas R M) (β × Log Q R)) {d}
    (h : rt (wp k (fun o => badW Gd o.2) ψ) ≤ d) : Both k (projd Gd k) ψ d := by
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩ <;> rw [wp_projd] <;>
    refine (rt_wp_le (e := fun o => badW Gd o.2) (.of_forall _ (fun o φ => ?_) _)).trans
      (by gcongr) <;> rw [← sub_onG]
  · exact (hf o).lip_sub _ _
  · rw [nsq_sub_comm]; exact (hf o).lip_sub _ _

theorem rt_two_le (m n : ℝ≥0∞) : rt (2 * m * n) ≤ rt (8 * m) * rt n := by
  rw [rt_mul]; gcongr; exact rt_mono (by gcongr; norm_num)

theorem both_ideal (hc : ∀ c, Cap Gd (fun _ => True) s c m) (hs : Supp (fun _ => True) s L ψ)
    (hg : OnGood Gd L ψ) (x : GX R M G P) :
    Both (coreI op x L) (projd Gd (coreI op x L)) ψ (wT x * rt (8 * m) * rt (nsq ψ)) := by
  refine both_projd _ ?_
  have z : ∀ φ : Vec (Bas R M), OnGood Gd L φ → badW Gd L φ = 0 := fun φ h => by
    rw [← sub_onG, onG_of h, sub_self, Eff.nsq.zero]
  rcases x with ((I | q) | q) | _ | c | q
  · refine (congrArg rt ((wp_co_act I _).trans (Finset.sum_eq_zero fun j _ => z _ ?_))).trans_le
      (by simp [rt])
    exact onGood_db hg fun b h => by simp [onW, h]
  · simp only [wT, Nat.cast_one, one_mul, ← rt_mul]
    exact rt_mono ((wp_co_query q _).trans_le (q1_query L q (fun _ c _ => hc c) hs hg))
  · simp only [wT, Nat.cast_one, one_mul]
    exact (rt_mono (q1_read L q (hc q) hs hg)).trans (rt_two_le ..)
  · exact (congrArg rt (z _ hg)).trans_le (by simp [rt])
  · simp only [wT, Nat.cast_one, one_mul, coreI, wp_map]
    exact (rt_mono (q1_read L c (hc c) hs hg)).trans (rt_two_le ..)
  · simp only [coreI, wp_map, wp_apply]
    exact (congrArg rt (z _ (onGood_db hg fun b h => h _))).trans_le (by simp [rt])

theorem both_real (hε : ∀ c a, Pr (unif R c) (fun r => X.pt c r = a) ≤ ε)
    (hm : (s + rev.length : ℕ) * ε ≤ m) (hs : Supp (fun _ => True) s L ψ)
    (hg : OnGood (X.Good rev op) L ψ) (x : GX R M G P) :
    Both (X.core rev x L) (projd (X.Good rev op) (coreI op x L)) ψ
      (wT x * rt (8 * m) * rt (nsq ψ)) := by
  classical
  have hc := fun c => (X.cap (rev := rev) (op := op) hε s c).mono hm
  have h0 := both_ideal (op := op) (G := G) hc hs hg
  rcases x with x | _ | c | q
  · have := h0 (.inl x)
    rcases x with x | x <;> exact this
  · exact h0 (.inr (.reveal ..))
  · have h1 := (h0 (.inl (.inr c))).map fun o => (X.shown rev c o.1, o.2)
    have e : ∀ f : Option P × Log Q R → Vec (Bas R M) → ℝ≥0∞, (∀ a, Eff (f a)) →
        wp ((fun o => (X.shown rev c o.1, o.2)) <$> projd (X.Good rev op) (cread c L)) f ψ =
        wp (projd (X.Good rev op) (coreI (G := G) op (.inr (.test c)) L)) f ψ := fun f hf => by
      simp only [coreI, wp_map, wp_projd]
      have : Always (cread c L) (fun o _ => o.2.get c = some o.1) ψ :=
        always_cread (fun _ h => h) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      refine wp_congr_always (this.mono fun o φ h => ?_)
      by_cases z : onG (X.Good rev op) o.2 φ = 0
      · rw [z, (hf _).zero, (hf _).zero]
      · obtain ⟨b, hb⟩ := Function.ne_iff.1 z
        rw [← (onGood_onG φ b hb).vis c, vis, view_of_get h]; rfl
    exact ⟨fun f hf => (h1.1 f hf).trans_eq (congrArg (rt · + _) (e f hf)),
      fun f hf => (congrArg rt (e f hf)).ge.trans (h1.2 f hf)⟩
  · refine both_one ((), L) (X.gate rev L q ψ) (gctrl L q (fun _ c => op.lookup c) ψ)
      (fun f _ => ?_) ?_
    · simp only [core, coreI, wp_projd, wp_map, wp_apply, true_and]
      exact congrArg _ (onG_of (onGood_db hg fun b h => h _))
    · have e : X.gate rev L q ψ - gctrl L q (fun _ c => op.lookup c) ψ = swapAt L (base q)
          (gctrl L q (X.vis rev) (swapAt L (base q) ψ) -
            gctrl L q (fun _ c => op.lookup c) (swapAt L (base q) ψ)) := by
        rw [map_sub, swapAt_gctrl_const, swapAt_swapAt]; rfl
      rw [e, nsq_swapAt]
      refine (gctrl_sub ..).trans ?_
      simp only [wT, Nat.cast_one, one_mul]
      rw [show rt (8 * m) = 2 * rt (2 * m) by rw [← rt_sq_mul, ← mul_assoc]; norm_num, mul_assoc,
        ← rt_mul]
      gcongr
      refine rt_mono (swapAt_move _ (fun b x hx => ?_) fun b ⟨c, _, h⟩ =>
        by_contra fun h' => h ((hg b h').vis c))
      obtain ⟨h1, h2⟩ := target_eq_some.1 hx
      refine (Privacy.Pr_mono _ fun r _ hr => by_contra fun h' => hr ?_).trans
        ((X.pr_rev hε rev x.1).trans (le_trans (by gcongr; omega) hm))
      have h1 : q.at' b.1 = some x.1 := h1
      simp [h1, vis, view_of_none x h2, shown, h']

end
end Sylvanite.Quantum.Points
