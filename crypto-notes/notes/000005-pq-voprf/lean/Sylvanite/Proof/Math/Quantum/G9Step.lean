import Sylvanite.Proof.Math.Quantum.G9Defs
import Sylvanite.Proof.Math.Quantum.HideLink
import Sylvanite.Proof.Math.Quantum.Couple
/-! The server with given symbols against the server that reveals them, call by call. -/
open ENNReal
namespace Sylvanite.Suite.G9
open Quantum Params
open Sylvanite.Comp hiding pure
open Hidden (fill show_ Cons)
variable {S : Suite} {M : Reg S.Q} {A : S.WAdv M} {qH qE qV : ℕ}

theorem fix_left {α} (G : S.SymQ → S.P.Mu) (c : S.M α) :
    (liftL c : S.SymM α).subst (fixG G) = c := by
  rw [liftL, subst_subst]; exact subst_ask_id c

theorem fix_forFin {α} (G : S.SymQ → S.P.Mu) {n} (c : Fin n → S.Sym α) (v : Fin n → α)
    (h : ∀ i, (liftR (c i) : S.SymM α).subst (fixG G) = pure (v i)) :
    (liftR (forFin c) : S.SymM _).subst (fixG G) = pure v := by
  induction n with
  | zero => exact congrArg Comp.pure (Subsingleton.elim _ _)
  | succ n ih =>
    have := ih (fun i => c i.succ) (fun i => v i.succ) fun i => h _
    simp only [liftR] at h this ⊢
    simp only [forFin, subst_bind, h, this, pure_bind]
    exact congrArg Comp.pure (Fin.cons_self_tail v)

theorem fix_symbols (G : S.SymQ → S.P.Mu) (h) (m : S.MG) :
    (liftR (forFin fun j => S.symbol h (m.1 j) (m.2 j)) : S.SymM _).subst (fixG G) =
      pure (symG G h m) :=
  fix_forFin G _ _ fun j => by
    unfold symbol symG; split_ifs <;> rfl

variable {kid : S.H.Kid} {b : Base kid} {ω : Ω S} {t : Log S.Q S.R}

/-- The table holds the hashes of the key and the outputs. -/
structure Tab (b : Base kid) (ω : Ω S) (t : Log S.Q S.R) : Prop where
  base : ∀ i, t.get (baseQ kid i) = some (b i)
  out : ∀ p, t.get (outQ b ω p) = some (ω (.inr p))

theorem Tab.mono (h : Tab b ω t) {t'} (e : t.Le t') : Tab b ω t' :=
  ⟨fun i => e _ _ (h.base i), fun p => e _ _ (h.out p)⟩

/-- The claimed output is right. -/
def Right (b : Base kid) (ω : Ω S) (tag : S.H.Tag) (input : S.H.Input) (out : S.H.Out) : Prop :=
  b.h tag ≠ none ∧ b.x tag input ≠ 0 ∧ ω (.inr (tag, input)) = out

theorem Tab.ht (h : Tab b ω t) (tag) : run (α := S.H.RT) (ro (unif S.R)) (hash (.ht kid tag)) t =
    PMF.pure (b (.inl tag), t) := (run_ask ..).trans (ro_of_some _ (h.base (.inl tag)))
theorem Tab.h1 (h : Tab b ω t) (tag i) :
    run (α := S.H.R1) (ro (unif S.R)) (hash (.h1 kid tag i)) t = PMF.pure (b (.inr (tag, i)), t) :=
  (run_ask ..).trans (ro_of_some _ (h.base (.inr (tag, i))))
theorem Tab.h2 (h : Tab b ω t) {tag g} (e : b.h tag = some g) (i) :
    run (α := S.H.Out) (ro (unif S.R))
      (hash (.h2 kid tag i (syms ω (g, b.x tag i) : S.P.Mu))) t = PMF.pure (ω (.inr (tag, i)), t) := by
  obtain rfl : (b.h tag).getD 0 = g := by simp [e]
  have := h.out (tag, i)
  exact (run_ask ..).trans (ro_of_some _ this)

open Classical in
theorem run_check (h : Tab b ω t) (tag input out) :
    ((checkMS kid tag input out).subst (fixG (syms ω))).run (ro (unif S.R)) t =
      PMF.pure (decide (Right b ω tag input out), t) := by
  simp only [checkMS, subst_bind, fix_left, run_bind, h.ht, PMF.pure_bind]
  have e : S.H.toH (b (.inl tag)) = b.h tag := rfl
  rw [e]
  cases hh : b.h tag with
  | none => simp [Right, hh]
  | some g =>
    simp only [subst_bind, fix_left, run_bind, h.h1, PMF.pure_bind]
    have : ∀ q : S.SymQ, (liftR (ask q : S.Sym _) : S.SymM S.P.F).subst (fixG (syms ω)) =
        pure (syms ω q : S.P.F) := fun _ => rfl
    simp only [this, pure_def, run_pure, PMF.pure_bind]
    change ((if b.x tag input = 0 ∨ (syms ω (g, b.x tag input) : S.P.F) = 0 then _ else _ :
      S.SymM Bool).subst _).run _ t = _
    simp only [mu_ne_zero, or_false]
    split_ifs with h0
    · simp [Right, h0]
    · have := h.h2 hh input
      simp only [Base.x] at this
      simp [Right, h0, hh, fix_left, this, PMF.pure_map]

theorem run_checks (h : Tab b ω t) (tag) (l : List (S.H.Input × S.H.Out)) :
    ∀ o ∈ (((allC (l.map fun io => checkMS kid tag io.1 io.2)).subst (fixG (syms ω))).run
      (ro (unif S.R)) t).support, o.1 = true → ∀ io ∈ l, Right b ω tag io.1 io.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, allC, subst_bind, run_bind, run_check h, PMF.pure_bind,
      PMF.mem_support_bind_iff]
    rintro o ⟨u, hu, ho⟩ e
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact List.forall_mem_cons.2 ⟨e.1, ih u hu e.2⟩

/-- The real game with hidden points as one oracle. -/
noncomputable abbrev gR (b : Base kid) (ω : Ω S) := compose (Hide.real (G := hide b) ω) roP

variable {st : (hide b).St}

theorem gR_ask (q : S.Q) : (Hide.ask q).run (gR b ω) (st, t) =
    (ro (unif S.R) q t).map fun o => (o.1, st, o.2) := by
  simp [Hide.ask, compose, Hide.real, askP, roP, PMF.map_comp, Function.comp_def]

theorem gR_reveal (h A) : (reveal b h A).run (gR b ω) (st, t) =
    PMF.pure (show_ st.ρ ω (revSet b h A), { st with ρ := show_ st.ρ ω (revSet b h A) }, t) := by
  simp [reveal, compose, Hide.real, PMF.pure_map]

theorem show_empty (ρ : Hidden.Part (N (S := S))) (h) : show_ ρ ω (revSet b h ∅) = ρ := by
  funext j
  have : j ∉ revSet b h ∅ := by rcases j with j | j <;> exact fun e => by simpa using e.2
  simp [show_, this]

theorem gR_look : (reveal b 0 ∅).run (gR b ω) (st, t) = PMF.pure (st.ρ, st, t) := by
  rw [gR_reveal, show_empty]

theorem gR_bet (p out) : (bet b p out).run (gR b ω) (st, t) =
    PMF.pure ((), st.bet fun ω => ω (.inr p) = out, t) := by
  simp [bet, compose, Hide.real, PMF.pure_map]

theorem gR_hide {k} (x : (hide b).Pt k) (h : st.ent k = none) :
    (ask (Q := (hide b).X) (R := (hide b).XR) (.hide k x)).run (gR b ω) (st, t) =
      (ro (unif S.R) (x.pt ω) t).map fun o => (x.eq ω o.1, st.put (x.ent (x.eq ω o.1)), o.2) := by
  simp [compose, Hide.real, askP, roP, PMF.map_comp, Function.comp_def, h]

theorem won_bet {φ} (h : st.won ω) : (st.bet φ).won ω := by
  unfold Hide.St.bet; split_ifs
  · obtain ⟨ψ, a, e⟩ := h; exact ⟨ψ, .tail _ a, e⟩
  · exact h

theorem gR_won (y) (s : (hide b).St × Log S.Q S.R) (h : s.1.won ω) :
    ∀ o ∈ (gR b ω y s).support, o.2.1.won ω := by
  intro o ho
  rcases y with q | ⟨A, hA⟩ | ⟨k, x⟩ | φ <;>
    simp only [gR, compose, Hide.real, PMF.support_map, Set.mem_image] at ho <;>
    obtain ⟨u, hu, rfl⟩ := ho
  · simp only [run_map, PMF.support_map, Set.mem_image] at hu; obtain ⟨_, -, rfl⟩ := hu; exact h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; exact h
  · split_ifs at hu
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; exact h
    · simp only [run_map, PMF.support_map, Set.mem_image] at hu; obtain ⟨_, -, rfl⟩ := hu; exact h
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; exact won_bet h

/-- A bet on an output that is not revealed counts. -/
theorem bet_won {p out} (h : st.ρ (.inr p) = none) (e : ω (.inr p) = out) :
    (st.bet fun ω => ω (.inr p) = out).won ω := by
  have : Hidden.Valid st.ρ (fun ω => ω (.inr p) = out) (hide b).β :=
    Hidden.Valid.of_unique (M := N) (.inr p) h fun ω _ v v' a a' => by
      simp only [Function.update_self] at a a'; exact a.trans a'.symm
  exact ⟨fun ω => ω (.inr p) = out, by simp [Hide.St.bet, this], e⟩

theorem bet_eq (φ) : (st.bet φ).ρ = st.ρ ∧ (st.bet φ).ent = st.ent := by
  unfold Hide.St.bet; split_ifs <;> exact ⟨rfl, rfl⟩

/-- The two servers agree. `m` requests may still come. -/
structure Agree (b : Base kid) (ω : Ω S) (qE m : ℕ) (x : S.WState × Log S.Q S.R)
    (y : HState S × (hide b).St × Log S.Q S.R) : Prop where
  state : x.1 = y.1.1
  log : x.2 = y.2.2
  tab : Tab b ω x.2
  cons : Cons y.2.1.ρ ω
  free : ∀ t c, y.1.2 t c = none → y.2.1.ent (.inr (t, c)) = none
  hon : ∀ t c d, y.1.2 t c = some d → ∃ h μ, b.h t = some h ∧ x.1.seen t c = some μ ∧
    x.2.get (chkQ kid (syms ω) t c h μ) = some d
  rev : ∃ rev : S.H.Tag → Finset S.P.F, (∀ t, (rev t).card ≤ x.1.cnt t * S.P.nMain) ∧
    ∀ p, y.2.1.ρ (.inr p) ≠ none → ∃ t, b.h t = some (b.pt p).1 ∧ (b.pt p).2 ∈ rev t
  sum : ∑ t, x.1.cnt t + m ≤ qE

theorem Agree.grow {qE m s s' st t t'} (h : Agree b ω qE m (s, t) (s', st, t')) {u}
    (e : t.Le u) : Agree b ω qE m (s, u) (s', st, u) :=
  ⟨h.state, rfl, h.tab.mono e, h.cons, h.free, fun t c d a =>
    let ⟨g, μ, x, y, z⟩ := h.hon t c d a; ⟨g, μ, x, y, e _ _ z⟩, h.rev, h.sum⟩

theorem agree_ask {qE m s s'} (q : S.Q) (t t') (h : Agree b ω qE m (s, t) (s', t')) :
    Lift (fun o o' => o.1 = o'.1 ∧ Agree b ω qE m (s, o.2) (s', o'.2)) 0
      ((ask q).run (ro (unif S.R)) t) ((Hide.ask q).run (gR b ω) t') := by
  obtain ⟨st, t'⟩ := t'
  obtain rfl : t = t' := h.log
  rw [gR_ask, run_ask]
  exact Lift.map_right (Lift.refl _ fun o ho => ⟨rfl, h.grow (ro_le _ ho)⟩)

theorem symG_main (ρ : Hidden.Part N) (h) (m : S.MG) (ω') (i) :
    symG (syms (fill (show_ ρ ω (revSet b h (pts m))) ω')) h m (S.P.main i) =
      symG (syms ω) h m (S.P.main i) := by
  unfold symG syms
  rw [Hidden.fill_of_some (v := ω _)]
  exact if_pos ⟨rfl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩

theorem cons_show {ρ : Hidden.Part N} (hρ : Cons ρ ω) (A) : Cons (show_ ρ ω A) ω := fun j v e => by
  unfold show_ at e; split_ifs at e
  exacts [Option.some.inj e, hρ j v e]

open Classical in
theorem Agree.next {qE m s hon st t} (h : Agree b ω qE (1 + m) (s, t) ((s, hon), st, t)) {tag g}
    (hg : b.h tag = some g) (ct) {μ μ₀ : S.MG} (hμ : μ = (s.seen tag ct).getD μ₀) :
    Agree b ω qE m (next s tag ct μ, t)
      ((next s tag ct μ, hon), { st with ρ := show_ st.ρ ω (revSet b g (pts μ)) }, t) := by
  refine ⟨rfl, rfl, h.tab, cons_show h.cons _, h.free, fun t c d a => ?_, ?_, ?_⟩
  · obtain ⟨g, ν, x, y, z⟩ := h.hon t c d a
    refine ⟨g, ν, x, ?_, z⟩
    simp only [G9.next]
    split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rw [hμ, show s.seen t c = some ν from y]; rfl
    · exact y
  · obtain ⟨rev, a, e⟩ := h.rev
    refine ⟨Function.update rev tag (rev tag ∪ pts μ), fun t => ?_, fun p hp => ?_⟩
    · by_cases ht : t = tag
      · subst ht
        simp only [G9.next, Function.update_self, add_mul, one_mul]
        exact (Finset.card_union_le _ _).trans
          (add_le_add (a t) (Finset.card_image_le.trans (by simp)))
      · simpa [G9.next, ht] using a t
    · by_cases hp' : (.inr p : J S) ∈ revSet b g (pts μ)
      · exact ⟨tag, hg.trans (congrArg some hp'.1.symm), by simp [hp'.2]⟩
      · obtain ⟨t, x, y⟩ := e p (by simpa [show_, hp'] using hp)
        refine ⟨t, x, ?_⟩
        by_cases ht : t = tag
        · subst ht; simp [y]
        · simpa [ht] using y
  · have := h.sum
    simp only [G9.next] at this ⊢
    rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tag), ← Finset.sdiff_singleton_eq_erase] at this
    omega

theorem agree_step (hl : Folds S) (k : S.Pub) (b : Base k.kid) (ω : Ω S) (qE : ℕ)
    (y : S.Q ⊕ S.WitQ) (m s s') (h : Agree b ω qE (Sum.elim (fun _ => 0) WitQ.wE y + m) s s') :
    Lift (fun o o' => o'.2.1.won ω ∨ o.1.1 = o'.1.1 ∧ Agree b ω qE m (o.1.2, o.2) (o'.1.2, o'.2)) 0
      (((witServer k y s.1).subst (fixG (syms ω))).run (ro (unif S.R)) s.2)
      ((srvH hl k b y s'.1).run (gR b ω) s'.2) := by
  classical
  obtain ⟨s, t⟩ := s
  obtain ⟨⟨s', hon⟩, st, t'⟩ := s'
  obtain rfl : s = s' := h.state
  obtain rfl : t = t' := h.log
  rcases y with q | ⟨tag, ct, w⟩ | ⟨tag, input, out⟩
  · simp only [witServer, srvH, subst_map, fix_left, run_map]
    exact Lift.map_iff ((agree_ask q _ _ (by simpa using h)).mono (fun _ _ e => .inr e) le_rfl)
  · have h₀ : Agree b ω qE m (s, t) ((s, hon), st, t) :=
      { h with sum := le_trans (by simp) h.sum }
    simp only [witServer, srvH, subst_bind, fix_left, run_bind, h.tab.ht, PMF.pure_bind]
    rw [show S.H.toH (b (.inl tag)) = b.h tag from rfl]
    cases hg : b.h tag with
    | none => exact Lift.pure (.inr ⟨rfl, h₀⟩)
    | some g =>
      by_cases hw : w.Short k.full g ct
      swap; · simp only [hw, not_false_eq_true, if_true]; exact Lift.pure (.inr ⟨rfl, h₀⟩)
      simp only [hw, not_true_eq_false, if_false, subst_bind, fix_left, run_bind, gR_reveal,
        PMF.pure_bind]
      generalize hμ : (s.seen tag ct).getD (w.mu, w.gamma k.full ct) = μ
      have h₁ := Agree.next h hg ct hμ.symm
      simp only [fix_symbols, pure_def, run_pure, PMF.pure_bind, symG_main, respondSym]
      split_ifs with hn
      · simp only [run_pure, PMF.pure_bind]; exact Lift.pure (.inr ⟨rfl, h₁⟩)
      have fin : ∀ d u st', t.Le u → u.get (chkQ k.kid (syms ω) tag ct g μ) = some d →
          st'.ρ = show_ st.ρ ω (revSet b g (pts μ)) →
          (∀ t c, ¬ (t = tag ∧ c = ct) → st'.ent (.inr (t, c)) = st.ent (.inr (t, c))) →
          Agree b ω qE m (next s tag ct μ, u) ((next s tag ct μ,
            fun t c => if t = tag ∧ c = ct then some d else hon t c), st', u) :=
        fun d u st' a e e₁ e₂ => by
          have h₂ := h₁.grow a
          refine ⟨rfl, rfl, h₂.tab, e₁ ▸ h₂.cons, fun t c x => ?_, fun t c d' x => ?_,
            e₁ ▸ h₂.rev, h₂.sum⟩ <;> simp only at x <;> split_ifs at x with z
          · exact (e₂ t c z).trans (h.free t c x)
          · obtain ⟨rfl, rfl⟩ := z
            exact ⟨g, μ, hg, by simp [G9.next], x ▸ e⟩
          · exact h₂.hon t c d' x
      cases hd : hon tag ct with
      | some d =>
        obtain ⟨g', ν, x, y, z⟩ := h.hon tag ct d hd
        obtain rfl : g = g' := Option.some.inj (hg.symm.trans x)
        obtain rfl : ν = μ := by rw [← hμ, show s.seen tag ct = some ν from y]; rfl
        simp only [run_bind, hash, run_ask]
        erw [ro_of_some _ z]
        simp only [PMF.pure_bind, Option.elim, run_map, pure_def, subst_pure, run_pure, PMF.pure_map]
        refine Lift.pure ?_
        exact .inr ⟨rfl, fin d t _ (.refl _) z rfl fun _ _ _ => rfl⟩
      | none =>
        simp only [Option.elim, run_map, run_bind, hash, PMF.bind_bind]
        erw [gR_hide (st := { st with ρ := show_ st.ρ ω (revSet b g (pts μ)) }) _ (h.free tag ct hd), run_ask]
        rw [PMF.map_comp]
        refine Lift.bind_same _ fun o ho => ?_
        simp only [run_pure, subst_pure, PMF.pure_bind]
        refine Lift.pure (.inr ⟨rfl, fin _ _ _ (ro_le _ ho) (ro_get _ ho) rfl fun t c z => ?_⟩)
        exact Function.update_of_ne (by simpa using z) _ _
  · have h₀ : Agree b ω qE m (s, t) ((s, hon), st, t) := by simpa [WitQ.wE] using h
    simp only [witServer, srvH, subst_map, run_map, run_check h.tab, PMF.pure_map]
    split_ifs with e
    · refine Lift.pure (.inr ⟨decide_eq_false ?_, h₀⟩)
      exact fun r => e.elim r.1 r.2.1
    rw [not_or] at e
    rw [run_bind, gR_look, PMF.pure_bind]
    cases hz : st.ρ (.inr (tag, input)) with
    | some o =>
      simp only [hz]
      refine Lift.pure (b := ((decide (o = out), s, hon), st, t))
        (Or.inr ⟨decide_eq_decide.2 ?_, h₀⟩)
      simp [Right, e.1, e.2, h.cons _ _ hz]
    | none =>
      simp only [hz, run_map, gR_bet, PMF.pure_map]
      by_cases hr : ω (.inr (tag, input)) = out
      · exact Lift.pure (.inl (bet_won hz hr))
      · refine Lift.pure (.inr ⟨decide_eq_false fun r => hr r.2.2, ?_⟩)
        have := bet_eq (st := st) fun ω => ω (.inr (tag, input)) = out
        exact ⟨rfl, rfl, h₀.tab, by simpa only [this.1] using h₀.cons,
          by simpa only [this.2] using h₀.free, h₀.hon, by simpa only [this.1] using h₀.rev, h₀.sum⟩

end Sylvanite.Suite.G9
