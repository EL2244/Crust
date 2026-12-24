import Sylvanite.Proof.Math.Quantum.G9Step
/-! A forgery means a collision or a bet won. -/
open ENNReal
namespace Sylvanite.Suite.G9
open Quantum Params
open Sylvanite.Comp hiding pure
open Hidden (fill show_ Cons)
variable {S : Suite} {M : Reg S.Q} {A : S.WAdv M} {qH qE qV : ℕ}

section
variable {kid : S.H.Kid} {b : Base kid} {ω : Ω S} {t : Log S.Q S.R}

theorem tab_start (L : Log S.Q S.R) : Tab b ω ((st₀ b).all ω ++ (b.tab ++ L)) where
  base i := by
    have h₁ : ((st₀ b).all ω).get (baseQ kid i) = none :=
      Option.eq_none_iff_forall_ne_some.2 fun r e => by
        obtain ⟨k, a, -, e⟩ := Hide.get_all.1 e
        have := a.key ω
        rw [e] at this
        rcases i with i | i <;> cases this
    have h₂ : b.tab.get (baseQ kid i) = some (b i) := by
      refine Log.get_of_mem ?_ (List.mem_map.2 ⟨i, by simp, rfl⟩)
      rw [List.NodupKeys, List.keys, Base.tab, List.map_map]
      refine (Finset.nodup_toList _).map ?_
      rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) e <;> simp_all [baseQ]
    rw [Hide.get_append, Hide.get_append, h₁, h₂]; rfl
  out p := by
    rw [Hide.get_append, (Hide.get_all (s := st₀ b)).2 ⟨.inl p, outEnt b p, rfl, rfl⟩]; rfl

theorem run_readAll (l : List S.Q) (t : Log S.Q S.R) :
    ∀ o ∈ ((readAll ask l).run (ro (unif S.R)) t).support, ∀ q ∈ l, ∀ r, t.get q = some r →
      o.1 q = r := by
  induction l generalizing t with
  | nil => simp
  | cons q l ih =>
    simp only [readAll, run_bind, run_ask, PMF.mem_support_bind_iff]
    rintro o ⟨u, hu, v, hv, ho⟩ q' hq' r e
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    by_cases h : q' = q
    · subst h
      rw [ro_of_some _ e] at hu
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu
      simp
    · simp only [Function.update_of_ne h]
      exact ih _ v hv q' ((List.mem_cons.1 hq').resolve_left h) r (ro_le _ hu _ _ e)

/-- If a one-more forgery has only outputs that are right and were revealed, two watched hashes collide. -/
theorem collide (hu : S.P.e = 0 → Subsingleton S.H.Tag) {qE m s y}
    (h : Agree b ω qE m (s, t) y) {fg : S.Forgery} (ho : S.OneMore s.cnt fg)
    (hr : ∀ io ∈ fg.2, Right b ω fg.1 io.1 io.2 ∧ y.2.1.ρ (.inr (fg.1, io.1)) ≠ none)
    {H : ∀ q, S.R q} (hH : ∀ i, baseQ kid i ∈ watch kid (some fg, s) → H (baseQ kid i) = b i) :
    Collide (watch kid (some fg, s)) H := by
  classical
  by_contra hc
  simp only [Collide, not_exists, not_and] at hc
  have mT : ∀ t, t = fg.1 ∨ s.cnt t ≠ 0 → baseQ kid (.inl t) ∈ watch kid (some fg, s) := fun t e => by
    simp only [watch, ho, if_true, List.mem_append, List.mem_map]
    exact .inl ⟨t, by simpa using e, rfl⟩
  have mI : ∀ io ∈ fg.2, baseQ kid (.inr (fg.1, io.1)) ∈ watch kid (some fg, s) := fun io e => by
    simp only [watch, ho, if_true, List.mem_append, List.mem_map]
    exact .inr ⟨io, e, rfl⟩
  obtain ⟨rev, card, hrev⟩ := h.rev
  have := Finset.card_le_card_of_injOn (s := (fg.2.map Prod.fst).toFinset) (t := rev fg.1)
    (fun i => b.x fg.1 i) (fun i hi => by
      obtain ⟨io, a, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      obtain ⟨t', x, z⟩ := hrev _ (hr io a).2
      obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 (hr io a).1.1
      by_cases e : t' = fg.1
      · exact e ▸ z
      have c : s.cnt t' ≠ 0 := fun c => by
        have := card t'
        simp only [c, zero_mul, Nat.le_zero, Finset.card_eq_zero] at this
        simp [this] at z
      have he : S.P.e ≠ 0 := fun he => e ((hu he).elim _ _)
      simp only [Base.pt, hg, Option.getD_some] at x
      refine (hc _ (mT t' (.inr c)) _ (mT _ (.inl rfl)) (by simpa using e) ?_ ?_).elim <;>
        simp only [hH _ (mT t' (.inr c)), hH _ (mT _ (.inl rfl)), val, he, if_false]
      · rw [show S.H.toH (b (.inl t')) = some g from x]; simp
      · rw [show S.H.toH (b (.inl t')) = some g from x, show S.H.toH (b (.inl fg.1)) = some g from hg])
    fun i hi j hj e => by
      obtain ⟨io, a, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
      obtain ⟨io', a', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
      by_contra n
      refine hc _ (mI io a) _ (mI io' a') (by simpa using n) ?_ ?_ <;>
        simp only [hH _ (mI io a), hH _ (mI io' a'), val]
      · simp
      · exact congrArg (fun x => some (Sum.inr (fg.1, x))) e
  rw [List.toFinset_card_of_nodup ho.2, List.length_map, ho.1] at this
  exact absurd (this.trans (card _)) (by simp)

theorem length_watch {s : S.WState} {qE} (h : ∑ t, s.cnt t ≤ qE) (o : Option S.Forgery) :
    (watch kid (o, s)).length ≤ qE * (S.P.nMain + 1) + 2 := by
  classical
  unfold watch
  rcases o with _ | fg
  · simp
  simp only
  split_ifs with ho
  swap; · simp
  have h₁ : (Finset.univ.filter fun t => s.cnt t ≠ 0).card ≤ qE := by
    refine le_trans ?_ h
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun t _ => by split_ifs <;> omega
  have h₂ : s.cnt fg.1 ≤ qE := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans h
  have h₃ := Nat.mul_le_mul_right S.P.nMain h₂
  have := Finset.card_insert_le fg.1 (Finset.univ.filter fun t => s.cnt t ≠ 0)
  simp only [List.length_append, List.length_map, Finset.length_toList, ho.1, mul_add]
  omega

theorem pr_one {α} {p : PMF α} {E : α → Prop} (h : ∀ a ∈ p.support, E a) : 1 ≤ Pr p E := by
  rw [pr_eq_ex]
  exact (ex_const p 1).ge.trans (ex_mono _ fun a ha => by simp [h a ha])
end

theorem win_le (hu : S.P.e = 0 → Subsingleton S.H.Tag) (hl : Folds S) (hA : A.Bounded qH qE qV) (k : S.Pub) (b : Base k.kid) (ω : Ω S)
    (L : Log S.Q S.R) :
    Pr (Sylvanite.out (unif S.R) (den ask (runG (syms ω) A k) >>= final (syms ω) k.kid)
        ((st₀ b).all ω ++ (b.tab ++ L))) (· = true) ≤
      Pr (Sylvanite.out (unif S.R) (den ask (collG (syms ω) A k (qE * (S.P.nMain + 1) + 2)))
        ((st₀ b).all ω ++ (b.tab ++ L))) (fun o => Collide o.1 o.2) +
      Pr (Hide.play (playH hl A k b) (st₀ b) (b.tab ++ L) ω) fun o => o.2.won ω := by
  classical
  set L₀ := (st₀ b).all ω ++ (b.tab ++ L)
  set n := qE * (S.P.nMain + 1) + 2
  have e₁ := run_den_under (M := M) ask (fun q s => (witServer k q s).subst (fixG (syms ω)))
    (ro (unif S.R)) (A k) pure ⟨fun _ => 0, fun _ _ => none⟩ L₀
  have e₂ := run_den_under (M := M) ask (fun q s => (witServer k q s).subst (fixG (syms ω)))
    (ro (unif S.R)) (A k) (fun o => ((watch k.kid o).take n, ·) <$>
      readAll ask ((watch k.kid o).take n)) ⟨fun _ => 0, fun _ _ => none⟩ L₀
  have e₃ := run_den_under (M := M) Hide.ask (srvH hl k b) (gR b ω) (A k) (fun o => lastBet b o.1)
    (⟨fun _ => 0, fun _ _ => none⟩, fun _ _ => none) (st₀ b, L₀)
  have e₁' : runG (syms ω) A k = runG (syms ω) A k >>= fun o => inProg (pure o) := (bind_pure _).symm
  rw [run_compose] at e₃
  have e₄ : Pr (Hide.play (playH hl A k b) (st₀ b) (b.tab ++ L) ω) (fun o => o.2.won ω) =
      Pr (PMF.map (fun o => (o.1.1, o.1.2, o.2))
        (((den Hide.ask (playH hl A k b)).sim (Hide.real ω) (st₀ b)).run roP L₀))
        fun o => o.2.1.won ω := by rw [Hide.play, Privacy.Pr_map, Privacy.Pr_map]
  rw [e₄, playH, e₃, Sylvanite.out, Sylvanite.out, Privacy.Pr_map, Privacy.Pr_map, run_bind, e₁', collG,
    bind_map_left, runG, e₁, e₂, PMF.bind_bind, pr_bind_ex, pr_bind_ex, pr_bind_ex]
  have lift := world_lift (M := M) (hash := ask) (hash' := Hide.ask)
    (k := fun q s => (witServer k q s).subst (fixG (syms ω))) (k' := srvH hl k b)
    (Sum.elim (fun _ => 0) WitQ.wE) (Agree b ω qE) (fun t => t.1.won ω) (gR_won (b := b))
    (fun m s s' q t t' h => agree_ask q t t' h) (agree_step hl k b ω qE) (hA k).2.1
    (s := (⟨fun _ => 0, fun _ _ => none⟩, L₀))
    (s' := ((⟨fun _ => 0, fun _ _ => none⟩, fun _ _ => none), st₀ b, L₀))
    ⟨rfl, rfl, tab_start L, fun _ _ e => (by cases e), fun _ _ _ => rfl, fun _ _ _ e => (by cases e),
      ⟨fun _ => ∅, (by simp), fun _ e => (e rfl).elim⟩, by simp⟩ M.init
  refine (ex_mono _ fun a _ => le_add_tsub).trans ((ex_add _ _ _).le.trans (add_le_add le_rfl ?_))
  refine (lift _ _ (fun a => tsub_le_self.trans (Privacy.Pr_le_one _ _)) ?_).trans (add_zero _).le
  rintro ⟨fg, ψ, s, t⟩ ⟨fg', ψ', s', st, t'⟩ (h | ⟨rfl, m, h⟩)
  · exact (tsub_le_self.trans (Privacy.Pr_le_one _ _)).trans
      (pr_one (run_inv _ (fun t : (hide b).St × _ => t.1.won ω) (gR_won (b := b)) _ _ h))
  simp only [pure_def, run_pure, PMF.pure_bind]
  by_cases hw : ∃ f ∈ fg, S.OneMore s.cnt f ∧ ∀ io ∈ f.2, Right b ω f.1 io.1 io.2
  swap
  · refine (tsub_le_self.trans (pr_eq_zero fun o ho e => hw ?_).le).trans zero_le
    rcases fg with _ | f <;> simp only [final] at ho
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; cases e
    split_ifs at ho with h1
    · exact ⟨f, rfl, h1, run_checks h.tab _ _ o ho e⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho; cases e
  obtain ⟨f, rfl, ho, hr⟩ := hw
  by_cases hx : ∃ g ∈ some f, ∃ io ∈ g.2, st.ρ (.inr (g.1, io.1)) = none
  · refine (tsub_le_self.trans (Privacy.Pr_le_one _ _)).trans (pr_one ?_)
    rw [lastBet, run_bind, gR_look, PMF.pure_bind, dif_pos hx, gR_bet]
    intro o ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    have e : f = hx.choose := Option.some.inj hx.choose_spec.1
    exact bet_won hx.choose_spec.2.choose_spec.2
      ((e ▸ hr :) _ hx.choose_spec.2.choose_spec.1).2.2
  · refine (tsub_eq_zero_of_le ((Privacy.Pr_le_one _ _).trans (pr_one ?_))).le.trans zero_le
    rw [List.take_of_length_le (length_watch (le_trans (Nat.le_add_right _ _) h.sum) _), run_map]
    simp only [PMF.support_map, Set.mem_image]
    rintro _ ⟨o, ho', rfl⟩
    exact collide hu h ho (fun io a => ⟨hr io a, fun e => hx ⟨f, rfl, io, a, e⟩⟩) fun i hi =>
      run_readAll _ _ o ho' _ hi _ (h.tab.base i)

end Sylvanite.Suite.G9
