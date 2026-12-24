import LargeTables.Proof.Engine.Ends.Pass

/-! The public program on the simulator's values lies below the ideal world, off bad and unsound logs. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common Setting
open scoped ENNReal
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {ω : Omega G}

def Twins (C C' : Finset G.H) (X : G.Profile) (ω : Omega G) (a : Pub G × Log G) (t : G.Sim × G.Func × Tab (Hash.Ans G)) : Prop :=
  t.2.2 = a.1.tab ∧ Twin C C' X ω a.1 t.1 t.2.1

theorem ideal_step (hX : ∀ x y, X x = some y → y.prog.Good) (facts : ∀ z τ, Reach C C' X z τ → ¬ z.clash → Facts C X z τ) (c : G.Call) (a : Pub G × Log G)
    (t : G.Sim × G.Func × Tab (Hash.Ans G)) (hs : Reach C C' X a.1 a.2) (good : a.1.Good) (hr : Twins C C' X ω a t)
    (F : Call.Ans G c × Pub G × Log G → ℝ≥0∞) (F' : Call.Ans G c × G.Sim × G.Func × Tab (Hash.Ans G) → ℝ≥0∞)
    (le : ∀ r a' t', Twins C C' X ω a' t' → F (r, a') ≤ F' (r, t')) (zero : ∀ r a', Dead C C' X ω a' → F (r, a') = 0) :
    mean (host C C' X true ω c a) F ≤ mean (under (fh C C' X) (front C C' X) c t) F' := by
  obtain ⟨z, τ⟩ := a
  obtain ⟨s, Fn, T⟩ := t
  obtain ⟨rfl, h⟩ : T = z.tab ∧ Twin C C' X ω z s Fn := hr
  have b : Base z := base hs
  have f : Facts C X z τ := facts z τ hs good.1
  rw [under, mean_map]
  dsimp only
  cases c with
  | hash y =>
    simp only [front]
    rw [mean_host, whole, mean_ask, mean_lawWith_map, mean_adv, adversary, mean_lawWith_map, lawWith_call]
    refine mean_mono _ fun r hr => le _ _ _ ⟨rfl, { h with records := fun rid B e => ?_ }⟩
    exact ⟨(ask_step (X := X) (b := z.clash) y hr).1 _ _ (h.records rid B e).1, (h.records rid B e).2⟩
  | fix k =>
    simp only [front]
    rw [mean_host, whole, mean_lawWith_map, mean_adv, adversary, mean_lawWith_pure, mean_lawWith_pure]
    exact le _ _ _ ⟨rfl, { h with parties := by rw [h.parties]; rfl, ready := ⟨fun _ => rfl, fun _ => trivial⟩ }⟩
  | store ρ l y =>
    simp only [front]
    rw [mean_host, whole, mean_lawWith_map, mean_user, user, mean_lawWith_pure, mean_lawWith_pure]
    exact le _ _ _ ⟨rfl, { h with store := congrArg (·.put ρ l y) h.store }⟩
  | result i n =>
    simp only [front]
    rw [mean_host, whole, mean_lawWith_map, mean_user, user, mean_lawWith_pure, mean_lawWith_pure, h.results]
    exact le _ _ _ ⟨rfl, h⟩
  | draw i =>
    simp only [front]
    rw [mean_host, whole, mean_lawWith_map, mean_user, user]
    by_cases d : i ∉ C ∧ z.known.isSome
    · rw [if_pos d, if_pos (And.intro d.1 (h.ready.2 d.2)), mean_lawWith_map, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_sample]
      exact mean_mono _ fun r _ => le _ _ _ ⟨rfl, { h with salts := congrArg (·.draw i r) h.salts }⟩
    · rw [if_neg d, if_neg fun e : i ∉ C ∧ Fn.ready => d ⟨e.1, h.ready.1 e.2⟩, mean_lawWith_pure, mean_lawWith_pure]; exact le _ _ _ ⟨rfl, h⟩
  | start i x priv =>
    simp only [front]
    rw [mean_lawWith_seq, mean_user]
    cases hx : X x with
    | none => rw [mean_host]; simp only [whole, user, hx, mean_lawWith_pure]; exact le _ _ _ ⟨rfl, h⟩
    | some y =>
      simp only [user, hx, h.salts, h.store, ← h.memory]
      by_cases hc : z.salts.newest i = some (y.salt i) ∧ ∀ ρ w, (y.prog.given i z.store (z.memory i) ρ w).isSome
      · rw [start_eq true ω priv τ hx hc, if_pos hc, mean_lawWith_map, lawWith_call]
        obtain ⟨k, blank, -⟩ := b.newest i (by simp [hc.1])
        refine mean_mono _ fun r hr => ?_
        obtain ⟨grow, new, -⟩ := ask_step (X := X) (b := z.clash) _ hr
        dsimp only
        generalize hz : (Pub.begun { z with tab := r.2, clash := z.clash ∨ Clash X z.tab (.name x) r.1 } i (z.born C' i y r.1 priv)) = z₁
        by_cases dead : Dead C C' X ω (z₁.say i (z.salts.count i) (((z.born C' i y r.1 priv).as C' true i).message ((z₁.snap (z.born C' i y r.1 priv)).table C C' ω.1) i),
            τ ++ [⟨.send i (z.born C' i y r.1 priv) (z₁.snap (z.born C' i y r.1 priv)),
              ((z.born C' i y r.1 priv).as C' true i).message ((z₁.snap (z.born C' i y r.1 priv)).table C C' ω.1) i⟩])
        · exact (zero _ _ dead).le.trans zero_le
        obtain ⟨re, go, -⟩ : _ ∧ _ ∧ _ := by simpa only [Dead, not_or, not_not] using dead
        have f' := facts _ _ re go.1
        subst hz
        have cond : ((Fn.records r.1).getD { x, prog := y.prog }).x = x ∧ ((Fn.records r.1).getD { x, prog := y.prog }).priv i = none := by
          cases o : Fn.records r.1 with
          | none => exact ⟨rfl, rfl⟩
          | some B =>
            obtain ⟨r₁, -, r₄, -⟩ := h.records _ B o
            refine ⟨Hash.name.inj ((base re).inj go.1 _ _ _ _ _ (grow _ _ r₁) new rfl rfl), (r₄ i).trans ?_⟩
            cases u : z.run r.1 i with
            | none => simp only [Pub.past, u, Option.bind_none, Option.map_none]
            | some m =>
              obtain ⟨q, a, hq, e⟩ := f.run _ i m u
              have ne : m ≠ z.salts.count i := fun c => by rw [c, blank] at hq; cases hq
              have := (f'.runs i m q a ((put_ne _ _ fun c => ne c.2).trans hq)).named.1
              simp only [e, Pub.say, Pub.begun, Pub.born, update_self, Option.some.injEq] at this
              exact absurd this.symm ne
        rw [if_pos cond]
        dsimp only
        rw [mean_lawWith_seq, mean_adv, adversary, mean_lawWith_pure, mean_lawWith_seq, mean_adv, adversary, mean_lawWith_pure, mean_lawWith_pure]
        simp only [put_self, Option.bind_some, update_self, Option.getD_some, Parties.begin]
        have gv : s.given C' y.prog (fun ρ l => (z.store ρ l).map fun y j => if j ∈ C' then y j else 0) i = (z.born C' i y r.1 priv).fake := by
          funext ρ w; rw [← h.store]; exact h.given_eq (hc.2 ρ w)
        have tb : s.parties.table C C' y.prog = (z.snap (z.born C' i y r.1 priv)).table C C' ω.1 := by rw [h.parties]; exact parties_table k rfl
        rw [gv, tb]
        have := h.start (p := z.born C' i y r.1 priv) (b := z.clash ∨ Clash X z.tab (.name x) r.1)
          (m := ((z.born C' i y r.1 priv).as C' true i).message ((z.snap (z.born C' i y r.1 priv)).table C C' ω.1) i) f blank hx grow new rfl cond.1
        rw [h.salts, h.store] at this
        exact le _ _ _ ⟨rfl, this⟩
      · rw [mean_host]; simp only [whole, hx]; rw [if_neg hc, if_neg hc, mean_lawWith_pure, mean_lawWith_pure]
        simp only [mean_lawWith_pure]
        exact le _ _ _ ⟨rfl, h⟩
  | reply i n e =>
    simp only [front]
    rw [mean_lawWith_seq, mean_hashed, h.parties]
    by_cases hl : ∃ p, z.runs i n = some (p, .live)
    · obtain ⟨p, hp⟩ := hl
      have e₁ : (parties C' true ω z).runs i n = .live (p.as C' true i) := by simp only [parties, hp, face]
      rw [mean_reply b hp]
      refine reply_le true ω τ e hp F _ (fun s₁ τ' k => ?_) (fun L s₁ τ₁ k w => ?_) fun L s₁ τ₁ d k w => ?_
      · simp only [e₁, put_self, mean_lawWith_pure]
        rw [← h.parties]
        refine le _ _ _ ⟨rfl, h.replace (z' := s₁.set i n p .stopped) (p' := p) (a := .stopped) hp (fun e => by cases e) ?_ ?_ rfl rfl⟩
        · rcases k with rfl | k; exacts [rfl, by rw [k.frame]; rfl]
        · rcases k with rfl | k; exacts [fun _ _ => id, k.later.tab]
      · have w' : ¬ ((p.next L).as C' true i).taken = p.L.levels + 4 := fun x => w (by rw [Live.levels, k.next.1]; exact x)
        simp only [if_neg w', e₁, put_self, mean_lawWith_pure]
        rw [← h.parties]
        exact le _ _ _ ⟨rfl, h.replace (z' := (s₁.went C i n (p.next L)).say i n _) (p' := p.next L) (a := .live) hp (fun e => by cases e) (by rw [k.frame]; rfl) k.later.tab k.next.2.1 k.next.2.2.1⟩
      · obtain ⟨sum, y, rfl, rfl, rfl, t⟩ := took_last d k w
        have w' : ((p.next { p.L with taken := p.L.taken + 1 }).as C' true i).taken = p.L.levels + 4 := congrArg (· + 1) t
        simp only [if_pos w', e₁, put_self]
        rw [mean_lawWith_seq, mean_adv, ← h.parties]
        simp only [mean_lawWith_pure]
        exact pass_le hX h b f good.1 hp t τ₁ (fun r => F (.stop, r.1, r.2)) (fun r => F' (.stop, r)) (fun z' τ' s' F₁ k => le _ _ _ ⟨rfl, k⟩) fun a d => zero _ a d
    · have l : whole C C' X (.reply i n e) z = pure (.stop, z) := by
        simp only [whole]; split
        · rename_i p hp; exact absurd ⟨p, hp⟩ hl
        · rfl
      rw [mean_host, l, mean_lawWith_pure]
      refine (le _ _ (s, Fn, z.tab) ⟨rfl, h⟩).trans_eq ?_
      have e' : s = { s with parties := parties C' true ω z } := by rw [← h.parties]
      rcases o : z.runs i n with _ | ⟨p, _ | _ | _⟩
      case some.live => exact absurd ⟨p, o⟩ hl
      all_goals
        simp only [Parties.reply, parties, o, face, mean_lawWith_pure]
        exact congrArg (fun a => F' (.stop, a, Fn, z.tab)) e'

theorem stepIdeal (hF : StepFacts) : StepIdeal := by
  intro G C C' X η gv α A g
  rw [avg_eq, mean_unif_prod, Env.mean_law]
  have e : (func C C' X).answer = fh C C' X := by
    refine congrArg (under _) (funext fun c => ?_); cases c <;> rfl
  have st : (func C C' X).start = PMF.pure ({}, fun _ => none) := PMF.pure_map ..
  rw [st, e, simulated]
  refine le_trans ?_ (Eq.ge (mean_pure _ _))
  refine le_trans ?_ (mean_lawWith_sample_seq ..).ge
  refine mean_mono _ fun t _ => mean_le _ fun r _ => ?_
  refine le_trans ?_ ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)).ge
  refine le_trans (le_of_eq ?_) (run_le (Inv := fun s : Pub G × Log G => Reach C C' X s.1 s.2) (Bad := fun s : Pub G × Log G => ¬ (s.1.Good ∧ Sound C C' true (t, r) s.2))
    (Rel := Twins C C' X (t, r)) (fun c s hs r hr => (host_step true _ hs r hr).1) (fun c s hs hb r hr k => ?_)
    (fun c s u hs nb hr F F' h z => ideal_step (fun x y e => (gv.profile x y e).1) (hF G C C' X η gv) c s u hs (not_not.1 nb).1 hr F F' h fun r a d => z r a d) g A
    (s := ({}, [])) .start ⟨rfl, ?_⟩)
  · simp only [not_not]
  · obtain ⟨-, l, p⟩ := host_step true _ hs r hr
    exact hb ⟨l.good k.1, fun e he => k.2 e (p.subset he)⟩
  · exact ⟨rfl, fun _ _ => rfl, by simp, rfl, rfl, fun _ _ => rfl, fun _ _ _ => by simp, fun _ _ => rfl, rfl, fun _ _ _ e => (by cases e),
      fun i => funext fun g => (if_neg (by simp)).symm, fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ _ e => (by cases e), fun _ _ => rfl, fun _ _ e => (by cases e)⟩

end LargeTables.Engine.Ends
