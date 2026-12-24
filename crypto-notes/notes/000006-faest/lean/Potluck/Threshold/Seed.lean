import Potluck.Threshold.SeedRel
import Potluck.Threshold.SeedBad
/-! Hop 2: Game 1 and `outer` over `mid` are identical until the adversary guesses a seed or a pair key. -/
namespace Faest
open Prog hiding pure bind
namespace Thr
namespace Seeds
open Group
variable {G : Group} {α β : Type} (E : Env G) {s : State G} {o : Outer G} {c : Mid G}

/-- One query preserves the relation or sets the bad event. -/
def StepLe (q : Call G) (s : State G) (o : Outer G) (c : Mid G) : Prop :=
  ∀ (K1 : G.Api.R q × State G → Rat) (K2 : G.Api.R q × Outer G → Mid G → Rat),
    (∀ r, K1 r ≤ 1) → (∀ r o c, Bad o ∨ BadKey E o → 1 ≤ K2 (r, o) c) →
    (∀ r s o c, Rel E s o c → K1 (r, s) ≤ K2 (r, o) c) →
    ex E.H (oracles1 G E.k E.pk E.share E.keys q s) K1 ≤ X E (G.outer E.share E.keys q o) c K2

theorem le_X {p : Prog G.MidApi α} {f} {x : Rat} (h : ∀ a c, x ≤ f a c) : x ≤ X E p c f :=
  le_X_on E (all_of_forall (fun _ => trivial) p) fun a c _ => h a c

theorem step_expand (h : Rel E s o c) (sid p κ) : StepLe E (.expand sid p κ) s o c := by
  intro K1 K2 h1 hb hK
  obtain @⟨cor, t1, m1, seen, seeds, ses, votes, signed, t2, m2, live, ed, wf, ht, hm, hd⟩ := h
  simp only [oracles1, oracles, outer_expand, bind_eq, pure_eq, ex_bind, ex_pure]
  by_cases hx : sid ∈ live ∧ ((sid, p), κ) ∈ seeds
  · by_cases hc : p ∈ cor
    · rw [ite_eq_left ⟨hx.1, hc, hx.2⟩, lazily, ht sid p κ, ite_eq_left hx, X_bind, X_ask]
      simp only [mid, base, ite_eq_left hc]
      exact hK _ _ _ _ (.mk wf ht hm hd)
    · rw [ite_eq_right fun x => hc x.2.1, X_bind]
      exact Rat.le_trans (expect_le _ fun _ => h1 _) (le_X_on E (all_mem _ _ _) fun x c hm => hb _ _ _ (.inl ⟨_, hm, hx⟩))
  · rw [ite_eq_right fun x => hx ⟨x.1, x.2.2⟩, X_bind]
    exact expand_le E ht hx fun x t1 t2 ht => hK _ _ _ _ (.mk ⟨wf.live, wf.seeds⟩ ht hm hd)

theorem step_mask (h : Rel E s o c) (r i j key) : StepLe E (.mask r (i, j) key) s o c := by
  intro K1 K2 h1 hb hK
  obtain @⟨cor, t1, m1, seen, seeds, ses, votes, signed, t2, m2, live, ed, wf, ht, hm, hd⟩ := h
  simp only [oracles1, oracles, outer_mask, bind_eq, pure_eq, ex_bind, ex_pure]
  by_cases hx : IsKey E.keys (i, j) key
  · by_cases hc : i ∈ cor ∨ j ∈ cor
    · rw [ite_eq_left ⟨hx.1, hx.2, hc⟩, X_bind, X_ask]
      have e1 : (if i ∈ cor then i else j) ∈ cor := by split; assumption; exact hc.resolve_left ‹_›
      have e2 : G.pair (if i ∈ cor then i else j) (if i ∈ cor then j else i) = (i, j) := by
        split
        · exact ite_eq_left hx.1
        · exact (pair_comm _ _).trans (ite_eq_left hx.1)
      simp only [mid, e1, e2, not_true, ↓reduceIte, bind_eq, pure_eq, ex_bind, ex_pure, X_pure]
      exact edge_le E hm hx fun w m1 ed hm => hK _ _ _ _ (.mk wf ht hm hd)
    · rw [ite_eq_right fun x => hc x.2.2, X_bind]
      exact Rat.le_trans (expect_le _ fun _ => h1 _) (le_X_on E (all_mem _ _ _) fun x c hm => hb _ _ _ (.inr ⟨_, hm, hx⟩))
  · rw [ite_eq_right fun x => hx ⟨x.1, x.2.1⟩, X_bind]
    exact junk_le E hm hx fun x m1 m2 hm => hK _ _ _ _ (.mk ⟨wf.live, wf.seeds⟩ ht hm hd)

theorem step_presign (h : Rel E s o c) (sid shares cs) : StepLe E (.presign sid shares cs) s o c := by
  intro K1 K2 h1 hb hK
  obtain @⟨cor, t1, m1, seen, seeds, ses, votes, signed, t2, m2, live, ed, wf, ht, hm, hd⟩ := h
  simp only [oracles1, outer_presign, bind_eq, pure_eq]
  by_cases hc : sid ∈ seen ∨ ¬ sid.wellFormed <;> simp only [hc, ↓reduceIte]
  · exact hK _ _ _ _ (.mk wf ht hm hd)
  have hs : sid ∉ seen := fun x => hc (.inl x)
  have hl : sid ∉ live := fun x => hs (wf.live _ x)
  have hn : sid.wellFormed = true := Classical.byContradiction fun x => hc (.inr x)
  rw [ex_bind, X_bind, X_seeds, ((samples_bits _).vec _).ex]
  refine avg_mono fun κ => ?_
  cases G.sharesOk E.share sid cor shares <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [ex_bind, ex_pure, X_bind, X_pure, (samples_random _).ex, X_samples E (samples_random _)]
    exact expandAll_le E hl (fun x t1 t2 ht => avg_mono fun v =>
      hK _ _ _ _ (.mk (wf.failed sid κ t2) (ht.fail hl cor κ) hm hd)) _ _ ht
  rw [X_bind]
  by_cases hg : ∃ p ∈ honest cor sid, ∃ x, t2.lookup (sid, p, κ[p]) = some x
  · obtain ⟨p, hp, x, hx⟩ := hg
    exact Rat.le_trans (expect_le _ h1) (le_X E fun r c => hb _ _ _ (.inl ⟨_, lookup_mem hx,
      List.mem_cons_self, List.mem_append_left _ (mem_drawn.2 ⟨rfl, hp, rfl⟩)⟩))
  have hnd : (honest cor sid).Nodup := (of_decide_eq_true hn).2.1.sublist List.filter_sublist
  rw [ex_bind, X_ask, expandAll_new _ _ _ hnd _ fun p hp => by
    rw [ht sid p _, ite_eq_right fun x => hl x.1]
    exact Option.eq_none_iff_forall_ne_some.2 fun x hx => hg ⟨p, hp, x, hx⟩]
  simp only [mid, base, hd sid hl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_eq, pure_eq, ex_bind, ex_pure,
    X_pure, (samples_coins.vec _).ex, fill_honest]
  unfold ex
  rw [expect_avg_comm]
  refine avg_mono fun v => expect_mono _ fun pre => expect_mono _ fun rs => expect_mono _ fun rk => hK _ _ _ _ ?_
  have := ht.pass hl (fun _ _ e => hs (wf.seeds _ _ _ e)) cor κ v cs pre
  rw [fill_honest] at this
  refine .mk (wf.passed sid κ) this hm fun x hx => ?_
  rw [lookup_ite, ite_eq_right fun e => hx (List.mem_cons.2 (.inl e))]
  exact hd x fun e => hx (List.mem_cons_of_mem _ e)

theorem ex_ite_le {P : Prop} [Decidable P] {a b : Prog G.C.O α} {a' b' : Prog G.C.O β} {F F'}
    (h1 : ex E.H a F ≤ ex E.H a' F') (h2 : ex E.H b F ≤ ex E.H b' F') :
    ex E.H (if P then a else b) F ≤ ex E.H (if P then a' else b') F' := by split <;> assumption

theorem step_round1 (h : Rel E s o c) (sid p Q m) : StepLe E (.round1 sid p Q m) s o c := by
  intro K1 K2 _ _ hK
  have h0 := hK none _ _ _ h
  obtain @⟨cor, t1, m1, seen, seeds, ses, votes, signed, t2, m2, live, ed, wf, ht, hm, hd⟩ := h
  rw [outer_round1, X_bind, X_ask]
  simp only [oracles1, oracles, mid, bind_eq, pure_eq, X_pure]
  rcases ses.lookup sid with _ | ⟨pre, coins⟩
  · exact h0
  refine ex_ite_le E h0 ?_
  rw [ex_bind, ex_bind]
  refine expect_mono _ fun mu => ex_ite_le E h0 ?_
  rw [ex_bind, ex_bind]
  exact edges_le E hm _ fun w m1 ed hm => hK _ _ _ _ (.mk wf ht hm hd)

theorem step_round2 (h : Rel E s o c) (sid p msg a m) : StepLe E (.round2 sid p msg a m) s o c := by
  intro K1 K2 _ _ hK
  have h0 (r) := hK r _ _ _ h
  obtain @⟨cor, t1, m1, seen, seeds, ses, votes, signed, t2, m2, live, ed, wf, ht, hm, hd⟩ := h
  rw [outer_round2, X_bind, X_ask]
  simp only [oracles1, oracles, mid, base, bind_eq, pure_eq, X_pure, ex_bind, ex_pure]
  rcases ses.lookup sid with _ | ⟨pre, coins⟩
  · exact h0 _
  refine ex_ite_le E (h0 _) ?_
  simp only [ex_bind, ex_pure]
  exact expect_mono _ fun mu => expect_mono _ h0

theorem step_le (h : Rel E s o c) (q : Call G) : StepLe E q s o c := by
  cases q with
  | expand => exact step_expand E h _ _ _
  | mask r ij => exact step_mask E h _ ij.1 ij.2 _
  | presign => exact step_presign E h _ _ _
  | round1 => exact step_round1 E h _ _ _ _
  | round2 => exact step_round2 E h _ _ _ _ _
  | ro q => exact fun K1 K2 _ _ hK => hK (E.H q) s o c h
  | sign m r =>
    intro K1 K2 _ _ hK
    obtain ⟨wf, ht, hm, hd⟩ := h
    rw [outer_sign, X_bind, X_ask]
    simp only [oracles1, oracles, mid, base, bind_eq, pure_eq, ex_bind, ex_pure, X_pure]
    exact expect_mono _ fun σ => hK _ _ _ _ (.mk wf ht hm hd)
  | corrupt i =>
    intro K1 K2 _ _ hK
    obtain @⟨cor, t1, m1, seen, seeds, ses, votes, signed, t2, m2, live, ed, wf, ht, hm, hd⟩ := h
    by_cases hc : i ∈ cor ∨ G.f ≤ cor.length <;> simp only [oracles1, oracles, outer_corrupt, pure_eq, hc, ↓reduceIte]
    · exact hK _ _ _ _ (.mk wf ht hm hd)
    rw [X_bind, X_ask]
    simp only [mid, base, ite_eq_right fun e => hc (.inr e), bind_eq, pure_eq, ex_bind, ex_pure, X_pure]
    exact hK _ _ _ _ (.mk ⟨wf.live, wf.seeds⟩ ht hm hd)

theorem until_bad (P : α → Base G → List (Vote G) → Prop) (A : Prog G.Api α) : ∀ s o c, Rel E s o c →
    ex E.H (A.simulate (oracles1 G E.k E.pk E.share E.keys) s)
        (fun r => ind (P r.1 ⟨r.2.corrupt, r.2.sessions, r.2.signed⟩ r.2.votes)) ≤
      X E (A.simulate (G.outer E.share E.keys) o) c fun r c => ind (P r.1 c.base c.votes) + ind (Bad r.2 ∨ BadKey E r.2) := by
  induction A with
  | pure a =>
    intro s o c h
    have h2 := ind_nonneg (Bad o ∨ BadKey E o)
    cases h
    simp only [simulate_pure, ex_pure, X_pure]; grind only
  | unif n k ih =>
    intro s o c h
    simp only [simulate_unif, ex_unif, X_unif]; exact avg_mono fun i => ih i s o c h
  | query q k ih =>
    intro s o c h
    simp only [simulate_query, ex_bind, X_bind]
    refine step_le E h q _ _ (fun _ => expect_le _ fun _ => ind_le_one _) (fun r o c hb => ?_) ih
    refine le_X_on E (all_run E (I := fun o => Bad o ∨ BadKey E o) (fun _ _ _ s => Or.imp s.bad s.badKey) _ hb) fun x c hx => ?_
    have := ind_nonneg (P x.1 c.base c.votes)
    clear ih
    rw [ind_true hx]; grind only

end Seeds

theorem seedHop (G : Group) (_hf : G.f < G.t) : SeedHop G := by
  intro α H k pk share A qe hA P
  have h := avg_mono fun keys => Seeds.until_bad ⟨H, k, pk, share, keys⟩ P A _ _ _ (Seeds.rel_init _)
  simp only [Seeds.X_add, avg_add] at h
  exact Rat.le_trans h (Rat.add_le_add_left.2 (Seeds.bad_bound ⟨H, k, pk, share, default⟩ hA))

end Thr
end Faest
