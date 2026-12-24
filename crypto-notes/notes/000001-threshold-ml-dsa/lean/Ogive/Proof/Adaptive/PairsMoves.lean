import Ogive.Proof.Adaptive.PairsJoint
/-! # Two pairs: each move of the adaptive game, beside the static game under the reduction -/
noncomputable section
namespace Ogive.Pairs.Adaptive
open Classical Finset Function Common Common.Hop Ogive.Adaptive
variable {slots : Bool} {Γ : Setting} {u : Γ.Party}
variable {g : Table (.pairs slots) (Γ.beside u)} {σ : State slots Γ} {τ : Pairs.State slots (Γ.beside u)} {k : Kept u slots} {a : Rho × Mat}
  {x x' : Fin 2 → Option Pair} (hx : ∀ c ≠ lacked u, x' c = x c)
include hx
theorem rel {σ : State slots Γ} {τ : Pairs.State slots (Γ.beside u)} {k} (h : Link σ τ) (m : Mirror a.2 σ k τ) : Rel (a, x, σ) ((a, x'), k, a, x (lacked u), τ) := ⟨x', k, τ, rfl, hx, h, m⟩
variable (h : Link σ τ) (m : Mirror a.2 σ k τ)
include h m
omit hx in
theorem passes {i} (c : ¬ (i = u ∧ ¬ k.gone)) (e : i = u) : σ.bad = some u := h.bad.resolve_left fun b => c ⟨e, by rw [m.gone, b]; nofun⟩
omit hx h in
theorem clean (c : ¬ k.gone) : σ.bad = none := by rwa [m.gone, Option.not_isSome_iff_eq_none] at c
theorem step_call (z) :
    Both Next (fixed g (recast u (host (.inl z) (a, x, σ)))) (fixed g (joint (.inl z) ((a, x'), k, a, x (lacked u), τ))) := by
  simp only [host, joint, relay, fixed_recast, serve_map, Functor.map_map, m.gone]
  have := serve_passed u ground (fun _ _ => rfl) h.bad z (a, x (lacked u), τ) g
  refine Both.evals (noDraw_map _ (noDraw_shown _ _)) (noDraw_map _ this.1) (.inr ?_)
  rw [eval_map, eval_map, this.2]; exact ⟨rfl, rel hx h m⟩
theorem step_deal (rest) :
    Both Next (fixed g (recast u (host (.inr (.deal rest)) (a, x, σ)))) (fixed g (joint (.inr (.deal rest)) ((a, x'), k, a, x (lacked u), τ))) := by
  simp only [host, joint, relay, reach, fixed_recast, serve_map, serve_down, Functor.map_map, answer, Move.recast, Pairs.answer]
  refine Both.pure ?_
  by_cases d : σ.dealt
  · simp only [if_pos d, if_pos (h.dealt.trans d)]
    refine .inr ⟨rfl, rel hx h ?_⟩
    have : ∀ o : Option (Fin 2 → Pair), (o <|> none) = o := by rintro (_ | _) <;> rfl
    exact ⟨m.gone, m.fresh, fun b => (this _).trans (m.key b), m.keeper, m.runs, m.attempts, m.fewer, m.length, m.below, m.log⟩
  simp only [if_neg d, if_neg (h.dealt ▸ d : ¬ τ.dealt)]
  generalize hs : (fun c : Fin 2 => if ∀ j ∈ σ.bad, lacked j = c then x c else some rest) = s
  have hs' (c) : (if ∀ j ∈ σ.bad, lacked j = c then x c else some rest) = s c := congrFun hs c
  simp only [hs']
  by_cases all : ∀ c, (s c).isSome
  swap; · exact .inl (.inr ⟨rfl, by simp only [if_neg all]; rfl⟩)
  have su : s (lacked u) = x (lacked u) := (hs' _).symm.trans (if_pos fun j hj => by rw [h.fits j hj])
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (su ▸ all (lacked u))
  have e : update (fun _ => if k.gone then rest else (x' (lacked u + 1)).getD 0) (lacked u) y = fun c => (s c).getD 0 := by
    funext c
    by_cases i : c = lacked u
    · rw [i, update_self, su, hy]; rfl
    · have two : ∀ c l : Fin 2, c ≠ l → l + 1 = c := by decide
      rw [update_of_ne i, m.gone, ← hs', two _ _ i, hx c i]
      rcases h.bad with b | b <;> simp [b, Ne.symm i]
  have e' : update (fun _ => if k.gone then rest else (x' (lacked u + 1)).getD 0) (lacked u) (standIn (Common.image a.2 y)) = held a.2 u fun c => (s c).getD 0 := by
    rw [← e, held, update_self, update_idem]
  simp only [if_pos all, Option.map_some, Option.filter_some, decide_eq_true_eq]
  by_cases ok : ∀ c, Γ.ρ.Checked ((s c).getD 0)
  swap; · exact .inl (.inr ⟨rfl, if_neg ok⟩)
  refine .inr ⟨?_, rel hx ⟨h.fits, rfl, ?_, h.seated, h.keepers, h.empty⟩
    ⟨m.gone, fun c => (c rfl).elim, fun b => ?_, m.keeper, m.runs, m.attempts, m.fewer, m.length, m.below, m.log⟩⟩
  · rw [hy]
    show some _ = some fun c => Common.image a.2 (update (fun _ => if k.gone then rest else (x' (lacked u + 1)).getD 0) (lacked u) (standIn (Common.image a.2 y)) c)
    rw [e']
    refine congrArg some (funext fun c => ?_)
    by_cases i : c = lacked u
    · rw [i, held, update_self, image_standIn]
    · rw [held, update_of_ne i]
  · dsimp only
    rw [hy, Option.map_some, if_pos ok]
    exact Option.filter_eq_some_iff.2 ⟨congrArg some e, by simp only [decide_eq_true_eq]; exact ok⟩
  · dsimp only; rw [if_pos ok, m.key b, m.fresh d, hy]; exact congrArg some e'
theorem step_ask {mv : Move slots Γ} (hm : Asks mv) :
    Both Next (fixed g (recast u (host (.inr (.move mv)) (a, x, σ)))) (fixed g (joint (.inr (.move mv)) ((a, x'), k, a, x (lacked u), τ))) := by
  simp only [host, joint, relay, reach_asks a x' hm, fixed_recast]
  split_ifs with c
  · have b := clean m c.2
    simp only [answer_asks a x hm c.1, serve_map, serve_here ground fun _ _ => rfl, Functor.map_map, m.key b, m.keeper b, m.attempts]
    refine Both.evals (noDraw_map _ (noDraw_byParty _ (noDraw_alone a (hm.recast _) _ _ _)))
      (noDraw_map _ (noDraw_via (noDraw_alone a (hm.recast _) _ _ _) fun z => noDraw_map _ (noDraw_answer z))) (.inr ?_)
    rw [eval_map, eval_map, eval_party, eval_seen, show pull (Γ := Γ.beside u) u g = g from pull_self (Γ := Γ.beside u) g]
    have up := eval_of_leaves (view g) (alone_grows (Γ := Γ.beside u) a (σ.key.map (held a.2 u)) σ.attempts (σ.keepers u) (hm.recast u))
    refine ⟨rfl, rel hx ⟨h.fits, h.dealt, h.key, h.seated, fun j hj => ?_, h.empty⟩
      ⟨m.gone, m.fresh, fun _ => rfl, fun _ => ?_, m.runs, rfl, m.fewer.trans up, m.length, m.below, fun e he => ?_⟩⟩
    · have : j ≠ u := fun e => by rw [b] at hj; cases hj e
      simpa only [update_of_ne this] using h.keepers j fun e => (this e).elim
    · dsimp only; rw [update_self]
    · rw [List.map_append]; exact List.mem_append_right _ (m.log e he)
  · by_cases cap : Capped mv σ.attempts
    · simp only [passOn_capped k (m.attempts ▸ cap), serve_map, serve_down, Functor.map_map]
      refine (both_request h a x _ hm rfl (passes h m c) cap (cap.mono m.fewer)).map ?_
      rintro r r' ⟨e, l, s, r₁, r₂, a₁, a₂⟩
      exact .inr ⟨e, rel hx l (m.stays s (m.runs.trans r₁.symm) (by rw [a₁, m.attempts, e]) (by rw [a₁, a₂]; exact added_mono _ _ m.fewer)
        (by rw [r₁, r₂, m.length]) (by rw [r₁, r₂]; exact m.below))⟩
    · cases mv <;> try exact (cap trivial).elim
      simp only [answer_over a x cap, passOn, m.attempts, if_neg (show ¬ _ ≤ Γ.Qa from cap)]
      exact Both.pure (.inr ⟨rfl, rel hx h m⟩)
theorem step_toss (i S J) :
    Both Next (fixed g (recast u (host (.inr (.move (.toss i S J))) (a, x, σ)))) (fixed g (joint (.inr (.move (.toss i S J))) ((a, x'), k, a, x (lacked u), τ))) := by
  simp only [host, joint, relay, reach, fixed_recast]
  by_cases c : ¬ (i = u ∧ k.gone) ∧ ∃ p, S p = i
  · simp only [dif_pos c]
    have nb : i ∉ σ.bad := fun b => c.1 ⟨h.fits i b, by rw [m.gone, b]; rfl⟩
    have hp' : ∃ p, S p = if i = u then S (mateOf c.2.choose) else i := by split_ifs; exacts [⟨_, rfl⟩, c.2]
    refine both_down (.toss (if i = u then S (mateOf c.2.choose) else i) S J) _ _ _ ((both_toss h a x _ J c.2 hp' fun ok => iff_of_true nb ?_).map ?_)
    · split_ifs with e
      · exact fun e' => mate_ne ok _ (e'.trans (c.2.choose_spec.trans e).symm)
      · exact e
    rintro ⟨r, σ'⟩ ⟨_, τ'⟩ ⟨rfl, l, s, a₁, a₂, r₁, r₂, -⟩
    refine .inr ⟨rfl, rel hx l (m.stays s (by rw [r₁, m.runs]; rfl) (m.attempts.trans a₁.symm) (by rw [a₁, a₂]; exact m.fewer) ?_ fun n y e ne => ?_)⟩
    · rw [r₁, r₂, List.length_append, List.length_append, m.length]; cases r <;> rfl
    rw [r₁] at e; rw [r₂]
    by_cases i' : n < σ.runs.length
    · rw [List.getElem?_append_left i'] at e; rw [List.getElem?_append_left (m.length ▸ i')]; exact m.below n y e ne
    rw [List.getElem?_append_right (not_lt.1 i')] at e; rw [List.getElem?_append_right (m.length ▸ not_lt.1 i'), m.length]
    rcases r with _ | r
    · cases e
    generalize n - σ.runs.length = t at e ⊢
    rcases t with _ | t
    swap; · cases e
    cases e
    have ne' : i ≠ u := c.2.choose_spec ▸ ne
    have : hp'.choose = c.2.choose := by simp only [if_neg ne']
    exact congrArg (fun p => some (some (⟨S, p, J, r⟩ : Tossed slots (Γ.beside u)))) this
  · simp only [dif_neg c, answer]
    rw [dif_neg fun e => c ⟨fun b => e.2.1 (passes h m (fun n => n.2 b.2) b.1 ▸ b.1 ▸ rfl), e.2.2.2.2.2⟩]
    exact Both.pure (.inr ⟨rfl, rel hx h m⟩)
theorem step_keep (n r) :
    Both Next (fixed g (recast u (host (.inr (.move (.keep n r))) (a, x, σ)))) (fixed g (joint (.inr (.move (.keep n r))) ((a, x'), k, a, x (lacked u), τ))) := by
  have idle : Rel (a, x, { σ with runs := σ.runs.set n none }) ((a, x'), { k with runs := σ.runs.set n none }, a, x (lacked u), τ) :=
    have := link_runs h (seated_set h n) τ.runs
    rel hx this.1 (m.stays this.2 rfl m.attempts m.fewer (m.length.trans (List.length_set ..).symm) fun i y e c => (below_set n m.below i y e c).2)
  simp only [host, joint, relay, reach, fixed_recast, m.runs]
  cases e : σ.runs[n]?.join with
  | none => simp only [answer, e]; exact Both.pure (.inr ⟨rfl, idle⟩)
  | some y =>
    simp only [Option.elim_some]
    by_cases c : owner y ≠ u
    · simp only [if_pos c]
      refine both_down (.keep n r) _ _ _ ((both_keep h a x _ n r e (by rw [m.below n y (Option.join_eq_some_iff.1 e) c]; rfl) c).map ?_)
      rintro s s' ⟨l, st, r₁, r₂, a₁, a₂⟩
      exact .inr ⟨rfl, rel hx l (m.stays st r₁.symm (m.attempts.trans a₁.symm) (by rw [a₁, a₂]; exact m.fewer)
        (by rw [r₁, r₂, List.length_set, List.length_set, m.length]) (by rw [r₁, r₂]; exact fun i y e c => (below_set n m.below i y e c).1))⟩
    obtain rfl := not_not.1 c
    simp only [if_neg c, answer, e, Option.filter_some, decide_eq_true_eq]
    by_cases t : k.gone ∨ r y.p ≠ y.r
    · rw [if_pos t, if_neg fun e => t.elim (fun b => e.2 (passes h m (fun n => n.2 b) rfl)) fun b => b e.1]
      exact Both.pure (.inr ⟨rfl, idle⟩)
    have b := clean m fun b => t (.inl b)
    rw [if_neg t, if_pos ⟨not_not.1 fun e => t (.inr e), by rw [b]; nofun⟩]
    simp only [Option.elim_some, serve_map, serve_here ground fun _ _ => rfl, Functor.map_map, m.keeper b]
    refine Both.evals (noDraw_map _ (noDraw_H _)) (noDraw_map _ (noDraw_via (noDraw_H _) fun z => noDraw_map _ (noDraw_answer z))) (.inr ⟨rfl, ?_⟩)
    rw [eval_map, eval_map]
    refine rel hx ⟨h.fits, h.dealt, h.key, seated_set h n, fun j hj => ?_, h.empty⟩ ⟨m.gone, m.fresh, m.key, fun _ => ?_, rfl, m.attempts, m.fewer,
      m.length.trans (List.length_set ..).symm, fun i y e c => (below_set n m.below i y e c).2, m.log⟩
    · have : j ≠ owner y := fun e => by rw [b] at hj; cases hj e
      simpa only [update_of_ne this] using h.keepers j fun e => (this e).elim
    · dsimp only; rw [update_self]; rfl
theorem step_corrupt (i) :
    Both Next (fixed g (recast u (host (.inr (.corrupt i)) (a, x, σ)))) (fixed g (joint (.inr (.corrupt i)) ((a, x'), k, a, x (lacked u), τ))) := by
  simp only [host, joint, relay, reach, fixed_recast, answer]
  refine Both.pure ?_
  rcases h.bad with b | b
  · simp only [b, Option.isSome_none, Bool.false_eq_true, if_false]
    by_cases c : i = u
    swap; · exact .inl (.inl ⟨i, rfl, c⟩)
    subst c
    rw [dif_pos ⟨rfl, by rw [m.gone, b]; nofun⟩]
    refine .inr ⟨?_, rel hx ⟨fun _ e => (Option.some.inj e).symm, h.dealt, h.key, h.seated, fun j _ => ?_, nofun⟩
      ⟨rfl, m.fresh, nofun, nofun, m.runs, m.attempts, m.fewer, m.length, m.below, m.log⟩⟩
    · simp only [m.key b, m.keeper b, m.runs]
    · by_cases e : j = i
      · subst e; simp only [update_self, h.empty b]; exact sim_empty
      · simpa only [update_of_ne e] using h.keepers j fun e' => (e e').elim
  · rw [if_pos (by rw [b]; rfl), dif_neg fun c => c.2 (by rw [m.gone, b]; rfl)]
    exact .inr ⟨rfl, rel hx h m⟩
end Ogive.Pairs.Adaptive
