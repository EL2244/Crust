import Ml87.Glaze.Groups.Proof.Pool.SimClaims
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimCommitProve` for keys on small groups.
/-! # Prove -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {s : Left Γ ν} {t : Right Γ ν}
/-- All checks of the step have passed, and the party asks for its proof. -/
theorem Rel.prove (h : Rel C k s t) {i id g b v kept o n x sum path seeds os r} (hi : i ∉ C) (hg : (s.ledger i).pools id = some g)
    (hb : g.stage b = .scored v kept o) (hn : n < g.order.K) (hx : kept n = some x) (fix : Fixed (opening k g.set g.order id b v.mu n sum path seeds) r t.table)
    (c : r.1 = some v.e ∧ seeds i = v.seed ∧ os i = o n ∧ g.order.line.InWindow (∑ j ∈ g.set, os j) ∧ r.2 = some x.1) (run pair) :
    let f : Option Four → Said Γ × Ledger Γ :=
      (·.elim (.refused, (s.ledger i).staged id g b .used) fun ℓ => (.proved ℓ, (s.ledger i).staged id g b (.proved v.ct n x os ℓ)))
    Coupled (Done C k s t i) 1 0 (lawWith (opL ν C Qa k i fun _ => true) (f <$> op (.prove id (g.order.number b n) v.ct x (o n))) (s.vault i, s.2))
      (lawWith (opR ν C Qa Qs i run pair (fun _ => true) (.inr (.prove id b n sum path seeds os))) (f <$> op (.prove id (g.order.number b n) v.ct x (o n)))
        (((t.st i).2, t.stand), t.2)) := by
  intro f
  obtain ⟨⟨_, _, _, st₁⟩, hg₁, rfl, rfl, rfl, stage⟩ := h.parties.held₁ hi hg
  have c₁ : st₁ b = .scored v kept o := (hb ▸ stage b : Stages (.scored v kept o) _).eq nofun
  obtain ⟨key, vault⟩ := h.parties.key i hi
  have begun := h.seats.begun hi hg (b := b) (by simp [hb])
  obtain ⟨tag, lt, spins, drawn, real, -⟩ := _root_.id begun
  obtain ⟨p, c', L, u, q, τ, w, a, set, order, -⟩ := h.live_of hi hg tag
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 spins
  have real := (real _ _ _ hb n (by simp [hx])).2
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.1 real
  have S := h.seats.sat i id p a.seat
  obtain ⟨Υ, ht⟩ := Option.ne_none_iff_exists'.1 (S.tie (by have := a.five; omega))
  have hm : g.order.number b n < p.order.size := order ▸ num_lt _ lt hn
  rw [← num_div g.order (b := b) hn] at hω
  generalize em : g.order.number b n = m at hm hω hE
  rw [order] at hω
  let X : Claimed Γ := ⟨m, i, v.ct, x, o n, p.mine (m / 4)⟩
  let ρ : ℤ := ((s.vault i).drawn (id, m)).elim 0 (·.1.1)
  have own : ∃ y, s.up.board.bound (p.toRound.node id i m) = some (some (some i, y)) := by
    obtain ⟨p', hp', one, d, hd, e⟩ := a.node h a.mem hm
    rw [e]; exact ((h.seats.sat i id p' hp').own one).2 _ d hd
  have sees := a.sees (x := X) h hm hω ht
  have eL := callL_prove (ν := ν) (Qa := Qa) (x := X) hi a.seat a.five a.ready.tossed a.ready.sized hm hω ht a.ready.coins a.shares (a.ready.set ▸ a.mem)
    (by rw [a.ready.order]; exact hm) hE own rfl (fun _ => true) ρ
  have eG := check_prove (x := X) (r := ρ) (ω := ω) a.pool a.tossed (a.set ▸ S.honest.2.1) (by rw [a.order]; exact hm) (by rw [a.order]; exact sees.spins)
    ((a.pooled.shares m).trans (congrArg _ hE)) (ok := ∃ e ∈ p.entries m, e.Proves p.order.line ((ω i).at (m % p.order.K)) x.2 ρ
      (o n - (E i + (p.known (m / 4)).1 (Fin.ofNat _ m)))) (by
      simp [X, a.links, a.joined, mem_sdiff.1 a.mem, a.pooled.honest i hi, a.seat, a.five, a.mine, a.order, a.ready.set, moved, Up.known]) t.table
  simp only [op, lawWith_map, lawWith_call, opR_eq, relay, a.round, lawWith_seq]
  rw [opL_eq _ _ _ _ _ _ (by simp), law_stepping _ _ (fun e => hi ((h.logs.corrupt i).1.1 e)) (by trivial), show (t.2.1.state i).1 = k from key,
    control_scored k i run sum path seeds os hg₁ c₁ hn, lawWith_seq, fix.party, PMF.pure_bind, hx, Option.elim_some, if_pos c]
  dsimp only
  rw [em]
  simp only [op, lawWith_map, lawWith_call, opG_eq, operate, Joined.ask, lawWith_call_seq, callL_link hi a.seat a.five, a.link _ (quartet_lt _ hm),
    callG_link a.pool a.tossed a.links (by rw [a.order]; exact quartet_lt _ hm), PMF.pure_bind, Option.map_some, Option.elim_some, callG_ask]
  rw [a.mine, show (t.2.1.state i).2.2.drawn = (s.vault i).drawn from (congrArg Vault.drawn vault :)]
  dsimp only [X] at eL
  erw [eL, eG]
  have grow (pr : Claimed Γ → Option ℤ) (e : ∀ y, q.proved y ≠ none → pr y ≠ none) (tr) := (h.trial a.seat tr).proved a.pool e
  split_ifs with ok
  · simp only [ok, decide_true, if_true, PMF.pure_map, PMF.pure_bind, Option.elim_some, lawWith_seq]
    erw [Sees.claiming (q := { q with proved := update q.proved X (some ρ) })
      ⟨sees.tag, sees.coins, update_self .., sees.order, sees.tossed, sees.lt, sees.spins, sees.tie⟩]
    simp only [PMF.pure_bind, lawWith_sample, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    refine Coupled.bind' (Coupled.refl _) ?_
    rintro (_ | tr) _ rfl
    · simp only [Function.comp, lawWith_pure, PMF.pure_map]
      exact Coupled.pure (done_staged (grow _ (fun _ => update_ne_none) 0) rfl hi hg hg₁ (.inr ⟨rfl, by rintro _ ⟨⟩⟩) (by rw [vault]) rfl (fun _ e => e) begun.plain rfl rfl)
    · simp only [Function.comp, lawWith_pure, PMF.pure_map, Below.tried, reduceCtorEq, if_false]
      exact Coupled.pure (done_staged (s := s) (t := t) ((grow (update q.proved X (some ρ)) (fun _ => update_ne_none) tr).noted (x := (claimOf p.toRound X ω Υ).shown) hi (update_self ..) ((update_self X ..).trans_ne (Option.some_ne_none ρ))) rfl hi hg hg₁
        (.inl rfl) (by rw [vault]) rfl (fun _ e => e) ⟨tag, lt, spins, drawn, by rintro _ _ _ ⟨⟩, by rintro _ _ _ _ _ ⟨⟩; exact ⟨hn, real⟩⟩ rfl rfl)
  · simp only [ok, decide_false, PMF.pure_map, PMF.pure_bind, Bool.false_eq_true, if_false, Option.elim_none, lawWith_pure]
    exact Coupled.pure (done_staged (grow _ (fun _ e => e) 0) rfl hi hg hg₁ (.inl rfl) (by rw [vault]) rfl (fun _ e => e) begun.plain rfl rfl)
theorem follows_prove (i run id b n sum path seeds os) : Follows ν C Qa Qs k (.step i run (.inr (.prove id b n sum path seeds os))) := by
  refine follows_within (y := .inr (.prove id b n sum path seeds os))
    (g := fun y β => match y with | .proved ℓ => .proved ℓ ((β.2.1.seats i id).elim 0 (·.trial)) | y => .inner y)
    (f := fun r => match r.1 with | .proved ℓ => .proved ℓ ((r.2.2 id).elim 0 (·.trial)) | y => .inner y)
    (by simp) (by simp) (fun o β => ?_) (fun _ => rfl) (fun _ => rfl) (fun y s st e => ?_) fun s t h hi => ?_
  · simp only [stepping, lawWith_seq]
    refine congrArg _ (funext fun ⟨⟨y, _⟩, β⟩ => ?_)
    cases y
    case proved =>
      simp only [Function.comp, lawWith_map, mid, lawWith_call, top_mid, upper, lawWith_pure, PMF.pure_map]
      cases β.2.1.seats i id <;> rfl
    all_goals rfl
  · cases y
    case proved => simp only [e]; cases s.up.seats i id <;> rfl
    all_goals rfl
  rcases hg : (s.ledger i).pools id with _ | g
  · simp only [control, hg]; exact Coupled.pure (h.done hi _)
  rcases hb : g.stage b with _ | _ | _ | ⟨v, kept, o⟩ | _ | _
  case scored =>
    by_cases hn : n < g.order.K
    swap
    · simp only [control, hg, hb, if_neg hn]; exact Coupled.pure (h.done hi _)
    rw [control_scored k i run sum path seeds os hg hb hn]
    refine h.reads (sure_opening ..) fun r T h₁ fix => ?_
    have used := h₁.done_used hi hg (b := b) (by rw [hb]) .refused
    rcases hx : kept n with _ | x
    · exact Coupled.pure used
    rw [Option.elim_some]
    split_ifs with c
    exacts [h₁.prove hi hg hb hn hx fix c run _, Coupled.pure used]
  all_goals simp only [control, hg, hb]; exact Coupled.pure (h.done hi _)
theorem onProve : OnProve := fun Γ _ _ _ _ _ x _ _ hx => by
  dsimp only at hx; split at hx
  exacts [follows_prove _ _ _ _ _ _ _ _ _, by cases hx]

end Glaze.Game.Joined.Hybrid
