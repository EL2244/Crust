import RimeCapped.Levers.Proof.Any.Rejection.ToSimAct
import RimeCapped.Levers.Proof.Rejection.ToSim
/-! # The simulator follows the early game: reveals -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.Follow
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open RimeCapped.Reject (chal)
open RimeCapped.Reject.OfCore (Clean)
open Reject (inputs puts planted nth_cases ranked_some)
open Reject.OfCore (length_inputs inputs_injective clean_puts puts_of_ne mean_challenges)
open Reject.Follow (merged_puts coined)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {p : PMF (Option Out)} {s : Log G} {a : Name G → Held G.ρ} {b : Name G → Cell G}
  {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair} {m : Name G} {C : Crew G}

/-- The records once the team m is aimed. -/
def aimedLog (s : Log G) (m : Name G) (C : Crew G) (mu : Bytes) (x : G.ρ.Places × Bytes) (c : Challenge) : Log G :=
  { s with teams := update s.teams m (some { C with aim := some x, val := c }), aimed := mu :: s.aimed }
theorem Link.aim (L : Link g key s a b τ rs) (hC : s.teams m = some C) (lead : ∀ u, s.attempts m = some u → u.stage ≠ .answered)
    (mates : ∀ n u, s.attempts n = some u → u.team = some m → u.stage ∉ [.flagged, .answered] ∧ n.1 ∈ C.S.honest) (mu x c) {bs coins : Party G → Bool}
    (same : ∀ l ∈ C.S.honest, bs l = coins l) (all : (∀ l ∈ C.S.honest, coins l) → Armed (τ m) ∧ armC (τ m) = c) :
    Link g key (aimedLog s m C mu x c) a (update b m (bs, none, (b m).2.2)) (update τ m ⟨(τ m).arm, coins, c⟩) rs := by
  have e2 (k) : (update b m (bs, none, (b m).2.2) k).2.2 = (b k).2.2 := by by_cases d : k = m <;> simp [d]
  have team {k T} (h : (aimedLog s m C mu x c).teams k = some T) : k = m ∧ T = { C with aim := some x, val := c } ∨ k ≠ m ∧ s.teams k = some T := by
    by_cases d : k = m
    · subst d; exact .inl ⟨rfl, by simpa [aimedLog, eq_comm] using h⟩
    · exact .inr ⟨d, by simpa [aimedLog, d] using h⟩
  refine ⟨L.point, fun k T h z => ?_, fun k T h z => ?_, fun k T h z => ?_, fun n u k hu hk st => ?_, fun n u k T hu hk h z st => ?_,
    by simp only [e2]; exact L.waits, fun k u T hu st h => ?_⟩
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · rw [update_self]; exact all
    · rw [update_of_ne d]; exact L.all k T h z
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · cases z
    · rw [update_of_ne d, update_of_ne d]; exact L.before k T h z
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · rw [update_self]
    · rw [update_of_ne d]; exact L.after k T h z
  · rw [update_of_ne fun d : k = m => (mates n u hu (d ▸ hk)).1 st]; exact L.set n u k hu hk st
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · rw [update_self, update_self]; exact same _ (mates n u hu hk).2
    · rw [update_of_ne d, update_of_ne d]; exact L.coin n u k T hu hk h z st
  · rcases team h with ⟨rfl, rfl⟩ | ⟨d, h⟩
    · exact absurd st (lead u hu)
    · rw [e2, update_of_ne d]; exact L.drew k u T hu st h
theorem recast_aimed (mu x c) (v : Sim.Toss G) : recast (aimedLog s m C mu x c) a (update τ m v) = { recast s a τ with
    teams := update (recast s a τ).teams m (some { simTeam (τ m) C with aim := some x, val := v }), aimed := mu :: s.aimed } := by
  simp only [recast, aimedLog, Record.mk.injEq, true_and, and_true]
  funext k
  by_cases d : k = m
  · subst d; simp only [update_self]; rfl
  · simp only [update_of_ne d]
theorem desk_aimed (hC : s.teams m = some C) (coins c c' mu x) :
    (fun k => (s.attempts k).map (entry (update τ m ⟨(τ m).arm, coins, c⟩) (a k))) = (fun k => (s.attempts k).map (entry τ (a k))) ∧
    armedOf A key (aimedLog s m C mu x c') (update τ m ⟨(τ m).arm, coins, c⟩) rs = armedOf A key s τ rs := by
  have e (k) : Armed (update τ m ⟨(τ m).arm, coins, c⟩ k) ↔ Armed (τ k) := by by_cases d : k = m <;> simp [d, Armed]
  refine ⟨by unfold entry; simp only [e], funext fun k => ?_⟩
  by_cases d : k = m
  · subst d
    simp only [armedOf, aimedLog, update_self, hC, Option.filter, show Armed ⟨(τ k).arm, coins, c⟩ = Armed (τ k) from rfl]
    by_cases o : Armed (τ k) <;> simp only [o, decide_true, decide_false, if_true, Bool.false_eq_true, if_false] <;> rfl
  · simp only [armedOf, aimedLog, update_of_ne d]
/-- Coins that are drawn given that not all are 1 are not all 1, and coins that are drawn given that all are 1 are 1. -/
theorem mem_coinsIf (M : 1 < G.ρ.M) {S : Signers G} (hS : S.honest.Nonempty) {all : Bool} {bs} (h : bs ∈ (coinsIf S all).support) :
    (∀ l ∈ S.honest, bs l) ↔ all := by
  have M0 : 0 < 1 / G.ρ.M := by positivity
  have M1 : 1 / G.ρ.M < 1 := (div_lt_one (by linarith)).2 M
  have mem (v : Bool) : (fun _ => v) ∈ (coins G).support := by
    rw [PMF.mem_support_iff, coins, each_apply, prod_ne_zero_iff]
    cases v <;> simp [coin_true M1.le, coin_false M0.le M1.le, M0, M1, - one_div]
  cases all
  · obtain ⟨l, hl⟩ := hS
    exact iff_of_false (given_passes (p := coins G) (test := fun b => ¬ ∀ l ∈ S.honest, b l)
      (event_ne_zero_iff.2 ⟨fun _ => false, fun c => Bool.false_ne_true (c l hl), mem false⟩) h) nofun
  · exact iff_of_true (given_passes (p := coins G) (test := fun b => ∀ l ∈ S.honest, b l) (event_ne_zero_iff.2 ⟨fun _ => true, fun _ _ => rfl, mem true⟩) h) rfl
theorem ite_bind {α : Type} (c : Prop) [Decidable c] (x y : Box.Player G α) (k : α → Box.Player G Prop) :
    (if c then x else y) >>= k = if c then x >>= k else y >>= k := by split_ifs <;> rfl
theorem follows_reveal {ℓ} (fit : Fit G κ ℓ) (n aim) : Follows A g key κ p (.reveal n aim : Core.Call G) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T F K w L L' Z H
  have stay := H none ((t, a), b) τ rs W T L L'
  rw [mean_host]
  simp only [plan, Sim.answer]
  rw [show (simOf A key (t, a) τ W).log = recast t.log a τ from rfl, recast_filter _ _ _ _ (· ∈ [.drawn, .dropped, .kept])]
  rcases hu : (t.log.attempts n).filter _ with _ | u
  · simpa only [Option.elim_none, Option.map_none, earlyAct, mean_pure, pure_bind] using stay
  obtain ⟨hu, st⟩ := Option.filter_eq_some_iff.1 hu
  replace st : u.stage ∈ [.drawn, .dropped, .kept] := of_decide_eq_true st
  have old : u.stage ≠ .answered := fun e => by simp [e] at st
  have early : u.stage ∉ [.flagged, .answered, .done] := by revert st; cases u.stage <;> simp
  simp only [Option.elim_some, Option.map_some, recast_aims, bind_assoc]
  rw [show (simTry (a n) u).kept = u.kept.map ({ · with r := (a n).2 }) from rfl, worthAt, worth_sample]
  rcases hv : u.kept with _ | v
  · simp only [Option.elim_none, Option.map_none, earlyAct, mean_map, pure_bind]
    refine mean_mono _ fun ν _ => (H _ ((t.ended n u, a), b) τ rs W T ⟨L.1, L.2, L.3⟩
      (L'.put' hu old (by simp) rfl (fun _ _ => rfl) (by simp [hv]) (by simp) (by simp))).trans_eq ?_
    unfold worthAt
    congr 2
    · simp only [simOf, Shared.ended, ← recast_put', simTry, hv, Option.map_none]
    · simp only [deskOf, Shared.ended]
      rw [entries_same hu (by simp [entry, old])]; rfl
  have P : Link g key (t.shown n u (a n).1 (a n).2).log a b τ rs :=
    L'.put' hu old (by simp) rfl (fun _ _ => rfl) (fun _ _ => rfl) (by simp) fun _ => early
  have sim : recast (t.shown n u (a n).1 (a n).2).log a τ = (recast t.log a τ).put n { simTry (a n) u with stage := .shown } :=
    (recast_put' ..).symm
  have desk : (fun k => ((t.shown n u (a n).1 (a n).2).log.attempts k).map (entry τ (a k))) = fun k => (t.log.attempts k).map (entry τ (a k)) :=
    entries_same hu (by simp [entry, old, hv])
  simp only [Option.elim_some, Option.map_some, earlyAct, Shared.revealed]
  rcases hz : t.log.aims n u aim with _ | ⟨m, C, x, e⟩
  · simp only [Option.filter_none, Option.elim_none, Option.map_none, mean_map, pure_bind]
    rw [mean_unif_prod]
    refine mean_le _ fun _ _ => mean_mono _ fun ν _ => (H _ ((t.shown n u (a n).1 (a n).2, a), b) τ rs W T ⟨L.1, L.2, L.3⟩ P).trans_eq ?_
    unfold worthAt
    congr 2
    · simp only [simOf, sim, simTry, hv, Option.map_some]; rfl
    · simp only [deskOf, desk]; rfl
  obtain ⟨hm, hC, -, -, len, free⟩ := aims_eq.1 hz
  dsimp only at hm hC len free
  simp only [Option.elim_some, Option.map_some, Option.filter, asked, chosen]
  rw [show position ((simTeam (τ m) C).offsets e (beta (simTeam (τ m) C).x)) v.I ((simTry (a n) u).val + x.up) (steps v.I (a n).2 + x.fine) =
    spot (m, C, x, e) v.I (a n).1 (a n).2 from rfl]
  obtain ⟨pt, hpt⟩ : ∃ pt, spot (m, C, x, e) v.I (a n).1 (a n).2 = pt := ⟨_, rfl⟩
  simp only [hpt]
  by_cases met : ∃ j, inputs x.mu v.I pt j ∈ t.met
  · simp only [met, not_true, decide_false, Bool.false_eq_true, if_false, if_true, Option.elim_none, mean_map]
    exact mean_le _ fun _ _ => (Z _ _ (Or.inl trivial)).le.trans zero_le
  have clean : Clean g T t.met := ⟨L.seeds, fun y hy => by
    by_contra c
    exact hy (L.fresh y (fun e => c (.inr e)) fun e => c (.inl e)).1⟩
  have new (i) := L.fresh _ (fun e => met ⟨i, e⟩) (length_inputs len v.I pt i)
  have inj := inputs_injective fit.row.1 x.mu v.I pt
  have unaimed (k w') (hk : t.log.attempts k = some w') (tm : w'.team = some m) : w'.stage ∉ [.flagged, .answered] := fun z => by
    obtain ⟨C', _, _, ⟨-, -, ⟨m', p, q⟩, r, -⟩, -⟩ := w.flagged k w' hk z
    obtain rfl : m = m' := Option.some.inj (tm.symm.trans p)
    obtain rfl : C = C' := Option.some.inj (hC.symm.trans q)
    rw [free] at r; cases r
  have mates (k w') (hk : (t.shown n u (a n).1 (a n).2).log.attempts k = some w') (tm : w'.team = some m) :
      w'.stage ∉ [.flagged, .answered] ∧ k.1 ∈ C.S.honest := by
    have mem (w₀) (h₀ : t.log.attempts k = some w₀) (t₀ : w₀.team = some m) : k.1 ∈ C.S.honest := by
      obtain ⟨C', p, q, -⟩ := w.team k w₀ m h₀ t₀
      exact Option.some.inj (hC.symm.trans p) ▸ q
    rcases put_cases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    exacts [⟨by simp, mem u hu hm⟩, ⟨unaimed k w' hk tm, mem w' hk tm⟩]
  have lead (k) (hk : (t.shown n u (a n).1 (a n).2).log.attempts m = some k) : k.stage ≠ .answered := fun z => by
    rcases put_cases hk with ⟨-, rfl⟩ | ⟨-, hk⟩
    · cases z
    · obtain ⟨k', p', q'⟩ := w.leader hC
      obtain rfl : k = k' := Option.some.inj (hk.symm.trans p')
      exact unaimed m k hk q' (by simp [z])
  let after (os' : Fin G.ρ.G → Out) (ν : Fin G.ρ.k) (W' : Bytes → Option Out) (coins : Party G → Bool) := K (some ((a n).1, some (steps v.I (a n).2), ν),
    ⟨t.key.map (img A key, ·), { (recast t.log a τ).put n { simTry (a n) u with stage := .shown } with
      teams := (picked x.rate x.mu v.I pt (chal g ∘ os') ν).elim (recast t.log a τ).teams fun z => update (recast t.log a τ).teams m
        (some { simTeam (τ m) C with aim := some (v.I, z.1), val := ⟨(τ m).arm, coins, z.2⟩ })
      aimed := x.mu :: t.log.aimed }, W', List.ofFn (inputs x.mu v.I pt) ++ t.met, false⟩)
  have fin (os os' : Fin G.ρ.G → Out) (ν : Fin G.ρ.k) (hit : Bool) (W' : Bytes → Option Out) (h1 : ∀ z, (∀ i, inputs x.mu v.I pt i ≠ z) → W' z = W z)
      (h2 : ∀ i, (W' (inputs x.mu v.I pt i)).getD (os i) = os' i)
      (h3 : ∀ z, picked x.rate x.mu v.I pt (chal g ∘ os') ν = some z → hit → Armed (τ m) ∧ armC (τ m) = z.2) :
      mean (spend g C.S (b m) ((os', ν), hit)) (fun o => F (some ((a n).1, some (steps v.I (a n).2), o.1.2),
        ((t.shown n u (a n).1 (a n).2).aimed m C x.mu v.I (inputs x.mu v.I pt) o.1.1 (picked x.rate x.mu v.I pt (chal g ∘ o.1.1) o.1.2), a), update b m o.2)) ≤
      worth (lateBox A key) (if hit then after os' ν W' fun _ => true else sample (Sim.short C.S) >>= after os' ν W') (puts _ (inputs x.mu v.I pt) os T)
        ((deskOf A key (t, a) τ rs).on _ ()) := by
    have tab (z) : Tables g ((t.shown n u (a n).1 (a n).2).aimed m C x.mu v.I (inputs x.mu v.I pt) os' z) W' (puts _ (inputs x.mu v.I pt) os T) :=
      ⟨(congrArg _ L.table).trans (merged_puts inj h1 h2), (clean_puts (length_inputs len v.I pt) os clean).1, fun y hy hy' => by
        have ne (i) : inputs x.mu v.I pt i ≠ y := fun e => hy (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, e⟩))
        have := L.fresh y (fun e => hy (List.mem_append_right _ e)) hy'
        exact ⟨(puts_of_ne _ _ ne).trans this.1, (h1 y ne).trans this.2⟩⟩
    have any {x : ℝ≥0∞} {k : (Party G → Bool) → Box.Player G Prop} {T' d} (h : ∀ cs, x ≤ worth (lateBox A key) (k cs) T' d) :
        x ≤ worth (lateBox A key) (if hit then k fun _ => true else sample (Sim.short C.S) >>= k) T' d := by
      split_ifs
      exacts [h _, (le_mean _ fun cs _ => h cs).trans (worth_sample ..).ge]
    rcases hp : picked x.rate x.mu v.I pt (chal g ∘ os') ν with _ | z
    · have short : ¬ #(firsts (chal g ∘ os')) = G.ρ.g := fun c => by
        obtain ⟨j, e⟩ := (numbers_rank (s := x.rate v.I pt (chal g ∘ os'))).exists_among c (ν.2.trans_le fit.row.1.pick.1)
        simp [picked, pick_eq, e] at hp
      simp only [spend, if_neg short, mean_pure, update_eq_self, hp, after, Option.elim_none]
      refine any fun _ => (H _ (_, b) τ rs W' _ (tab none) ⟨P.1, P.2, P.3, P.4, P.5, P.6, P.7, P.8⟩).trans_eq ?_
      unfold worthAt
      congr 2
      · rw [← sim]; rfl
      · exact congrArg (Desk.mk t.books · _) desk
    obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.1 hp
    simp only [spend, if_pos (among_some hj).1, mean_map, hp, after, Option.elim_some]
    have step (bs coins : Party G → Bool) (same : ∀ l ∈ C.S.honest, bs l = coins l) (all : (∀ l ∈ C.S.honest, coins l) → Armed (τ m) ∧ armC (τ m) = z.2) :=
      H (some ((a n).1, some (steps v.I (a n).2), ν)) (((t.shown n u (a n).1 (a n).2).aimed m C x.mu v.I (inputs x.mu v.I pt) os' (some z), a),
        update b m (bs, none, (b m).2.2)) (update τ m ⟨(τ m).arm, coins, z.2⟩) rs W' _ (tab (some z)) (P.aim hC lead mates x.mu (v.I, z.1) z.2 same all)
    have desk' (coins) : deskOf A key ((t.shown n u (a n).1 (a n).2).aimed m C x.mu v.I (inputs x.mu v.I pt) os' (some z), a)
        (update τ m ⟨(τ m).arm, coins, z.2⟩) rs = deskOf A key (t, a) τ rs := by
      obtain ⟨d1, d2⟩ := desk_aimed (A := A) (key := key) (a := a) (rs := rs) (τ := τ) (s := (t.shown n u (a n).1 (a n).2).log) hC coins z.2 z.2 x.mu (v.I, z.1)
      exact congrArg₂ (Desk.mk t.books) (d1.trans desk) d2
    have sim' (y) : simOf A key ((t.shown n u (a n).1 (a n).2).aimed m C x.mu v.I (inputs x.mu v.I pt) os' (some z), a) (update τ m y) W' =
        ⟨t.key.map (img A key, ·), { (recast t.log a τ).put n { simTry (a n) u with stage := .shown } with
          teams := update (recast t.log a τ).teams m (some { simTeam (τ m) C with aim := some (v.I, z.1), val := y }), aimed := x.mu :: t.log.aimed },
          W', List.ofFn (inputs x.mu v.I pt) ++ t.met, false⟩ :=
      congrArg (Sim.State.mk _ · _ _ _) ((recast_aimed (s := (t.shown n u (a n).1 (a n).2).log) x.mu (v.I, z.1) z.2 y).trans (by rw [sim]; rfl))
    simp only [worthAt, desk', sim'] at step
    have mem {all bs} := mem_coinsIf fit.row.1.orders.1 (honest_nonempty fit C.S) (all := all) (bs := bs)
    cases hit
    · exact (mean_mono (coinsIf C.S false) fun bs h => step bs bs (fun _ _ => rfl) fun c => nomatch (mem h).1 c).trans
        (worth_sample (Sim.short C.S) _).ge
    · exact mean_le _ fun bs h => step bs (fun _ => true) ((mem h).2 rfl) fun _ => h3 z hp rfl
  have met' : ¬ ∃ j, x.mu ++ w1Encode (candidate v.I pt j) ∈ (simOf A key (t, a) τ W).met := met
  simp only [met, met', not_false_eq_true, decide_true, if_true, if_false, Option.elim_some, planting, mean_bind, mean_map, hpt]
  rw [mean_unif_prod, mean_comm (unif (Fin G.ρ.G → Out))]
  refine mean_mono _ fun ν _ => ?_
  rw [challenges_own, bind_assoc, worth_own, mean_challenges fit.row.1 len clean met]
  simp only [bind_assoc, worth_sample, pure_bind]
  refine mean_mono _ fun os _ => mean_mono _ fun i _ => ?_
  rw [show (simTeam (τ m) C).val = τ m from rfl, L'.before m C hC free]
  have plain (i) : (W (inputs x.mu v.I pt i)).getD (os i) = os i := by rw [(new i).2]; rfl
  have arm := L'.before m C hC free
  obtain ⟨full, j, e⟩ | ⟨full, e⟩ := nth_cases (chal g) os i
  · rcases ho : (b m).2.1 with _ | o'
    · simp only [planted, e, Levers.Sim.plant, show among _ _ _ = some j from e, coined, Option.elim_some, Option.elim_none, Option.map_none, bind_assoc, pure_bind, ite_bind,
        Option.bind_eq_bind, Option.bind_some, Option.bind_none]
      have := fin os os ν false W (fun _ _ => rfl) plain fun _ _ => nofun
      simp only [after, arm, ho, simTry, hv, Option.map_some] at this
      exact this
    · simp only [planted, e, Levers.Sim.plant, show among _ _ _ = some j from e, coined, Option.elim_some, Option.map_some, comp_update,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, bind_assoc, pure_bind, ite_bind]
      have := fin os (update os j o') ((Levers.Sim.ranked (chal g ∘ update os j o') (x.rate v.I pt (chal g ∘ update os j o')) j).getD ν)
        (Levers.Sim.ranked (chal g ∘ update os j o') (x.rate v.I pt (chal g ∘ update os j o')) j).isSome
        (update W (inputs x.mu v.I pt j) (some o')) (fun z hz => update_of_ne (hz j).symm ..) (fun i => ?_) fun z hz hit => ?_
      · simp only [after, comp_update, arm, ho, coined, simTry, hv, Option.map_some] at this
        exact this
      · by_cases c : i = j
        · subst c; simp
        · rw [update_of_ne (inj.ne c), update_of_ne c, plain]
      · obtain ⟨n', hn⟩ := Option.isSome_iff_exists.1 hit
        rw [hn, Option.getD_some, picked, ranked_some.1 hn] at hz
        obtain rfl := Option.some.inj hz
        simp [Armed, armC, arm, ho, coined]
  · simp only [planted, e, Levers.Sim.plant, show among _ _ _ = none from e, Option.elim_none, bind_assoc, pure_bind, ite_bind]
    have := fin os os ν false W (fun _ _ => rfl) plain fun _ _ => nofun
    simp only [after, arm, simTry, hv, Option.map_some] at this
    exact this
end RimeCapped.Levers.Any.Teams.Follow
