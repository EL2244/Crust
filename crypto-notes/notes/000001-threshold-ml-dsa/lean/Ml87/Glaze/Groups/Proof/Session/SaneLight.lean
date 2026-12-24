import Ml87.Glaze.Groups.Proof.Session.StepsCheck
-- A copy of `Ml87.Glaze.Joined.Proof.Session.SaneLight` for keys on small groups.
/-! # Sessions: oracle calls, commands, calls of the check, Join and Ready keep the state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {s : Sim Γ} {c : Core U Z} {id : Sid} {p : Pool Γ}
  {i : Party Γ.ρ} {run : ℕ}

/-- A call of a typed oracle, by the adversary or in a step. -/
theorem Sane.fine_ora {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {y : Inner Γ} {z}
    (hy : y = .ora z ∨ ∃ i, y = .act i (.ora z)) : ∀ r ∈ (nowHost U Z g N d a j K y R).support, Fine U Z j g N d a t r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  rcases hy with rfl | ⟨i, rfl⟩
  all_goals
    obtain ⟨e, ⟨-, e'⟩ | ⟨e₁, e'⟩⟩ := mem_ora hw
    · exact .inr (by dsimp only; rw [e, e']; exact H)
    by_cases cl : Clash R.1.1.table (commits R.1.1) z w.1.1
    · exact .inl (.inl (.inr ⟨e₁, cl⟩))
    · exact .inr (by dsimp only; rw [e, e']; exact H.ora hT e₁ cl)
/-- The read of a tag changes no state. -/
theorem law_tag (caller) (u : LowSt U Z) : lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.tag id)) u =
    .pure (((s.pools id).bind (·.tossed.map fun τ => (τ.tag, τ.lam)), s), u) := by
  cases e : s.pools id <;> simp only [midCheck_eq, poolFor, Ask.pool, e, Option.elim]
  · rfl
  · cases caller <;> simp only [Pool.serve, map_pure, put_same e] <;> rfl
theorem tag_map (x : Option (Pool Γ)) : (x.bind (·.tossed.map fun τ => (τ.tag, τ.lam))).map (·.1) = x.bind (·.tossed.map (·.tag)) := by
  cases x; exacts [rfl, Option.map_map ..]
theorem now_tag (R : NowSt U Z) : nowOp U Z j g N d a K i (.tag id) R = .pure ((R.1.1.pools id).bind (·.tossed.map (·.tag)), R) := by
  rw [now_op]; simp only [midOp]; rw [lawWith_map, law_tag, PMF.pure_map, PMF.pure_map, ← tag_map]; rfl
theorem saneAt0 : SaneAt 0 := by
  intro Γ hρ U Z j g N d a K x hx
  have hT := rows_T hρ
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · intro t R H r hr
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hw
    obtain ⟨v, hv, rfl⟩ := mem_nowHost.1 hw
    obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hv
    rw [low, lawWith_call] at hu
    exact .inr (by dsimp only; rw [low_still (x := .hash x) nofun u hu]; exact H)
  · intro t R H r hr
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hw
    exact H.fine_ora hT (.inl rfl) w hw
  · refine keepsSane_step fun t R H hi al r hr => .inr ?_
    rcases x with x | x
    · cases x <;> rw [mem_lawWith_pure.1 hr]
      case sign q =>
        split_ifs with e
        · refine H.noted hT al rfl fun r M h => ?_
          by_cases c : r = run
          · subst c; obtain rfl : q.msg = M := by simpa using h
            exact ⟨i, r, q, ⟨_, _, List.mem_cons_self⟩, e, rfl⟩
          · exact (H.approved i r M (by simpa [c] using h)).mono (events_step _)
        · exact H.refused hT al
      all_goals exact H.refused hT al
    cases x <;> try cases hx
    rename_i id
    simp only [control] at hr
    split at hr
    · rename_i h hh
      rw [op, lawWith_call_seq, show nowHost U Z g N d a j K (.act i (.tag id)) R = _ from now_tag R, PMF.pure_bind] at hr
      rw [mem_lawWith_pure.1 hr]
      split_ifs with e
      · obtain ⟨hi, q, hq, h1, h2, -, h4⟩ := H.ledgers i id h hh
        have e' : (R.1.1.pools id).bind (·.tossed.map (·.tag)) = q.tossed.map (·.tag) := by rw [show R.1.1.pools id = some q from hq]; rfl
        exact H.restaged hT al hh ⟨hi, q, hq, h1, h2, fun _ => e', fun b => ⟨(h4 b).1, fun c => ⟨e.2, ((h4 b).2 c).2⟩⟩⟩
          (fun _ h => h) fun _ h => h
      · exact H.refused hT al
    · rw [mem_lawWith_pure.1 hr]; exact H.refused hT al
  · intro t R H r hr
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    rw [mem_lawWith_pure.1 hy]; exact .inr H
  · cases hx
theorem saneAt1 : SaneAt 1 := by
  intro Γ hρ U Z j g N d a K x hx
  rcases x with _ | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
  any_goals cases hx
  · cases x <;> cases hx
  intro t R H r hr
  obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
  simp only [ruling] at hy
  split_ifs at hy with e
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hw
    obtain ⟨v, hv, rfl⟩ := mem_nowHost.1 hw
    refine (H.check (rows_T hρ) (fun i hi => .inl (e i hi)) v hv).imp_left fun o => ?_
    cases x <;> first | exact o.elim | exact .inr (.inr (.inr o))
  · rw [mem_lawWith_pure.1 hy]; exact .inr H

/-! ## Join -/
/-- The pool after a hidden party joined and entered. -/
abbrev entered (p : Pool Γ) (i : Party Γ.ρ) (e : ℕ → Option Leaf) : Pool Γ :=
  { p with joined := insert i p.joined, entries := update p.entries i (some e) }
theorem PoolOk.untossed (h : PoolOk U Z j g k t s c id p) (hi : i ∉ U.1) (hm : i ∈ p.set) (hj : i ∉ p.joined) : p.tossed = none :=
  by_contra fun e => hj (h.joinedOf e hm hi)
theorem Sane.joined (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') (hp : p ∈ s.pools id) (hi : i ∉ U.1) (hm : i ∈ p.set)
    (hj : i ∉ p.joined) (ls : Γ.Δ.listed p.set p.order.row) (al : (model Γ N.a N.s).allows t.1 i run (.inr (.join id p.set p.order))) (out) :
    Sane U Z j g N k (t.step i run (.inr (.join id p.set p.order)) out ((t.2 i).put id { set := p.set, order := p.order }))
      (s.put id (entered p i fun _ => none)) c := by
  have h := H.pools id p hp
  have ht := h.untossed hi hm hj
  have no : ∀ y, y ∉ (t.2 i).pools id := fun y hy => hj ((h.hidden i hi).2.1.2 (hy ▸ Option.some_ne_none y))
  have A : Follows p (entered p i fun _ => none) := ⟨rfl, rfl, absurd ht, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩
  have A' : ∀ q ∈ s.pools id, Follows q (entered p i fun _ => none) := fun q hq => Option.mem_unique hp hq ▸ A
  have F : Frame t s c (t.step i run (.inr (.join id p.set p.order)) out ((t.2 i).put id { set := p.set, order := p.order }))
      (s.put id (entered p i fun _ => none)) c :=
    ⟨rfl, events_step _, used_put fun y hy => (no y hy).elim, busy_put fun y hy => (no y hy).elim, .refl _, .refl _, rfl, rfl, rfl, rfl, rfl,
      fun _ _ => rfl, ⟨rfl, rfl⟩, after_put A'⟩
  refine H.frame F (fun id' q hq => ?_) (fun i' id' y hy => ?_)
    (fun i' r M e => (H.approved i' r M (by rwa [approved_put] at e)).mono (events_step _)) (H.joins_le al _)
    (H.placedPut A' fun b e => ⟨p, hp, e⟩) H.unique H.fresh
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique put_mem hq
      refine H.poolOk hT F hp A (insert_subset hm h.size.2.2) ⟨fun l hl => ?_, absurd ht⟩ (fun l hl => ?_) (fun e => not_off e)
        (fun _ _ e e' => by simp [e] at e') (fun _ e e' => absurd e e') (fun _ _ e e' => absurd e e') fun _ _ _ e => .inl e
      · by_cases e : l = i; exacts [e ▸ hm, h.entries.1 l (by simpa [e] using hl)]
      · rw [pools_put, joins_step]
        refine and_assoc.1 ⟨?_, fun _ => ⟨mem_insert_self .., ls⟩⟩
        by_cases e : l = i
        · simp [e]
        · simpa [e] using And.intro (h.hidden l hl).1 (h.hidden l hl).2.1
    · exact H.poolSame hT F ((update_off e).symm.trans hq) fun l _ => by rw [pools_put, if_neg fun c => e c.2]
  · rw [pools_put] at hy
    split_ifs at hy with e
    · obtain ⟨rfl, rfl⟩ := e; cases hy
      exact ⟨hi, _, put_mem, rfl, rfl, fun e => absurd rfl e, fun b => ⟨by_contra fun e => (H.made_tag e hp).1 ht, fun e => absurd rfl e⟩⟩
    · refine H.heldSame F hy fun q hq q' hq' _ _ e => ?_
      by_cases e' : id' = id
      · subst e'; obtain rfl := Option.mem_unique put_mem hq'; obtain rfl := Option.mem_unique hp hq; exact e
      · exact Option.mem_unique hq ((update_off e').symm.trans hq') ▸ e
theorem mid_enter (hp : p ∈ s.pools id) (h : i ∈ p.set ∧ p.entries i = none) (e) :
    midCheck U Z j s (some i) (.enter id e) = pure ((), s.put id { p with entries := update p.entries i (some e) }) := by
  simp only [midCheck_eq, poolFor, Ask.pool, show s.pools id = some p from hp, Option.elim_some, Pool.serve, if_pos h, map_pure]
theorem midOp_join {o S B} (hp : poolFor s.pools (.join id S B) = some p) (ok : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined ∧ p.entries i = none) :
    midOp U Z j o K i (.join id S B) s =
      (fun _ => (true, s.put id (entered p i fun _ => none))) <$> (List.range B.size).forM fun n => low (.list id n S B i) := by
  simp only [midOp]
  rw [midCheck_eq]
  simp only [hp, Option.elim_some, Pool.serve, if_pos ok, map_pure, pure_bind, if_true, Ask.pool]
  rw [mid_enter (p := { p with joined := insert i p.joined }) put_mem ⟨ok.1 ▸ ok.2.2.1, ok.2.2.2.2⟩, put_put, ← bind_pure_comp]
  rfl
theorem midOp_join_no {o S B} (no : ∀ p ∈ poolFor s.pools (.join id S B), ¬ (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined ∧ p.entries i = none)) :
    midOp U Z j o K i (.join id S B) s = pure (false, (poolFor s.pools (.join id S B)).elim s (s.put id)) := by
  simp only [midOp]
  rw [midCheck_eq]
  cases hp : poolFor s.pools (.join id S B)
  · rfl
  · simp only [Option.elim_some, Pool.serve, if_neg (no _ hp), map_pure, pure_bind]; rfl
theorem saneAt2 : SaneAt 2 := by
  intro Γ hρ U Z j g N d a K x hx
  have hT := rows_T hρ
  rcases x with _ | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
  any_goals cases hx
  cases x <;> try cases hx
  rename_i id S B
  refine keepsSane_step fun t R H hi al r hr => .inr ?_
  simp only [control] at hr
  split_ifs at hr with e
  swap
  · rw [mem_lawWith_pure.1 hr]; exact H.refused hT al
  rw [op, lawWith_call_seq] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hy
  by_cases no : ∀ p ∈ poolFor R.1.1.pools (.join id S B), ¬ (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined ∧ p.entries i = none)
  · simp only [midBare, midOp_join_no no] at hw
    obtain rfl := mem_lawWith_pure.1 hw
    rw [mem_lawWith_pure.1 hr]
    refine Sane.refused ?_ hT al
    cases hp : poolFor R.1.1.pools (.join id S B)
    · exact H
    · exact H.poolFor hT hp
  push Not at no
  obtain ⟨p, hp, rfl, rfl, h3, h4⟩ := no
  have H₁ := H.poolFor hT hp
  simp only [midBare, midOp_join hp ⟨rfl, rfl, h3, h4⟩] at hw
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hw
  have still := ((Runs.forM (ok := fun x : Low U Z => ∀ id n y, x ≠ .core id n y) fun n _ =>
    Runs.call (x := Low.list id n p.set p.order i) nofun).law
    (J := fun u : LowSt U Z => u.1.1 = R.2.1.1) (fun x u hx hu r hr => (low_still hx r hr).trans hu) rfl v hv).2
  rw [mem_lawWith_pure.1 hr]
  have := H₁.joined hT put_mem hi h3 h4.1 e.2.2 al .done
  rw [put_put] at this
  exact still ▸ this

/-! ## Blocks that are used up -/
theorem staged_eq (l : Ledger Γ) (h : Held Γ) (b st) : l.staged id h b st = l.put id { h with stage := update h.stage b st } := rfl
/-- A block that is used up with no proof. -/
theorem Sane.usedUp (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {x out} (al : (model Γ N.a N.s).allows t.1 i run x) {h : Held Γ}
    (hh : h ∈ (t.2 i).pools id) {b} (hv : s.view (id, b, i) ≠ none) (hb : h.stage b ≠ .fresh) :
    Sane U Z j g N k (t.step i run x out ((t.2 i).staged id h b .used)) s c := by
  obtain ⟨hi, q, hq, h1, h2, h3, h4⟩ := H.ledgers i id h hh
  refine H.restaged hT al hh ⟨hi, q, hq, h1, h2, h3, fun b' => ?_⟩ (fun b' e => ?_) fun b' e => ?_
  all_goals by_cases c : b' = b
  any_goals simp only [update_of_ne c]; assumption
  any_goals subst c; simp only [update_self]
  · exact ⟨hv, fun _ => (h4 b').2 hb⟩
  · simp only [update_of_ne c]; exact h4 b'
  · nofun

end Glaze.Game.Joined.Sess
