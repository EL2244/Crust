import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsCheck
-- A copy of `Glaze.Centred.Game.Proof.Sessions.SaneLight` at the constants of ML-DSA-87.
/-! # Sessions: oracle calls, commands, calls of the check, Join, Ready and Prove keep the state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {d : Deal Γ.ρ} {a : Rho × Mat} {K : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {s : Sim Γ} {c : Core U Z} {id : B32} {p : Pool Γ}
  {i : Party Γ.ρ} {run : ℕ}

/-- A call of a typed oracle, by the adversary or in a step. -/
theorem Sane.fine_ora {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {y : Inner Γ} {z}
    (hy : y = .ora z ∨ ∃ i, y = .act i (.ora z)) : ∀ r ∈ (nowHost U Z g N d a j K y R).support, Fine U Z j g N d a t r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  rcases hy with rfl | ⟨i, rfl⟩
  all_goals
    obtain ⟨e, ⟨-, e'⟩ | ⟨e₁, e'⟩⟩ := mem_ora hw
    · exact .inr (.inr (by dsimp only; rw [e, e']; exact H))
    by_cases cl : Clash R.1.1.table (fun x => (R.1.1.made x).map (·.1)) R.1.1.view z w.1.1
    · exact .inl (.inr ⟨e₁, cl⟩)
    · exact .inr (.inr (by dsimp only; rw [e, e']; exact H.ora hT e₁ cl))
/-- The read of a tag, or of a proved statement, changes no state. -/
theorem law_tag (caller) (u : LowSt U Z) : lawWith (lowHost U Z g N d a) (midCheck U Z j s caller (.tag id)) u =
    .pure (((s.pools id).bind (·.tag), s), u) := by
  cases e : s.pools id <;> simp only [midCheck_eq, poolFor, Ask.pool, e, Option.elim]
  · rfl
  · cases caller <;> simp only [Pool.serve, map_pure, put_same e] <;> rfl
theorem now_tag (R : NowSt U Z) : nowOp U Z j g N d a K i (.tag id) R = .pure ((R.1.1.pools id).bind (·.tag), R) := by
  rw [now_op]; simp only [midOp]; rw [law_tag, PMF.pure_map]; rfl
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
    exact .inr (.inr (by dsimp only; rw [low_still (x := .hash x) nofun u hu]; exact H))
  · intro t R H r hr
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
    rw [lawWith_call] at hw
    exact H.fine_ora hT (.inl rfl) w hw
  · refine keepsSane_step fun t R H hi al r hr => .inr (.inr ?_)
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
        have e' : (R.1.1.pools id).bind (·.tag) = q.tag := by rw [show R.1.1.pools id = some q from hq]; rfl
        exact H.restaged hT al hh ⟨hi, q, hq, h1, h2, fun _ => e', fun b => ⟨(h4 b).1, fun c => ⟨e.2, ((h4 b).2 c).2⟩⟩⟩
          (fun _ h => h) fun _ h => h
      · exact H.refused hT al
    · rw [mem_lawWith_pure.1 hr]; exact H.refused hT al
  · intro t R H r hr
    obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    rw [mem_lawWith_pure.1 hy]; exact .inr (.inr H)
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
    exact .inr (.inr (H.check (rows_T hρ) (fun i hi => .inl (e i hi)) v hv))
  · rw [mem_lawWith_pure.1 hy]; exact .inr (.inr H)

/-! ## Join -/
/-- The pool after a hidden party joined and entered. -/
abbrev entered (p : Pool Γ) (i : Party Γ.ρ) (e : ℕ → Option Entry) : Pool Γ :=
  { p with joined := insert i p.joined, entries := update p.entries i (some e) }
/-- The first hidden member gives a pool its places in the core. -/
def placed (s : Sim Γ) (id : B32) (B : Order Γ) : Sim Γ :=
  if s.base id = none then { s with base := update s.base id (some s.next), next := s.next + B.size } else s
theorem PoolOk.untagged (h : PoolOk U Z j g k t s c id p) (hm : i ∈ p.set) (hj : i ∉ p.joined) : p.tag = none :=
  by_contra fun e => hj (h.entries.1 i (h.entries.2 e i hm))
theorem frame_join (H : Sane U Z j g N k t s c) (hp : p ∈ s.pools id) (hi : i ∉ U.1) (hm : i ∈ p.set) (hj : i ∉ p.joined) (x out h) :
    Frame t s c (t.step i run x out ((t.2 i).put id h)) (placed (s.put id (entered p i fun _ => none)) id p.order) c := by
  have ok := H.pools id p hp
  have no : ∀ y, y ∉ (t.2 i).pools id := fun y hy => hj ((ok.hidden i hi).2.2 (hy ▸ Option.some_ne_none y))
  have A : ∀ q ∈ s.pools id, Follows q (entered p i fun _ => none) := fun q hq => Option.mem_unique hp hq ▸
    ⟨rfl, rfl, fun e => absurd (ok.untagged hm hj) e, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
  unfold placed
  split_ifs with e
  · exact ⟨rfl, events_step _, used_put fun y hy => (no y hy).elim, busy_put fun y hy => (no y hy).elim, fun _ _ h => h,
      fun _ _ _ _ _ sd _ h => ⟨sd, h⟩, rfl, rfl, rfl, rfl, rfl, fun id' h => update_off fun e' => h (e' ▸ e), Nat.le_add_right ..,
      fun _ _ => rfl, ⟨rfl, rfl⟩, after_put A⟩
  · exact ⟨rfl, events_step _, used_put fun y hy => (no y hy).elim, busy_put fun y hy => (no y hy).elim, fun _ _ h => h,
      fun _ _ _ _ _ sd _ h => ⟨sd, h⟩, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl, ⟨rfl, rfl⟩, after_put A⟩
theorem placed_pools (B) : (placed s id B).pools = s.pools := by unfold placed; split_ifs <;> rfl
theorem placed_table (B) : (placed s id B).table = s.table := by unfold placed; split_ifs <;> rfl
theorem placed_off (B) {id'} (e : id' ≠ id) : (placed s id B).base id' = s.base id' := by
  unfold placed; split_ifs; exacts [update_off e, rfl]
theorem Sane.joined (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') (hp : p ∈ s.pools id) (hi : i ∉ U.1) (hm : i ∈ p.set)
    (hj : i ∉ p.joined) (ls : Γ.Δ.listed p.set p.order.row) (al : (model Γ N.a N.s).allows t.1 i run (.inr (.join id p.set p.order))) (out) :
    Sane U Z j g N k (t.step i run (.inr (.join id p.set p.order)) out ((t.2 i).put id { set := p.set, order := p.order }))
      (placed (s.put id (entered p i fun _ => none)) id p.order) c := by
  have h := H.pools id p hp
  have F := frame_join (run := run) H hp hi hm hj (.inr (.join id p.set p.order)) out { set := p.set, order := p.order }
  have ht := h.untagged hm hj
  have mem : entered p i (fun _ => none) ∈ (placed (s.put id (entered p i fun _ => none)) id p.order).pools id := by
    rw [placed_pools]; exact put_mem
  have old {id' q} (e : id' ≠ id) (hq : q ∈ (placed (s.put id (entered p i fun _ => none)) id p.order).pools id') : q ∈ s.pools id' := by
    rw [placed_pools] at hq; exact (update_off e).symm.trans hq
  have off {id'} (e : id' ≠ id) : (placed (s.put id (entered p i fun _ => none)) id p.order).base id' = s.base id' := placed_off _ e
  obtain ⟨p', hp', A⟩ := F.pools id p hp
  obtain rfl := Option.mem_unique mem hp'
  have base : (placed (s.put id (entered p i fun _ => none)) id p.order).base id ≠ none ∧
      ∀ β ∈ (placed (s.put id (entered p i fun _ => none)) id p.order).base id,
        β + p.order.size ≤ (placed (s.put id (entered p i fun _ => none)) id p.order).next := by
    unfold placed; split_ifs with e
    · simp
    · exact ⟨e, h.base.2⟩
  refine H.frame F (fun id' q hq => ?_) (fun i' id' y hy => ?_)
    (fun i' r M e => (H.approved i' r M (by rwa [approved_put] at e)).mono (events_step _)) ?_ ⟨?_, H.joins_le al _⟩
    (fun _ e e' => absurd e e') (by rw [placed_table]; exact H.contents) (by rw [placed_table, F.view, F.made]; exact H.commits)
  · by_cases e : id' = id
    · subst e; obtain rfl := Option.mem_unique mem hq
      refine H.poolOk hT F hp A (insert_subset hm h.size.2.2) ⟨fun l hl => ?_, fun e => absurd ht e⟩ (fun l hl => ?_)
        ⟨⟨fun _ => ⟨i, mem_insert_self .., hi⟩, fun _ => base.1⟩, base.2⟩ (fun _ e e' => absurd e e') (fun _ e e' => absurd e e')
        (fun _ _ _ _ e e' => by simp [e] at e') (fun _ _ _ _ _ _ e e' => absurd e e') (fun _ _ _ _ _ _ _ e => .inl e) fun _ _ => ls
      · by_cases e : l = i
        · simp [e]
        · exact mem_insert_of_mem (h.entries.1 l (by simpa [e] using hl))
      · rw [pools_put]
        by_cases e : l = i
        · simp [e]
        · simpa [e] using h.hidden l hl
    · exact H.poolSame hT F (old e hq) (fun l _ => by rw [pools_put, if_neg fun c => e c.2]) (placed_off _ e)
  · rw [pools_put] at hy
    split_ifs at hy with e
    · obtain ⟨rfl, rfl⟩ := e; cases hy
      refine ⟨hi, _, mem, rfl, rfl, fun e => absurd rfl e, fun b => ⟨?_, fun e => absurd rfl e⟩⟩
      exact (congrFun F.made _).trans (by_contra fun e => (H.made_tag e hp).1 ht)
    · refine H.heldSame hT F hy fun q hq q' hq' _ _ _ _ e => ?_
      by_cases e' : id' = id
      · subst e'; obtain rfl := Option.mem_unique mem hq'; obtain rfl := Option.mem_unique hp hq; exact e
      · exact Option.mem_unique hq (old e' hq') ▸ e
  · by_cases e : s.base id = none
    swap
    · exact H.basesSame F (by unfold placed; rw [if_neg e])
    have new : (placed (s.put id (entered p i fun _ => none)) id p.order).base id = some s.next := by
      unfold placed; rw [if_pos e]; exact update_on
    refine ⟨fun id' e' => ?_, fun id₁ id₂ ne β hβ β' hβ' q hq q' hq' => ?_⟩
    · by_cases c : id' = id
      · subst c; exact mem ▸ Option.some_ne_none _
      · rw [placed_off _ c] at e'; rw [placed_pools]; exact (update_off c).trans_ne (H.bases.1 id' e')
    by_cases c₁ : id₁ = id
    · subst c₁; obtain rfl := Option.mem_unique new hβ
      exact .inr ((H.pools id₂ q' (old ne.symm hq')).base.2 β' ((off ne.symm).symm.trans hβ'))
    by_cases c₂ : id₂ = id
    · subst c₂; obtain rfl := Option.mem_unique new hβ'
      exact .inl ((H.pools id₁ q (old ne hq)).base.2 β ((off ne).symm.trans hβ))
    · exact H.bases.2 id₁ id₂ ne β ((off c₁).symm.trans hβ) β' ((off c₂).symm.trans hβ') q (old c₁ hq) q' (old c₂ hq')
  · by_cases e : s.base id = none
    swap
    · exact H.nextSame F (by unfold placed; rw [if_neg e])
    obtain ⟨G, h1, h2, h3⟩ := H.next.1
    refine ⟨insert (id, p.order) G, ?_, ?_, fun x hx => ?_⟩
    · rw [joins_step]; exact insert_subset_insert _ h1
    · rw [sum_insert fun c => h3 _ c e, ← h2, add_comm]; unfold placed; rw [if_pos e]
    · rcases mem_insert.1 hx with rfl | hx
      · exact base.1
      · rw [F.base _ (h3 x hx)]; exact h3 x hx
theorem mid_enter (hp : p ∈ s.pools id) (h : i ∈ p.joined ∧ p.entries i = none) (e) :
    midCheck U Z j s (some i) (.enter id e) = pure ((), s.put id { p with entries := update p.entries i (some e) }) := by
  simp only [midCheck_eq, poolFor, Ask.pool, show s.pools id = some p from hp, Option.elim_some, Pool.serve, if_pos h, map_pure]
theorem midOp_join {o S B} (hp : poolFor s.pools (.join id S B) = some p) (ok : p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined)
    (he : p.entries i = none) : midOp U Z j o K i (.join id S B) s =
      (fun _ => (true, placed (s.put id (entered p i fun _ => none)) id B)) <$> (List.range B.size).forM fun n => low (.list id n S B i) := by
  simp only [midOp]
  rw [midCheck_eq]
  simp only [hp, Option.elim_some, Pool.serve, if_pos ok, map_pure, pure_bind, if_true, Ask.pool]
  rw [mid_enter (p := { p with joined := insert i p.joined }) put_mem ⟨mem_insert_self .., he⟩, put_put, ← bind_pure_comp]
  rfl
theorem midOp_join_no {o S B} (no : ∀ p ∈ poolFor s.pools (.join id S B), ¬ (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined)) :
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
  refine keepsSane_step fun t R H hi al r hr => .inr (.inr ?_)
  simp only [control] at hr
  split_ifs at hr with e
  swap
  · rw [mem_lawWith_pure.1 hr]; exact H.refused hT al
  rw [op, lawWith_call_seq] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hy
  by_cases no : ∀ p ∈ poolFor R.1.1.pools (.join id S B), ¬ (p.set = S ∧ p.order = B ∧ i ∈ S ∧ i ∉ p.joined)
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
  simp only [midBare, midOp_join hp ⟨rfl, rfl, h3, h4⟩ (by_contra fun c => h4 ((H₁.pools _ p put_mem).entries.1 i c))] at hw
  obtain ⟨v, hv, rfl⟩ := mem_lawWith_map.1 hw
  have still := ((Runs.forM (ok := fun x : Low U Z => ∀ id n p y, x ≠ .core id n p y) fun n _ =>
    Runs.call (x := Low.list id n p.set p.order i) nofun).law
    (J := fun u : LowSt U Z => u.1.1 = R.2.1.1) (fun x u hx hu r hr => (low_still hx r hr).trans hu) rfl v hv).2
  rw [mem_lawWith_pure.1 hr]
  have := H₁.joined hT put_mem hi h3 h4 e.2.2 al .done
  rw [put_put] at this
  exact still ▸ this

/-! ## Prove -/
theorem staged_eq (l : Ledger Γ) (h : Held Γ) (b st) : l.staged id h b st = l.put id { h with stage := update h.stage b st } := rfl
/-- A block that is used up with no proof. -/
theorem Sane.spent (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {x out} (al : (model Γ N.a N.s).allows t.1 i run x) {h : Held Γ}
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
theorem Sane.proved (H : Sane U Z j g N k t s c) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {x out} (al : (model Γ N.a N.s).allows t.1 i run x) {h : Held Γ}
    (hh : h ∈ (t.2 i).pools id) (hp : p ∈ s.pools id) {b ct picks o n ch os} (st : h.stage b = .scored ct picks o) (pk : picks n = some ch)
    (e : os i = o n ∧ (Γ.row h.order.row).InWindow (∑ l ∈ h.set, os l)) :
    Sane U Z j g N k (t.step i run x out ((t.2 i).staged id h b (.proved ct n ch os)))
      (s.put id { p with proved := update p.proved (h.order.number b n, i, ct, ch, o n) (some 0) }) c := by
  obtain ⟨hi, q, hq, h1, h2, h3, h4⟩ := H.ledgers i id h hh
  obtain rfl := Option.mem_unique hp hq
  rw [h2] at e ⊢
  have ok := H.pools id p hp
  have now := h4 b
  rw [st] at now
  obtain ⟨⟨⟨v, bd⟩, sent, -, lt⟩, tg⟩ := now
  have hn : n < p.order.K := lt n (by simp [pk])
  replace sent : Sent s c id (p.order.number b n) i ch (o n) := by have := sent n hn; rwa [pk] at this
  have ht : p.tag ≠ none := h3 (tg nofun).1 ▸ (tg nofun).1
  have A : Follows p { p with proved := update p.proved (p.order.number b n, i, ct, ch, o n) (some 0) } :=
    ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ h => update_ne_none _ h⟩
  have F : Frame t s c (t.step i run x out ((t.2 i).staged id h b (.proved ct n ch os)))
      (s.put id { p with proved := update p.proved (p.order.number b n, i, ct, ch, o n) (some 0) }) c :=
    ⟨rfl, events_step _, used_put fun y hy b' e => ?_, busy_put fun y hy b' e => ?_, fun _ _ h => h,
      fun _ _ _ _ _ sd _ h => ⟨sd, h⟩, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, le_rfl, fun _ _ => rfl, ⟨rfl, rfl⟩,
      after_put fun q hq => Option.mem_unique hp hq ▸ A⟩
  rotate_left
  · obtain rfl := Option.mem_unique hh hy
    exact (update_off fun c => by rw [c, st] at e; cases e).trans e
  · obtain rfl := Option.mem_unique hh hy
    by_cases c : b' = b
    · subst c; exact update_on.trans_ne nofun
    · exact (update_off c).trans_ne e
  have names (l id') : ((t.step i run x out ((t.2 i).staged id h b (.proved ct n ch os))).2 l).pools id' ≠ none ↔
      (t.2 l).pools id' ≠ none := by
    rw [staged_eq, pools_put]; split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; simp [show (t.2 l).pools id' = some h from hh]
    · rfl
  refine H.frame F (fun id' q hq => ?_) (fun i' id' y hy => ?_)
    (fun i' r M e => (H.approved i' r M (by rwa [staged_eq, approved_put] at e)).mono (events_step _)) (H.basesSame F rfl)
    ⟨H.nextSame F rfl, H.joins_le al _⟩ (fun _ e e' => absurd e e') H.contents H.commits
  · by_cases c : id' = id
    swap
    · exact H.poolSame hT F ((update_off c).symm.trans hq) (fun l _ => names l id') rfl
    subst c; obtain rfl := Option.mem_unique hq put_mem
    refine H.poolOk hT F hp A ok.size.2.2 ok.entries (fun l hl => ⟨(ok.hidden l hl).1, (ok.hidden l hl).2.trans (names l _).symm⟩) ok.base
      (fun _ e e' => absurd e e') (fun _ e e' => absurd e e') (fun _ _ _ _ e e' => by simp [e] at e') (fun m l ct' ch' o' _ e e' => ?_)
      fun m l ct' ch' o' r hl e => .inl ((update_off fun c => hi (by cases c; exact hl)).symm.trans e)
    obtain ⟨⟩ : (m, l, ct', ch', o') = (p.order.number b n, i, ct, ch, o n) := by_contra fun c => e' ((update_off c).trans e)
    exact ⟨ok.size.2.2 ((ok.hidden i hi).2.2 (hh ▸ Option.some_ne_none _)), b, n, v, ⟨rfl, hn⟩, bd, sent⟩
  · rw [staged_eq, pools_put] at hy
    split_ifs at hy with c
    · obtain ⟨rfl, rfl⟩ := c; cases hy
      refine ⟨hi, _, put_mem, h1, h2, h3, fun b' => ?_⟩
      by_cases c : b' = b
      · subst c; simp only [update_self]
        exact ⟨⟨⟨v, bd⟩, e.1 ▸ sent, h1 ▸ e.2, by simp [e.1], hn⟩, fun _ => tg nofun⟩
      · simp only [update_of_ne c]
        exact ⟨F.stage A (fun _ => ⟨ht, ok.based hT ht⟩) (fun m hm ct' ch' o' e =>
          (update_off fun e' => c (number_inj hm hn (Prod.mk.inj e').1).1).trans e) (h4 b').1, (h4 b').2⟩
    · refine H.heldSame hT F hy fun q h₁ q' h₂ _ _ _ _ e => ?_
      by_cases c' : id' = id
      · subst c'; obtain rfl := Option.mem_unique h₂ put_mem; obtain rfl := Option.mem_unique hp h₁
        exact (update_off fun e' => c ⟨(Prod.mk.inj (Prod.mk.inj e').2).1, rfl⟩).trans e
      · exact Option.mem_unique h₁ ((update_off c').symm.trans h₂) ▸ e
theorem now_prove {R : NowSt U Z} (hp : p ∈ R.1.1.pools id) (n ct ch o) : nowOp U Z j g N d a K i (.prove id n ct ch o) R =
    .pure (true, (R.1.1.put id { p with proved := update p.proved (n, i, ct, ch, o) (some 0) }, R.1.2), R.2) := by
  rw [now_op]; simp only [midOp, show R.1.1.pools id = some p from hp, lawWith_pure, PMF.pure_map]; rfl
theorem saneAt6 : SaneAt 6 := by
  intro Γ hρ U Z j g N d a K x hx
  have hT := rows_T hρ
  rcases x with _ | ⟨i, run, x | x⟩ | i | ⟨c, x⟩
  any_goals cases hx
  cases x <;> try cases hx
  rename_i id b n os
  refine keepsSane_step fun t R H hi al r hr => .inr (.inr ?_)
  simp only [control] at hr
  split at hr
  swap
  · rw [mem_lawWith_pure.1 hr]; exact H.refused hT al
  rename_i h hh
  split at hr
  swap
  · rw [mem_lawWith_pure.1 hr]; exact H.refused hT al
  rename_i ct picks o st
  obtain ⟨-, p, hp, -, -, -, h4⟩ := H.ledgers i id h hh
  have hv : R.1.1.view (id, b, i) ≠ none := by
    have := (h4 b).1; rw [st] at this; obtain ⟨⟨v, e, -⟩, -⟩ := this; exact e ▸ Option.some_ne_none v
  have hb : h.stage b ≠ .fresh := st ▸ nofun
  split at hr
  swap
  · rw [mem_lawWith_pure.1 hr]; exact H.spent hT al hh hv hb
  rename_i ch pk
  split_ifs at hr with e
  swap
  · rw [mem_lawWith_pure.1 hr]; exact H.spent hT al hh hv hb
  rw [op, lawWith_call_seq, show nowHost U Z g N d a j K (.act i (.prove ..)) R = _ from now_prove hp .., PMF.pure_bind] at hr
  rw [mem_lawWith_pure.1 hr]
  exact H.proved hT al hh hp st pk e

end Glaze.Game.Sess
