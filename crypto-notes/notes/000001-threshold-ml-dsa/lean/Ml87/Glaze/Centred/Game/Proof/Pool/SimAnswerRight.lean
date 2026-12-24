import Ml87.Glaze.Centred.Game.Proof.Pool.SimAnswerLeft
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimAnswerRight` at the constants of ML-DSA-87.
/-! # Answer: the calls of the simulator and of the party over the check -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {i : Party Γ.ρ} {id : B32} {n : ℕ} {q : Pool Γ} {g : Game₁ Γ}

/-- The game with another state of one pool of the check. -/
def Game₁.put (g : Game₁ Γ) (id : B32) (q : Pool Γ) : Game₁ Γ := ({ g.1 with shared := update g.1.shared id (some q) }, g.2)
theorem Game₁.put_self (hq : g.1.shared id = some q) : g.put id q = g := by rw [Game₁.put, ← hq, update_eq_self]
theorem Game₁.put_put (q q' : Pool Γ) : (g.put id q).put id q' = g.put id q' := by simp only [Game₁.put, update_idem]
theorem Game₁.put_shared (q : Pool Γ) : (g.put id q).1.shared id = some q := update_self ..
/-- A call on a pool that exists. -/
theorem ideal_pool {c x} (h : ∀ l ∈ c, g.1.log.Corrupt l) (hq : poolFor g.1.shared x = some q) : checkHost Qa Qs (.ideal c x) g =
    (lawWith (envHost Γ) (q.serve (sample (Common.unif _)) (fun _ _ => sample (tossed Γ.ρ Γ.R)) (fun p => sample (sharing p.set p.order.row)) c x)
      g.2).map fun r => (some r.1.1, { g.1 with shared := update g.1.shared x.pool (some r.1.2) }, r.2) := by
  rw [check_ideal Qa Qs h, check, hq, Option.elim_some, lawWith_map, PMF.map_comp]; rfl
variable (hq : g.1.shared id = some q)
include hq
theorem ideal_twist (tag : q.tag ≠ none) (hn : n < q.order.size) : checkHost Qa Qs (.ideal none (.twist id n)) g =
    (twistLaw (q.twists n)).map fun ω => (some (some ω), g.put id { q with twists := update q.twists n (some ω) }) := by
  rw [ideal_pool (q := q) (by simp) (by exact hq)]
  simp only [Pool.serve, if_pos (And.intro tag hn), lawWith_map, lawWith_cell, PMF.map_comp]
  rfl
theorem ideal_share {l u} (bad : g.1.log.Corrupt l) (joined : l ∈ q.joined) (hn : n < q.order.size) (hu : q.shares n = some u) :
    checkHost Qa Qs (.ideal (some l) (.share id n)) g = .pure (some (some (u l)), g) := by
  rw [ideal_pool (q := q) (by simpa using bad) (by exact hq)]
  simp only [Pool.serve, if_pos (And.intro joined hn), cell, hu, Option.elim_some, map_pure, lawWith_pure, PMF.pure_map, Ask.pool]
  exact congrArg (fun x => PMF.pure (_, x)) (Game₁.put_self hq)
theorem ideal_prove {l u ω ct c o r} (bad : g.1.log.Corrupt l) (tag : q.tag ≠ none) (mem : l ∈ q.set) (hn : n < q.order.size)
    (hu : q.shares n = some u) (hω : q.twists n = some ω) (ok : ∃ e ∈ (q.entries l).bind (· n), e.Proves (Γ.row q.order.row) (ω l) c r (o - u l)) :
    checkHost Qa Qs (.ideal (some l) (.prove id n ct c o r)) g =
      .pure (some true, g.put id { q with proved := update q.proved (n, l, ct, c, o) (some r) }) := by
  rw [ideal_pool (q := q) (by simpa using bad) (by exact hq)]
  simp only [Pool.serve, if_pos (And.intro tag (And.intro mem hn)), cell, hu, hω, Option.elim_some, pure_bind, lawWith_pure, PMF.pure_map,
    Ask.pool, ok, if_true, decide_true]
  rfl
theorem below_twist {z : Stand Γ} {seed} (a : z.tossed seed = some id) (tag : q.tag ≠ none) (hn : n < q.order.size) (c l) :
    lawWith (checkHost Qa Qs) (below C c (.inl (.inr (.inr (.tossOut seed l n)))) z) g =
      (twistLaw (q.twists n)).map fun ω => ((ω l, z), g.put id { q with twists := update q.twists n (some ω) }) := by
  simp only [below, a, Option.elim_some, lawWith_seq, lawWith_map, move, lawWith_call, ideal_twist hq tag hn, PMF.map_comp, PMF.bind_map]
  rfl
theorem opR_check {z : Stand Γ} {rs : Rounds Γ} {p : Round Γ} (hp : rs id = some p)
    (a : z.tossed p.seed = some id) (tag : q.tag ≠ none) (hn : n < q.order.size)
    (run pair sent x l ct c o) :
    opR C Qa Qs i run pair sent x (.check id (n, l, ct, c, o)) ((rs, z), g) = if sent l = none then .pure (false, (rs, z), g) else
      (twistLaw (q.twists n)).map fun ω => (verdict z.ideal id p n ct c l (ω l) o (sent l), (rs, z),
        g.put id { q with twists := update q.twists n (some ω) }) := by
  simp only [opR, under, relay, adapt, Ask.pool, hp]
  rcases sent l with _ | ℓ
  · simp only [Option.elim_none, serve_pure, map_pure, lawWith_pure, PMF.pure_map, if_true]
  · simp only [Option.elim_some, serve_seq, serve_map, ora₂, ask₂, serve_call, lawWith_map, lawWith_seq]
    erw [below_twist hq a tag hn]
    simp only [below, ideal₂, lawWith_map, lawWith_sample, PMF.map_comp, PMF.bind_map, PMF.map_bind, reduceCtorEq, if_false, Function.comp]
    exact congrArg _ (funext fun ω => PMF.pure_map ..)
/-- The shifts, once the shares are drawn. -/
theorem offsets_drawn {u} (bad : ∀ l ∈ C, g.1.log.Corrupt l) (joined : q.set ∩ C ⊆ q.joined) (hn : n < q.order.size)
    (hu : q.shares n = some u) (z : Stand Γ) : lawWith (checkHost Qa Qs) (offsets C id q.set n z) g =
      .pure (shiftOf C id q.set n z fun l => if l ∈ q.set ∩ C then u l else 0, g) := by
  rw [offsets, lawWith_seq, forMembers, lawWith_each_pure (v := fun l => if l ∈ q.set ∩ C then u l else 0) fun l => ?_, PMF.pure_bind]
  · rfl
  · split_ifs with hl
    · rw [lawWith_map, move, lawWith_call, ideal_share hq (bad l (mem_inter.1 hl).2) (joined hl) hn hu, PMF.pure_map]; rfl
    · rfl
/-- The simulator proves the cheaters' statements in the check. -/
theorem proving {S : Finset (Party Γ.ρ)} {u ω ct c} {z : Stand Γ} {seed} {o : Party Γ.ρ → Score} {r : Party Γ.ρ → Twist Γ.R → ℤ}
    (a : z.tossed seed = some id) (bad : ∀ l ∈ S, g.1.log.Corrupt l) (tag : q.tag ≠ none) (mem : S ⊆ q.set) (hn : n < q.order.size)
    (hu : q.shares n = some u) (hω : ∀ l ∈ S, q.twists n = some ω)
    (ok : ∀ l ∈ S, ∃ e ∈ (q.entries l).bind (· n), e.Proves (Γ.row q.order.row) (ω l) c (r l (ω l)) (o l - u l)) :
    ∃ v pr, lawWith (checkHost Qa Qs) (forMembers S none fun l => below C none (.inl (.inr (.inr (.tossOut seed l n)))) z >>= fun w =>
        move (.ideal (some l) (.prove id n ct c (o l) (r l w.1)))) g = .pure (v, g.put id { q with proved := pr }) ∧
      (∀ x, q.proved x ≠ none → pr x ≠ none) ∧ ∀ l ∈ S, pr (n, l, ct, c, o l) ≠ none := by
  let proved (g : Game₁ Γ) (x) : Prop := (g.1.shared id).bind (·.proved x) ≠ none
  obtain ⟨v, _, e, ⟨pr, rfl⟩, grow, all⟩ := lawWith_each_grow (h := checkHost Qa Qs) (Inv := fun g' => ∃ pr, g' = g.put id { q with proved := pr })
    (P := fun l g' => l ∈ S → proved g' (n, l, ct, c, o l)) (K := fun a b => ∀ x, proved a x → proved b x)
    (f := fun l => if l ∈ S then below C none (.inl (.inr (.inr (.tossOut seed l n)))) z >>= fun w =>
      move (.ideal (some l) (.prove id n ct c (o l) (r l w.1))) else pure none)
    (fun _ _ e => e) (fun _ _ _ e e' x y => e' x (e x y)) (fun _ _ _ e y hl => e _ (y hl)) (s := g) (by
      rintro l _ ⟨pr, rfl⟩
      by_cases hl : l ∈ S
      · refine ⟨some true, g.put id { q with proved := update pr (n, l, ct, c, o l) (some (r l (ω l))) }, ?_, ⟨_, rfl⟩, fun x => ?_, fun _ => ?_⟩
        · rw [if_pos hl, lawWith_seq, below_twist (q := { q with proved := pr }) (Game₁.put_shared _) a tag hn, PMF.bind_map]
          simp only [hω l hl, peek, Option.elim_some, PMF.pure_bind, Function.comp, Game₁.put_put, move, lawWith_call]
          rw [← hω l hl, update_eq_self]
          exact (ideal_prove (q := { q with proved := pr }) (Game₁.put_shared _) (bad l hl) tag (mem hl) hn hu (hω l hl) (ok l hl)).trans (by rw [Game₁.put_put])
        · simp only [proved, Game₁.put_shared, Option.bind_some]
          by_cases e : x = (n, l, ct, c, o l)
          · subst e; simp
          · rw [update_of_ne e]; exact fun y => y
        · simp [proved, Game₁.put_shared]
      · exact ⟨none, _, by rw [if_neg hl]; rfl, ⟨pr, rfl⟩, fun _ e => e, fun e => absurd e hl⟩) ⟨q.proved, (Game₁.put_self hq).symm⟩
  exact ⟨v, pr, e, fun x y => by simpa [proved, Game₁.put_shared] using grow x (by simpa [proved, hq] using y),
    fun l hl => by simpa [proved, Game₁.put_shared] using all l hl⟩
omit hq
theorem opG_check {z : B32 → Option (Pool Γ)} (hq : z id = some q) (y v T) :
    opG k i (.check id y) (v, z, T) = .pure (decide (q.proved y ≠ none), v, z, T) := by
  simp only [opG, under, operate, ask, lawWith_map, lawWith_call, callG_ask, check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve,
    map_pure, lawWith_pure, PMF.pure_map]
  rw [← hq, update_eq_self]
theorem opG_respond (S ct c os) (v : Vault Γ) (u : Under Γ) : opG k i (.respond id S n ct c os) (v, u) =
    (lawWith (callG i) (masks (fun l => ora (.mask (v.pair l) ct n)) S i) u).map fun r =>
      (modq ((v.drawn (id, n)).elim 0 (·.2.1)) + timesShare (Γ := Γ) c (v.key.share S i) + r.1, v, r.2) := by
  simp only [opG, under, operate, lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
/-- The party over the check answers once all statements are proved. -/
theorem stepping_answer {run b H ct κ c os} (good : ¬ g.1.log.Corrupt i) (cap : #(insert (id, b) (answers g.1.log)) ≤ Qs)
    (hq : g.1.shared id = some q) (hH : (g.1.state i).2.1.pools id = some H) (stage : H.stage b = .proved ct κ c os)
    (all : ∀ l ∈ H.set.erase i, q.proved (H.order.number b κ, l, ct, c, os l) ≠ none) :
    lawWith (checkHost Qa Qs) (Game.stepping i run (.answer id b)) g =
      (opG (g.1.state i).1 i (.respond id H.set (H.order.number b κ) ct c os) ((g.1.state i).2.2, g.1.shared, g.2)).map fun r =>
        (.response r.1, ⟨g.1.log.add (.step i run (.inr (.answer id b)) (.response r.1) []),
          update g.1.state i ((g.1.state i).1, (g.1.state i).2.1.staged id H b .used, r.2.1), r.2.2.1⟩, r.2.2.2) := by
  rw [Game.stepping, lawWith_map, move, lawWith_call, check_step Qa Qs (x := .inr (.answer id b)) ⟨good, cap, by simp⟩]
  simp only [control, hH, stage, lawWith_seq, forMembers]
  rw [lawWith_each_pure (v := fun _ => true) fun l => ?_, PMF.pure_bind]
  · simp only [implies_true, if_true, lawWith_seq, op, lawWith_call, lawWith_pure, PMF.map_bind, PMF.pure_map]; rfl
  · split_ifs with hl
    · rw [op, lawWith_call, opG_check hq, decide_eq_true (all l hl)]
    · rfl
variable {s : Left Γ} {t : Right Γ}
/-- The relation is kept when the check takes more proofs. -/
theorem Rel.proved (h : Rel C k s t) (hq : t.cfg.shared id = some q) {pr} (grow : ∀ x, q.proved x ≠ none → pr x ≠ none) :
    Rel C k s (t.1, t.2.put id { q with proved := pr }) := by
  have sh (id' m x) (e : t.Shift C id' m x) : Right.Shift C (t.1, t.2.put id { q with proved := pr }) id' m x :=
    e.mono rfl rfl rfl rfl fun q' hq' => by
      by_cases e : id' = id
      · subst e; obtain rfl := Option.mem_unique hq' hq; exact ⟨_, update_self .., rfl, fun _ h => h⟩
      · exact ⟨q', (update_of_ne e ..).trans hq', rfl, fun _ h => h⟩
  refine { h with
    tables := { h.tables with }
    parties := { h.parties with pools i hi id' := h.parties.pools_mono hi (sh id') }
    pools := ⟨fun id' => ?_, fun id' q' hq' => ?_⟩ } <;> by_cases e : id' = id
  · subst e; simpa [hq, Game₁.put] using h.pools.absent id'
  · simpa [e, Game₁.put] using h.pools.absent id'
  · subst e
    obtain rfl := Option.mem_unique hq' (update_self ..)
    obtain ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.pools.present id' q hq
    refine ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, fun l hl p hp one z hz => ?_⟩
    obtain ⟨b1, b2, x, hx, b3⟩ := a8 l hl p hp one z hz
    exact ⟨b1, b2, x, sh _ _ _ hx, grow _ b3⟩
  · obtain ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.pools.present id' q' ((update_of_ne e ..).symm.trans hq')
    refine ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, fun l hl p hp one z hz => ?_⟩
    obtain ⟨b1, b2, x, hx, b3⟩ := a8 l hl p hp one z hz
    exact ⟨b1, b2, x, sh _ _ _ hx, b3⟩
/-- Both sides read the same masks. -/
theorem Rel.masked (h : Rel C k s t) (hi : i ∉ C) (S ct) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r'.2.1 = t.cfg.shared ∧ Rel C k (s.1, r.2) (t.1, t.cfg, r'.2.2)) 1 0
      (lawWith (topHost C Qa Qr) (masks (fun l => mid (.mask i l ct n)) S i) s.2)
      (lawWith (callG i) (masks (fun l => Game.ora (.mask ((t.cfg.state i).2.2.pair l) ct n)) S i) (t.cfg.shared, t.table)) := by
  simp only [Game.masks, lawWith_seq, forMembers]
  refine Coupled.bind' (coupled_each (Inv := fun u v => v.1 = t.cfg.shared ∧ Rel C k (s.1, u) (t.1, t.cfg, v.2)) ?_ ⟨rfl, h⟩)
    fun r r' e => Coupled.pure ⟨by rw [e.1], e.2⟩
  rintro l u v ⟨e, h'⟩
  split_ifs with hl
  · rw [top_mask (ne_of_mem_erase hl).symm, Game.ora, lawWith_call, callG_oracle, show (t.cfg.state i).2.2 = _ from (h'.parties.key i hi).2,
      show v.2 (.inr _) = _ from h'.tables.ora _]
    exact coupled_maps _ fun y _ => ⟨rfl, e, h'.ora _ y⟩
  · exact Coupled.pure ⟨rfl, e, h'⟩

end Glaze.Game.Hybrid
