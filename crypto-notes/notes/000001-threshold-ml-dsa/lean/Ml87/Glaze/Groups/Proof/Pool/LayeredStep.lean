import Ml87.Glaze.Groups.Proof.Pool.LayeredOp
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.LayeredStep` for keys on small groups.
/-! # The steps of an honest party -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix Glaze.Game.Hybrid.Lay
open Finset hiding image
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {Qa : ℕ} {k : Public} {J : List (Sid × Order Γ)} {rs : Party Γ.ρ → Rounds Γ}
  {s : Shared Γ × Table Γ} {w : TopSt Γ} {i : Party Γ.ρ} {marked : Party Γ.ρ → Bool} {l : Ledger Γ} {r : Rounds Γ} {o : Outline Γ}

/-- A tag is held only after the pass, ledger and round hold one order, and a block leaves its first stage only with a tag. -/
def Tagged (l : Ledger Γ) (o : Outline Γ) : Prop := ∀ id, ∀ p ∈ l.pools id,
  (p.tag ≠ none → Rdy o id) ∧ (∀ q ∈ o id, q.2 = p.order) ∧ ∀ b, p.stage b ≠ .fresh → p.tag ≠ none ∧ b < p.order.blocks
theorem Tagged.put (h : Tagged l o) {id} {p : Held Γ} (a : (p.tag ≠ none → Rdy o id) ∧ (∀ q ∈ o id, q.2 = p.order) ∧ ∀ b, p.stage b ≠ .fresh → p.tag ≠ none ∧ b < p.order.blocks) :
    Tagged { l with pools := update l.pools id (some p) } o := fun id' p' e => by
  by_cases c : id' = id
  · subst c; cases (update_self ..).symm.trans e; exact a
  · exact h id' p' ((update_of_ne c ..).symm.trans e)
theorem Tagged.staged (h : Tagged l o) {id p b} (e : l.pools id = some p) (t : p.tag ≠ none ∧ b < p.order.blocks) (x) : Tagged (l.staged id p b x) o :=
  h.put ⟨(h id p e).1, (h id p e).2.1, fun b' ne => by
    by_cases c : b' = b
    · exact c ▸ t
    · exact (h id p e).2.2 b' (by simpa only [update_of_ne c] using ne)⟩
theorem Tagged.tag (h : Tagged l o) {id p b x} (e : l.pools id = some p) (a : p.stage b = x) (ne : x ≠ .fresh) : p.tag ≠ none ∧ b < p.order.blocks :=
  (h id p e).2.2 b (a ▸ ne)
theorem Tagged.within (h : Tagged l o) {id p b n} (e : l.pools id = some p) (t : p.tag ≠ none ∧ b < p.order.blocks) (hn : n < p.order.K) : Within o id (p.order.number b n) :=
  ⟨(h id p e).1 t.1, fun q hq => by rw [(h id p e).2.1 q hq]; exact (Nat.add_lt_add_left hn _).trans_le ((Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ t.2))⟩
theorem runs_members {α : Type} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Code Γ α} (h : ∀ j, Runs (FineOp o) (fun _ => True) (f j)) :
    Runs (FineOp o) (fun _ => True) (forMembers S d f) := .each fun j => .ite (fun _ => h j) fun _ => trivial
theorem runs_elim {α β : Type} {P : β → Prop} {y : Option α} {p : Code Γ β} {f : α → Code Γ β} (h : Runs (FineOp o) P p) (h' : ∀ a, Runs (FineOp o) P (f a)) :
    Runs (FineOp o) P (y.elim p f) := by cases y; exacts [h, h' _]
theorem runs_climb (d p x y) : Runs (FineOp o) (fun _ => True) (HashTree.climb (fun l r => op (Γ := Γ) (.ora (.sumTree l r))) d p x y) := by
  induction d generalizing p y with
  | zero => trivial
  | succ d ih =>
    cases y
    · trivial
    exact .seq (ih ..) fun z => runs_elim trivial fun _ => .map (.ite (fun _ => .call trivial) fun _ => .call trivial)
/-- The inputs that neither join a pool nor take its tag. -/
def Plain : Command (types Γ) ⊕ In Γ → Prop | .inr (.join ..) | .inr (.ready _) => False | _ => True
theorem runs_control (h : Tagged l o) (run x) (hx : Plain x) : Runs (FineOp o) (Tagged ·.2 o) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> simp only [control] <;> try exact h
    refine .pure ?_; split_ifs <;> exact h
  cases x <;> simp only [control]
  case join | ready => exact hx.elim
  case commit id b =>
    split
    · rename_i p e
      exact .ite (fun m => .seq (.call ((h id p e).1 m.1)) fun _ => h.staged e ⟨m.1, m.2.1⟩ _) fun _ => h
    · exact h
  case reveal id b _ =>
    split
    · rename_i p M e _
      exact .ite (fun m => .seq (.seq (.call trivial) fun _ => .seq (.call trivial) fun _ => trivial) fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ =>
        h.staged e (h.tag e m nofun) _) fun _ => h
    · exact h
  all_goals
    split
    swap; · exact h
    rename_i p e
    split
    swap; · exact h
    rename_i a
    have t := h.tag e a nofun
  · exact .seq (.each fun n => .seq (.call trivial) fun _ => .ite (fun _ => .map (.call (h.within e t n.2))) fun _ => trivial) fun _ => h.staged e t _
  · refine .ite (fun hn => .seq ?_ fun _ => .seq (runs_members fun _ => .call trivial) fun _ => .seq ?_ fun _ => ?_) fun _ => h
    · exact .seq (runs_members fun _ => .call trivial) fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => .seq (runs_climb ..) fun z =>
        runs_elim trivial fun _ => .map (.call trivial)
    · exact .seq (.each fun _ => .call trivial) fun _ => .seq (.each fun _ => .map (.call trivial)) fun _ => trivial
    · exact runs_elim (h.staged e t _) fun _ => .ite (fun _ => .seq (.call (h.within e t hn)) fun z => by cases z <;> exact h.staged e t _) fun _ => h.staged e t _
  · have y := (h _ p e).1 t.1
    exact .seq (.call y) fun _ => .seq (runs_members fun _ => .call y) fun _ => .ite (fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => h.staged e t _)
      fun _ => h.staged e t _

/-- Each `κ` that the part `d` of the key gives is in range. -/
def Keyed (i : Party Γ.ρ) (d : Deal Γ.ρ) : Prop := ∀ S r, #S = (Γ.line r).T' → Γ.Δ.listed S r → i ∈ S → Short (Γ.Δ.shape r (Γ.Δ.rest d S i))
/-- The state of a party against its ledger and vault. -/
def Holds (K : Keys Γ) (k : Public) (i : Party Γ.ρ) (x : State₂ Γ) (v : Own Γ) : Prop := x.1 = (k, v.1, paired K i v.2) ∧ Keyed i v.2.key ∧ Tagged v.1 (outline x.2)
theorem sim_within {run x} {v : Own Γ} (key : Keyed i v.2.key) {P : Rounds Γ → Shared Γ × Table Γ → TopSt Γ → Prop}
    (c : Sim (under (adapted ν C K i marked) (operate k i)) (under (top ν C Qa) (operating k i marked)) (control k i run x v.1) (paired K i v.2, r, s)
      (control k i run x v.1) (v.2, w) fun a s b w => a = b ∧ s.1 = paired K i w.1 ∧ w.1.key = v.2.key ∧ Tagged a.2 (outline s.2.1) ∧ P s.2.1 s.2.2 w.2) :
    Sim (bot ν C (some i)) (top ν C Qa) (inner true i run marked x ((k, v.1, paired K i v.2), r)) s (within k i run marked x v) w
      fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ P a.2.2 s w :=
  .map (.serve_left (.map_left (.serve_left (.serve_right (c.mono fun _ _ _ _ e => by
    obtain ⟨rfl, a, b, c, d⟩ := e; exact ⟨rfl, ⟨by rw [a], b ▸ key, c⟩, d⟩)))))
theorem sim_op (hi : i ∉ C) {d} (y s w) (ok : FineOp o y) (h : s.1 = paired K i w.1 ∧ w.1.key = d ∧ Stay C K k J rs i o s.2 w.2) :
    Sim (under (adapted ν C K i marked) (operate k i)) (under (top ν C Qa) (operating k i marked)) (call y) s (call y) w
      fun a s b w => a = b ∧ s.1 = paired K i w.1 ∧ w.1.key = d ∧ Stay C K k J rs i o s.2 w.2 := by
  obtain ⟨_, s⟩ := s; obtain ⟨v, w⟩ := w; obtain ⟨rfl, rfl, h⟩ := h
  exact .under_left (.under_right ((sim_operate hi y ok v s w h).mono fun _ _ _ _ e => e.1 ▸ ⟨rfl, rfl, e.2⟩))
variable {v : Own Γ}
theorem sim_plain (hi : i ∉ C) (run x) (hx : Plain x) (key : Keyed i v.2.key) (tg : Tagged v.1 (outline (rs i))) (h : Both C K k J rs s w) :
    Sim (bot ν C (some i)) (top ν C Qa) (inner true i run marked x ((k, v.1, paired K i v.2), rs i)) s (within k i run marked x v) w
      fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w :=
  sim_within key (P := fun r s w => Both C K k J (update rs i r) s w) ((Sim.run (sim_op hi) (runs_control tg run x hx) ⟨rfl, rfl, rfl, by rwa [update_eq_self]⟩).mono
    fun _ _ _ _ e => ⟨e.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1 ▸ e.2.1, e.2.2.2.2.2⟩)
theorem sim_ready (hi : i ∉ C) (run id) (key : Keyed i v.2.key) (tg : Tagged v.1 (outline (rs i))) (h : Both C K k J rs s w) :
    Sim (bot ν C (some i)) (top ν C Qa) (inner true i run marked (.inr (.ready id)) ((k, v.1, paired K i v.2), rs i)) s
      (within k i run marked (.inr (.ready id)) v) w fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w := by
  refine sim_within key (P := fun r s w => Both C K k J (update rs i r) s w) ?_
  replace h : Both C K k J (update rs i (rs i)) s w := by rwa [update_eq_self]
  simp only [control]
  split
  swap; · exact .pure ⟨rfl, rfl, rfl, tg, h⟩
  rename_i p e
  refine .seq ((sim_op hi (.tag id) _ _ trivial ⟨rfl, rfl, rfl, h⟩).and_left (E := fun a => a ≠ none → Rdy (outline (rs i)) id) fun y hy ne q hq => ?_) ?_
  · obtain ⟨q, hr, rfl⟩ := Option.map_eq_some_iff.1 hq
    rw [law_under] at hy
    simp only [operate, ask, lawWith_map, adapted] at hy
    rw [law_under] at hy
    simp only [adapt, Ask.pool, hr, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
    subst hy; by_contra a; exact ne (congrArg (Option.map _) (if_neg a))
  · rintro t s _ w ⟨⟨rfl, a, b, c, d⟩, y⟩
    refine .pure ⟨rfl, a, b, c ▸ ?_, d⟩
    split_ifs with m
    · exact tg.put ⟨fun _ => y m.2, (tg _ p e).2.1, fun b ne => ⟨m.2, ((tg _ p e).2.2 b ne).2⟩⟩
    · exact tg
theorem sim_joining (hi : i ∉ C) (run id S B) (key : Keyed i v.2.key) (tg : Tagged v.1 (outline (rs i))) (h : Both C K k J rs s w)
    (caps : ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa ∧ B.blocks ≠ 0) (card : #S = B.line.T') :
    Sim (bot ν C (some i)) (top ν C Qa) (inner true i run marked (.inr (.join id S B)) ((k, v.1, paired K i v.2), rs i)) s
      (within k i run marked (.inr (.join id S B)) v) w fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k ((id, B) :: J) (update rs i a.2.2) s w := by
  refine sim_within key (P := fun r s w => Both C K k ((id, B) :: J) (update rs i r) s w) ?_
  simp only [control]
  refine .ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, rfl, rfl, tg, by rw [update_eq_self]; exact h.more (List.sublist_cons_self ..)⟩
  refine .seq (P := fun a s b w => a = b ∧ s.1 = paired K i w.1 ∧ w.1.key = v.2.key ∧ Both C K k ((id, B) :: J) (update rs i s.2.1) s.2.2 w.2 ∧
    (∀ id' ≠ id, s.2.1 id' = rs i id') ∧ (b = true → ∀ p ∈ s.2.1 id, p.order = B)) (.under_left (.under_right
      ((sim_operate_join hi id S B v.2 h caps (key _ _ card m.2.2 m.2.1)).mono fun _ _ _ _ e => e.1 ▸ ⟨rfl, rfl, e.2⟩))) ?_
  rintro ok s _ w ⟨rfl, a, b, c, off, ord⟩
  have tg' : Tagged v.1 (outline s.2.1) := fun id' p e => by
    have := tg id' p e; simp only [Rdy, outline] at this ⊢; rwa [off id' fun c => nomatch (c ▸ m.1).symm.trans e]
  refine .ite Iff.rfl (fun y => .pure ⟨rfl, a, b, tg'.put ⟨fun a => absurd rfl a, fun q hq => ?_, fun _ a => absurd rfl a⟩, c⟩) fun _ => .pure ⟨rfl, a, b, tg', c⟩
  obtain ⟨q, hr, rfl⟩ := Option.map_eq_some_iff.1 hq
  exact ord y q hr

/-! ## The steps -/
theorem top_look (i id) (w : TopSt Γ) : lawWith (top ν C Qa) (mid (.look i id)) w = .pure ((w.2.1.seats i id).map fun p => (p.own, p.trial), w) :=
  (top_mid _ w).trans (PMF.pure_map ..)
theorem Both.look (h : Both C K k J (update rs i r) s w) (hi : i ∉ C) (id) : ((w.2.1.seats i id).map fun p => (p.own, p.trial)) = (r id).map fun p => (p.own, p.trial) := by
  rcases h.cases hi id with ⟨c, f, -⟩ | ⟨r, e, c, f, -⟩ <;> simp only [update_self] at c <;> simp only [c, f] <;> rfl
def poolStep (i : Party Γ.ρ) (id : Sid) (x : In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (s.2 id).elim (pure (.inner .refused, s)) fun p => do
    let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
    (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr i x
def poolCall (k : Public) (i : Party Γ.ρ) (id : Sid) (x : In₂ Γ) (s : Own Γ) : Top Γ (Said₂ Γ × Own Γ) := do
  if (← mid (.look i id)) = none then pure (.inner .refused, s) else
    (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← hash k.pk.encode)) id x)
theorem sim_pool (hi : i ∉ C) (id x) (hx : About id x) (key : Keyed i v.2.key) (tg : Tagged v.1 (outline (rs i))) (h : Both C K k J rs s w) :
    Sim (bot ν C (some i)) (top ν C Qa) (poolStep i id x ((k, v.1, paired K i v.2), rs i)) s (poolCall k i id x v) w
      fun a s b w => a.1 = b.1 ∧ b.2 = v ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w := by
  refine .right_pure (top_look ..) ?_
  rcases h.cases hi id with ⟨e, f, -⟩ | ⟨r, y, e, f, -⟩
  · simp only [poolStep, e, f, Option.map_none, if_true]
    exact .pure ⟨rfl, rfl, ⟨rfl, key, tg⟩, by rw [update_eq_self]; exact h⟩
  simp only [poolStep, e, f, Option.map_some, reduceCtorEq, if_false, Option.elim_some, bind_map_left]
  have a := top_hash (ν := ν) (C := C) (Qa := Qa) k.pk.encode w
  rw [← h.tabs.hash] at a
  refine .seq (P := fun a s b w' => a = b ∧ Both C K k J rs s w' ∧ w'.1 k.pk.encode = some a ∧ w'.2 = w.2) (.of_laws (bot_ora ν C _ (.inl _) s.1 s.2) a
    (Cp.maps _ fun v hv => ⟨rfl, h.hash hv, put_self (V := fun _ => Out) .., rfl⟩)) ?_
  rintro c s _ w ⟨rfl, h, a, b⟩
  obtain ⟨a, h'⟩ := h.hashed a
  rw [← b] at f
  refine .map (sim_mid ?_)
  rw [upper, if_pos hi, f, Option.elim_some, a]
  refine (sim_next h' hi _ e f x hx).mono ?_
  rintro (_ | y) s ⟨_, u⟩ t ⟨rfl, h, ne⟩
  · exact ⟨rfl, rfl, ⟨rfl, key, tg⟩, by rw [Option.elim_none, update_eq_self]; exact h⟩
  · refine ⟨rfl, rfl, ⟨rfl, key, fun id' p c => ?_⟩, h⟩
    have := tg id' p c
    by_cases b : id' = id
    · subst b
      simp only [Rdy, outline, Option.elim_some, update_self, e, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq'] at this ⊢
      exact ⟨fun t => absurd (this.1 t) (ne _ rfl).1, (ne _ rfl).2.trans this.2.1, this.2.2⟩
    · simpa only [Rdy, outline, Option.elim_some, update_of_ne b] using this
/-- The list of requests for pools, after a step. -/
def joined (J : List (Sid × Order Γ)) : Command (types Γ) ⊕ In₂ Γ → List (Sid × Order Γ) | .inr (.list id _ B) => (id, B) :: J | _ => J
theorem sim_step (hi : i ∉ C) (run x) (key : Keyed i v.2.key) (tg : Tagged v.1 (outline (rs i))) (h : Both C K k J rs s w)
    (caps : ∀ id S B, x = .inr (.list id S B) → ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa) :
    Sim (bot ν C (some i)) (top ν C Qa) (step₂ true i run x ((k, v.1, paired K i v.2), rs i)) s (stepping k i run x v) w
      fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k (joined J x) (update rs i a.2.2) s w := by
  have plain (marked y) (hy : Plain y) : Sim (bot ν C (some i)) (top ν C Qa)
      ((fun r => (Said₂.inner r.1, r.2)) <$> inner true i run marked y ((k, v.1, paired K i v.2), rs i)) s
      ((fun r => (Said₂.inner r.1, r.2)) <$> within k i run marked y v) w
      fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w :=
    .map ((sim_plain hi run y hy key tg h).mono fun _ _ _ _ e => ⟨congrArg _ e.1, e.2⟩)
  have pool (id y) (hy : About id y) := (sim_pool (ν := ν) (Qa := Qa) hi id y hy key tg h).mono
    (P' := fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w) fun _ _ _ _ e => ⟨e.1, e.2.2⟩
  rcases x with x | x
  · simp only [step₂, outer, via_map, via_call]; exact plain _ _ trivial
  cases x <;> simp only [step₂, outer, via_map, via_call, via_bind, via_via, via_self, via_ite, via_pure]
  case commit | reveal | score | answer => exact plain _ _ trivial
  case toss | link | check => exact pool _ _ rfl
  case list id S B =>
    refine .ite Iff.rfl (fun _ => .pure ⟨rfl, ⟨rfl, key, tg⟩, by rw [update_eq_self]; exact h.more (List.sublist_cons_self ..)⟩) fun m => ?_
    refine .map_seq (sim_joining hi run id S B key tg h ⟨caps _ _ _ rfl, fun a => m (.inl a)⟩ (by tauto)) ?_
    rintro ⟨y, a⟩ s ⟨_, b⟩ w ⟨rfl, e, h⟩
    by_cases m : y = .done
    · simp only [if_pos m]
      refine .right_pure (top_look ..) (.pure ⟨?_, e, h⟩)
      rw [h.look hi]; cases a.2 id <;> rfl
    · simp only [if_neg m]; exact .pure ⟨rfl, e, h⟩
  case ready id =>
    refine .seq (sim_pool hi id (.ready id) rfl key tg h) ?_
    rintro ⟨_, _, r⟩ s ⟨_, o'⟩ w ⟨-, rfl, ⟨rfl, key, tg⟩, h⟩
    have := sim_ready (ν := ν) (Qa := Qa) (marked := fun _ => true) hi run id key (by rw [update_self]; exact tg) h
    simp only [update_self, update_idem] at this
    exact .map (this.mono fun _ _ _ _ e => ⟨congrArg _ e.1, e.2⟩)
  case prove id b n sum path seeds os =>
    refine .map_seq (sim_plain hi run (.inr (.prove id b n sum path seeds os)) trivial key tg h) ?_
    rintro ⟨y, a⟩ s ⟨_, o'⟩ w ⟨rfl, e, h⟩
    cases y <;> try exact .pure ⟨rfl, e, h⟩
    refine .right_pure (top_look ..) (.pure ⟨?_, e, h⟩)
    rw [h.look hi]; cases a.2 id <;> rfl

end Glaze.Game.Joined.Hybrid.Lay
