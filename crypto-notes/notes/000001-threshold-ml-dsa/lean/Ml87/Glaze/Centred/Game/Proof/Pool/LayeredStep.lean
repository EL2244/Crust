import Ml87.Glaze.Centred.Game.Proof.Pool.LayeredOp
-- A copy of `Glaze.Centred.Game.Proof.Pool.LayeredStep` at the constants of ML-DSA-87.
/-! # The steps of an honest party -/
noncomputable section
namespace Glaze.Game.Hybrid.Lay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {K : Keys Γ} {Qa Qr : ℕ} {k : Public} {J : List (B32 × Order Γ)} {rs : Party Γ.ρ → Rounds Γ}
  {s : Ideal Γ × Table Γ} {w : TopSt Γ} {i : Party Γ.ρ} {sent : Party Γ.ρ → Option Four} {l : Ledger Γ} {r : Rounds Γ}

/-- A tag is held only after the check has passed, and a block leaves its first stage only with a tag. -/
def Tagged (l : Ledger Γ) (r : Rounds Γ) : Prop := ∀ id, ∀ p ∈ l.pools id, (p.tag ≠ none → Rdy r id) ∧ ∀ b, p.stage b ≠ .fresh → p.tag ≠ none
theorem Tagged.put (h : Tagged l r) {id} {p : Held Γ} (a : p.tag ≠ none → Rdy r id) (b : ∀ b, p.stage b ≠ .fresh → p.tag ≠ none) :
    Tagged { l with pools := update l.pools id (some p) } r := fun id' p' e => by
  by_cases c : id' = id
  · subst c; cases (update_self ..).symm.trans e; exact ⟨a, b⟩
  · exact h id' p' ((update_of_ne c ..).symm.trans e)
theorem Tagged.staged (h : Tagged l r) {id p} (e : l.pools id = some p) (t : p.tag ≠ none) (b x) : Tagged (l.staged id p b x) r :=
  h.put (h id p e).1 fun _ _ => t
theorem Tagged.tag (h : Tagged l r) {id p b x} (e : l.pools id = some p) (a : p.stage b = x) (ne : x ≠ .fresh) : p.tag ≠ none :=
  (h id p e).2 b (a ▸ ne)
theorem runs_digest (m) : Runs (FineOp r) (fun _ => True) (digest (fun x => op (.hash x)) k.pk m) :=
  .seq (.call trivial) fun _ => .seq (.call trivial) fun _ => trivial
theorem runs_members {α : Type} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Code Γ α} (h : ∀ j, Runs (FineOp r) (fun _ => True) (f j)) :
    Runs (FineOp r) (fun _ => True) (forMembers S d f) := .each fun j => .ite (fun _ => h j) fun _ => trivial
/-- The inputs that neither join a pool nor take its tag. -/
def Plain : Command (types Γ) ⊕ In Γ → Prop | .inr (.join ..) | .inr (.ready _) => False | _ => True
theorem runs_control (h : Tagged l r) (run x) (hx : Plain x) : Runs (FineOp r)
    (fun a => Tagged a.2 r ∧ ∀ id b n os, x = .inr (.prove id b n os) → a.1 ≠ .refused → Rdy r id) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> simp only [control] <;> try exact ⟨h, nofun⟩
    refine .pure ⟨?_, nofun⟩; split_ifs <;> exact h
  cases x <;> simp only [control]
  case join | ready => exact hx.elim
  case commit id b =>
    split
    · rename_i p e
      exact .ite (fun m => .seq (.call ((h id p e).1 m.1)) fun _ => ⟨h.staged e m.1 _ _, nofun⟩) fun _ => ⟨h, nofun⟩
    · exact ⟨h, nofun⟩
  case reveal id b cms sums =>
    split
    · rename_i p M e _
      exact .ite (fun m => .seq (runs_digest _) fun _ => .seq (.call trivial) fun _ => .seq (.call trivial) fun _ =>
        ⟨h.staged e (h.tag e m nofun) _ _, nofun⟩) fun _ => ⟨h, nofun⟩
    · exact ⟨h, nofun⟩
  case score id b seeds =>
    split
    · rename_i p e
      split
      · rename_i v ct a
        have t := h.tag e a nofun
        refine .seq (runs_members fun _ => .call trivial) fun _ => .ite (fun _ => .seq (runs_digest _) fun _ => .seq (.each fun n =>
          .seq (runs_members fun _ => .call trivial) fun _ => .seq ?_ fun c => .map ?_) fun _ => ⟨h.staged e t _ _, nofun⟩) fun _ => ⟨h, nofun⟩
        · exact .seq (.each fun _ => .call trivial) fun _ => .seq (.each fun _ => .map (.call trivial)) fun _ => trivial
        · cases c
          · trivial
          · exact .call ((h id p e).1 t)
      · exact ⟨h, nofun⟩
    · exact ⟨h, nofun⟩
  case prove id b n os =>
    split
    · rename_i p e
      split
      · rename_i ct picks o a
        have t := h.tag e a nofun
        have y := (h id p e).1 t
        have fin (x z) : Tagged (l.staged id p b z) r ∧ ∀ id' b' n' os', (Sum.inr (.prove id b n os) : Command (types Γ) ⊕ In Γ) =
            .inr (.prove id' b' n' os') → x ≠ Said.refused (Γ := Γ) → Rdy r id' := ⟨h.staged e t _ _, fun _ _ _ _ a _ => by cases a; exact y⟩
        split
        · exact .ite (fun _ => .seq (.call y) fun _ => .ite (fun _ => fin ..) fun _ => fin ..) fun _ => fin ..
        · exact fin ..
      · exact ⟨h, fun _ _ _ _ _ a => absurd rfl a⟩
    · exact ⟨h, fun _ _ _ _ _ a => absurd rfl a⟩
  case answer id b =>
    split
    · rename_i p e
      split
      · rename_i ct n c os a
        have t := h.tag e a nofun
        exact .seq (runs_members fun _ => .call ((h id p e).1 t)) fun _ => .ite (fun _ => .seq (.call trivial) fun _ => ⟨h.staged e t _ _, nofun⟩)
          fun _ => ⟨h.staged e t _ _, nofun⟩
      · exact ⟨h, nofun⟩
    · exact ⟨h, nofun⟩

/-- The state of a party against its ledger and vault. -/
def Holds (K : Keys Γ) (k : Public) (i : Party Γ.ρ) (x : State₂ Γ) (o : Own Γ) : Prop := x.1 = (k, o.1, paired K i o.2) ∧ Tagged o.1 x.2
theorem sim_within {run x} {o : Own Γ} {P : Said Γ × Ledger Γ → Rounds Γ → Ideal Γ × Table Γ → TopSt Γ → Prop}
    (c : Sim (under (adapted C K i sent) (operate k i)) (under (top C Qa Qr) (operating k i sent)) (control k i run x o.1) (paired K i o.2, r, s)
      (control k i run x o.1) (o.2, w) fun a s b w => a = b ∧ s.1 = paired K i w.1 ∧ P a s.2.1 s.2.2 w.2) :
    Sim (bot C (some i)) (top C Qa Qr) (inner i run sent x ((k, o.1, paired K i o.2), r)) s (within k i run sent x o) w
      fun a s b w => a.1 = b.1 ∧ a.2.1 = (k, b.2.1, paired K i b.2.2) ∧ P (b.1, b.2.1) a.2.2 s w :=
  .map (.serve_left (.map_left (.serve_left (.serve_right (c.mono fun _ _ _ _ e => by
    obtain ⟨rfl, a, b⟩ := e; exact ⟨rfl, by rw [a], b⟩)))))
theorem sim_op (hi : i ∉ C) (y s w) (ok : FineOp (rs i) y) (h : s.1 = paired K i w.1 ∧ Stay C K k J rs i s.2 w.2) :
    Sim (under (adapted C K i sent) (operate k i)) (under (top C Qa Qr) (operating k i sent)) (call y) s (call y) w
      fun a s b w => a = b ∧ s.1 = paired K i w.1 ∧ Stay C K k J rs i s.2 w.2 := by
  obtain ⟨_, s⟩ := s; obtain ⟨v, w⟩ := w; obtain ⟨rfl, h⟩ := h
  exact .under_left (.under_right ((sim_operate hi y ok v s w h).mono fun _ _ _ _ e => e.1 ▸ ⟨rfl, rfl, e.2⟩))
theorem sim_plain (hi : i ∉ C) (run x) (hx : Plain x) (o : Own Γ) (tg : Tagged o.1 (rs i)) (h : Both C K k J rs s w) :
    Sim (bot C (some i)) (top C Qa Qr) (inner i run sent x ((k, o.1, paired K i o.2), rs i)) s (within k i run sent x o) w
      fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ a.2.2 = rs i ∧ Both C K k J rs s w ∧
        ∀ id b n os, x = .inr (.prove id b n os) → a.1 ≠ .refused → Rdy (rs i) id :=
  (sim_within (P := fun a r s w => (Tagged a.2 (rs i) ∧ ∀ id b n os, x = .inr (.prove id b n os) → a.1 ≠ .refused → Rdy (rs i) id) ∧
    Stay C K k J rs i (r, s) w) ((Sim.run (sim_op hi) (runs_control tg run x hx) ⟨rfl, rfl, h⟩).mono fun _ _ _ _ e =>
      ⟨e.1, e.2.2.1, e.2.1, e.2.2.2⟩)).mono fun _ _ _ _ e => ⟨e.1, ⟨e.2.1, (congrArg (Tagged _) e.2.2.2.1).mpr e.2.2.1.1⟩, e.2.2.2.1, e.2.2.2.2, e.1 ▸ e.2.2.1.2⟩
theorem sim_ready (hi : i ∉ C) (run id) (o : Own Γ) (tg : Tagged o.1 (rs i)) (h : Both C K k J rs s w) :
    Sim (bot C (some i)) (top C Qa Qr) (inner i run sent (.inr (.ready id)) ((k, o.1, paired K i o.2), rs i)) s
      (within k i run sent (.inr (.ready id)) o) w fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ a.2.2 = rs i ∧ Both C K k J rs s w := by
  refine (sim_within (P := fun a r s w => Tagged a.2 (rs i) ∧ Stay C K k J rs i (r, s) w) ?_).mono fun _ _ _ _ e =>
    ⟨e.1, ⟨e.2.1, (congrArg (Tagged _) e.2.2.2.1).mpr e.2.2.1⟩, e.2.2.2.1, e.2.2.2.2⟩
  simp only [control]
  split
  swap; · exact .pure ⟨rfl, rfl, tg, rfl, h⟩
  rename_i p e
  refine .seq ((sim_op hi (.tag id) _ _ trivial ⟨rfl, rfl, h⟩).and_left (E := fun a => a ≠ none → Rdy (rs i) id) fun y hy ne q hq => ?_) ?_
  · rw [law_under] at hy
    simp only [operate, ask, lawWith_map, adapted] at hy
    rw [law_under] at hy
    simp only [adapt, Ask.pool, show rs i id = some q from hq, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
    subst hy; by_contra a; exact ne (if_neg a)
  · rintro t s _ w ⟨⟨rfl, a, b⟩, y⟩
    refine .pure ⟨rfl, a, ?_, b⟩
    split_ifs with m
    · exact tg.put y fun _ _ => m.2
    · exact tg
theorem sim_joining (hi : i ∉ C) (run id S B) (o : Own Γ) (tg : Tagged o.1 (rs i)) (h : Both C K k J rs s w)
    (caps : ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa ∧ J.length < Qr) :
    Sim (bot C (some i)) (top C Qa Qr) (inner i run sent (.inr (.join id S B)) ((k, o.1, paired K i o.2), rs i)) s
      (within k i run sent (.inr (.join id S B)) o) w fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧
        Both C K k ((id, B) :: J) (update rs i a.2.2) s w := by
  refine (sim_within (P := fun a r s w => Tagged a.2 r ∧ Both C K k ((id, B) :: J) (update rs i r) s w) ?_).mono fun _ _ _ _ e =>
    ⟨e.1, ⟨e.2.1, e.2.2.1⟩, e.2.2.2⟩
  simp only [control]
  refine .ite Iff.rfl (fun m => ?_) fun _ => .pure ⟨rfl, rfl, tg, by rw [update_eq_self]; exact h.more (List.sublist_cons_self ..)⟩
  refine .seq (P := fun a s b w => a = b ∧ s.1 = paired K i w.1 ∧ Both C K k ((id, B) :: J) (update rs i s.2.1) s.2.2 w.2 ∧
    ∀ id' ≠ id, s.2.1 id' = rs i id') (.under_left (.under_right ((sim_operate_join hi id S B o.2 h caps).mono fun _ _ _ _ e =>
      e.1 ▸ ⟨rfl, rfl, e.2⟩))) ?_
  rintro ok s _ w ⟨rfl, a, b, off⟩
  have tg' : Tagged o.1 s.2.1 := fun id' p e => ⟨fun t q hq => (tg id' p e).1 t q
    ((off id' fun c => nomatch (c ▸ m.1).symm.trans e).symm.trans hq), (tg id' p e).2⟩
  exact .ite Iff.rfl (fun _ => .pure ⟨rfl, a, tg'.put (fun a => absurd rfl a) fun _ a => absurd rfl a, b⟩) fun _ => .pure ⟨rfl, a, tg', b⟩

/-! ## What the caller looks up -/
theorem top_look (i id) (w : TopSt Γ) : lawWith (top C Qa Qr) (mid (.look i id)) w = .pure ((w.2.1.seats i id).map fun p => (p.set, p.own), w) :=
  (top_mid _ w).trans (PMF.pure_map ..)
theorem top_link (i id n) (w : TopSt Γ) : lawWith (top C Qa Qr) (mid (.link i id n)) w =
    .pure ((w.2.1.seats i id).elim 0 fun p => if p.step = 7 then (p.trip (p.order.number n.1 n.2)).1 else 0, w) := (top_mid _ w).trans (PMF.pure_map ..)
theorem top_gate (i id n ℓ) (w : TopSt Γ) : lawWith (top C Qa Qr) (mid (.gate i id n ℓ)) w =
    .pure ((w.2.1.seats i id).elim false fun p =>
      p.step = 7 ∧ (p.trip (p.order.number n.1 n.2)).1 + ℓ = p.links (p.order.number n.1 n.2), w) := (top_mid _ w).trans (PMF.pure_map ..)
theorem top_receiving (hi : i ∉ C) (h : Both C K k J rs s w) {o : Own Γ} (tg : Tagged o.1 (rs i)) (id b replies) :
    lawWith (top C Qa Qr) (receiving i o id b replies) w = .pure (received i ((k, o.1, paired K i o.2), rs i) id b replies, w) := by
  rw [receiving, lawWith_seq, top_look, PMF.pure_bind]
  rcases h.cases hi id with ⟨e, f, -⟩ | ⟨r, known, trip, entries, e, f, d⟩
  · simp only [f, Option.map_none]; refine congrArg (fun f => PMF.pure (f, w)) (funext fun l => ?_); simp [received, e]
  simp only [f, Option.map_some]
  rcases a : o.1.pools id with _ | p
  · refine congrArg (fun f => PMF.pure (f, w)) (funext fun l => ?_); simp [received, e, a]
  rcases c : p.stage b with _ | _ | _ | _ | ⟨ct, n, ch, os⟩ | _ <;> simp only [Option.map_some, c]
  case proved =>
    have st : r.step = 7 := (tg id p a).1 (tg.tag a c nofun) r e
    rw [lawWith_seq, top_gate, PMF.pure_bind, f]
    refine congrArg (fun f => PMF.pure (f, w)) (funext fun l => ?_)
    simp [received, e, a, c, seat, st, d.trip (by omega), triple]
  all_goals refine congrArg (fun f => PMF.pure (f, w)) (funext fun l => ?_); simp [received, e, a, c]

/-! ## The steps -/
def poolStep (i : Party Γ.ρ) (id : B32) (x : In₂ Γ) (s : State₂ Γ) : Calls₂ Γ (Said₂ Γ × State₂ Γ) :=
  (s.2 id).elim (pure (.inner .refused, s)) fun p => do
    let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
    (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x
def poolCall (k : Public) (i : Party Γ.ρ) (id : B32) (x : In₂ Γ) (s : Own Γ) : Top Γ (Said₂ Γ × Own Γ) := do
  if (← mid (.look i id)) = none then pure (.inner .refused, s) else
    (·.getD (.inner .refused), s) <$> mid (.pool i (take 64 (← hash k.pk.encode)) id x)
theorem sim_pool (hi : i ∉ C) (id x) (hx : About id x) (o : Own Γ) (tg : Tagged o.1 (rs i)) (h : Both C K k J rs s w) :
    Sim (bot C (some i)) (top C Qa Qr) (poolStep i id x ((k, o.1, paired K i o.2), rs i)) s (poolCall k i id x o) w
      fun a s b w => a.1 = b.1 ∧ b.2 = o ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w := by
  refine .right_pure (top_look ..) ?_
  rcases h.cases hi id with ⟨e, f, -⟩ | ⟨r, known, trip, entries, e, f, -⟩
  · simp only [poolStep, e, f, Option.map_none, if_true]
    exact .pure ⟨rfl, rfl, ⟨rfl, tg⟩, by rw [update_eq_self]; exact h⟩
  simp only [poolStep, e, f, Option.map_some, reduceCtorEq, if_false, Option.elim_some, bind_map_left]
  have a := top_hash (C := C) (Qa := Qa) (Qr := Qr) k.pk.encode w
  rw [← h.tabs.hash] at a
  refine .seq (P := fun a s b w => a = b ∧ Both C K k J rs s w ∧ w.1 k.pk.encode = some a) (.of_laws (bot_ora C _ (.inl _) s.1 s.2) a
    (Cp.maps _ fun v hv => ⟨rfl, h.hash hv, put_self (V := fun _ => Out) ..⟩)) ?_
  rintro y s _ w ⟨rfl, h, a⟩
  obtain ⟨a, h'⟩ := h.hashed a
  rcases h'.cases hi id with ⟨e', -⟩ | ⟨r', known, trip, entries, e', f, d⟩
  · exact nomatch e.symm.trans e'
  cases e.symm.trans e'
  refine .map (.mid ?_)
  rw [upper, if_pos hi, show w.2.1.seats i id = _ from f, Option.elim_some, a]
  refine (sim_next h' hi _ e d x hx).mono ?_
  rintro (_ | y) s ⟨_, u⟩ t ⟨rfl, h, ne⟩
  · exact ⟨rfl, rfl, ⟨rfl, tg⟩, by rw [Option.elim_none, update_eq_self]; exact h⟩
  · refine ⟨rfl, rfl, ⟨rfl, fun id' p c => ⟨fun t q hq => ?_, (tg id' p c).2⟩⟩, h⟩
    by_cases b : id' = id
    · subst b; exact absurd ((tg _ p c).1 t r e) (ne nofun)
    · exact (tg _ p c).1 t q ((update_of_ne b ..).symm.trans hq)
/-- The list of requests to join, after a step. -/
def joined (J : List (B32 × Order Γ)) : Command (types Γ) ⊕ In₂ Γ → List (B32 × Order Γ) | .inr (.pool1 id _ B) => (id, B) :: J | _ => J
theorem sim_step (hi : i ∉ C) (run x) (o : Own Γ) (tg : Tagged o.1 (rs i)) (h : Both C K k J rs s w)
    (caps : ∀ id S B, x = .inr (.pool1 id S B) → ∑ p ∈ insert (id, B) J.toFinset, p.2.size ≤ Qa ∧ J.length < Qr) :
    Sim (bot C (some i)) (top C Qa Qr) (step₂ i run x ((k, o.1, paired K i o.2), rs i)) s (stepping k i run x o) w
      fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k (joined J x) (update rs i a.2.2) s w := by
  have plain (sent y) (hy : Plain y) : Sim (bot C (some i)) (top C Qa Qr)
      ((fun r => (Said₂.inner r.1, r.2)) <$> inner i run sent y ((k, o.1, paired K i o.2), rs i)) s
      ((fun r => (Said₂.inner r.1, r.2)) <$> within k i run sent y o) w
      fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w :=
    .map ((sim_plain hi run y hy o tg h).mono fun _ _ _ _ e => ⟨congrArg _ e.1, e.2.1, by rw [e.2.2.1, update_eq_self]; exact e.2.2.2.1⟩)
  have pool (id y) (hy : About id y) := (sim_pool (Qa := Qa) (Qr := Qr) hi id y hy o tg h).mono
    (P' := fun a s b w => a.1 = b.1 ∧ Holds K k i a.2 b.2 ∧ Both C K k J (update rs i a.2.2) s w) fun _ _ _ _ e => ⟨e.1, e.2.2⟩
  rcases x with x | x
  · simp only [step₂, outer, via_map, via_call]; exact plain _ _ trivial
  cases x <;> simp only [step₂, outer, via_map, via_call, via_bind, via_via, via_self]
  case commit | reveal | score => exact plain _ _ trivial
  case pool2 | pool3 | pool5 => exact pool _ _ rfl
  case pool4 | pool6 => exact pool _ _ trivial
  case pool1 id S B =>
    refine .map_seq (sim_joining hi run id S B o tg h (caps _ _ _ rfl)) ?_
    rintro ⟨y, a⟩ s ⟨_, b⟩ w ⟨rfl, e, h⟩
    by_cases m : y = .done
    · simp only [if_pos m]
      refine .right_pure (top_look ..) (.pure ⟨?_, e, h⟩)
      rcases h.cases hi id with ⟨c, f, -⟩ | ⟨r, known, trip, entries, c, f, -⟩ <;> simp only [update_self] at c <;> simp only [c, f] <;> rfl
    · simp only [if_neg m]; exact .pure ⟨rfl, e, h⟩
  case pool7 id x =>
    refine .seq (sim_pool hi id (.pool7 id x) rfl o tg h) ?_
    rintro ⟨_, _, r⟩ s ⟨_, o'⟩ w ⟨-, rfl, ⟨rfl, tg⟩, h⟩
    have := sim_ready (Qa := Qa) (Qr := Qr) (sent := fun _ => none) hi run id o' (by rw [update_self]; exact tg) h
    simp only [update_self] at this
    exact .map (this.mono fun _ _ _ _ e => ⟨congrArg _ e.1, e.2.1, e.2.2.1 ▸ e.2.2.2⟩)
  case prove id b n os =>
    refine .map_seq (sim_plain hi run (.inr (.prove id b n os)) trivial o tg h) ?_
    rintro ⟨y, a⟩ s ⟨_, o'⟩ w ⟨rfl, e, c, h, rdy⟩
    have h' : Both C K k J (update rs i a.2) s w := by rw [show a.2 = rs i from c, update_eq_self]; exact h
    by_cases m : y = .refused
    · simp only [if_pos m]; exact .pure ⟨rfl, e, h'⟩
    · simp only [if_neg m]
      refine .right_pure (top_link ..) (.pure ⟨?_, e, h'⟩)
      rcases h.cases hi id with ⟨c, f, -⟩ | ⟨r, known, trip, entries, c, f, d⟩
      · simp only [c, f]; rfl
      · have st : r.step = 7 := rdy _ _ _ _ rfl m r c
        simp [c, f, seat, st, d.trip (by omega), triple]
  case answer id b replies => exact .right_pure (top_receiving hi h tg ..) (plain _ _ trivial)

end Glaze.Game.Hybrid.Lay
