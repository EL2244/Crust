import Glaze.Finer.Game.Proof.Streams.Defs
-- A copy of `Glaze.Game.Proof.Streams.Stays` for cells of 11 bits and more signers.
/-! # A spent key stays spent -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Fixed.Factor (Took Grows Takes take_cases ideal_grows)
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {g : Fix Γ} {bad : Party Γ.ρ → Prop} {i : Party Γ.ρ}
  {os : Party Γ.ρ → Option Opening} {pair : Party Γ.ρ → B32} {sent : Party Γ.ρ → Option Four} {k : Public} {run : ℕ} {z z' : Ideal Γ}
  {id : B32}

theorem Ends.serve_off {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o 0) (hH : ∀ x s, o x = false → I s → Ends (fun r => I r.2) (H x s)) {s : σ} (hs : I s) :
    Ends (fun r => I r.2) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b _ => ih b (h b) hs
  | ask x k ih =>
    have e : o x = false := by have := h.1; cases e : o x <;> simp_all
    exact (hH x s e hs).bind fun r hr => ih r.1 (by simpa using h.2 r.1) hr
theorem Taken.grows {j : Party Γ.ρ} (t : Taken z id j) (h : Grows z z') : Taken z' id j := t.imp fun _ => h.took _ _

/-! ## Coins -/
theorem link_grows (x z') (h : Grows z z') : Ends (fun r => Grows z r.2) (link₁ N g bad i x z') := by
  rcases x with x | x
  · exact h
  · exact fun r hr => h.trans (ideal_grows hr)
theorem arg_grows (y) (l : Low Γ) (h : Grows z l.2) : Ends (fun r => Grows z r.2.2) (arg₁ N g bad i os y l) :=
  ((Ends.all (P := fun _ => True) _ fun _ => trivial).serve link_grows h).map fun _ m => m.2
theorem arg_take {S B} (l : Low Γ) : Ends (fun r => Grows l.2 r.2.2 ∧ (r.1 ≠ none → Takes l.2 r.2.2 i id S B))
    (arg₁ N g bad i os (.inr (.take id S B)) l) := by
  simp only [arg₁, Game.argue, serve_map, serve_call, link₁, Functor.map_map]
  exact (Ends.sample (P := fun r => Grows l.2 r.2 ∧ (r.1 ≠ none → Takes l.2 r.2 i id S B)) fun r hr =>
    ⟨(take_cases hr).1, fun n => (take_cases hr).2 n i rfl⟩).map fun _ m => m

/-! ## Rounds -/
def opens : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Bool | .inr (.join ..) | .inr (.enter ..) => true | _ => false
theorem adapt_still (x) (r : Rounds Γ) (o : opens x = false) : Ends (·.2 = r) (adapt i pair sent x r) := by
  have map {α β : Type} (p : Calls₂ Γ α) (f : α → β) : Ends (·.2 = r) ((fun a => (f a, r)) <$> p) := .step p fun _ => rfl
  rcases x with (x | x) | x
  · exact map _ fun a => a
  · exact map _ fun a => a
  cases x with
  | join | enter => cases o
  | toss id => simp only [adapt]; rfl
  | tag id => cases e : r id <;> simp only [adapt, Ask.pool, e] <;> rfl
  | share id n => cases e : r id <;> simp only [adapt, Ask.pool, e] <;> rfl
  | twist id n =>
    cases e : r id <;> simp only [adapt, Ask.pool, e]
    · rfl
    · exact map _ _
  | prove id n ct c o x =>
    cases e : r id <;> simp only [adapt, Ask.pool, e]
    · rfl
    · exact .step _ fun _ => map _ fun a => a
  | check id x =>
    obtain ⟨n, l, ct, c, o⟩ := x
    cases e : r id <;> simp only [adapt, Ask.pool, e]
    · rfl
    · cases sent l
      · rfl
      · exact .step _ fun _ => map _ fun a => a
theorem adapt_enter (e) (r : Rounds Γ) :
    Ends (fun x => x.2 = r ∨ r id ≠ none ∧ ∃ p, x.2 = update r id (some p)) (adapt i pair sent (.inr (.enter id e)) r) := by
  cases q : r id <;> simp only [adapt, Ask.pool, q]
  · exact .inl rfl
  · exact .step _ fun _ => .step _ fun _ => .step _ fun _ => .step _ fun _ => .step _ fun _ => .inr ⟨nofun, _, rfl⟩
variable (i) in
/-- The rounds of the start are kept, and each round has its coins. -/
def Firm (r : Rounds Γ) (z : Ideal Γ) (m : Rounds Γ × Low Γ) : Prop :=
  Grows z m.2.2 ∧ (∀ id, m.1 id ≠ none → Taken m.2.2 id i) ∧ ∀ id, r id ≠ none → m.1 id = r id
theorem Firm.put {r r' : Rounds Γ} {l l' : Low Γ} {p} (h : Firm i r z (r', l)) (new : r id = none) (gr : Grows l.2 l'.2) (t : Taken l'.2 id i) :
    Firm i r z (update r' id (some p), l') := by
  refine ⟨h.1.trans gr, fun id' n => ?_, fun id' n => (update_of_ne (fun e : id' = id => n (e.symm ▸ new)) ..).trans (h.2.2 id' n)⟩
  by_cases e : id' = id
  · exact e ▸ t
  · exact (h.2.1 id' (by simpa only [update_of_ne e] using n)).grows gr
theorem Firm.grows {r r' : Rounds Γ} {l l' : Low Γ} (h : Firm i r z (r', l)) (gr : Grows l.2 l'.2) : Firm i r z (r', l') :=
  ⟨h.1.trans gr, fun id n => (h.2.1 id n).grows gr, h.2.2⟩
theorem mid_still {r} (x) (m : Rounds Γ × Low Γ) (o : opens x = false) (h : Firm i r z m) :
    Ends (fun x => Firm i r z x.2) (mid₁ N g bad i os pair sent x m) :=
  ((adapt_still x m.1 o).serve arg_grows (.refl _)).map fun x e => by rw [e.1]; exact h.grows e.2
theorem mid_join {r S B} (m : Rounds Γ × Low Γ) (h : Firm i r z m) :
    Ends (fun x => Firm i r z x.2 ∧ (x.1 = true → r id = none)) (mid₁ N g bad i os pair sent (.inr (.join id S B)) m) := by
  simp only [mid₁, adapt, ask₂, serve_seq, serve_call, _root_.map_bind]
  refine (arg_take m.2).bind ?_
  rintro ⟨_ | u, l⟩ ⟨gr, t⟩
  · exact ⟨h.grows gr, nofun⟩
  have t := t nofun
  have new : r id = none := by_contra fun n => (h.2.1 id (h.2.2 id n ▸ n)).elim t.new
  simp only [serve_seq, serve_pure, _root_.map_bind, map_pure]
  exact ((Ends.all (P := fun _ => True) _ fun _ => trivial).serve arg_grows (.refl _)).bind fun x e =>
    ⟨h.put new (gr.trans e.2) (Taken.grows ⟨B, t.took⟩ e.2), fun _ => new⟩
theorem mid_enter {r e} (new : r id = none) (m : Rounds Γ × Low Γ) (h : Firm i r z m) :
    Ends (fun x => Firm i r z x.2) (mid₁ N g bad i os pair sent (.inr (.enter id e)) m) :=
  ((adapt_enter e m.1).serve arg_grows (.refl _)).map fun x e => by
    obtain q | ⟨n, p, q⟩ := e.1 <;> rw [q]
    exacts [h.grows e.2, h.put new e.2 ((h.2.1 id n).grows e.2)]
theorem top_firm {r} (x : Op Γ) (a) (h : Firm i r z a.2) : Ends (fun x => Firm i r z x.2.2) (top₁ N g bad i os pair sent k x a) := by
  obtain ⟨⟨v, t⟩, m⟩ := a
  have off {x : Op Γ} (c : (P.draws.operate k i x (v, t)).Calls opens 0) :
      Ends (fun x => Firm i r z x.2.2) (top₁ N g bad i os pair sent k x ((v, t), m)) :=
    (Ends.serve_off c mid_still h).map fun _ m => m
  have one (y) (o : opens y = false) : (call y : Calls Γ _).Calls opens 0 := .call_zero o 0
  cases x with
  | join id S B =>
    simp only [top₁, Draws.operate, ask, serve_seq, serve_call, _root_.map_bind]
    refine (mid_join m h).bind ?_
    rintro ⟨_ | _, m⟩ ⟨h, new⟩
    · exact h
    simp only [if_true, serve_seq, serve_sample, _root_.map_bind, bind_map_left]
    refine .step _ fun d => ?_
    split
    · simp only [serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
      exact (mid_enter (new rfl) m h).bind fun _ h => h
    · exact h
  | commit id S b =>
    refine off (.sample_bind fun sd => .bind (b := 0) (one _ rfl) fun cm => .bind_le (a := Γ.ρ.K * 0) (b := 0)
      (.each fun n => .bind (b := 0) (one _ rfl) fun w => ?_) (fun _ => .pure ..) (by simp))
    split
    · exact .sample_bind fun d => .bind (b := 0) (one _ rfl) fun _ => .pure ..
    · exact .pure ..
  | score id S n c =>
    refine off (.bind (b := 0) (one _ rfl) fun E => ?_)
    split
    · exact .map (.sample _ _)
    · exact .pure ..
  | respond id S n ct c os =>
    refine off (.bind (b := 0) (.bind_le (a := _ * 0) (b := 0) (.each fun l => .ite (one _ rfl) (.pure ..)) (fun _ => .pure ..) (by simp))
      fun _ => .pure ..)
  | prove => exact off (.map (one _ rfl))
  | «open» => exact off (.map (.pure ..))
  | _ => exact off (.map (.map (one _ rfl)))

/-! ## Stages -/
theorem level_staged {l : Ledger Γ} {p b s} (e : l.pools id = some p) (h : rank (p.stage b) ≤ rank s) (id' b') :
    level l id' b' ≤ level (l.staged id p b s) id' b' := by
  simp only [level, Ledger.staged]
  by_cases q : id' = id
  · subst q
    rw [update_self, e, Option.elim_some, Option.elim_some]
    by_cases q : b' = b
    · subst q; simpa only [update_self] using h
    · simp only [update_of_ne q, le_refl]
  · rw [update_of_ne q]
theorem control_level (x) (l : Ledger Γ) : Ends (fun r => ∀ id b, level l id b ≤ level r.2 id b) (control k i run x l) := by
  have still {y} : Ends (fun r => ∀ id b, level l id b ≤ level r.2 id b) (pure (y, l) : Code Γ (Said Γ × Ledger Γ)) := fun _ _ => le_rfl
  have put {id p} (h : ∀ b, level l id b ≤ rank (p.stage b)) (id' b) : level l id' b ≤ level { l with pools := update l.pools id (some p) } id' b := by
    by_cases q : id' = id
    · subst q; simpa only [level, update_self, Option.elim_some] using h b
    · simp only [level, update_of_ne q, le_refl]
  rcases x with x | x
  · cases x <;> try exact still
    rw [control]; split <;> exact fun _ _ => le_rfl
  cases x with
  | join id S B =>
    rw [control]; split
    · rename_i m
      refine .step _ fun ok => ?_
      split
      · exact put fun b => by simp only [level, m.1, Option.elim_none, Nat.zero_le]
      · exact still
    · exact still
  | ready id =>
    rw [control]; split
    · rename_i h e
      refine .step _ fun t => ?_
      split
      · exact put fun b => by simp only [level, e, Option.elim_some, le_refl]
      · exact still
    · exact still
  | commit id b =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i m
        exact .step _ fun _ => level_staged e (by rw [m.2.2]; exact Nat.zero_le _)
      · exact still
    · exact still
  | reveal id b cms sums =>
    rw [control]; split
    · rename_i h M e _
      split
      · rename_i m
        exact .step _ fun _ => .step _ fun _ => .step _ fun _ => level_staged e (by rw [m]; simp [rank])
      · exact still
    · exact still
  | score id b seeds =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i v ct st
        refine .step _ fun _ => ?_
        split
        · exact .step _ fun _ => .step _ fun _ => level_staged e (by rw [st]; simp [rank])
        · exact still
      · exact still
    · exact still
  | prove id b n os =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i st
        split
        · split
          · exact .step _ fun _ => by split <;> exact level_staged e (by rw [st]; simp [rank])
          · exact level_staged e (by rw [st]; simp [rank])
        · exact level_staged e (by rw [st]; simp [rank])
      · exact still
    · exact still
  | answer id b =>
    rw [control]; split
    · rename_i h e
      split
      · rename_i st
        refine .step _ fun _ => ?_
        split
        · exact .step _ fun _ => level_staged e (by rw [st]; simp [rank])
        · exact level_staged e (by rw [st]; simp [rank])
      · exact still
    · exact still

/-! ## Steps -/
variable (i) in
def Rises (s : State₂ Γ) (z : Ideal Γ) (s' : State₂ Γ) (z' : Ideal Γ) : Prop :=
  Held₂ i s' z' ∧ Grows z z' ∧ ∀ κ, Spent s z κ → Spent s' z' κ
theorem Rises.of {s s' : State₂ Γ} (h : Held₂ i s' z') (gr : Grows z z') (lv : ∀ id b, level s.1.2.1 id b ≤ level s'.1.2.1 id b)
    (st : ∀ id p, s.2 id = some p → ∃ p', s'.2 id = some p' ∧ p.step ≤ p'.step) : Rises i s z s' z' := by
  refine ⟨h, gr, fun κ m => ?_⟩
  cases κ with
  | pool id j => exact Taken.grows m gr
  | salt id j => obtain ⟨p, e, m⟩ := m; obtain ⟨p', e', m'⟩ := st id p e; exact ⟨p', e', m.trans m'⟩
  | _ => exact le_trans m (lv ..)
theorem inner_rises (x) (s : State₂ Γ) (a) (h : Held₂ i s a.2.2) :
    Ends (fun r => Rises i s a.2.2 r.1.2 r.2.2.2) (inner₁ N g bad i os run (sent, x, s) a) :=
  ((control_level x _).serve (I := fun b : (Vault Γ × P.draws.Store) × Rounds Γ × Low Γ => Firm i s.2 a.2.2 b.2) top_firm
    (s := ((s.1.2.2, a.1), s.2, a.2)) ⟨.refl _, h, fun _ _ => rfl⟩).map fun _ ⟨lv, gr, t, same⟩ =>
    .of t gr lv fun id p e => ⟨p, (same id (by rw [e]; nofun)).trans e, le_rfl⟩
theorem next_step (tr) (p : Round Γ) (x) : Ends (fun o => ∀ r ∈ o, p.step ≤ r.2.step) (p.next tr pair i x) := by
  have no : Ends (fun o => ∀ r ∈ o, p.step ≤ r.2.step) (pure none : Calls₂ Γ (Option (Said₂ Γ × Round Γ))) := nofun
  have yes {y : Said₂ Γ × Round Γ} (h : p.step ≤ y.2.step) :
      Ends (fun o => ∀ r ∈ o, p.step ≤ r.2.step) (pure (some y) : Calls₂ Γ (Option (Said₂ Γ × Round Γ))) := fun _ e => by cases e; exact h
  cases x with
  | pool2 id lines =>
    rw [Round.next]; split
    · rename_i m; exact .step _ fun _ => yes (by rw [m.1]; simp)
    · exact no
  | pool3 id secrets =>
    refine .step _ fun _ => ?_
    split
    · rename_i m; exact .step _ fun _ => .step _ fun _ => yes (by rw [m.1]; simp)
    · exact no
  | pool4 id links =>
    rw [Round.next]; split
    · rename_i m; exact yes (by rw [m]; simp)
    · exact no
  | pool5 id secrets =>
    refine .step _ fun _ => ?_
    split
    · rename_i m
      exact .step _ fun _ => .step _ fun _ => .step _ fun _ => .step _ fun _ => .step _ fun _ => .step _ fun _ => yes (by rw [m.1]; simp)
    · exact no
  | pool6 id commits =>
    rw [Round.next]; split
    · rename_i m; exact yes (by rw [m.1]; simp)
    · exact no
  | pool7 id openings =>
    refine .step _ fun _ => ?_
    split
    · rename_i m; exact yes (by rw [m.1]; dsimp only; split <;> simp)
    · exact no
  | _ => exact no
theorem pool_rises (x : In₂ Γ) (s : State₂ Γ) (a) (h : Held₂ i s a.2.2) : Ends (fun r => Rises i s a.2.2 r.1.2 r.2.2.2)
    ((Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <| (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
      let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
      (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x).serve
      (outer₁ N g bad i os run) a) := by
  have still {z'} (gr : Grows a.2.2 z') : Rises i s a.2.2 s z' :=
    .of (fun id n => (h id n).grows gr) gr (fun _ _ => le_rfl) fun _ p e => ⟨p, e, le_rfl⟩
  rw [serve_via]
  refine (Ends.serve (P := fun r : Said₂ Γ × State₂ Γ => ∀ z', Grows a.2.2 z' → Rises i s a.2.2 r.2 z') (I := fun b => Grows a.2.2 b.2.2) ?_
    (fun y b m => ?_) (.refl _)).mono fun r m => m.1 _ m.2
  · cases e : s.2 id with
    | none => exact fun _ => still
    | some p =>
      refine .step _ fun tr => (next_step tr p x).map ?_
      rintro (_ | r) m z' gr
      · exact still gr
      refine .of (fun id' n => ?_) gr (fun _ _ => le_rfl) fun id' p' e' => ?_
      · by_cases q : id' = id
        · exact q ▸ (h id (by rw [e]; nofun)).grows gr
        · exact (h id' (by simpa only [Option.elim_some, update_of_ne q] using n)).grows gr
      · by_cases q : id' = id
        · subst q; cases e.symm.trans e'; exact ⟨_, update_self .., m r rfl⟩
        · exact ⟨p', (update_of_ne q ..).trans e', le_rfl⟩
  · rw [serve_call]; exact (arg_grows y b.2 m).map fun _ m => m

variable (N g bad i os run) in
theorem stays : Stays N g bad i os run := fun x s a h => by
  have plain {β : Type} (sent x) (s : State₂ Γ) (a) (h : Held₂ i s a.2.2) (f : Said Γ × State₂ Γ → β) :
      Ends (fun r => Rises i s a.2.2 r.1.2 r.2.2.2) (((fun r => (f r, r.2)) <$> call (R := Steps.Ans Γ) (.inr (sent, x, s))).serve
        (outer₁ N g bad i os run) a) := by
    rw [serve_map, serve_call]; exact (inner_rises x s a h).map fun _ m => m
  rcases x with x | x
  · exact plain _ _ s a h _
  cases x with
  | pool2 | pool3 | pool4 | pool5 | pool6 => exact pool_rises _ s a h
  | pool7 id x =>
    simp only [body₁, outer, serve_seq]
    exact (pool_rises _ s a h).bind fun r m => (plain _ _ r.1.2 r.2 m.1 _).mono fun _ m' =>
      ⟨m'.1, m.2.1.trans m'.2.1, fun κ q => m'.2.2 κ (m.2.2 κ q)⟩
  | _ => exact plain _ _ s a h _

end Glaze.Game.Streams
