import Graupel.Turns.Crew.Proof.Hosting
import Graupel.Turns.Crew.Proof.Walk
/-! # Graupel by turns: steps and answers keep what holds of the states -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Hop Paths
open Graupel.Proof.Text (leaves_then leaves_via)
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party} {α β Q : Type} {R : Q → Type}

theorem Paths.Walk.leaves {route : (c : Cells) → Prog Q R c.Ans} {hidden q v x} {p : Graupel.Code E α} {l ρ P} (h : Walk F v p l ρ P) :
    Leaves (fun y => ∃ ρ', P y.1 y.2 ρ') (p.serve (placing F C route hidden q v x) l) := by
  induction p generalizing l ρ with
  | ret a => exact ⟨ρ, h⟩
  | draw d k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with z | y | ⟨j, y⟩
    · exact leaves_bind (P := (·.2 = l)) (leaves_then (leaves_true _) fun _ _ => rfl) fun r e => e ▸ ih r.1 (h r.1)
    · exact ih _ h
    · exact leaves_bind (P := (·.2 = l)) (leaves_then (leaves_true _) fun _ _ => rfl) fun r e => e ▸ ih r.1 (h r.1)

variable {handle : Digest} {state : Party → State E} {u u' : Late} {γ γ' : Ghost E} {i : Party} {r : ℕ}
theorem Late.Open.mono {x} (h : u.Open C handle x) (s : u.sent ⊆ u'.sent) : u'.Open C handle x := fun c m => s (h c m)
theorem RunFits.mono {j r'} {y : Run E} (h : RunFits F C handle u γ j r' y) (g : Grows u γ u' γ')
    (a : u'.signers j r' = u.signers j r') (b : γ'.under j r' = γ.under j r') : RunFits F C handle u' γ' j r' y := by
  have runs {e : Record} {t rid} (h : e.Runs u γ j r' t rid) : e.Runs u' γ' j r' t rid :=
    ⟨g.opened h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, a.trans h.2.2.2.2.2⟩
  cases y <;> try exact h
  · obtain ⟨e, h1, h2, h3, h4, h5⟩ := h
    exact ⟨e, runs h1, h2, h3, b.trans h4, h5⟩
  · obtain ⟨e, h1, h2, o, h3, h4, h5, h6⟩ := h
    exact ⟨e, runs h1, h2.mono g.sent, o, h3, b.trans h4, g.hashed h5, g.hashed h6⟩
theorem BatchFits.mono {j rid} {b : Batch E} (h : BatchFits F γ j rid b) (g : γ.hashed ⊆ γ'.hashed) : BatchFits F γ' j rid b := by
  cases b <;> try exact h
  exact ⟨h.1, h.2.1, g h.2.2⟩
/-- A change of run r and of batches at party i, which adds no record. -/
theorem Sound.change (z : Sound F Z C handle state u γ) (hi : i ∉ C) {s' : State E} {l v}
    (sec : s'.secrets = (state i).secrets) (sub : γ.hashed ⊆ l) (other : ∀ r' ≠ r, s'.run r' = (state i).run r')
    (here : RunFits F C handle u { γ with hashed := l, under := update γ.under i (update (γ.under i) r v) } i r (s'.run r))
    (batch : ∀ rid, s'.batch rid = (state i).batch rid ∨ (∀ b ∈ s'.batch rid, BatchFits F { γ with hashed := l } i rid b) ∧
      ∀ e : Record, e.Spent ((state i).batch rid) → e.Spent (s'.batch rid)) :
    Sound F Z C handle (update state i s') u { γ with hashed := l, under := update γ.under i (update (γ.under i) r v) } := by
  have g : Grows u γ u { γ with hashed := l, under := update γ.under i (update (γ.under i) r v) } :=
    ⟨List.Subset.refl _, sub, List.Subset.refl _, List.prefix_rfl⟩
  refine ⟨fun j hj => ?_, fun j hj r' => ?_, fun j hj rid b m => ?_, fun e he => ?_, z.once, z.gates, z.touched, z.hides⟩
  · by_cases c : j = i
    · subst c; rw [update_self, sec]; exact z.secrets j hj
    · rw [update_of_ne c]; exact z.secrets j hj
  · by_cases c : j = i
    · subst c
      rw [update_self]
      by_cases d : r' = r
      · exact d ▸ here
      · rw [other r' d]; exact (z.runs j hj r').mono g rfl (by simp [d])
    · rw [update_of_ne c]; exact (z.runs j hj r').mono g rfl (by simp [c])
  · by_cases c : j = i
    · subst c
      rw [update_self] at m
      rcases batch rid with e | e
      exacts [(z.batches j hj rid b (e ▸ m)).mono sub, (e.1 b m).mono (List.Subset.refl _)]
    · rw [update_of_ne c] at m; exact (z.batches j hj rid b m).mono sub
  · obtain ⟨a1, a2, a3, a4, a5, a6, ⟨x, a7, a8⟩, a9, a10⟩ := z.records e he
    refine ⟨a1, a2, a3, a4, sub a5, sub a6, ⟨x, a7, sub a8⟩, a9, ?_⟩
    by_cases c : e.party = i
    · rw [c, update_self]
      rw [c] at a10
      rcases batch e.rid with d | d
      exacts [d ▸ a10, d.2 e a10]
    · rw [update_of_ne c]; exact a10
/-- A list of openers that passes the tests was not replaced, so its session is open. -/
theorem Sound.opens (z : Sound F Z C handle state u γ) (hi : i ∉ C) {x t rid view μ b kept o}
    (run : (state i).run r = .opened t rid view μ b kept) (e : u.guarded C (state i) r x = .openers o)
    (fit' : ∀ a, On (fun j => j ∈ t.signers ∧ (kept a).isSome) (o a)) : ∃ d : Record, d.Runs u γ i r t rid ∧
      view = F.hash d.high ∧ γ.under i r = F.hash d.low ∧ u.Open C handle (d.session F) := by
  have fit := z.runs i hi r
  rw [run] at fit
  obtain ⟨d, runs, rfl, rfl, low, kept'⟩ := fit
  refine ⟨d, runs, rfl, low, ?_⟩
  obtain ⟨m, rfl, -, crew, rfl, signers⟩ := runs
  obtain ⟨-, mem, -, ⟨a, ha⟩, -⟩ := z.records d m
  have own := (fit' a d.party).2 ⟨crew ▸ mem, (kept' a).2 ha⟩
  unfold Late.guarded at e
  rw [run] at e
  cases x <;> try cases e
  simp only [(z.secrets _ hi).1, (z.secrets _ hi).2] at e
  split_ifs at e with op
  · rw [signers, ← crew] at op; exact op
  · cases e; cases own
theorem guarded_ne {s : State E} {x} (no : ∀ S rid I m, x ≠ .sign S rid I m) (S rid I m) : u.guarded C s r x ≠ .sign S rid I m := by
  unfold Late.guarded
  split
  · dsimp only; split_ifs <;> nofun
  · exact no _ _ _ _
/-- Each end of a step keeps Sound. -/
theorem Sound.after (z : Sound F Z C handle state u γ) (hi : i ∉ C) {x y l ρ}
    (h : After F (γ.under i r) γ.hashed (state i) r (u.guarded C (state i) r x) y l ρ) :
    Sound F Z C handle (update state i y.2) u { γ with
      hashed := l, under := update γ.under i (update (γ.under i) r (match y.1 with
        | .valueShares _ => lowView F (γ.under i r) (u.guarded C (state i) r x) 0 | _ => γ.under i r)) } ∧
    γ.hashed ⊆ l ∧ y.2.secrets = (state i).secrets := by
  have id := (z.secrets i hi).1
  have put {s : State E} {y} (r') (ne : r' ≠ r) : (s.put r y).run r' = s.run r' := update_of_ne ne ..
  have store {s : State E} {rid₀ b₀ l} (fit : BatchFits F { γ with hashed := l } i rid₀ b₀)
      (spent : ∀ e : Record, e.Spent ((state i).batch rid₀) → e.Spent (some b₀)) (same : s.batch = (state i).batch) (rid) :
      (s.store rid₀ b₀).batch rid = (state i).batch rid ∨ (∀ b ∈ (s.store rid₀ b₀).batch rid, BatchFits F { γ with hashed := l } i rid b) ∧
        ∀ e : Record, e.Spent ((state i).batch rid) → e.Spent ((s.store rid₀ b₀).batch rid) := by
    by_cases c : rid = rid₀
    · subst c
      have : (s.store rid b₀).batch rid = some b₀ := update_self ..
      exact .inr ⟨fun b m => by cases this.symm.trans m; exact fit, fun e h => this ▸ spent e h⟩
    · exact .inl ((update_of_ne c ..).trans (congrFun same _))
  have refl := List.Subset.refl γ.hashed
  have at' {s : State E} {y} : (s.put r y).run r = y := update_self ..
  cases h with
  | same =>
    exact ⟨z.change hi rfl refl (fun _ _ => rfl) ((z.runs i hi r).mono ⟨List.Subset.refl _, refl, List.Subset.refl _, List.prefix_rfl⟩
      rfl (by simp)) fun _ => .inl rfl, refl, rfl⟩
  | stop => exact ⟨z.change hi rfl refl put (at' ▸ trivial) fun _ => .inl rfl, refl, rfl⟩
  | drop rid => exact ⟨z.change hi rfl refl put (at' ▸ trivial) (store trivial (fun _ _ => trivial) rfl), refl, rfl⟩
  | start t string tid o c ρ _ m => exact ⟨z.change hi rfl refl put (at' ▸ (id ▸ m : i ∈ t.signers)) fun _ => .inl rfl, refl, rfl⟩
  | listed t string tid o c L e =>
    exact ⟨z.change hi rfl refl put (at' ▸ (e ▸ z.runs i hi r : RunFits F C handle u γ i r (.coinCommitted ..))) fun _ => .inl rfl, refl, rfl⟩
  | bound t string tid own L o rid y kept ρ e _ new =>
    exact ⟨z.change hi rfl refl put (at' ▸ trivial) (store (e ▸ z.runs i hi r : RunFits F C handle u γ i r (.coinOpened ..))
      (fun _ h => (new ▸ h : Record.Spent _ none).elim) rfl), refl, rfl⟩
  | ready rid t kept b kept' e =>
    have sub := List.subset_cons_self (HashInput.bodies rid b) γ.hashed
    exact ⟨z.change hi rfl sub put (at' ▸ trivial) (store ⟨z.batches i hi rid _ e, rfl, List.mem_cons_self⟩
      (fun _ h => (e ▸ h : Record.Spent _ (some (.committed t kept))).elim) rfl), sub, rfl⟩
  | told t rid view μ b kept o y live ρ e ex fit =>
    obtain ⟨d, runs, rfl, low, op⟩ := z.opens hi e ex fit
    have sub : γ.hashed ⊆ .openers (F.hash d.high) o :: .openers (γ.under i r) o :: γ.hashed := fun _ m => .tail _ (.tail _ m)
    refine ⟨z.change hi rfl sub put (at' ▸ ⟨d, runs, op, o, rfl, ?_, .head _, ?_⟩) fun _ => .inl rfl, sub, rfl⟩
    · simp only [update_self, ex, lowView, low]
    · exact .tail _ (low ▸ .head _)
  | closed t rid view live w y ρ e =>
    have sub : γ.hashed ⊆ .values view w :: .values (γ.under i r) w :: γ.hashed := fun _ m => .tail _ (.tail _ m)
    exact ⟨z.change hi rfl sub put (at' ▸ trivial) fun _ => .inl rfl, sub, rfl⟩

/-! ## The new steps, and the oracle for masks -/
theorem Grows.refl : Grows u γ u γ := ⟨List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.prefix_rfl⟩
/-- More pieces of approvers, more strings read at open sessions, and more messages seen. -/
theorem Sound.more (z : Sound F Z C handle state u γ) {sent touched seen} (a : u.sent ⊆ sent)
    (b : ∀ lo hi v j, .gate lo hi v j ∈ sent → .gate lo hi v j ∈ u.sent)
    (c : ∀ x ∈ touched, x ∈ u.touched ∨ u.Open C handle x.1) (d : γ.seen <+: seen) :
    Sound F Z C handle state { u with sent := sent, touched := touched } { γ with seen := seen } := by
  have g : Grows u γ { u with sent := sent, touched := touched } { γ with seen := seen } :=
    ⟨a, List.Subset.refl _, List.Subset.refl _, d⟩
  refine ⟨z.secrets, fun j hj r => (z.runs j hj r).mono g rfl rfl, fun j hj rid y m => (z.batches j hj rid y m).mono g.hashed,
    fun e he => ?_, z.once, fun lo hi v j m => z.gates lo hi v j (b _ _ _ _ m), fun x y m => ?_, z.hides⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a9, a10⟩ := z.records e he
    exact ⟨a1, a2, a3, a4, a5, a6, a7, d.subset a9, a10⟩
  · rcases c _ m with m | m
    exacts [(z.touched x y m).imp_left (·.mono a), .inl (m.mono a)]
theorem Sound.answer (z : Sound F Z C handle state u γ) (q) :
    Leaves (fun y => Sound F Z C handle state y.2 γ ∧ Grows u γ y.2 γ) (Late.answer F C q state u) := by
  have stay {β : Type} (p : Here β) : Leaves (fun y : β × Late => Sound F Z C handle state y.2 γ ∧ Grows u γ y.2 γ) ((·, u) <$> p) :=
    leaves_then (leaves_true _) fun _ _ => ⟨z, .refl⟩
  rcases q with q | q
  · exact stay _
  unfold Late.answer
  dsimp only
  split_ifs with c
  swap; · exact stay _
  refine leaves_bind (leaves_true _) fun keys _ => ?_
  split_ifs
  swap; · exact stay _
  refine leaves_then (leaves_true _) fun _ _ => ⟨z.more (List.Subset.refl _) (fun _ _ _ _ => id) (fun x m => ?_) List.prefix_rfl,
    List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.prefix_rfl⟩
  rcases List.mem_cons.1 m with rfl | m
  exacts [.inr ((z.secrets _ c.1).2 ▸ c.2), .inl m]
theorem Sound.approval (z : Sound F Z C handle state u γ) (S rid D msg) :
    Leaves (fun y => let γ' := y.2.2.elim γ fun μ => { γ with seen := γ.seen ++ [(μ, msg)] }
      y.1.2 = state i ∧ Sound F Z C handle state y.2.1 γ' ∧ Grows u γ y.2.1 γ') (Late.approval F Z C S rid D msg (state i) u) := by
  unfold Late.approval
  split_ifs
  swap; · exact ⟨rfl, z, .refl⟩
  refine leaves_bind (leaves_true _) fun μ _ => leaves_bind (leaves_true _) fun v _ => ⟨rfl,
    z.more (List.subset_append_right ..) (fun _ _ _ _ m => (List.mem_append.1 m).resolve_left fun m => ?_) (fun _ => .inl)
      (List.prefix_append ..), List.subset_append_right .., List.Subset.refl _, List.Subset.refl _, List.prefix_append ..⟩
  obtain ⟨_, -, e⟩ := List.mem_map.1 m
  cases e
/-- The side state after a first online round. -/
def Ghost.opening (F : Primitives E) (γ : Ghost E) (e : Record) : Ghost E :=
  ⟨update γ.under e.party (update (γ.under e.party) e.run (F.hash e.low)), e.low :: e.high :: γ.hashed, e :: γ.opened,
    γ.seen ++ [(e.μ, e.msg)]⟩
theorem Sound.opened (z : Sound F Z C handle state u γ) {e : Record} (hi : e.party ∉ C) {t : Task} {x kept} {s' : State E}
    (batch : (state e.party).batch e.rid = some (.ready t e.first x kept)) (crew : e.crew = t.signers) (takes : Z.Takes e.signers)
    (some' : e.attempts.Nonempty) (full : ∀ a ∈ e.attempts, (kept a).isSome) (sec : s'.secrets = (state e.party).secrets)
    (run : s'.run = update (state e.party).run e.run (.opened t e.rid (F.hash e.high) e.μ x fun a => if a ∈ e.attempts then kept a else none))
    (store : s'.batch = update (state e.party).batch e.rid (some (.ready t e.first x fun a => if a ∈ e.attempts then none else kept a)))
    (signers : u'.signers = update u.signers e.party (update (u.signers e.party) e.run e.signers))
    (sent : u'.sent = ((e.crew.erase e.party \ C).toList.map fun j => .gate (min e.party j) (max e.party j) (F.hash e.high) j) ++ u.sent)
    (touched : u'.touched = e.attempts.toList.map (e.session F, ·) ++ u.touched)
    (hides : ∀ y a, u'.hides y a = u.hides y a ∨ y = e.session F ∧ a ∈ e.attempts) :
    Sound F Z C handle (update state e.party s') u' (γ.opening F e) ∧ Grows u γ u' (γ.opening F e) := by
  obtain ⟨mem, first, listed⟩ := z.batches _ hi _ _ batch
  have old {d : Record} (m : d ∈ γ.opened) (p : d.party = e.party) (q : d.rid = e.rid) : ∀ a ∈ d.attempts, kept a = none := by
    have := (z.records d m).2.2.2.2.2.2.2.2
    rwa [p, q, batch] at this
  have apart {d : Record} (m : d ∈ γ.opened) (p : d.party = e.party) (q : d.rid = e.rid) : Disjoint e.attempts d.attempts :=
    disjoint_left.2 fun a h h' => by simpa [old m p q a h'] using full a h
  have g : Grows u γ u' (γ.opening F e) :=
    ⟨sent ▸ List.subset_append_right .., fun _ m => .tail _ (.tail _ m), List.subset_cons_self .., List.prefix_append ..⟩
  refine ⟨⟨fun j hj => ?_, fun j hj r' => ?_, fun j hj rid' b m => ?_, fun d hd => ?_, fun d hd d' hd' p q no => ?_,
    fun lo hi v j m => ?_, fun y a m => ?_, fun y a => ?_⟩, g⟩
  · by_cases c : j = e.party
    · subst c; rw [update_self, sec]; exact z.secrets _ hj
    · rw [update_of_ne c]; exact z.secrets j hj
  · by_cases c : j = e.party
    · subst c
      rw [update_self, run]
      by_cases d : r' = e.run
      · subst d
        rw [update_self]
        refine ⟨e, ⟨.head _, rfl, rfl, crew, rfl, by simp [signers]⟩, rfl, rfl, by simp [Ghost.opening], fun a => ?_⟩
        beta_reduce
        split_ifs with c
        exacts [iff_of_true (full a c) c, iff_of_false nofun c]
      · rw [update_of_ne d]; exact (z.runs _ hj r').mono g (by simp [signers, d]) (by simp [Ghost.opening, d])
    · rw [update_of_ne c]; exact (z.runs j hj r').mono g (by simp [signers, c]) (by simp [Ghost.opening, c])
  · by_cases c : j = e.party
    · subst c
      rw [update_self, store] at m
      by_cases d : rid' = e.rid
      · subst d
        rw [update_self] at m; cases m
        exact ⟨mem, first, g.hashed listed⟩
      · rw [update_of_ne d] at m; exact (z.batches _ hj rid' b m).mono g.hashed
    · rw [update_of_ne c] at m; exact (z.batches j hj rid' b m).mono g.hashed
  · rcases List.mem_cons.1 hd with rfl | hd
    · refine ⟨hi, crew ▸ mem, takes, some', .head _, .tail _ (.head _), ⟨x, first, g.hashed listed⟩,
        List.mem_append_right _ (.head _), ?_⟩
      rw [update_self, store, update_self]
      exact fun a h => if_pos h
    · obtain ⟨a1, a2, a3, a4, a5, a6, ⟨x, a7, a8⟩, a9, a10⟩ := z.records d hd
      refine ⟨a1, a2, a3, a4, g.hashed a5, g.hashed a6, ⟨x, a7, g.hashed a8⟩, g.seen.subset a9, ?_⟩
      by_cases c : d.party = e.party
      · rw [c, update_self, store]
        by_cases c' : d.rid = e.rid
        · rw [c', update_self]
          intro a h
          beta_reduce
          rw [old hd c c' a h, ite_self]
        · rw [update_of_ne c']; exact c ▸ a10
      · rw [update_of_ne c]; exact a10
  · rcases List.mem_cons.1 hd with rfl | h₁ <;> rcases List.mem_cons.1 hd' with rfl | h₂
    exacts [rfl, (no (apart h₂ p.symm q.symm)).elim, (no (apart h₁ p q).symm).elim, z.once d h₁ d' h₂ p q no]
  · rcases List.mem_append.1 (sent ▸ m) with m | m
    · obtain ⟨k, m', c⟩ := List.mem_map.1 m
      cases c
      exact ⟨e, .head _, rfl, rfl, (mem_sdiff.1 (mem_toList.1 m')).1, rfl⟩
    · obtain ⟨d, m, c⟩ := z.gates lo hi v j m
      exact ⟨d, .tail _ m, c⟩
  · rcases List.mem_append.1 (touched ▸ m) with m | m
    · obtain ⟨k, m, c⟩ := List.mem_map.1 m
      cases c
      exact .inr ⟨e, .head _, rfl, mem_toList.1 m⟩
    · exact (z.touched y a m).imp (·.mono g.sent) fun ⟨d, m, c⟩ => ⟨d, .tail _ m, c⟩
  · rcases hides y a with h | h
    · rw [h]; exact (z.hides y a).imp_right fun ⟨d, m, c⟩ => ⟨d, .tail _ m, c⟩
    · exact .inr ⟨e, .head _, h⟩
theorem Sound.opening (z : Sound F Z C handle state u γ) (hi : i ∉ C) (S rid I msg) :
    Leaves (fun y => let γ' := y.2.2.elim γ fun d => γ.opening F ⟨i, r, d.1.crew, rid, d.2, I, S, d.1.μ, msg⟩
      y.1.2.secrets = (state i).secrets ∧ Sound F Z C handle (update state i y.1.2) y.2.1 γ' ∧ Grows u γ y.2.1 γ')
      (Late.opening F Z C r S rid I msg (state i) u) := by
  have stay : (state i).secrets = (state i).secrets ∧ Sound F Z C handle (update state i (state i)) u γ ∧ Grows u γ u γ :=
    ⟨rfl, by rwa [update_eq_self], .refl⟩
  unfold Late.opening
  split
  swap; · exact stay
  next t view x kept run batch =>
  split_ifs with ok
  swap; · exact stay
  simp only [(z.secrets i hi).1]
  refine leaves_bind (leaves_true _) fun μ _ => leaves_bind (leaves_true _) fun others _ => leaves_bind (leaves_true _) fun masked _ =>
    ⟨rfl, z.opened (e := ⟨i, r, t.signers, rid, view, I, S, μ, msg⟩) hi batch rfl ok.1 ok.2.2.1 ok.2.2.2 rfl rfl rfl rfl rfl rfl fun y a => ?_⟩
  by_cases c : y = Record.session F ⟨i, r, t.signers, rid, view, I, S, μ, msg⟩
  swap; · exact .inl (congrFun (update_of_ne c ..) a)
  subst c
  by_cases c' : a ∈ I
  · exact .inr ⟨rfl, c'⟩
  · exact .inl (by simp only [Record.session, Record.high, update_self, c', if_false, Option.elim_none, ite_self])
theorem keeps : Keeps := fun E F Z C Q R route hidden handle state u γ z => by
  refine ⟨fun q => leaves_then (leaves_via (z.answer q) _) fun _ h => h, fun i hi r x no => ?_⟩
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · refine leaves_then (leaves_via (z.opening (r := r) hi S rid I msg) _) fun y h => ?_
    rw [(z.secrets i hi).1]
    exact ⟨h.2.1, h.2.2, h.1⟩
  · refine leaves_then (leaves_via (z.approval (i := i) S rid D msg) _) fun y h => ⟨?_, h.2.2, congrArg _ h.1⟩
    rw [show y.1.2 = state i from h.1, update_eq_self]; exact h.2.1
  · unfold Ghost.act
    simp only [(z.secrets i hi).1]
    refine leaves_then (walk_step F _ _ _ r _ (guarded_ne fun S rid I m e => no S rid I m (congrArg _ e))).leaves ?_
    rintro y ⟨ρ, h⟩
    obtain ⟨a, b, c⟩ := z.after hi h
    exact ⟨a, ⟨List.Subset.refl _, b, List.Subset.refl _, List.prefix_rfl⟩, c⟩
end Graupel.Turns.Crew
