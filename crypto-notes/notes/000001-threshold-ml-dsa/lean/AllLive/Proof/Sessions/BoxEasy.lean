import AllLive.Proof.Sessions.BoxRel
/-! # The calls of oracles, Deal, Load and Commit keep the tie -/
noncomputable section
namespace AllLive.Proof.Boxed
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Outer (Side Entry)
open Held (Content)
variable {G : Setting} {α β : Type} {g : Tbl G} {b : Fixed G} {s : Front G} {K : Kept G} {E : List (Entry G.r)} {cs : List (Content G.r)}

theorem left_req (x : Req G) (F : Reply G (.inr x) × All G → ℝ≥0∞) : avg (fixed g (reply flat (.inr x) (b, s, K))) F =
    avg (fixed g (step (masked summed) b x s K)) fun y => F (y.1.1, b, y.1.2, y.2) := by
  rw [reply, fixed_map, avg_map']; rfl
theorem right_req (x : Req G) (a t) (F : Reply G (.inr x) × Outer.State G × BS G → ℝ≥0∞) : avg (right g (.inr x) (a, t)) F =
    avg (run g (Outer.answer x a) t) fun y => F (y.1.1, y.1.2, y.2) := avg_map' ..
/-- A request on both sides, with the states taken apart. -/
def Asked (g : Tbl G) (x : Req G) : Prop := ∀ b s K E cs (F : x.Rep × All G → ℝ≥0∞) (F' : x.Rep × Outer.State G × BS G → ℝ≥0∞),
  Live g (b, s, K) → Tie g (b, s, K) E cs → (∀ r s' K', ¬ Live g (b, s', K') → F (r, b, s', K') = 0) →
  (∀ r s' K' E' cs', (Live g (b, s', K') → Tie g (b, s', K') E' cs') → F (r, b, s', K') ≤ F' (r, above (b, s', K') E', below b cs')) →
  avg (fixed g (step (masked summed) b x s K)) (fun y => F (y.1.1, b, y.1.2, y.2)) ≤
    avg (run g (Outer.answer x (above (b, s, K) E)) (below b cs)) fun y => F' (y.1.1, y.1.2, y.2)
theorem Asked.step {x : Req G} (h : Asked g x) : Step g (.inr x) := fun ⟨b, s, K⟩ E cs F F' l t z le => by
  rw [left_req, right_req]; exact h b s K E cs F F' l t (fun r s' K' => z r _) fun r s' K' => le r (b, s', K')
theorem step_f (y : Bytes) : Step g (.inl (.inl y)) := fun ⟨b, s, K⟩ E cs F F' _ t _ le => by
  have : right g (.inl (.inl y)) (above (b, s, K) E, below b cs) = .pure (g.f y, above (b, s, K) E, below b cs) := by
    show PMF.map _ (run g (_ <$> Outer.fips y) _) = _
    erw [run_map, run_fips, PMF.pure_map, PMF.pure_map]
  erw [this]; rw [avg_pure]
  exact (avg_pure _ _).trans_le (le _ _ _ _ fun _ => t)
theorem look_eq (w) (x : Point G.r G.κ) (t : BS G) :
    ∃ v, fixed g ((masked summed).h b w x) = .pure v ∧ run g (Outer.look b.k.a w x) t = .pure (v, t) := by
  cases x
  case commit => exact ⟨_, fixed_commit .., run_commit ..⟩
  case commitPad => exact ⟨_, fixed_pad .., run_pad ..⟩
  case expandA rho =>
    show ∃ v, fixed g (planted b (.expandA rho)) = _ ∧ _
    simp only [planted, Outer.look]; split_ifs
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, run_side _⟩]
  all_goals exact ⟨_, rfl, run_side _⟩
theorem step_point (x : Point G.r G.κ) : Step g (.inl (.inr x)) := fun ⟨b, s, K⟩ E cs F F' _ t _ le => by
  obtain ⟨v, e, e'⟩ := look_eq (g := g) (b := b) K.written x (below b cs)
  have : right g (.inl (.inr x)) (above (b, s, K) E, below b cs) = .pure (v, above (b, s, K) E, below b cs) := by
    show PMF.map _ (run g (_ <$> Outer.look b.k.a K.written x) _) = _
    erw [run_map, e', PMF.pure_map, PMF.pure_map]
  erw [this]; rw [avg_pure, reply, fixed_map]; erw [e]; rw [PMF.pure_map, avg_pure]
  exact le _ _ _ _ fun _ => t

/-- Code on both sides that has one law and keeps the records and the box. -/
def Twin (g : Tbl G) (p : LK G α) (p' : Outer.Code G α) : Prop :=
  ∃ q : PMF α, (∀ K, fixed g (p K) = q.map (·, K)) ∧ ∀ t, run g p' t = q.map (·, t)
theorem Twin.pure (a : α) : Twin g (pure a) (pure a) := ⟨.pure a, pure_pair a, pure_pair a⟩
theorem Twin.bind {p p'} {f : α → LK G β} {f'} (h : Twin g p p') (h' : ∀ a, Twin g (f a) (f' a)) : Twin g (p >>= f) (p' >>= f') := by
  obtain ⟨q, a, a'⟩ := h; choose r c c' using h'
  exact ⟨q.bind r, fun K => by rw [fixed_then, a, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun x => c x K),
    fun t => by rw [run_bind, a', PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext fun x => c' x t)⟩
theorem Twin.each {n : ℕ} {f : Fin n → LK G α} {f'} (h : ∀ j, Twin g (f j) (f' j)) : Twin g (each n f) (each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .pure _
theorem Twin.sample (p : PMF α) : Twin g (up (sample p)) (sample p) := ⟨p, fun _ => by rw [up, fixed_map]; congr 1; exact PMF.bind_pure p, fun _ => rfl⟩
theorem Twin.ask {μ} (x : Point G.r G.κ) (h : ∀ w, (masked μ).h b w x = call (Low.s x)) : Twin g (ask (masked μ) b x) (Outer.side (.point x)) :=
  ⟨.pure (g (.s x)), fun K => by rw [Proof.ask, fixed_map, h]; rfl, fun t => (run_side _).trans (pure_pair _ t)⟩
theorem twin_deal (ek) : Twin g (dealing (masked summed) b ek) (Outer.deal (above (b, s, K) E) ek) := by
  unfold dealing Outer.deal
  refine .bind (.each fun i => (Twin.sample _).bind fun _ => ?_) fun _ => .bind (.each fun _ => ?_) fun _ => .pure _
  · dsimp only; split_ifs with c
    · have : (above (b, s, K) E).given.2.2 i = b.k.x i := if_pos c
      rw [this]
      exact (Twin.ask _ fun _ => rfl).bind fun _ => (Twin.ask _ fun _ => rfl).bind fun _ => .pure _
    · exact (Twin.sample _).bind fun _ => .pure _
  · exact Twin.ask _ fun _ => rfl
theorem asked_deal (ek) : Asked g (.deal ek) := fun b s K E cs F F' l t _ le => by
  have fresh (c : ¬ s.asked) (d) : Tie g (b, { s with asked := true, dealt := d }, K) E cs := by
    obtain ⟨e, e'⟩ : s = .start ∧ K = .empty := l.1.fresh (by simpa using c)
    subst e e'
    refine ⟨t.length, t.once, t.cover, t.sent, t.room, fun m e c he hc => ?_⟩
    obtain ⟨_, _, _, x, -⟩ := (t.both m e c he hc).made
    cases x
  simp only [step, Outer.answer]
  show avg (fixed g ((if s.asked then _ else _ : LK G _) K)) _ ≤ avg (run g (if s.asked then _ else if G.κ.Fit (merged b.ek ek) then _ else _) _) _
  split_ifs with c₁ c₂
  · exact sure_le (le _ _ _ _ _ fun _ => t)
  · obtain ⟨q, a, a'⟩ := twin_deal (g := g) (b := b) (s := s) (K := K) (E := E) (merged b.ek ek)
    rw [map_eq_pure_bind, fixed_then, a, run_map]; erw [a']
    simp only [avg_bind', avg_map']
    exact avg_le_avg fun d _ => (avg_pure _ _).trans_le (le _ _ _ _ _ fun _ => fresh c₁ (some d))
  · exact sure_le (le _ _ _ _ _ fun _ => fresh c₁ s.dealt)
theorem asked_load (i p) : Asked g (.load i p) := fun b s K E cs F F' _ t _ le => by
  have idle : avg (PMF.pure ((false, s), K)) (fun y => F (y.1.1, b, y.1.2, y.2)) ≤
      avg (PMF.pure ((false, above (b, s, K) E), below b cs)) fun y => F' (y.1.1, y.1.2, y.2) := sure_le (le _ _ _ _ _ fun _ => t)
  have e' : (above (b, s, K) E).dealt = s.dealt := rfl
  cases e : s.dealt <;> simp only [step, Outer.answer, e', e]
  · exact idle
  · rename_i d
    by_cases c : i ∉ G.C ∧ s.loaded i = none ∧ p = d.2 i
    · erw [if_pos c, if_pos c, run_map, run_side, PMF.pure_map]
      refine sure_le ?_
      rw [← e]
      exact le _ _ _ _ _ fun _ => t.more rfl rfl rfl rfl (fun _ => id) fun _ _ _ _ _ _ _ _ => id
    · erw [if_neg c, if_neg c]; exact idle
theorem above_add (i gid p K') (w : K'.written = K.written) : above (b, s.add i gid p, K') E =
    { above (b, s, K) E with states := (above (b, s, K) E).states ++ [view E (i, gid, p)] } := by
  simp only [above, Front.add, List.map_append, List.map_cons, List.map_nil, w]
theorem asked_commit (i) : Asked g (.commit i) := fun b s K E cs F F' _ t _ le => by
  have idle : avg (PMF.pure ((none, s), K)) (fun y => F (y.1.1, b, y.1.2, y.2)) ≤
      avg (PMF.pure ((none, above (b, s, K) E), below b cs)) fun y => F' (y.1.1, y.1.2, y.2) := sure_le (le _ _ _ _ _ fun _ => t)
  have e' : (above (b, s, K) E).loaded i = s.loaded i := rfl
  have len : (above (b, s, K) E).states.length = s.states.length := List.length_map _
  cases e : s.loaded i with
  | none => simp only [step, Outer.answer, e', e]; exact idle
  | some gid =>
    by_cases c : s.states.length < G.qc
    swap
    · simp only [step, Outer.answer, e', e, len, c, if_false]; exact idle
    have add (p K') (gr : Grown g K K') (np : ∀ a e lb picks bits, p ≠ .flagged a e lb picks bits) : Tie g (b, s.add i gid p, K') E cs :=
      t.more rfl rfl gr.fields.2.2.1 gr.fields.2.1 (gr.fields.2.2.2 ▸ fun _ => id) fun _ _ _ _ _ _ _ _ h =>
        (add_cases h).elim (fun y => (np _ _ _ _ _ (congrArg (·.2.2) y.2).symm).elim) id
    rw [commit_law g _ b e c]
    simp only [Outer.answer, e', e, len, c, if_true, run_bind, run_sample, PMF.bind_map, avg_bind', comp_def]
    refine avg_le_avg fun ok _ => ?_
    cases ok
    · simp only [Bool.false_eq_true, if_false, run_pure, avg_pure]
      exact (le _ _ _ _ _ fun _ => add _ K (.refl g K) fun _ _ _ _ _ h => by cases h).trans_eq (by rw [above_add (K := K) _ _ _ _ rfl]; rfl)
    · simp only [if_true, run_bind]; erw [run_side]
      simp only [PMF.pure_bind, run_sample, PMF.bind_map, avg_bind', avg_map', comp_def, run_pure, avg_pure]
      exact avg_le_avg fun sw _ => (le _ _ _ _ _ fun _ => add _ _ (.note K (.tok _)) fun _ _ _ _ _ h => by cases h).trans_eq
        (by rw [above_add (K := K) _ _ _ (K.note _ _) rfl, len]; rfl)
end AllLive.Proof.Boxed
