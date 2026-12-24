import KeyMoves.Proof.RunsTrueTests

/-! # The first share of a coin in a run that passes -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

/-- The act at which a property first holds. -/
theorem first_act {P : State T → Prop} (h0 : ¬ P {}) {xs : List (Act T)} (h : ∃ s ∈ states D C k t xs, P s) : ∃ later x ys s₁, xs = later ++ x :: ys ∧
    (∀ s ∈ states D C k t ys, ¬ P s) ∧ P s₁ ∧ Did D C k (after D C k t ys) x s₁ ∧ s₁ :: states D C k t ys <:+ states D C k t xs := by
  induction xs with
  | nil => obtain ⟨s, hs, e⟩ := h; cases List.mem_singleton.1 hs; exact (h0 e).elim
  | cons x xs ih =>
    by_cases old : ∃ s ∈ states D C k t xs, P s
    · obtain ⟨later, y, ys, s₁, a, b, c, d, e⟩ := ih old
      exact ⟨x :: later, y, ys, s₁, by rw [a]; rfl, b, c, d, e.trans (List.suffix_cons _ _)⟩
    obtain ⟨s, hs, e⟩ := h
    obtain rfl := (List.mem_cons.1 hs).resolve_right fun m => old ⟨s, m, e⟩
    refine ⟨[], x, xs, _, rfl, fun s m c => old ⟨s, m, c⟩, e, ?_, List.suffix_rfl⟩
    rcases v : val t (step D C k x (after D C k t xs)) with _ | ⟨o, s₁⟩
    · obtain ⟨tr, htr⟩ := states_head D C k t xs
      exact (old ⟨_, htr ▸ List.mem_cons_self, by simpa only [after, v, Option.map_none, Option.getD_none] using e⟩).elim
    · simpa only [after, v, Option.map_some, Option.getD_some] using Did.of_val v
/-- A run ends at its highest step. -/
theorem Trace.ended_at (h : Trace D C k tr) {s₀ x s₁} (i : StepIn D C k tr s₀ x s₁ pre) (a : (s₀.place p).runs n = some r)
    (e : (s₁.place p).runs n = none) (b : Was tr p n r') : r'.step ≤ r.step := by
  obtain ⟨s, hs, b⟩ := b
  obtain ⟨u, su, hu⟩ := h.upTo hs
  rcases List.suffix_or_suffix_of_suffix i.suffix su with c | c
  · cases b.symm.trans (StepIn.ended hu ⟨c, i.trace, i.did⟩ a e)
  rcases List.suffix_cons_iff.1 c with c | c
  · cases c; cases b.symm.trans e
  · exact (i.trace.tail.rises ⟨s, c.subset List.mem_cons_self, b⟩ a).1
/-- A role that has taken the deal belongs to the task and lies outside `C`. -/
theorem Trace.dealt_role (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) {l} (b : Dealt tr r.rid l r') :
    l ∈ r.cast ∧ r.Good D l := by
  obtain ⟨q, m, w, h4, ri, rfl⟩ := b
  obtain ⟨i, -, ta, -⟩ := h.same_rid hH w a (by omega) h2 ri
  obtain ⟨x, -, -, c, -⟩ := (h.fine w).task (by omega)
  exact ⟨by simpa only [Run.cast, Run.sets, ta] using c, by simpa only [Run.Good, i] using (h.fine w).good⟩

/-- In a run that passes, the first old role that sends its share of the coin finds the coin closed, and it holds the hashes of the sheet. -/
theorem first_share (hH : Injective D.H) {xs : List (Act T)} {r₀ : Run T} (a : Was (states D C k t xs) q m r₀) (e : r₀.Rows old new) (h8 : 8 ≤ r₀.step) :
    ∃ later p n hash ys st tr r, xs = later ++ .openCoin p n hash :: ys ∧ states D C k t ys = st :: tr ∧ st :: tr <:+ states D C k t xs ∧
      Unopened D st tr p n r old new ∧ r.rid = r₀.rid ∧ r₀.seals = listed r.sets.2 (fun j => listed (new.all.erase j) (hash j)) ∧
      ∀ y ∈ r₀.seals, ∀ z ∈ y.2, ∀ s, z.2 = .honest s → s ∈ st.bound.map Prod.fst := by
  have h := (states_on D C k t xs).trace
  obtain ⟨later, x, ys, s₁, split, no, ⟨p, n, r₁, run, ri, me, h5⟩, d, suf⟩ := first_act
    (P := fun s => ∃ p n r, (s.place p).runs n = some r ∧ r.rid = r₀.rid ∧ r.me.new = false ∧ 5 ≤ r.step) (by simp)
    (let ⟨s, hs, b⟩ := a; ⟨s, hs, q, m, r₀, b, rfl, (h.passed hH a e h8).1, by omega⟩)
  obtain ⟨tr, htr⟩ := states_head D C k t ys
  generalize after D C k t ys = st at d htr
  rw [htr] at no suf
  have suf' : st :: tr <:+ states D C k t xs := (List.suffix_cons _ _).trans suf
  have h' := h.suffix suf' (by simp)
  have first {p n r} (w : Was (st :: tr) p n r) (ri : r.rid = r₀.rid) (me : r.me.new = false) : r.step < 5 :=
    let ⟨s, hs, b⟩ := w; not_le.1 fun c => no s hs ⟨p, n, r, b, ri, me, c⟩
  obtain c | ⟨c, -⟩ | ⟨r, live, next⟩ := d.runCases run
  · have := first (.head c) ri me; omega
  · omega
  have g := next.grows.2.1
  have low : r.step < 5 := not_le.1 fun c => c.not_gt (first (.head live.run) ((g.two (by omega)).2.symm.trans ri) (g.me ▸ me))
  have w₁ : Was (states D C k t xs) p n r₁ := ⟨s₁, suf.subset List.mem_cons_self, run⟩
  obtain ⟨ro, -, -, r₇, w₇, s₇, -, se⟩ := h.twin hH w₁ (by omega) a e h8 ri
  have se₁ := (h.grows w₁ w₇ (by cases next <;> dsimp only at h5 ⊢ <;> omega)).five h5
  cases next <;> dsimp only at h5 <;> try omega
  rename_i old' new' hash seals step rows list sent own heard
  obtain ⟨rfl, rfl⟩ := rows.unique ro
  obtain ⟨tags, tags'⟩ := heard me
  refine ⟨later, p, n, hash, ys, st, tr, r, split, htr, suf', ⟨live.run, step, rows, fun l hl gl => ?_, fun _ _ _ w c => first w (c.trans ri), fun op => ?_⟩,
    ri, by rw [← se, se₁, list], by rw [← se, se₁]; exact sent⟩
  · by_cases c : l = r.me
    · exact ⟨r, p, n, .head live.run, step.ge, rfl, c.symm⟩
    have : ∃ y, r.Hears D st 3 l y := by
      obtain ⟨_ | _, i⟩ := l
      · exact ⟨_, tags _ (mem_others.2 ⟨rfl, mem_roles.1 hl, c⟩)⟩
      · exact ⟨_, tags' (i, listed (new'.all.erase i) (hash i)) (list ▸ mem_listed.2 ⟨mem_roles.1 hl, rfl⟩)⟩
    obtain ⟨y, hy⟩ := this
    obtain ⟨p', n', r', w, b₁, b₂, -, sent, -⟩ := h'.hears hH live.run (by omega) gl hy
    refine ⟨r', p', n', w, ?_, b₂, b₁⟩
    rcases sent with c | ⟨_, _, -, c | c | c | c | c⟩ <;> omega
  · obtain ⟨x, s₂, s₃, pre, i, b₀, b₁, -⟩ := h'.first (P := fun s => r.rid ∈ s.past.opened) (by simp) List.mem_cons_self op
    obtain ⟨p', n', r', live', ri', gone, why⟩ := (i.did.opened b₁).resolve_left b₀
    have w : Was (st :: tr) p' n' r' := ⟨s₂, i.old, live'.run⟩
    have range : 2 ≤ r'.step ∧ r'.step < 7 := by
      rcases why with ⟨-, c⟩ | ⟨l, -, me', waits⟩
      · exact c
      · have := first w (ri'.symm.trans ri) me'
        unfold Run.Waits at waits; split at waits <;> omega
    obtain ⟨-, -, -, r₇, w₇, s₇, -⟩ := h.twin hH (w.within suf'.subset) range.1 a e h8 (ri'.symm.trans ri)
    have := h.ended_at ⟨i.suffix.trans suf', i.trace, i.did⟩ live'.run gone w₇
    omega

end KeyMoves
