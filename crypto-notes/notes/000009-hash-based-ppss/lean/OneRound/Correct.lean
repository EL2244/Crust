import OneRound.Tickets
import OneRound.SharingHit
import OneRound.Moves

/-! Undisturbed recoveries return the key, and the cap bounds the answers. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X : Type} {Y : X → Type} {Server : Type} [Fintype Server]

/-- If servers count their answers and stop at `B`, the adversary gets at most `B` from each honest server. -/
theorem Scheme.Game.answers_le {W K : Type} {T : ℕ} {P : Scheme Y Server T W K} {G : P.Game} (count : P.State → ℕ) (B : ℕ)
    (zero : count P.state = 0)
    (rule : ∀ O k st a b req, let r := (P.serve k st a b req).run O
      count a + (if r.1.isSome ∧ P.Last req then 1 else 0) ≤ count r.2.1 ∧ (count a ≤ B → count r.2.1 ≤ B))
    (A : G.Adversary) (real ω) : (result A real ω).2.answers ≤ B * (Fintype.card Server - #G.M) := by
  let Good (s : G.Run) := s.answers ≤ ∑ k ∈ G.Mᶜ, count (s.state k) ∧ ∀ k, count (s.state k) ≤ B
  have serve (s : G.Run) (h : Good s) (k) (hk : k ∉ G.M) (a : P.State) (n) (up : count (s.state k) + n ≤ count a)
      (cap : count a ≤ B) : s.answers + n ≤ ∑ i ∈ G.Mᶜ, count (Function.update s.state k a i) ∧
        ∀ i, count (Function.update s.state k a i) ≤ B := by
    refine ⟨?_, fun i => ?_⟩
    · have := h.1
      rw [← add_sum_erase _ _ (mem_compl.2 hk)] at this ⊢
      rw [Function.update_self, sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.1 hi).1]]
      omega
    · by_cases e : i = k
      · subst e; simpa
      · simpa [e] using h.2 i
  have good : Good (result A real ω).2 := by
    rw [result, run_play]
    refine Alg.drive_inv (bad := fun _ _ => False) (fun s x h _ _ => ?_) _ _
      ⟨by simp [Run.init, Run.answers], fun k => by simp [Run.init, zero]⟩ (Alg.not_ever _ _)
    cases x with
    | request k n req =>
      by_cases hk : k ∈ G.M
      · rwa [Plain.request_skip _ hk]
      · rw [Plain.request_go _ hk]
        have r := rule (G.oracle ω.1) k (((P.setup (G.word ω.2.1) ω.2.2.2.1).run (G.oracle ω.1)).2 k) (s.state k)
          (s.session k (.inl n)) req
        simpa [Good, Run.answers, Run.served, List.countP_cons, honest] using serve s h k hk _ _ r.1 (r.2 (h.2 k))
    | deliver c k =>
      rcases Plain.deliver_cases s c k with e | ⟨req, e, e'⟩
      · rwa [Plain.deliver_skip _ e]
      · rw [Plain.deliver_go _ e e']
        have r := rule (G.oracle ω.1) k (((P.setup (G.word ω.2.1) ω.2.2.2.1).run (G.oracle ω.1)).2 k) (s.state k)
          (s.session k (.inr c)) req
        exact serve s h k (fun hk => e' (.inl hk)) _ 0 (le_of_add_le_left r.1) (r.2 (h.2 k))
    | advance c m =>
      rcases Plain.advance_cases s c with e | ⟨now, e, e'⟩
      · rwa [Plain.advance_skip _ e]
      · rwa [Plain.advance_go _ e e']
    | start | reply => simp only [Plain.step]; split_ifs <;> exact h
    | _ => exact h
  refine good.1.trans ((sum_le_card_nsmul _ _ B fun k _ => good.2 k).trans ?_)
  rw [card_compl, smul_eq_mul, mul_comm]

namespace Sharing

variable {F V Key : Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] {π : Params Y Server F}

theorem recovers (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (O : Oracle (Value π V Key)) (pw : F) (r₀ r)
    (S : Sets Server π.T) (count : Server → ℕ) (low : ∀ k ∈ S.1, count k < π.B) :
    (scheme π V Key).Recovers O ((setup π pw r₀).run O).2 pw r ((setup π pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => (count k, false) := by
  obtain ⟨s, cs, cp, key⟩ := r₀
  let made (k) := (π.Com.commit (π.ctx S k) (share π r.1 pw k) (r.2 k)).run fun x => O (.pub x)
  let ℓ : Label π := (S, fun k => if k ∈ S.1 then some (made k).1 else none)
  let tab (n) : F := O (.prf n (key n) ℓ)
  refine .round (later := .asked ℓ pw) (sent := fun k => if k ∈ S.1 then some ⟨ℓ, share π r.1 pw k, (made k).2⟩ else none)
    (served := fun k => if k ∈ S.1 then (some ((O (.h₂ (s, pw))).1,
      val π S.1 tab k (share π cs s k) (share π cp pw k) (share π r.1 pw k)), count k + 1, true) else (none, count k, false))
    ?_ (fun k => ?_) (.done ?_)
  · simp only [next, Alg.run_bind', Alg.run_each, Alg.run_pure, Alg.run_ite, Alg.run_map, pub, Alg.run_sub, Alg.run_query,
      apply_ite (Option.map _), Option.map_some, Option.map_none]
    rfl
  · by_cases hk : k ∈ S.1
    · have pass : Passes (fun x => O (.pub x)) k (count k) false ⟨ℓ, share π r.1 pw k, (made k).2⟩ :=
        ⟨(made k).1, ite_eq_left hk, ⟨rfl, fun i => by simp [ℓ], low k hk⟩, π.Com.complete ..⟩
      simp only [hk, ite_true, run_serve, pass, setup, h₂, Alg.run_bind', Alg.run_pure, Alg.run_query, run_value]
      rfl
    · simp only [hk, ite_false]
  · obtain ⟨k₀, h₀⟩ : S.1.Nonempty := card_pos.1 (by have := S.2; omega)
    have ex : ∃ C, ∀ k ∈ S.1, Option.map Prod.fst (if k ∈ S.1 then (some ((O (.h₂ (s, pw))).1, val π S.1 tab k (share π cs s k)
        (share π cp pw k) (share π r.1 pw k)), count k + 1, true) else (none, count k, false)).1 = some C :=
      ⟨(O (.h₂ (s, pw))).1, fun k hk => by simp [hk]⟩
    have := ex.choose_spec k₀ h₀
    simp only [h₀, ite_true, Option.map_some, Option.some.injEq] at this
    simp only [next, ℓ, dite_eq_left ex, ← this, setup, h₂, Alg.run_bind', Alg.run_pure, Alg.run_query]
    rw [sum_congr rfl (g := fun k => val π S.1 tab k (share π cs s k) (share π cp pw k) (share π r.1 pw k))
      fun k hk => by simp [hk], sum_val π high nonzero,
      sub_self, mul_zero, add_zero]
    simp

end Sharing

namespace Tickets

variable {W V Key : Type} [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}

theorem leastOutside_spec {J : Finset (Fin L)} {j₀ : Fin L} (h : j₀ ∉ J) :
    ∃ j, leastOutside J = some j ∧ j ∉ J ∧ ∀ i < j, i ∈ J := by
  obtain ⟨j, hj⟩ := min_of_mem (mem_compl.2 h)
  exact ⟨j, hj, mem_compl.1 (mem_of_min hj), fun i hi => by simpa using notMem_of_lt_min hi hj⟩

omit [AddCommGroup V] [Fintype V] in
/-- Line 2 finds an index that no server had marked, if there is one. -/
theorem pick_spec {parts : Server → Option (Part V L)} {k₀ p₀} (h₀ : parts k₀ = some p₀) {j₀ : Fin L}
    (free : ∀ k p, parts k = some p → j₀ ∉ p.earlier) (least : ∀ k p, parts k = some p → ∀ i < p.j, i ∈ p.earlier) :
    ∃ j, pick parts = some j ∧ ∀ k p, parts k = some p → j ∉ p.earlier := by
  obtain ⟨m, hm⟩ := max_of_mem (s := univ.filter fun j => ∃ k p, parts k = some p ∧ p.j = j)
    (mem_filter.2 ⟨mem_univ _, k₀, p₀, h₀, rfl⟩)
  unfold pick
  simp only [hm]
  split_ifs with h
  · obtain ⟨j, e, out, -⟩ := leastOutside_spec (J := (univ.filter fun j => ∃ k p, parts k = some p ∧ p.j = j) ∪
      univ.filter fun j => ∃ k p, parts k = some p ∧ j ∈ p.earlier) (j₀ := j₀) fun h' => by
        obtain ⟨k, p, e, rfl⟩ := (mem_filter.1 (mem_of_max hm)).2
        obtain ⟨k', p', e', m⟩ := (mem_filter.1 h).2
        rcases mem_union.1 h' with h' | h'
        · rcases (le_max_of_eq h' hm).lt_or_eq with lt | rfl
          exacts [free k p e (least k p e _ lt), free k' p' e' m]
        · obtain ⟨k, p, e, m⟩ := (mem_filter.1 h').2
          exact free k p e m
    exact ⟨j, e, fun k p e m => out (mem_union_right _ (mem_filter.2 ⟨mem_univ _, k, p, e, m⟩))⟩
  · exact ⟨m, rfl, fun k p e m => h (mem_filter.2 ⟨mem_univ _, k, p, e, m⟩)⟩

variable (O : Oracle (Value Y Server W V Key T L)) (pw : W) (s : V) (σ : Server → Key)

/-- The value `c_z` of the set-up. -/
noncomputable def masked (z : Ticket Server T L) : V := s + ∑ k ∈ z.1.1, (show V from O (.prf k (σ k) (.inr (z,
  O (.h₁ (z, fun k => if k ∈ z.1.1 then some (O (.prf k (σ k) (.inl z))) else none, pw))))))

omit [Fintype V] [Fintype Key] [Nonempty Key] in
theorem setup_eq : (setup pw (s, σ)).run O = ((O (.h₂ (s, pw))).2, fun k => ⟨σ k, (O (.h₂ (s, pw))).1,
    fun z => if k ∈ z.1.1 then some (masked O pw s σ z) else none⟩) := by
  have (z : Ticket Server T L) : (Alg.each fun k => if k ∈ z.1.1 then some <$> prf k (σ k) (.inl z) else pure none).run O =
      fun k => if k ∈ z.1.1 then some (O (.prf k (σ k) (.inl z))) else none := by simp [Alg.run_ite, prf]
  simp only [setup, Alg.run_bind', Alg.run_each (fun z : Ticket Server T L => _), this]
  simp [h₁, h₂, prf, Alg.run_ite, masked]

/-- Lines 3 to 5. -/
theorem recovers_of_agree (hT : 1 ≤ T) {now replies S j} {parts : Server → Option (Part V L)}
    {st : Server → (Finset (Ticket Server T L) × ℕ) × Finset (Ticket Server T L)}
    (h : (next (Y := Y) (Key := Key) now pw replies) = agree S parts pw)
    (hp : ∀ k ∈ S.1, ∃ e, parts k = some ⟨j, O (.prf k (σ k) (.inl (S, j))), masked O pw s σ (S, j), (O (.h₂ (s, pw))).1, e⟩)
    (held : ∀ k ∈ S.1, (S, j) ∈ (st k).2 ∧ (st k).1.2 < B) :
    (scheme Y Server W V Key T L B).Recovers O ((setup pw (s, σ)).run O).2 pw () ((setup pw (s, σ)).run O).1 now replies st := by
  obtain ⟨k₀, h₀⟩ : S.1.Nonempty := card_pos.1 (by have := S.2; omega)
  have ex : ∃ t : Fin L × V × V, ∀ k ∈ S.1, ∃ p, parts k = some p ∧ (p.j, p.c, p.C) = t :=
    ⟨(j, masked O pw s σ (S, j), (O (.h₂ (s, pw))).1), fun k hk => (hp k hk).elim fun e he => ⟨_, he, rfl⟩⟩
  have t : ex.choose = (j, masked O pw s σ (S, j), (O (.h₂ (s, pw))).1) := by
    obtain ⟨p, e, e'⟩ := ex.choose_spec k₀ h₀
    obtain ⟨_, e''⟩ := hp k₀ h₀
    obtain rfl := Option.some.inj (e.symm.trans e'')
    exact e'.symm
  let u (k) : Option V := if k ∈ S.1 then some (O (.prf k (σ k) (.inl (S, j)))) else none
  have hu : (fun k => if k ∈ S.1 then (parts k).map (·.u) else none) = u := funext fun k => by
    unfold u
    split_ifs with hk
    · obtain ⟨_, e⟩ := hp k hk
      simp [e]
    · rfl
  let d : V := O (.h₁ ((S, j), u, pw))
  rw [setup_eq]
  refine .round (later := .asked ⟨(S, j), u, masked O pw s σ (S, j), (O (.h₂ (s, pw))).1, [pw]⟩ pw)
    (sent := fun k => if k ∈ S.1 then some (.digest (S, j) d) else none)
    (served := fun k => if k ∈ S.1 then (some (.inr (O (.prf k (σ k) (.inr ((S, j), d))))), ((st k).1.1, (st k).1.2 + 1), (st k).2)
      else (none, st k)) ?_ (fun k => ?_) (.done ?_)
  · simp only [h, agree, dite_eq_left ex]
    rw [t, hu]
    simp only [digest, List.not_mem_nil, ite_false, h₁, Alg.run_bind', Alg.run_query, Alg.run_pure]
    rfl
  · by_cases hk : k ∈ S.1
    · simp [hk, serve, held k hk, prf]
    · simp only [hk, ite_false]
  · simp only [next]
    rw [ite_eq_right (by rintro ⟨k, hk, e⟩; simp [hk] at e), sum_congr rfl (g := fun k => (O (.prf k (σ k) (.inr ((S, j), d))) : V))
      fun k hk => by simp [hk], show masked O pw s σ (S, j) - _ = s from add_sub_cancel_right ..]
    simp [h₂]

theorem recovers (hT : 1 ≤ T) (r₀) (S : Sets Server T) (marks : Server → Finset (Ticket Server T L)) (count : Server → ℕ)
    (low : ∀ k ∈ S.1, count k < B) (j₀ : Fin L) (free : ∀ k ∈ S.1, (S, j₀) ∉ marks k) :
    (scheme Y Server W V Key T L B).Recovers O ((setup pw r₀).run O).2 pw () ((setup pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => ((marks k, count k), ∅) := by
  obtain ⟨s, σ⟩ := r₀
  have key (k) : (((setup pw (s, σ)).run O).2 k).key = σ k := by rw [setup_eq]
  let earlier (k) : Finset (Fin L) := univ.filter fun j => (S, j) ∈ marks k
  have least (k) : ∃ j, k ∈ S.1 → leastOutside (earlier k) = some j ∧ j ∉ earlier k ∧ ∀ i < j, i ∈ earlier k := by
    by_cases hk : k ∈ S.1
    · exact (leastOutside_spec (j₀ := j₀) (by simpa [earlier] using free k hk)).imp fun _ h _ => h
    · exact ⟨j₀, fun h => (hk h).elim⟩
  choose j hj using least
  let part (k i e) : Part V L := ⟨i, O (.prf k (σ k) (.inl (S, i))), masked O pw s σ (S, i), (O (.h₂ (s, pw))).1, e⟩
  let first (k) : Option (Part V L) := if k ∈ S.1 then some (part k (j k) (earlier k)) else none
  refine .round (later := .opened S) (sent := fun k => if k ∈ S.1 then some (.salt S none) else none)
    (served := fun k => if k ∈ S.1 then (some (.inl (part k (j k) (earlier k))), (insert (S, j k) (marks k), count k), {(S, j k)})
      else (none, (marks k, count k), ∅)) rfl (fun k => ?_) ?_
  · by_cases hk : k ∈ S.1
    · have := hj k hk
      simp only [earlier] at this
      simp [hk, serve, setup_eq, this.1, this.2.1, prf, part, earlier]
      rw [key]
    · simp only [hk, ite_false]
  have got : (fun k => ((if k ∈ S.1 then (some (.inl (part k (j k) (earlier k))), (insert (S, j k) (marks k), count k), {(S, j k)})
      else (none, (marks k, count k), ∅) : Option (Rep V L) × (Finset (Ticket Server T L) × ℕ) × Finset (Ticket Server T L)).1).bind
      Sum.getLeft?) = first := funext fun k => by unfold first; split_ifs <;> rfl
  have all : ¬ ∃ k ∈ S.1, first k = none := by rintro ⟨k, hk, e⟩; simp [first, hk] at e
  by_cases same : ∃ i, ∀ k ∈ S.1, (first k).map (·.j) = some i
  · obtain ⟨i, hi⟩ := id same
    have e (k) (hk : k ∈ S.1) : j k = i := by simpa [first, hk, part] using hi k hk
    refine recovers_of_agree O pw s σ hT (S := S) (j := i) (parts := first) ?_
      (fun k hk => ⟨earlier k, by rw [← e k hk]; exact ite_eq_left hk⟩) fun k hk => by simp [hk, e k hk, low k hk]
    simp only [next, funext_iff.1 got, ite_eq_right all, ite_eq_left same]
  obtain ⟨k₀, h₀⟩ : S.1.Nonempty := card_pos.1 (by have := S.2; omega)
  have inv (k p) (e : first k = some p) : k ∈ S.1 ∧ p = part k (j k) (earlier k) := by
    unfold first at e
    split_ifs at e with hk
    exact ⟨hk, (Option.some.inj e).symm⟩
  obtain ⟨i, hi, out⟩ := pick_spec (parts := first) (k₀ := k₀) (ite_eq_left h₀) (j₀ := j₀)
    (fun k p e => by obtain ⟨hk, rfl⟩ := inv k p e; simpa [part, earlier] using free k hk)
    fun k p e => by obtain ⟨hk, rfl⟩ := inv k p e; exact (hj k hk).2.2
  let again (k) := k ∈ S.1 ∧ (first k).map (·.j) ≠ some i
  refine .round (later := .again S i first) (sent := fun k => if again k then some (.salt S (some i)) else none)
    (served := fun k => if again k then (some (.inl (part k i (univ.filter fun j' => (S, j') ∈ insert (S, j k) (marks k)))),
      (insert (S, i) (insert (S, j k) (marks k)), count k), insert (S, i) {(S, j k)})
      else (none, (if k ∈ S.1 then ((insert (S, j k) (marks k), count k), {(S, j k)}) else ((marks k, count k), ∅))))
    ?_ (fun k => ?_) (recovers_of_agree O pw s σ hT (S := S) (j := i) rfl (fun k hk => ?_) fun k hk => ?_)
  · simp only [next, funext_iff.1 got, ite_eq_right all, ite_eq_right same, hi]
    rfl
  · by_cases hk : again k
    · have ne : i ≠ j k := by simpa [first, hk.1, part, eq_comm] using hk.2
      have new : (S, i) ∉ marks k := by simpa [part, earlier] using out k _ (ite_eq_left hk.1)
      simp [hk, hk.1, serve, setup_eq, ne, new, prf, part]
      rw [key]
    · simp only [hk, ite_false]
      split_ifs <;> rfl
  · by_cases e : (first k).map (·.j) = some i
    · have : j k = i := by simpa [first, hk, part] using e
      exact ⟨earlier k, by rw [ite_eq_left e, ← this]; exact ite_eq_left hk⟩
    · have : again k := ⟨hk, e⟩
      exact ⟨_, by simp only [e, this, ite_false, ite_true]; rfl⟩
  · by_cases e : again k
    · simp [e, low k hk]
    · have : j k = i := by simpa [again, first, hk, part] using e
      simp [e, hk, this, low k hk]

end Tickets

end OneRound
