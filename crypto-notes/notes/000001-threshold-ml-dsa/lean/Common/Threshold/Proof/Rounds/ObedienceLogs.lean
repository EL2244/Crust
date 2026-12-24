import Common.Threshold.Proof.Rounds.ObedienceLock
/-! # What the masked log shows -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {C : Finset τ.Id} {w : Log S}

theorem mask_pub : (maskLog C w).pub = w.pub := rfl
theorem mask_clean (h : ∀ i, ¬ w.Corrupt i) {c} :
    (maskLog C w).Clean c ↔ (∃ i, S.card w.pub i = c) ∧ ∀ i ∈ C, S.card w.pub i ≠ c :=
  ⟨fun ⟨⟨i, e, _⟩, n⟩ => ⟨⟨i, e⟩, fun j hj q => n ⟨j, q, (mask_corrupt h).2 hj⟩⟩,
    fun ⟨⟨i, e⟩, n⟩ => ⟨⟨i, e, trivial⟩, fun ⟨j, q, b⟩ => n j ((mask_corrupt h).1 b) q⟩⟩
theorem clean_of_mask (h : ∀ i, ¬ w.Corrupt i) {c} (q : (maskLog C w).Clean c) : w.Clean c :=
  ⟨q.1, fun ⟨i, _, b⟩ => h i b⟩
/-- What a clean party did is in the masked log. -/
theorem party_mask (h : ∀ i, ¬ w.Corrupt i) {c} (q : (maskLog C w).Clean c) {P P' : τ.Id → Prop} (p : w.Party c P)
    (i : ∀ j, j ∉ C → P j → P' j) : (maskLog C w).Party c P' := by
  obtain ⟨j, e, p⟩ := p
  exact ⟨j, e, i j (fun hj => ((mask_clean h).1 q).2 j hj e) p⟩
theorem not_hid (h : ∀ i, ¬ w.Corrupt i) {c} (q : (maskLog C w).Clean c) : ¬ Hid (S := S) w.pub C c :=
  fun ⟨i, hi, b⟩ => ((mask_clean h).1 q).2 i b (machine_card hi)
theorem unclean_mask (h : ∀ i, ¬ w.Corrupt i) (P : Finset τ.Card) : {x ∈ P | ¬ (maskLog C w).Clean x} =
    {x ∈ P | (∀ i, S.card w.pub i ≠ x) ∨ ∃ i ∈ C, S.card w.pub i = x} := by
  refine Finset.filter_congr fun x _ => ?_
  rw [mask_clean h]; push Not
  rw [imp_iff_not_or, not_exists]
theorem honest_mask (h : ∀ i, ¬ w.Corrupt i) {k c} : M.Honest (maskLog C w) k c ↔ (maskLog C w).Clean c := by
  refine and_congr_right fun _ => not_congr (exists_congr fun i => and_congr_right fun _ => ⟨And.left, fun b => ⟨b, ?_⟩⟩)
  rintro ⟨-, run, q⟩
  exact (mask_noted.1 q).2 ((mask_corrupt h).1 b)
theorem reach_mask {h₀ k} (q : M.Reach (maskLog C w) false h₀ k) :
    k = h₀ ∨ ∃ i run k' a, w.Started i run (.reshare k' k.com a) := by
  cases q with
  | first => exact .inl rfl
  | next _ ag =>
    obtain ⟨a, c, -, i, -, run, q⟩ := ag
    exact .inr ⟨i, run, _, a, (mask_started.1 q).1⟩
/-- The frames of a clean party are not masked. -/
theorem mem_mask {pub} {fs : List (Frame S)} {f : Frame S} (n : ¬ Hid (S := S) pub C f.card) :
    f ∈ fs.map (maskFrame pub C) ↔ f ∈ fs := by
  constructor
  · intro q
    obtain ⟨f', a, b⟩ := List.mem_map.1 q
    have : f'.card = f.card := b ▸ (maskFrame_card f').symm
    rwa [← b, maskFrame, if_neg (this ▸ n)]
  · exact fun q => List.mem_map.2 ⟨f, q, if_neg n⟩
theorem missed_mask {pub} {r : Record S} {c} (n : ¬ Hid (S := S) pub C c) : (maskRecord pub C r).Missed c ↔ r.Missed c := by
  simp only [Record.Missed, frames_mask]
  refine exists_congr fun f => ?_
  by_cases e : f.card = c
  · rw [mem_mask (e ▸ n)]
  · simp [e]
/-! ## Keys that sessions made -/
variable {r : Record S} {l : List (Record S)}
theorem took_new (hn : r.task.new ≠ none) (w : Log S) (k c) : r.Took w k c ↔ Got w k c fun _ run y => r.task.Covers y ∧
    ∃ f ∈ r.frames, f.card = c ∧ f.input.1 = run := by
  obtain ⟨t, rs, v⟩ := r
  cases t <;> first | rfl | exact absurd rfl hn
theorem took_mask (h : ∀ i, ¬ w.Corrupt i) (hn : r.task.new ≠ none) {k c} (q : (maskLog C w).Clean c) (p : r.Took w k c) :
    (maskRecord w.pub C r).Took (maskLog C w) k c := by
  rw [took_new hn] at p
  refine (took_new (r := maskRecord w.pub C r) hn _ _ _).2 (party_mask h q p fun j hj ⟨run, y, a, b, d, e, f, hf, e₁, e₂⟩ =>
    ⟨run, y, a, mask_started.2 ⟨b, hj⟩, mask_noted.2 ⟨d, hj⟩, e, f, ?_, e₁, e₂⟩)
  rw [frames_mask]
  exact (mem_mask (e₁ ▸ not_hid h q)).2 hf
theorem made_takers (na : ∀ h P x, r.task ≠ .adopt h P x) {w : Log S} {k D} (m : r.Made w k D) : ∃ P, r.task.new = some (k.com, P) := by
  obtain ⟨⟨P, a | ⟨x, a⟩, -⟩, -⟩ := m
  exacts [⟨P, a⟩, absurd a (na _ _ _)]
theorem made_mask (h : ∀ i, ¬ w.Corrupt i) (na : ∀ h P x, r.task ≠ .adopt h P x) {k D} (m : r.Made w k D) :
    (maskRecord w.pub C r).Made (maskLog C w) k D := by
  have hn : r.task.new ≠ none := by obtain ⟨P, e⟩ := made_takers na m; simp [e]
  obtain ⟨a, b, c, d, e⟩ := m
  refine ⟨a, b, c, d, e.trans (Finset.card_le_card fun x hx => ?_)⟩
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, fun q => took_mask h hn q (hx.2 (clean_of_mask h q))⟩
theorem made_unique {r' : Record S} (na : ∀ h P x, r.task ≠ .adopt h P x) (et : r'.task = r.task) (ev : r'.verdict = r.verdict)
    {w w' : Log S} {k k' D D'} (m : r.Made w k D) (m' : r'.Made w' k' D') : k' = k ∧ D' = D := by
  obtain ⟨P, a⟩ := made_takers na m
  obtain ⟨P', a'⟩ := made_takers (et ▸ na) m'
  obtain ⟨-, b, -⟩ := m
  obtain ⟨-, b', -⟩ := m'
  rw [et, a] at a'; rw [ev, b] at b'
  obtain ⟨k₁, k₂⟩ := k
  obtain ⟨k₁', k₂'⟩ := k'
  simp only [Option.some.injEq, Prod.mk.injEq] at a' b'
  exact ⟨by rw [a'.1, b'.1], b'.2.symm⟩
theorem holds_mask (h : ∀ i, ¬ w.Corrupt i) (na : ∀ q ∈ l, ∀ h P x, q.task ≠ .adopt h P x) (o : Orderly w l) {k c}
    (p : Holds w l k c) : Holds (maskLog C w) (l.map (maskRecord w.pub C)) k c := by
  induction l with
  | nil => exact p
  | cons r l ih =>
    have na₁ := na r List.mem_cons_self
    rcases p with ⟨D, m, hc⟩ | ⟨n, p⟩
    · exact .inl ⟨D, made_mask h na₁ m, hc⟩
    · refine .inr ⟨fun k' D m' => ?_, ih (fun q hq => na q (List.mem_cons_of_mem _ hq)) o.2 p⟩
      obtain ⟨P, a⟩ := made_takers (r := maskRecord w.pub C r) na₁ m'
      obtain ⟨k₀, m⟩ := (o.1 (by rw [show r.task.new = _ from a]; simp) _ m'.2.1).1
      rw [(made_unique (r' := maskRecord w.pub C r) na₁ rfl rfl m m').1]
      exact n _ _ m
theorem known_of_holds {k c} (p : Holds w l k c) : S.given w.pub k ∨ ∃ q ∈ l, ∃ D, q.Made w k D := by
  induction l with
  | nil => exact .inl p
  | cons r l ih =>
    rcases p with ⟨D, m, -⟩ | ⟨-, p⟩
    · exact .inr ⟨r, List.mem_cons_self, D, m⟩
    · exact (ih p).imp_right fun ⟨q, hq, m⟩ => ⟨q, List.mem_cons_of_mem _ hq, m⟩
/-- A key that was given or made in an orderly life was born, in the masked log, to a committee that bears `C`. -/
theorem born_mask (h : ∀ i, ¬ w.Corrupt i) (small : ∀ c B, M.tolerates c B → #B < c.T)
    (na : ∀ q ∈ l, ∀ h P x, q.task ≠ .adopt h P x) (o : Orderly w l)
    (fit : ∀ q ∈ l, (∀ x ∈ q.task.old, M.Fitting (maskLog C w) x.1.com) ∧ ∀ x ∈ q.task.new, M.Fitting (maskLog C w) x.1) {k}
    (hk : M.Fitting (maskLog C w) k.com) (p : S.given w.pub k ∨ ∃ q ∈ l, ∃ D, q.Made w k D) :
    ∃ k₀, k₀.key = k.key ∧ (maskLog C w).Born k₀ ∧ M.Fitting (maskLog C w) k₀.com := by
  induction l generalizing k with
  | nil => exact ⟨k, rfl, .inl (p.resolve_right (by simp)), hk⟩
  | cons r l ih =>
    have ih {k} := ih (k := k) (fun q hq => na q (List.mem_cons_of_mem _ hq)) o.2 fun q hq => fit q (List.mem_cons_of_mem _ hq)
    have na₁ := na r List.mem_cons_self
    rcases p with p | ⟨q, hq, D, m⟩
    · exact ⟨k, rfl, .inl p, hk⟩
    rcases List.mem_cons.1 hq with rfl | hq
    swap
    · exact ih hk (.inr ⟨q, hq, D, m⟩)
    obtain ⟨P, a⟩ := made_takers na₁ m
    have hn : q.task.new ≠ none := by simp [a]
    obtain ⟨⟨k₀, m₀⟩, old⟩ := o.1 hn _ m.2.1
    obtain rfl := (made_unique na₁ rfl rfl m m₀).1
    have sub := m.2.2.2.1
    cases ho : q.task.old with
    | some y =>
      obtain ⟨k₁, e, b⟩ := ih ((fit q List.mem_cons_self).1 y ho) (old y ho)
      exact ⟨k₁, e.trans (m.2.2.1 y ho), b⟩
    | none =>
      obtain ⟨c, hc, cl, took⟩ : ∃ c ∈ D, (maskLog C w).Clean c ∧ (w.Clean c → q.Took w k₀ c) := by
        by_contra n
        refine absurd ((small _ _ hk).trans_le m.2.2.2.2) (not_lt.2 (Finset.card_le_card fun x hx => ?_))
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨sub hx.1, fun cl => n ⟨x, hx.1, cl, hx.2⟩⟩
      refine ⟨k₀, rfl, .inr ⟨c, sub hc, party_mask h cl ((took_new hn _ _ _).1 (took (clean_of_mask h cl)))
        fun j hj ⟨run, y, ⟨x, e⟩, b, d, cov, _⟩ => ?_⟩, hk⟩
      rcases e with rfl | ⟨c', rfl⟩
      · exact ⟨run, x, mask_started.2 ⟨b, hj⟩, mask_noted.2 ⟨d, hj⟩⟩
      · generalize q.task = t at ho cov
        cases t <;> first | exact cov.elim | cases ho
end Common.Threshold.Rounds
