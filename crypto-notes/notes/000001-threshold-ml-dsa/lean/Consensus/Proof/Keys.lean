import Consensus.Proof.Mean
/-! A forgery under one key of the store is a forgery in the single-key game. -/
noncomputable section
namespace Consensus
open Common Classical
open scoped ENNReal

variable (S : Suite) (n i : ℕ) {α : Type}

/-- The store whose key at place i is k₀, drawn ahead. -/
def ahead (k₀ : Bytes × Bytes) : (c : KeyCall) → Store → Closed (Option Bytes × Store)
  | .draw, (ks, log) =>
    if ks.length < n ∧ ks.length = i then pure (some k₀.1, ks ++ [k₀], .draw :: log) else store S n .draw (ks, log)
  | c, s => store S n c s

theorem store_length (c : KeyCall) (s : Store) :
    Leaves (fun r => s.1.length ≤ r.2.1.length ∧ (c ≠ .draw → r.2.1 = s.1) ∧ r.2.1.length ≤ s.1.length + 1)
      (store S n c s) := by
  obtain ⟨ks, log⟩ := s
  cases c with
  | draw => simp only [store]; split <;> simp [Leaves]
  | sign j m => simp only [store]; split <;> simp [Leaves]
  | leak j => simp only [store]; split <;> simp [Leaves]
  | shown pk m sig => simp [store, Leaves]

theorem ahead_of_ne {k₀ c} {s : Store} (h : c ≠ .draw ∨ s.1.length ≠ i ∨ ¬ s.1.length < n) :
    ahead S n i k₀ c s = store S n c s := by
  obtain ⟨ks, log⟩ := s
  cases c with
  | draw =>
    simp only [ahead]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases h with h | h | h
    · exact h rfl
    · exact h h2
    · exact h h1
  | _ => rfl

theorem ahead_late (k₀) (p : Keyed α) (s : Store) (hs : i < s.1.length) (F : α × Store → ℝ≥0∞) :
    ex (p.serve (store S n) s) F = ex (p.serve (ahead S n i k₀) s) F := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp [ih _ s hs]
  | ask c k ih =>
    rw [serve_ask, serve_ask, ex_bind, ex_bind, ahead_of_ne S n i (.inr (.inl hs.ne'))]
    exact le_antisymm
      (ex_le_of_leaves (store_length S n c s) fun r hr => (ih r.1 r.2 (hs.trans_le hr.1)).le)
      (ex_le_of_leaves (store_length S n c s) fun r hr => (ih r.1 r.2 (hs.trans_le hr.1)).ge)

theorem ahead_early (p : Keyed α) (s : Store) (hs : s.1.length ≤ i) (F : α × Store → ℝ≥0∞) :
    ex (p.serve (store S n) s) F = ∑' k₀, S.keygen k₀ * ex (p.serve (ahead S n i k₀) s) F := by
  induction p generalizing s with
  | ret a => simp [ENNReal.tsum_mul_right]
  | draw p k ih =>
    simp only [serve_draw, ex_draw, ih _ s hs, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    congr 1; ext c; congr 1; ext b; ring
  | ask c k ih =>
    by_cases h : c ≠ .draw ∨ s.1.length ≠ i ∨ ¬ s.1.length < n
    · simp only [serve_ask, ex_bind, ahead_of_ne S n i h]
      rw [← ex_tsum]
      have hl : Leaves (fun r => r.2.1.length ≤ i) (store S n c s) := by
        rcases h with h | h | h
        · exact leaves_mono (store_length S n c s) fun r hr => by rw [hr.2.1 h]; exact hs
        · exact leaves_mono (store_length S n c s) fun r hr => by have := hr.2.2; omega
        · obtain ⟨ks, log⟩ := s
          by_cases hc : c = .draw
          · subst hc; simp only [store]; rw [if_neg h]; exact hs
          · exact leaves_mono (store_length S n c _) fun r hr => by rw [hr.2.1 hc]; exact hs
      exact le_antisymm (ex_le_of_leaves hl fun r hr => (ih r.1 r.2 hr).le)
        (ex_le_of_leaves hl fun r hr => (ih r.1 r.2 hr).ge)
    · push Not at h
      obtain ⟨rfl, h1, h2⟩ := h
      obtain ⟨ks, log⟩ := s
      simp only at h1 h2
      simp only [serve_ask, store, ahead, if_pos h2, if_pos (And.intro h2 h1), map_eq, sample_eq, draw_bind, ret_bind,
        ex_draw, pure_eq]
      congr 1; ext k₀; congr 1
      exact ahead_late S n i k₀ _ _ (by simp; omega) F

variable (pk sk : Bytes)
/-- A forgery under the key drawn ahead, read from the calls alone. -/
def Seen (log : List KeyCall) : Prop := ∃ m sig before,
  .shown pk m sig :: before <:+ log ∧ S.verify pk m sig ∧ .sign i m ∉ before ∧ .leak i ∉ before
/-- Place i is empty or holds the key drawn ahead. -/
def Fixed (ks : List (Bytes × Bytes)) : Prop := ∀ k, ks[i]? = some k → k = (pk, sk)
abbrev Asked := List (Bytes × Option Bytes)
/-- The signing oracle of the single-key game. -/
def signer : (x : Empty ⊕ Bytes) → Asked → Closed (Two (fun _ => Unit) (fun _ => Option Bytes) x × Asked)
  | .inl y, _ => y.elim
  | .inr m, log => .draw (S.sign sk m) fun s => .ret (s, (m, s) :: log)
theorem oracle_eq : S.scheme.oracle sk = signer S sk := by
  funext x log
  cases x with
  | inl y => exact y.elim
  | inr m => rfl
def Won (t : Planted) (lg : Asked) : Prop :=
  ∃ m sig, t.2.2 = some (m, sig) ∧ S.verify pk m sig ∧ m ∉ lg.map Prod.fst
def Lost (s : Store) : Prop := Fixed i pk sk s.1 ∧ .leak i ∈ s.2 ∧ ¬ Seen S i pk s.2
structure Sync (s : Store) (t : Planted) (lg : Asked) : Prop where
  fixed : Fixed i pk sk s.1
  open' : t.2.2 = none
  unseen : ¬ Seen S i pk s.2
  unleaked : .leak i ∉ s.2
  length : t.1.length = s.1.length
  same : ∀ j, j ≠ i → t.1[j]? = s.1[j]?
  asked : ∀ m ∈ t.2.1, .sign i m ∈ s.2
  logged : ∀ m ∈ lg.map Prod.fst, m ∈ t.2.1

variable {S i pk sk}
theorem seen_cons {c : KeyCall} {log : List KeyCall} (h : Seen S i pk (c :: log)) :
    Seen S i pk log ∨ ∃ m sig, c = .shown pk m sig ∧ S.verify pk m sig ∧ .sign i m ∉ log ∧ .leak i ∉ log := by
  obtain ⟨m, sig, before, h1, h2, h3, h4⟩ := h
  rcases List.suffix_cons_iff.1 h1 with h | h
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact .inr ⟨m, sig, rfl, h2, h3, h4⟩
  · exact .inl ⟨m, sig, before, h, h2, h3, h4⟩
theorem fixed_append {ks : List (Bytes × Bytes)} {k} (h : Fixed i pk sk ks) (hk : ks.length = i → k = (pk, sk)) :
    Fixed i pk sk (ks ++ [k]) := by
  intro k' hk'
  rcases lt_trichotomy i ks.length with hl | hl | hl
  · rw [List.getElem?_append_left hl] at hk'; exact h _ hk'
  · subst hl; simp at hk'; rw [← hk']; exact hk rfl
  · rw [List.getElem?_eq_none (by simp; omega)] at hk'; cases hk'

theorem lost_step (c : KeyCall) (s : Store) (h : Lost S i pk sk s) :
    Leaves (fun r => Lost S i pk sk r.2) (ahead S n i (pk, sk) c s) := by
  obtain ⟨ks, log⟩ := s
  obtain ⟨h1, h2, h3⟩ := h
  have more : ∀ c, ¬ Seen S i pk (c :: log) := fun c hc => by
    rcases seen_cons hc with h | ⟨_, _, _, _, _, h⟩
    · exact h3 h
    · exact h h2
  cases c with
  | draw =>
    simp only [ahead, store]
    split
    · exact ⟨fixed_append h1 fun _ => rfl, List.mem_cons_of_mem _ h2, more _⟩
    · split
      · exact fun k => ⟨fixed_append h1 fun e => absurd (And.intro ‹ks.length < n› e) ‹_›, List.mem_cons_of_mem _ h2, more _⟩
      · exact ⟨h1, h2, h3⟩
  | sign j m =>
    simp only [ahead, store]
    split
    · exact fun k => ⟨h1, List.mem_cons_of_mem _ h2, more _⟩
    · exact ⟨h1, h2, h3⟩
  | leak j =>
    simp only [ahead, store]
    split
    · exact ⟨h1, List.mem_cons_of_mem _ h2, more _⟩
    · exact ⟨h1, h2, h3⟩
  | shown pk' m sig => exact ⟨h1, List.mem_cons_of_mem _ h2, more _⟩

theorem won_step (c : KeyCall) (t : Planted) (lg : Asked) (h : Won S pk t lg) :
    Leaves (fun r => Won S pk r.1.2 r.2) ((planted S n i pk c t).serve (signer S sk) lg) := by
  obtain ⟨ks, asked, found⟩ := t
  obtain ⟨m, sig, h1, h2, h3⟩ := h
  simp only at h1
  subst h1
  have keep : ∀ ks', Won S pk (ks', asked, some (m, sig)) lg := fun _ => ⟨m, sig, rfl, h2, h3⟩
  cases c with
  | draw =>
    simp only [planted]
    split
    · split
      · exact keep _
      · exact fun _ => keep _
    · exact keep _
  | sign j m' =>
    simp only [planted]
    split
    · split
      · exact fun _ => keep _
      · exact keep _
    · exact keep _
  | leak j => exact keep _
  | shown pk' m' sig' => simp only [planted]; rw [if_neg (by simp)]; exact keep _

/-- The value of a result in the game of the store, and in the game of the forger. -/
def left (r : α × Store) : ℝ≥0∞ := ind (Forged S i r.2)
def right (r : (α × Planted) × Asked) : ℝ≥0∞ := ind (Won S pk r.1.2 r.2)

theorem forged_seen {s : Store} (h : Fixed i pk sk s.1) (hf : Forged S i s) : Seen S i pk s.2 := by
  obtain ⟨pk', sk', m, sig, before, h1, h2, h3, h4, h5⟩ := hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h _ h1)
  exact ⟨m, sig, before, h2, h3, h4, h5⟩
theorem lost_zero (p : Keyed α) (s : Store) (h : Lost S i pk sk s) :
    ex (p.serve (ahead S n i (pk, sk)) s) (left (S := S) (i := i)) = 0 := by
  refine le_antisymm ((ex_le_of_leaves (g := fun _ => 0) (leaves_serve (lost_step n) p s h) fun r hr => ?_).trans
    (by simp)) (by simp)
  exact (ind_false fun hf => hr.2.2 (forged_seen hr.1 hf)).le
theorem won_one (p : Keyed α) (t : Planted) (lg : Asked) (h : Won S pk t lg) :
    1 ≤ ex ((p.serve (planted S n i pk) t).serve (signer S sk) lg) (right (S := S) (pk := pk)) := by
  refine le_trans (ex_const _ 1).ge (ex_le_of_leaves (leaves_serve₂ (I := Won S pk) (won_step n) p t lg h) ?_)
  exact fun r hr => (ind_true hr).ge

theorem sync_le (p : Keyed α) (s : Store) (t : Planted) (lg : Asked) (h : Sync S i pk sk s t lg) :
    ex (p.serve (ahead S n i (pk, sk)) s) (left (S := S) (i := i)) ≤
      ex ((p.serve (planted S n i pk) t).serve (signer S sk) lg) (right (S := S) (pk := pk)) := by
  induction p generalizing s t lg with
  | ret a => exact (ind_false fun hf => h.unseen (forged_seen h.fixed hf)).le.trans (by simp)
  | draw p k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b s t lg h
  | ask c k ih =>
    obtain ⟨ks, log⟩ := s
    obtain ⟨ks', asked, found⟩ := t
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    simp only at h1 h2 h3 h4 h5 h6 h7 h8
    subst h2
    have quiet : ∀ c, (∀ pk m sig, c ≠ .shown pk m sig) → ¬ Seen S i pk (c :: log) := fun c hc hs => by
      rcases seen_cons hs with h | ⟨_, _, e, _⟩
      · exact h3 h
      · exact hc _ _ _ e
    have grow : ∀ k k', (ks.length = i → k = (pk, sk)) → (ks.length ≠ i → k' = k) →
        Sync S i pk sk (ks ++ [k], .draw :: log) (ks' ++ [k'], asked, none) lg := fun k k' e1 e2 =>
      ⟨fixed_append h1 e1, rfl, quiet _ (by simp), by simpa using h4, by simp [h5], fun j hj => by
        rcases lt_trichotomy j ks.length with hl | hl | hl
        · simp only; rw [List.getElem?_append_left hl, List.getElem?_append_left (h5 ▸ hl)]; exact h6 j hj
        · subst hl
          simp only
          rw [e2 hj, List.getElem?_append_right (by omega), List.getElem?_append_right le_rfl, h5]
        · simp only; rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)],
        fun m hm => List.mem_cons_of_mem _ (h7 m hm), h8⟩
    have same : Sync S i pk sk (ks, log) (ks', asked, none) lg := ⟨h1, rfl, h3, h4, h5, h6, h7, h8⟩
    rw [serve_ask, serve_ask, serve_bind, ex_bind, ex_bind]
    cases c with
    | draw =>
      simp only [ahead, store, planted, h5]
      by_cases a1 : ks.length < n
      · by_cases a2 : ks.length = i
        · rw [if_pos ⟨a1, a2⟩, if_pos a1, if_pos a2]
          exact ih _ _ _ _ (grow _ (pk, []) (fun _ => rfl) fun e => absurd a2 e)
        · simp only [a1, a2, and_false, if_true, if_false]
          exact ENNReal.tsum_le_tsum fun b => by
            gcongr
            exact ih _ _ _ _ (grow b b (fun e => absurd e a2) fun _ => rfl)
      · simp only [a1, false_and, if_false]
        exact ih _ _ _ _ same
    | sign j m =>
      simp only [ahead, store, planted]
      by_cases a1 : j = i
      · subst a1
        cases e : ks[j]? with
        | none =>
          have : ks'[j]? = none := by
            rw [List.getElem?_eq_none_iff] at e ⊢; omega
          simp only [this]
          exact ih _ _ _ _ same
        | some k0 =>
          obtain rfl := h1 _ e
          obtain ⟨k1, e1⟩ : ∃ k1, ks'[j]? = some k1 := by
            have := (List.getElem?_eq_some_iff.1 e).1
            exact ⟨_, List.getElem?_eq_getElem (h5 ▸ this)⟩
          simp only [e1, ne_eq, not_true, if_false, if_true]
          exact ENNReal.tsum_le_tsum fun b => by
            gcongr
            refine ih b _ (ks', m :: asked, none) ((m, b) :: lg)
              ⟨h1, rfl, quiet _ (by simp), by simpa using h4, h5, h6, ?_, ?_⟩
            · intro m' hm'
              rcases List.mem_cons.1 hm' with rfl | hm'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (h7 _ hm')
            · intro m' hm'
              rcases List.mem_cons.1 hm' with rfl | hm'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (h8 _ hm')
      · rw [h6 j a1]
        cases e : ks[j]? with
        | none => exact ih _ _ _ _ same
        | some k0 =>
          simp only [ne_eq, a1, not_false_eq_true, if_true]
          exact ENNReal.tsum_le_tsum fun b => by
            gcongr
            exact ih b _ (ks', asked, none) lg ⟨h1, rfl, quiet _ (by simp), by simpa using h4, h5, h6,
              fun m hm => List.mem_cons_of_mem _ (h7 m hm), h8⟩
    | leak j =>
      simp only [ahead, store, planted]
      cases e : ks[j]? with
      | none =>
        have : ks'[j]? = none := by
          rw [List.getElem?_eq_none_iff] at e ⊢; omega
        simp only [this]
        exact ih _ _ _ _ same
      | some k0 =>
        by_cases a1 : j = i
        · subst a1
          exact (lost_zero n _ _ ⟨h1, List.mem_cons_self, quiet _ (by simp)⟩).le.trans (by simp)
        · rw [h6 j a1, e]
          exact ih _ _ (ks', asked, none) lg ⟨h1, rfl, quiet _ (by simp), by simpa [Ne.symm a1] using h4, h5, h6,
            fun m hm => List.mem_cons_of_mem _ (h7 m hm), h8⟩
    | shown pk' m sig =>
      simp only [ahead, store, planted]
      by_cases a : pk' = pk ∧ S.verify pk m sig ∧ m ∉ asked
      · rw [if_pos ⟨trivial, a⟩]
        exact (ex_le_const fun _ => ind_le_one _).trans
          (won_one n _ _ lg ⟨m, sig, rfl, a.2.1, fun hm => a.2.2 (h8 m hm)⟩)
      · rw [if_neg fun h => a h.2]
        refine ih _ _ (ks', asked, none) lg ⟨h1, rfl, fun hs => ?_, by simpa using h4, h5, h6,
          fun m hm => List.mem_cons_of_mem _ (h7 m hm), h8⟩
        rcases seen_cons hs with h | ⟨m', sig', e, b1, b2, _⟩
        · exact h3 h
        · cases e
          exact a ⟨rfl, b1, fun hm => b2 (h7 _ hm)⟩

variable (S i)
/-- A forger, with the types of its calls written out. -/
abbrev Forger' := Bytes → Prog (Empty ⊕ Bytes) (Two (fun _ => Unit) fun _ => Option Bytes) (Bytes × Bytes)
/-- The advantage of a forger as a mean over keys and runs. -/
def wins (B : S.Forger) : ℝ≥0∞ := ∑' k, S.keygen k * ex ((B k.1).serve (signer S k.2) [])
  fun r => ind (S.verify k.1 r.1.1 r.1.2 ∧ r.1.1 ∉ r.2.map Prod.fst)
theorem euf_eq (B : S.Forger) : S.euf B = (wins S B).toReal := by
  have e : S.euf B = chance (.draw S.keygen fun k => ((B k.1).serve (S.scheme.oracle k.2) []).bind fun r =>
      .ret (S.verify k.1 r.1.1 r.1.2 ∧ r.1.1 ∉ r.2.map Prod.fst)) := rfl
  rw [e, chance_eq, wins, ex_draw]
  congr 2; ext k; congr 1
  rw [oracle_eq]
  exact ex_bind _ _ _
theorem wins_le_one (B : S.Forger) : wins S B ≤ 1 :=
  calc _ ≤ ∑' k, S.keygen k * 1 := ENNReal.tsum_le_tsum fun k => by
        gcongr; exact ex_le_const fun _ => ind_le_one _
    _ = 1 := by simp
theorem wins_ne_top (B : S.Forger) : wins S B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (wins_le_one S B)

theorem forged_le (p : Keyed α) :
    ex (p.serve (store S n) ([], [])) (fun r => ind (Forged S i r.2)) ≤ wins S (forger S n i p) := by
  rw [ahead_early S n i p _ (Nat.zero_le _)]
  refine ENNReal.tsum_le_tsum fun k => ?_
  gcongr
  obtain ⟨pk, sk⟩ := k
  refine (sync_le n p ([], []) ([], [], none) [] (pk := pk) (sk := sk)
    ⟨by simp [Fixed], rfl, by simp [Seen], by simp, rfl, by simp, by simp, by simp⟩).trans ?_
  have e : forger S n i p pk = (p.serve (planted S n i pk) ([], [], none)).bind fun r =>
      .ret (r.2.2.2.getD ([], [])) := rfl
  simp only [e]
  rw [serve_bind, ex_bind]
  refine ex_mono _ fun r => ind_mono ?_
  rintro ⟨m, sig, h1, h2, h3⟩
  simp only [h1, Option.getD_some]
  exact ⟨h2, h3⟩

theorem many_keys : ManyKeys := fun S n i _ p => by
  rw [chance_map]
  exact (ENNReal.toReal_mono (wins_ne_top S _) (forged_le S n i p)).trans (euf_eq S _).ge

end Consensus
