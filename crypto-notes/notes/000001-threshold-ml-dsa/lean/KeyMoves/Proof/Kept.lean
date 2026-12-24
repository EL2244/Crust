import KeyMoves.Proof.Erased
import KeyMoves.Proof.KeyedReal

/-! # Claims, coins and erasure -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {α : Type}

theorem coinsStay : CoinsStay := fun _ _ _ hH => always_of_trace fun _ _ h _ _ _ _ hp hj => h.kept_hidden hH hp hj
theorem runKeys : RunKeys := fun _ _ _ hH => always_of_trace fun _ _ h _ _ _ e h2 l hc hp hl =>
  ⟨h.key_hidden hH (.head e) h2 (.inl (by rw [Option.mem_def.1 e]; rfl)) hc hp hl,
    fun _ _ ⟨a, ha, b, hb, t⟩ => ⟨a, ha, b, hb, t.resolve_left (h.tagKey_hidden hH e ha hl)⟩⟩
theorem claimsTrue : ClaimsTrue := fun _ _ _ hH => always_of_trace fun _ _ h _ _ _ _ _ e => (h.claim_true hH List.mem_cons_self e).2

theorem enough_sound {A Q : Finset ℕ} {P : ℕ → Prop} [DecidablePred P] {f : ℕ} (sub : Q ⊆ A) (size : 2 * f + 1 ≤ #Q) (few : #(A.filter fun j => ¬ P j) ≤ f) :
    f + 1 ≤ #(Q.filter P) := by
  have := card_filter_add_card_filter_not (s := Q) P
  have := card_le_card (filter_subset_filter (fun j => ¬ P j) sub)
  omega
theorem Trace.notLost_of (hH : Injective D.H) {st tr} (h : Trace D C k (st :: tr)) {σ G} (gens : st.gens σ = some G) (first : G.first.setting = σ)
    (ok : G.first.Ok D) (votes : ∀ K ∈ voters G.first (st.chain σ), (σ, K) ∈ st.past.triggers → K.setting = σ)
    (few : ∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound D st K j) ≤ K.f) :
    ∃ K, (K = G.first ∨ (σ, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain σ)) ∧
      (∀ j p, K.line j = some (p, p) → Sound D st K j → (st.place p).gone = false) ∧ ∃ R Q, Q ⊆ K.all ∧ K.f + 1 ≤ #Q ∧ ∀ j ∈ Q, Sound D st K j ∧
        ∃ p v, K.line j = some (p, p) ∧ (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v := by
  subst first
  have hs : st ∈ st :: tr := List.mem_cons_self
  obtain ⟨gone, trig⟩ := h.erased hH hs
  obtain ⟨K, hK, top⟩ := exists_max_image (G.first :: (st.past.triggers.filter (·.1 = G.first.setting)).map (·.2)).toFinset
    (fun K => (voters G.first (st.chain G.first.setting)).idxOf K) ⟨G.first, by simp⟩
  have mem {K} : K ∈ (G.first :: (st.past.triggers.filter (·.1 = G.first.setting)).map (·.2)).toFinset ↔
      K = G.first ∨ (G.first.setting, K) ∈ st.past.triggers := by simp
  replace hK := mem.1 hK
  have hK' : K = G.first ∨ (G.first.setting, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain G.first.setting) := hK.imp_right fun a =>
    ⟨a, by obtain ⟨G', _, _, b, c, -⟩ := trig _ _ a; cases gens.symm.trans b; exact c⟩
  have setting : K.setting = G.first.setting := hK'.elim (· ▸ rfl) fun a => votes K a.2 a.1
  have stays (j p) (line : K.line j = some (p, p)) (sound : Sound D st K j) : (st.place p).gone = false := by
    refine Bool.eq_false_iff.2 fun a => ?_
    obtain ⟨K₁, j₁, G', K', seat, b, c, d⟩ := gone p a
    obtain ⟨z, hz, -, -, -, e, -⟩ := sound
    cases line.symm.trans hz; cases e _ seat
    rw [setting] at b c d; cases gens.symm.trans b
    exact absurd d.2 (not_lt.2 (top K' (mem.2 (.inr c))))
  have holds {j p R} (line : K.line j = some (p, p)) (sound : Sound D st K j) (e : (p, K, j, R, G.key) ∈ st.past.stored) :
      ∃ p v, K.line j = some (p, p) ∧ (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v := by
    obtain ⟨seat, G', a, b, e | e | e⟩ := h.stored_holds hH hs e
    · obtain ⟨z, hz, -, -, -, -, lost⟩ := sound
      cases line.symm.trans hz; exact (lost e).elim
    · simp [stays j p line sound] at e
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 e
      rcases e' : (st.place p).rows.lookup y.1 with _ | row
      · simpa using List.lookup_eq_none_iff.1 e' y hy
      · exact ⟨p, _, line, seat, .inl ⟨G', a, b, row, e', rfl⟩⟩
  refine ⟨K, hK', stays, ?_⟩
  rcases hK with rfl | a
  · refine ⟨G.kid, _, filter_subset _ _, enough_sound (Subset.refl _) (by rw [Com.card_all]; have := ok.2.2.1; have := ok.threshold_eq.2; omega) (few _ (.inl rfl)),
      fun j hj => ?_⟩
    obtain ⟨hj, sound⟩ := mem_filter.1 hj
    obtain ⟨p, line, seat, e | e | ⟨v, e⟩⟩ := h.first_held hH hs gens hj sound
    · simp [stays j p line sound] at e
    · exact ⟨sound, holds line sound e⟩
    · exact ⟨sound, p, v, line, seat, .inr e⟩
  · obtain ⟨G', R, Q, b, -, ok', size, claims⟩ := trig _ _ a
    cases gens.symm.trans b
    have sub : Q ⊆ K.all := fun j hj => (claims j hj).1
    refine ⟨R, _, (filter_subset _ _).trans sub, enough_sound sub (ok'.le_threshold.trans size) (few _ (.inr a)), fun j hj => ?_⟩
    obtain ⟨hj, sound⟩ := mem_filter.1 hj
    obtain ⟨q, line, e⟩ := (claims j hj).2 (by
      obtain ⟨z, hz, e, named, -⟩ := sound
      simp [Com.bad, Option.mem_def.1 hz, e, ← e ▸ named])
    exact ⟨sound, holds line sound e⟩
theorem Trace.notLost (hH : Injective D.H) {st tr} (h : Trace D C k (st :: tr)) {σ G} (gens : st.gens σ = some G) (first : G.first.setting = σ)
    (ok : G.first.Ok D) (votes : ∀ K ∈ voters G.first (st.chain σ), K.setting = σ)
    (few : ∀ K, K = G.first ∨ (σ, K) ∈ st.past.triggers → #(K.all.filter fun j => ¬ Sound D st K j) ≤ K.f) :
    ∃ K, (K = G.first ∨ (σ, K) ∈ st.past.triggers ∧ K ∈ voters G.first (st.chain σ)) ∧
      (∀ j p, K.line j = some (p, p) → Sound D st K j → (st.place p).gone = false) ∧ ∃ R Q, Q ⊆ K.all ∧ K.f + 1 ≤ #Q ∧ ∀ j ∈ Q, Sound D st K j ∧
        ∃ p v, K.line j = some (p, p) ∧ (st.place p).seat = some (K, j) ∧ (st.place p).Holds R G.key v :=
  h.notLost_of hH gens first ok (fun K a _ => votes K a) few
theorem notLost : NotLost := fun _ _ _ hH => always_of_trace fun _ _ h _ _ => h.notLost hH

end KeyMoves
