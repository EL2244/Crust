import RobustTables.Proof.Run.BareTwin

/-! # The run for `u`: the relation between the game on values and the game on opened values -/
noncomputable section
namespace RobustTables.Run.Bare
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party} {U : Sets p.Party p.f}
  {val : Under → Under} {P P' : Pub Y C} {S : Priv Y C} {N : Notes Y C} {K : Stock Y} {b : Name} {j l : p.Party} {u : Y.Sight} {G : Y.Ground}

/-- All honest preparers have sent on this view, at a level or at Open. -/
def Done (P : Pub Y C) (S : Priv Y C) (b : Name) (u : Y.Sight) : Prop :=
  Reach P b u ∧ u.said ≠ [] ∧ u.said.length < Sight.rounds Y b ∧ ∀ l ∈ X.crew b \ C, S.wl.sent u.label l ≠ none
/-- The messages agree, each completed round has shown its true values, and the masks of all other rounds stand. -/
structure Link (val : Under → Under) (P : Pub Y C) (S : Priv Y C) (N : Notes Y C) (K : Stock Y) : Prop where
  msgs : ∀ g l, N.msgs g l = (S.wl.sent g l).map (·.2.2)
  shown : ∀ b G u, P.ground b = some G → Done P S b u →
    part Y (cell u b) (N.shown b) = part Y (cell u b) (opens u (val G.under) (S.masks b) b)
  stock : ∀ b k, P.offers b ≠ none → (∀ u, Done P S b u → cell u b ≠ k) → (b, k) ∈ K.2 ∧ part Y k (K.1 b) = part Y k (S.masks b)
/-- The acts from opened values, on masks that were drawn at the offer. -/
abbrev bareOps (U : Sets p.Party p.f) (val : Under → Under) : (o : Op Y C) → Notes Y C × Stock Y → PMF (o.Ans × Notes Y C × Stock Y) :=
  under (eager (part Y) (looked val)) (bared U)

theorem sizes (fit : Fit Y C U) (b : Name) : C ⊆ U.1 ∧ #C ≤ p.f ∧ 2 * p.f + 1 ≤ #(X.crew b) := by
  obtain ⟨ε, h⟩ := fit.fine
  exact ⟨h.sub, (card_le_card h.sub).trans h.card.le, h.ok.holders.2.1 ▸ h.ok.crews b⟩
theorem honest (fit : Fit Y C U) (b : Name) : ∃ l, l ∈ X.crew b \ C := by
  obtain ⟨-, h, h'⟩ := sizes fit b
  exact card_pos.1 (by have := le_card_sdiff C (X.crew b); omega)
theorem ground_offers (h : P.ground b = some G) : P.offers b ≠ none := fun e => by
  unfold Pub.ground at h; rw [e] at h; split at h <;> simp_all
theorem Reach.grow (h : Reach P b u) (e : ∀ z a, P.ch z = some a → P'.ch z = some a) : Reach P' b u := h.imp fun _ c => c.mono e

/-- A message under the label of a view was sent on this view. -/
theorem sent_view (good : Good U val P S) (hc : P.Clean) (hu : Reach P b u) {y} (h : S.wl.sent u.label l = some y) :
    ∃ G, P.ground b = some G ∧ y.1 = u.frame b ∧ y.2.1 = (u.sending C U.1 (S.fill val b G) b l).t ∧ ∃ u' ph, P.runs l b = some (u', ph) ∧ Before u u' := by
  obtain ⟨b', u', G, hG, r, e, -, -, h₁, h₂, h₃⟩ := good.sent _ _ _ h
  obtain ⟨rfl, rfl⟩ := reach_unique hc r hu (congrArg Prod.snd e)
  exact ⟨G, hG, h₁, h₂, h₃⟩
/-- A party has sent on no view that is longer than its own. -/
theorem not_sent (good : Good U val P S) (hc : P.Clean) (hu : Reach P b u) {n : ℕ} (new : ∀ u' ph, P.runs j b = some (u', ph) → u'.said.length < n)
    (hn : n ≤ u.said.length) : S.wl.sent u.label j = none := by
  by_contra h
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨-, -, -, -, u', ph, r, e⟩ := sent_view good hc hu h
  have := new _ _ r; have := e.2.length_le; omega
theorem done_grow (fit : Fit Y C U) (good : Good U val P S) (e : ∀ z a, P.ch z = some a → P'.ch z = some a) (hc : P'.Clean) (d : Done P' S b u) :
    Done P S b u := by
  obtain ⟨l, hl⟩ := honest fit b
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 (d.2.2.2 l hl)
  obtain ⟨b', u', G, -, r, e', -⟩ := good.sent _ _ _ h
  obtain ⟨rfl, rfl⟩ := reach_unique hc (Reach.grow r e) d.1 (congrArg Prod.snd e')
  exact ⟨r, d.2⟩
/-- The relation stays while the table grows and stays clean. -/
theorem Link.grow (fit : Fit Y C U) (good : Good U val P S) (link : Link val P S N K) (e : ∀ z a, P.ch z = some a → P'.ch z = some a) (hc : P'.Clean)
    (known : P'.known = P.known) (offers : P'.offers = P.offers) : Link val P' S N K := by
  have gr (b) : P'.ground b = P.ground b := by simp only [Pub.ground, known, offers]
  exact ⟨link.msgs, fun b G u hG d => link.shown b G u (gr b ▸ hG) (done_grow fit good e hc d),
    fun b k ho no => link.stock b k (offers ▸ ho) fun u d => no u ⟨Reach.grow d.1 e, d.2⟩⟩
/-- The relation reads the table, the known values and the offers only. -/
theorem Link.same (link : Link val P S N K) (ch : P'.ch = P.ch) (known : P'.known = P.known) (offers : P'.offers = P.offers) : Link val P' S N K := by
  have gr (b) : P'.ground b = P.ground b := by simp only [Pub.ground, known, offers]
  have dn (b u) : Done P' S b u ↔ Done P S b u := by simp only [Done, Reach, ch]
  exact ⟨link.msgs, fun b G u hG d => link.shown b G u (gr b ▸ hG) ((dn b u).1 d),
    fun b k ho no => link.stock b k (offers ▸ ho) fun u d => no u ((dn b u).2 d)⟩
theorem Link.fix (good : Good U val P S) (link : Link val P S N K) (k : Y.Known) : Link val { P with known := some (P.known.getD k) } S N K := by
  refine ⟨link.msgs, fun b G u hG d => link.shown b G u ?_ d, link.stock⟩
  obtain ⟨k', e⟩ := Option.ne_none_iff_exists'.1 (good.offers b (have := ground_offers hG; this))
  simpa only [Pub.ground, e, Option.getD_some] using hG
/-- An offer. -/
theorem fresh_twin (good : Good U val P S) (link : Link val P S N K) (no : P.offers b = none) (o) :
    Twin (fun r r' => Link val { P with offers := update P.offers b (some o) } r.2 r'.2.1 r'.2.2) (valued U val (.fresh b) S) (bareOps U val (.fresh b) (N, K)) := by
  have e : bareOps U val (.fresh b) (N, K) = (unif Y.Masks).map fun μ => ((), N, update K.1 b μ, K.2 ∪ {y | y.1 = b}) := by
    simp only [bareOps, under, bared, lawWith_map, lawWith_call, eager, PMF.map_comp, comp_def]; congr!
  rw [e]
  refine Twin.same_map _ fun μ _ => ?_
  have nb {u} (d : Reach P b u) : False := by
    obtain ⟨x, c⟩ := d
    exact good.names b x (by rw [c.name]; simp) no
  refine ⟨link.msgs, fun b' G u hG d => ?_, fun b' k ho nd => ?_⟩
  · have ne : b' ≠ b := fun e => nb (e ▸ d.1)
    simp only [update_of_ne ne]
    exact link.shown b' G u (by simpa only [Pub.ground, update_of_ne ne] using hG) d
  · by_cases ne : b' = b
    · subst ne; simp
    · simp only [update_of_ne ne] at ho ⊢
      exact (link.stock b' k ho nd).imp_left fun h => .inl h

/-! ## Rounds and their masks -/
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem rounds_le (hn : u.said ≠ []) (h : u.said.length < Sight.rounds Y b) : u.said.length ≤ (levels Y b).length + 1 ∧ Y.blocks b ≠ none := by
  have := List.length_pos_iff.2 hn
  unfold Sight.rounds at h; unfold levels
  cases e : Y.blocks b <;> simp_all <;> omega
omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
/-- A view whose masks are those of `u` or of Open is no shorter than `u`. -/
theorem cell_le {u' : Y.Sight} (hn : u.said ≠ []) (h : u.said.length < Sight.rounds Y b) (hn' : u'.said ≠ [])
    (e : cell u' b = cell u b ∨ cell u' b = none) : u.said.length ≤ u'.said.length := by
  have := (rounds_le hn h).1; have := List.length_pos_iff.2 hn; have := List.length_pos_iff.2 hn'
  unfold cell at e
  split_ifs at e <;> simp at e <;> omega

end RobustTables.Run.Bare
