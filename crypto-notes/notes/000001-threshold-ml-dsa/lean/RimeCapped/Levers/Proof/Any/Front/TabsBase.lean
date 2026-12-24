import RimeCapped.Levers.Proof.Any.Front.Rel
/-! # Any T of N: facts on records, states and single cells -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open Levers.Mid (idx top lowPads highPads Secret secret Hidden hidden)
variable {G : Sharing} {D : Draws G} {a : Rho × Mat} {b b' h : ℕ} {t t' : St G} {ω ω' : Hidden G.ρ} {T T' U : Table D} {g : Dig}
  {u u' v : Rec G} {σ σ' : Secret G.ρ} {z : Spot G} {S : Signers G}

/-! ## The holders' state -/
theorem fill_one (e : u.stage = 1) : u.fill σ = .committed (u.made σ) := by simp only [Rec.fill, e]
theorem fill_two (e : u.stage = 2) (hS : u.S = some S) : u.fill σ = .opened (u.seen σ S) := by simp only [Rec.fill, e, hS]
theorem fill_three (e : u.stage = 3) (hS : u.S = some S) : u.fill σ = .refined ⟨u.seen σ S, u.lows, u.kept⟩ := by simp only [Rec.fill, e, hS]
theorem fill_four (e : u.stage = 4) (hS : u.S = some S) : u.fill σ = .revealed ⟨⟨u.seen σ S, u.lows, u.kept⟩, u.mu, u.live⟩ := by
  simp only [Rec.fill, e, hS]
theorem fill_five (e : u.stage = 5) (hS : u.S = some S) : u.fill σ = .flagged (u.seen σ S) u.ready := by simp only [Rec.fill, e, hS]
theorem fill_zero (e : u.stage = 0) : u.fill σ = .gone := by simp only [Rec.fill, e]
/-- The number of the last step of a state. -/
def number : Session G → ℕ | .committed _ => 1 | .opened _ => 2 | .refined _ => 3 | .revealed _ => 4 | .flagged .. => 5 | .gone => 0
theorem number_fill (u : Rec G) (σ : Secret G.ρ) : number (u.fill σ) = u.stage ∨ number (u.fill σ) = 0 := by
  unfold Rec.fill; split <;> simp_all [number]
theorem slots_fill (w : u.Well) (σ : Secret G.ρ) : (u.fill σ).slots = u.slots := by
  have p := w.passed
  rcases w.stage with e | e
  · simp [fill_zero e, Rec.slots, e, Session.slots]
  by_cases c : u.stage = 1
  · simp [fill_one c, Rec.slots, c, Session.slots]
  obtain ⟨S, -, hS, -⟩ := w.listed (by omega)
  obtain c | c | c | c : u.stage = 2 ∨ u.stage = 3 ∨ u.stage = 4 ∨ u.stage = 5 := by omega
  · rw [fill_two c hS, Rec.slots, if_pos c.ge]; rfl
  · rw [fill_three c hS, Rec.slots, if_pos (by omega)]; rfl
  · rw [fill_four c hS, Rec.slots, if_pos (by omega)]; rfl
  · rw [fill_five c hS, Rec.slots, if_pos (by omega)]; rfl
theorem real_get : (t.real ω).sessions[h]? = t.sessions[h]?.map fun u => (u.i, u.fill (ω u.run)) := List.getElem?_map
theorem real_put (u : Rec G) (bk : Books G.ρ) : (t.real ω).put h u.i (u.fill (ω u.run)) bk =
    St.real { t.put h u with books := update t.books u.i bk } ω := by simp only [State.put, St.real, St.put, List.map_set]
theorem real_put' (u : Rec G) : (t.real ω).put h u.i (u.fill (ω u.run)) (t.books u.i) = (t.put h u).real ω := by
  rw [real_put, update_eq_self]; rfl
theorem put_put (t : St G) (h : ℕ) (u u' : Rec G) : (t.put h u).put h u' = t.put h u' := by simp only [St.put, List.set_set]
theorem put_get (hu : t.sessions[h]? = some u) (u' : Rec G) : (t.put h u').sessions[h]? = some u' :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 hu).1
theorem put_self (hu : t.sessions[h]? = some u) : t.put h u = t := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  simp only [St.put, List.set_getElem_self]

/-! ## Facts under growth -/
theorem Digests.grows {pk msg mu} (h : Digests T pk msg mu) (hg : Grows T U) : Digests U pk msg mu :=
  let ⟨o, o', h1, h2, h3⟩ := h; ⟨o, o', hg _ _ h1, hg _ _ h2, h3⟩
theorem Challenged.grows {y ct c} (h : Challenged T y ct c) (hg : Grows T U) : Challenged U y ct c :=
  let ⟨o, o', h1, h2, h3, h4⟩ := h; ⟨o, o', hg _ _ h1, h2, hg _ _ h3, h4⟩
theorem Hit.grows {pads j n w} (h : Hit T u pads j n w) (hg : Grows T U) : Hit U u pads j n w :=
  fun S' e k e' => let ⟨hs, h1, h2⟩ := h S' e k e'; ⟨hs, fun m => (h1 m).grows hg, h2⟩
theorem Viewed.grows {F list sums vw} (h : Viewed T g F S list sums vw) (hg : Grows T U) : Viewed U g F S list sums vw :=
  let ⟨fd, h1, h2⟩ := h; ⟨fd, hg _ _ h1, hg _ _ h2⟩
theorem Own.grows (h : Own a g σ T u) (hg : Grows T U) : Own a g σ U u := ⟨hg _ _ h.1, hg _ _ h.2⟩
theorem Shown.grows (h : Shown a g T u) (hg : Grows T U) : Shown a g U u where
  opened c := let ⟨S, h1, h2, h3⟩ := h.opened c; ⟨S, h1, h2.grows hg, hg _ _ h3⟩
  refined c S e := let ⟨h1, h2, h3⟩ := h.refined c S e
    ⟨hg _ _ h1, fun m => hg _ _ (h2 m), fun j k e => let ⟨x, p, keys, q, r⟩ := h3 j k e; ⟨x, p, keys, hg _ _ q, r⟩⟩
  revealed c := ⟨hg _ _ (h.revealed c).1, hg _ _ (h.revealed c).2⟩
theorem Joined.Holds.grows {vw} {J : Joined G} (h : J.Holds g T vw) (hg : Grows T U) : J.Holds g U vw :=
  let ⟨h1, h2, p, h3, h4⟩ := h; ⟨h1.grows hg, fun j => hg _ _ (h2 j), p, fun m => hg _ _ (h3 m), h4⟩
theorem Aimed.Holds.grows {X : Aimed G} (h : X.Holds g T) (hg : Grows T U) : X.Holds g U :=
  let ⟨p, ns, h1, h2⟩ := h; ⟨p, ns, fun m => hg _ _ (h1 m), fun j => ⟨hg _ _ (h2 j).1, (h2 j).2.grows hg⟩⟩
/-- A record that has shown more hides less. -/
theorem Hides.of_less {gid} (c : Hides gid σ u' z) (ei : u'.i = u.i) (h : u'.passed < 2 → u.passed < 2) (h' : u'.passed < 4 → u.passed < 4) :
    Hides gid σ u z := by
  rcases z with y | c' | d
  · exact c
  · cases c' <;> first | exact c | exact ⟨c.1, c.2.1.trans ei, c.2.2.1, h c.2.2.2⟩ | exact ⟨c.1, c.2.1.trans ei, c.2.2.1, h' c.2.2.2⟩
  · exact c
theorem covered_put (hs : t.Shape) (hu : t.sessions[h]? = some u) (run : u'.run = u.run) :
    Covered (t.put h u') ω z ↔ (∃ d, z = sealed d) ∨ Hides t.gid (ω u.run) u' z ∨ ∃ v ∈ t.all, v.run ≠ u.run ∧ Hides t.gid (ω v.run) v z := by
  simp only [Covered, St.mem_put_all hs hu, or_and_right, exists_or, exists_eq_left, run, and_assoc]; rfl
theorem covered_self (hs : t.Shape) (hu : t.sessions[h]? = some u) :
    Covered t ω z ↔ (∃ d, z = sealed d) ∨ Hides t.gid (ω u.run) u z ∨ ∃ v ∈ t.all, v.run ≠ u.run ∧ Hides t.gid (ω v.run) v z := by
  rw [← covered_put hs hu rfl, put_self hu]
theorem not_covered_hash (y : Bytes) : ¬ Covered t ω (.inl y) := by
  rintro (⟨d, h⟩ | ⟨k, -, h⟩)
  · cases h
  · exact h
theorem not_covered_view {fd S list sums} : ¬ Covered t ω (cell (.view g fd S list sums)) := by simp [Covered, Hides]
theorem not_covered_file {F} : ¬ Covered t ω (cell (.file g F)) := by simp [Covered, Hides]
theorem not_covered_rank {vw sds j} : ¬ Covered t ω (cell (.rank vw sds j)) := by simp [Covered, Hides]
theorem not_covered_view2 {vw sds es} : ¬ Covered t ω (cell (.view2 vw sds es)) := by simp [Covered, Hides]
theorem not_covered_view3 {vw mu live} : ¬ Covered t ω (cell (.view3 vw mu live)) := by simp [Covered, Hides]
theorem not_covered_order {vw sds j} : ¬ Covered t ω (cell (.order vw sds j)) := by simp [Covered, Hides]

/-! ## Secrets that agree -/
theorem Rec.Same.refl (u : Rec G) (σ : Secret G.ρ) : u.Same σ σ := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem Rec.Same.symm (h : u.Same σ σ') : u.Same σ' σ :=
  ⟨h.1.symm, h.2.1.symm, fun c => (h.2.2.1 c).symm, fun c => (h.2.2.2.1 c).symm, fun c => ⟨(h.2.2.2.2 c).1.symm, (h.2.2.2.2 c).2.symm⟩⟩
theorem Rec.Same.hides {gid} (h : u.Same σ σ') : Hides gid σ u z ↔ Hides gid σ' u z := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  rcases z with y | c | d
  · rfl
  · cases c <;> simp only [Hides, h1, h2]
    · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun s => by rw [h3 s]
    · exact and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun s => by rw [h4 s]
  · rfl
theorem Rec.Same.seeds (h : u.Same σ σ') : u.seed σ = u.seed σ' ∧ u.seed' σ = u.seed' σ' := by
  unfold Rec.seed Rec.seed'
  exact ⟨by split_ifs with c; exacts [h.2.2.1 c, rfl], by split_ifs with c; exacts [h.2.2.2.1 c, rfl]⟩
theorem Rec.Same.fill (h : u.Same σ σ') (h1 : 1 ≤ u.passed) : u.fill σ = u.fill σ' := by
  have : u.made σ = u.made σ' := by simp only [Rec.made, h.2.1, h.seeds.1, h.seeds.2, h.2.2.2.2 h1]
  simp only [Rec.fill, Rec.seen, this]
theorem Rec.Same.own (h : u.Same σ σ') (h1 : 1 ≤ u.passed) (c : Own a g σ T u) : Own a g σ' T u := by
  simpa only [Own, h.seeds.1, h.seeds.2, h.2.2.2.2 h1] using c
theorem Agree.covered (e : Agree t ω ω') : Covered t ω z ↔ Covered t ω' z :=
  or_congr_right (exists_congr fun k => and_congr_right fun hk => (e k hk).hides)
/-- Secrets that differ at one run alone. -/
theorem agree_update {k : ℕ} (h : ∀ v ∈ t.all, v.run = k → v.Same σ (ω k)) : Agree t (update ω k σ) ω := fun v hv => by
  by_cases c : v.run = k
  · rw [c, update_self]; exact h v hv c
  · rw [update_of_ne c]; exact .refl _ _
theorem agree_put (hs : t.Shape) (hu : t.sessions[h]? = some u) (run : u'.run = u.run) (e : t'.all = (t.put h u').all)
    (c : u'.Same σ (ω u.run)) : Agree t' (update ω u.run σ) ω := agree_update fun v hv q => by
  rcases (St.mem_put_all hs hu).1 (e ▸ hv) with rfl | p
  exacts [c, absurd q p.2]

/-! ## One new cell -/
theorem of_update {v : Val D z} {y : Spot G} {o : Val D y} (h : update T z (some v) y = some o) :
    T y = some o ∨ (⟨y, o⟩ : Σ z, Val D z) = ⟨z, v⟩ := by
  by_cases c : y = z
  · subst c; rw [update_self] at h; cases h; exact .inr rfl
  · rw [update_of_ne c] at h; exact .inl h
theorem Clean.update (h : Clean T) {v : Val D z} (hv : ∀ m z' v', mark z v = some m → T z' = some v' → mark z' v' ≠ some m) :
    Clean (update T z (some v)) := by
  intro y y' o o' m e e' c c'
  rcases of_update e with e | e <;> rcases of_update e' with e' | e'
  · exact h y y' o o' m e e' c c'
  · cases e'; exact (hv m y o c' e c).elim
  · cases e; exact (hv m y' o' c e' c').elim
  · exact (congrArg Sigma.fst e).trans (congrArg Sigma.fst e').symm
theorem not_hits {v : Val D z} (h : mark z v = none) : ¬ Hits t T z v := fun ⟨_, e, _⟩ => by rw [h] at e; cases e

/-! ## Guards -/
theorem Guards.update (h : Guards g t T) {v : Val D z} (hv : ∀ u ∈ t.sessions, ∀ m, mark z v = some m → u.watch z ≠ some m) :
    Guards g t (update T z (some v)) := by
  refine ⟨fun u hu c S hS p => (h.opened u hu c S hS p).imp_right (Or.imp_right fun ⟨m, q⟩ => ⟨m, fun x y e => ?_⟩),
    fun u hu c S hS p => (h.revealed u hu c S hS p).imp_right fun ⟨m, q⟩ => ⟨m, fun x y e => ?_⟩⟩ <;> rcases of_update e with e | e
  · exact q x y e
  · cases e; exact hv u hu _ rfl (by simp [Rec.watch, c, show u.S = some S from hS, place_eq_some.2 rfl])
  · exact q x y e
  · cases e; exact hv u hu _ rfl (by simp [Rec.watch, c, show u.S = some S from hS, place_eq_some.2 rfl])
theorem Joins.of_same (h : Joins g t T) (e : ∀ l x, U.low g l x = T.low g l x) : Joins g t U := fun u hu c S hS p => by
  simpa only [e] using h u hu c S hS p
theorem Aims.of_same (h : Aims g t T) (e : ∀ l x, U.high g l x = T.high g l x) : Aims g t U := fun u hu c S hS p => by
  simpa only [e] using h u hu c S hS p
/-- A record gives way to one on the same first view. -/
theorem Joins.put (k : Joins g t T) (hs : t.Shape) (hu : t.sessions[h]? = some u) (e : t'.sessions = (t.put h u').sessions)
    (ej : ∀ vw, (t.joined vw).isSome → (t'.joined vw).isSome) (ei : u'.i = u.i) (e2 : 2 ≤ u'.passed → 2 ≤ u.passed)
    (es : u'.S = u.S ∧ u'.list = u.list ∧ u'.vw = u.vw) (e0 : u.passed = 2 → u.stage = 0 → u'.passed = 2 ∧ u'.stage = 0) : Joins g t' T := by
  have m := List.mem_of_getElem? hu
  have A : ∀ v ∈ t'.sessions, ∃ w ∈ t.sessions, w.i = v.i ∧ (2 ≤ v.passed → 2 ≤ w.passed) ∧ w.S = v.S ∧ w.list = v.list ∧ w.vw = v.vw := fun v hv => by
    rcases (St.mem_put hs hu).1 (e ▸ hv) with rfl | c
    exacts [⟨u, m, ei.symm, e2, es.1.symm, es.2.1.symm, es.2.2.symm⟩, ⟨v, c.1, rfl, id, rfl, rfl, rfl⟩]
  intro v hv c S hS p
  obtain ⟨w, hw, -, w2, w3, w4, w5⟩ := A v hv
  rw [← w5, ← w4]
  refine (k w hw (w2 c) S (w3 ▸ hS) fun l hl => ?_).imp (ej _) (Or.imp_left fun ⟨y, hy, y1, y2, y3⟩ => ?_)
  · obtain ⟨x, hx, x1, x2, x3⟩ := p l hl
    obtain ⟨y, hy, y1, y2, -, -, y5⟩ := A x hx
    exact ⟨y, hy, y1.trans x1, y2 x2, y5.trans (x3.trans w5.symm)⟩
  · by_cases q : y.run = u.run
    · cases hs.eq (St.mem_all hy) (St.mem_all m) q
      exact ⟨u', e ▸ (St.mem_put hs hu).2 (.inl rfl), es.2.2.trans y1, e0 y2 y3⟩
    · exact ⟨y, e ▸ (St.mem_put hs hu).2 (.inr ⟨hy, q⟩), y1, y2, y3⟩
/-- A record gives way to one on the same last view. -/
theorem Aims.put (k : Aims g t T) (hs : t.Shape) (hu : t.sessions[h]? = some u) (e : t'.sessions = (t.put h u').sessions)
    (ea : ∀ vw, (t.aims vw).isSome → (t'.aims vw).isSome) (ei : u'.i = u.i)
    (es : 4 ≤ u'.passed → 4 ≤ u.passed ∧ u'.S = u.S ∧ u'.list = u.list ∧ u'.last = u.last) : Aims g t' T := by
  have A : ∀ v ∈ t'.sessions, 4 ≤ v.passed → ∃ w ∈ t.sessions, w.i = v.i ∧ 4 ≤ w.passed ∧ w.S = v.S ∧ w.list = v.list ∧ w.last = v.last := fun v hv c => by
    rcases (St.mem_put hs hu).1 (e ▸ hv) with rfl | p
    exacts [⟨u, List.mem_of_getElem? hu, ei.symm, (es c).1, (es c).2.1.symm, (es c).2.2.1.symm, (es c).2.2.2.symm⟩, ⟨v, p.1, rfl, c, rfl, rfl, rfl⟩]
  intro v hv c S hS p
  obtain ⟨w, hw, -, w2, w3, w4, w5⟩ := A v hv c
  rw [← w5, ← w4]
  refine (k w hw w2 S (w3 ▸ hS) fun l hl => ?_).imp_left (ea _)
  obtain ⟨x, hx, x1, x2, x3⟩ := p l hl
  obtain ⟨y, hy, y1, y2, -, -, y5⟩ := A x hx x2
  exact ⟨y, hy, y1.trans x1, y2, y5.trans (x3.trans w5.symm)⟩

/-! ## Tags and masks -/
/-- The cell holds no tag and no mask. -/
def Plain (z : Spot G) : Prop := ∀ d, z = sealed d → ∃ i lb, d = .own i lb
theorem plain_cell (c : Cell G) : Plain (cell c) := nofun
theorem plain_hash (y : Bytes) : Plain (G := G) (.inl y) := nofun
theorem plain_own (i : Party G) (lb : Dig) : Plain (sealed (.own i lb)) := fun _ e => by cases e; exact ⟨_, _, rfl⟩
theorem Seals.of_same (h : Seals t T) (e : ∀ z, ¬ Plain z → U z = T z) : Seals t U := by
  have e1 (vw i l) : U (sealed (.tag vw i l)) = T (sealed (.tag vw i l)) := e _ fun c => nomatch c _ rfl
  have e2 (vw j ct c i l) : U (sealed (.mask vw j ct c i l)) = T (sealed (.mask vw j ct c i l)) := e _ fun c => nomatch c _ rfl
  exact ⟨fun vw i l => (e1 ..).trans (h.tags vw i l), fun vw j ct c i l q => h.unread vw j ct c i l (e2 .. ▸ q),
    fun vw X hX j x hx => by simpa only [Masks, Table.mask, pairMask, e2] using h.masks vw X hX j x hx⟩
theorem Seals.frame (h : Seals t T) (e : t'.aims = t.aims ∧ t'.tags = t.tags ∧ t'.done = t.done ∧ t'.owed = t.owed ∧ t'.given = t.given) :
    Seals t' T := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  exact ⟨e2 ▸ h.tags, e3 ▸ h.unread, fun vw X hX j x hx => by simpa only [Masks, e3, e4, e5] using h.masks vw X (e1 ▸ hX) j x hx⟩
end RimeCapped.Levers.Any.Middle
