import ExactSeeds.Shares.Proof.Facts
/-! A step in which no party sends and no run begins or moves on keeps the order of acts. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Outer
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof (hintOf HasSent Has Keeps Reach Going Passed Extends honest_online)
variable {X : Setup} {p p' : X.Pub} {u v : X.G.Sight} {j : X.G.H}

theorem keeps_refl (st : X.St) : Keeps st st :=
  ⟨fun h => ⟨_, h, rfl, id, id, id⟩, id, fun h => ⟨_, h, .refl _⟩, id, id, id, id, id, id⟩
/-- The runs of a party stay or close, in public memory and in the ideal engine alike. -/
structure Shuts (l l' : List (Option (Bool × X.G.Sight))) (k k' : List (Protocol.Run X.Γ.N)) : Prop where
  left : l'.length = l.length
  right : k'.length = k.length
  each : ∀ n : ℕ, (l'[n]? = l[n]? ∧ k'[n]? = k[n]?) ∨ (l'[n]? = some none ∧ ∃ z, k[n]? = some z ∧ k'[n]? = some { z with live := false })
theorem Shuts.refl (l : List (Option (Bool × X.G.Sight))) (k) : Shuts l l k k := ⟨rfl, rfl, fun _ => .inl ⟨rfl, rfl⟩⟩
theorem Shuts.back {l l' : List (Option (Bool × X.G.Sight))} {k k' x'} (h : Shuts l l' k k') (m : x' ∈ k') :
    ∃ x ∈ k, x.req = x'.req ∧ x.sent = x'.sent ∧ x.view = x'.view := by
  obtain ⟨n, e⟩ := List.getElem?_of_mem m
  rcases h.each n with ⟨-, b⟩ | ⟨-, z, a, b⟩
  · exact ⟨x', List.mem_of_getElem? (b ▸ e), rfl, rfl, rfl⟩
  · rw [e] at b; cases b; exact ⟨z, List.mem_of_getElem? a, rfl, rfl, rfl⟩

/-- No party sends, the table and the digests grow without a clash, and runs stay or close. -/
structure Calm (p p' : X.Pub) : Prop where
  said : p'.said = p.said
  maced : p'.maced = p.maced
  table : ∀ z y, p.T z = some y → p'.T z = some y
  digest : ∀ b g, p.m.digest b = some g → p'.m.digest b = some g
  reqs : ∀ b, p.m.digest b ≠ none → p'.m.reqs[b]? = p.m.reqs[b]?
  tidy : X.Tidy p'.m p'.T
  keeps : Keeps p.st p'.st
  runs : ∀ i, Shuts (p.m.runs i) (p'.m.runs i) (p.st.party i).runs (p'.st.party i).runs
  tokens : ∀ i, ∀ t ∈ (p'.st.party i).tokens, t ∈ (p.st.party i).tokens

namespace Calm
variable (c : Calm p p')
include c
theorem leads (h : p.Leads u) : p'.Leads u := Leads.mono h c.table c.digest c.reqs
theorem steps (h : X.Steps p.T u v) : X.Steps p'.T u v := let ⟨e, y, a, b, d⟩ := h; ⟨e, y, a, c.table _ _ b, d⟩
theorem path (h : ReflTransGen (X.Steps p.T) u v) : ReflTransGen (X.Steps p'.T) u v := ReflTransGen.mono (fun _ _ => c.steps) _ _ h
theorem has {r} (h : Has p'.st j r) : Has p.st j r :=
  let ⟨_, m, e⟩ := h; let ⟨x, a, b, _⟩ := (c.runs j).back m; ⟨x, a, b.trans e⟩
theorem hasSent {r w} (h : HasSent X.Γ p'.st j r w) : HasSent X.Γ p.st j r w :=
  let ⟨_, m, e⟩ := h; let ⟨x, a, b, d, f⟩ := (c.runs j).back m; ⟨x, a, b.trans e.1, d.trans e.2.1, f ▸ e.2.2⟩
theorem whole (h : p.Whole u) : p'.Whole u := ⟨c.leads h.1, h.2.1, c.said ▸ h.2.2⟩
theorem done {a y} (h : p.Done u a y) : p'.Done u a y := ⟨c.leads h.1, h.2.1, c.said ▸ h.2.2⟩
variable {pend : X.Pend} (o : Order p pend)
include o
/-- A new path bears no digest on which a party has sent. -/
theorem old (h : p'.Leads u) (s : p.said u.g j) : p.Leads u := by
  obtain ⟨u', l, e, -⟩ := o.said _ _ s
  rwa [← Leads.unique c.tidy (c.leads l) h e]
theorem whole_old (h : p'.Whole u) : p.Whole u := by
  obtain ⟨j, a, b⟩ := honest_online X.fits.profile X.corrupt_le h.2.1
  have s := h.2.2; rw [c.said] at s
  exact ⟨c.old o h.1 (s j (mem_sdiff.2 ⟨a, b⟩)), h.2.1, s⟩
theorem done_old {a y} (h : p'.Done u a y) : p.Done u a y := by
  obtain ⟨l, q, ⟨j, s⟩, t⟩ := h
  rw [c.said] at s t
  exact ⟨c.old o l s, q, ⟨j, s⟩, t⟩
theorem newest (h : p.Newest j u) : p'.Newest j u := fun u' l s e => by
  rw [c.said] at s; exact c.path (h u' (c.old o l s) s e)
omit o in
theorem came (l : p.Leads u) (h : p.Came j u) : p'.Came j u := fun u' l' s => by
  rcases Leads.back l with r | ⟨w, a, b⟩
  · have := follows_round s.follows; omega
  · obtain rfl := Leads.parent c.tidy (c.leads a) l' (c.steps b) s
    exact ⟨c.said ▸ (h w a b).1, fun k => c.whole ((h w a b).2 k)⟩
end Calm

theorem Calm.order (c : Calm p p') (o : Order p none) (reach : Reach X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf p'.st)
    (reqs : p'.m.reqs = p'.st.batches.map (·.req)) (going : ∀ b, p'.m.digest b ≠ none ↔ Going p'.st b)
    (passed : ∀ b, p'.m.passed b ↔ Passed p'.st b)
    (known : p'.m.known = none → (∀ g, p'.m.offers g = none) ∧ ∀ b, ¬ Going p'.st b) : Order p' none where
  reach := reach
  reqs := reqs
  going := going
  passed := passed
  known := known
  tidy := c.tidy
  length i := by rw [(c.runs i).left, (c.runs i).right, o.length]
  corrupt i h := List.eq_nil_of_length_eq_zero (by rw [(c.runs i).left, o.corrupt i h]; rfl)
  named j r h := by
    obtain ⟨n, t⟩ := o.named j r (c.has h)
    obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.1 t
    exact ⟨n.mono c.digest c.reqs, by rw [n.naming c.digest, c.table _ _ e]; simp⟩
  shut i n h := by
    rcases (c.runs i).each n with ⟨a, b⟩ | ⟨-, z, -, b⟩
    · rw [b]; exact o.shut i n (a ▸ h)
    · exact ⟨_, b, rfl⟩
  waits i n u h k := by
    rcases (c.runs i).each n with ⟨a, b⟩ | ⟨a, -⟩
    · obtain ⟨x, l, r, s⟩ := o.waits i n u (a ▸ h) k
      exact ⟨b ▸ x, c.leads l, r, fun u' l' e s' => by rw [c.said] at s'; exact s u' (c.old o l' s') e s'⟩
    · rw [h] at a; cases a
  runs i n u h k := by
    rcases (c.runs i).each n with ⟨a, b⟩ | ⟨a, -⟩
    · obtain ⟨x, l, r, s, w⟩ := o.runs i n u (a ▸ h) k
      exact ⟨b ▸ x, c.leads l, r, c.said ▸ s, c.newest o w⟩
    · rw [h] at a; cases a
  pend _ _ _ h := by cases h
  said g j s := by
    rw [c.said] at s
    obtain ⟨u, l, e, a, ⟨x, m, b⟩, d, f⟩ := o.said g j s
    obtain ⟨x', m', k⟩ := c.keeps.mem_runs m
    exact ⟨u, c.leads l, e, a, ⟨x', m', k.1.trans b.1, k.2.1 b.2.1, b.2.2.trans k.2.2.1⟩, d, c.came l f⟩
  line j u u' l l' s s' e := by
    rw [c.said] at s s'
    exact (o.line j u u' (c.old o l s) (c.old o l' s') s s' e).imp c.path c.path
  maced g j := by
    rw [c.maced, o.maced]
    refine exists_congr fun r => ⟨fun ⟨h, t, k⟩ => ⟨h.mono c.keeps, ?_, k⟩, fun ⟨h, t, k⟩ => ⟨c.has h, ?_, k⟩⟩
    · rw [(o.named j r h).1.naming c.digest]; exact c.table _ _ t
    · obtain ⟨n, t'⟩ := o.named j r (c.has h)
      obtain ⟨g', e⟩ := Option.ne_none_iff_exists'.1 t'
      rw [n.naming c.digest, c.table _ _ e] at t
      exact t ▸ e
  tokens j y h := let ⟨r, e, s⟩ := o.tokens j y (c.tokens j y h); ⟨r, e, c.keeps.started s⟩
end ExactSeeds.Shares.Proof.Outer
