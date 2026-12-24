import Glaze.Finer.Game.Proof.Generated.WireSealsSaneSteps
-- A copy of `Glaze.Game.Proof.Generated.WireSealsSaneRuns` for cells of 11 bits and more signers.
/-! # The desk keeps its invariant -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Keeping
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Plant.Order WireService
variable {Γ : Setting} {π : Suite Γ.ρ} {R₀ : ℕ} (C : Finset (Party Γ.ρ)) {test : Pair → Prop} (n : Numbers) (Qr k : ℕ) (z : Stock π R₀)
  (i : Party Γ.ρ) (run : ℕ)

/-- The run sent a first message, and its view holds it. -/
def Owned (d : Desk π test) (r : Run Γ.ρ) : Prop := ∃ b s, d.first (i, run) = some (b, s) ∧ (r.trail = [] → r.own = b ∧ r.ident = none) ∧
  (r.trail ≠ [] → r.trail.step 1 i = b ∧ ∀ l, .inl ([], r.trail.step 1 l) ∈ d.board.signed l)
def Local (d : Desk π test) : Prop :=
  d.view (i, run) = (d.runOf i run).map (fun r => (r.trail, r.ident)) ∧ ∀ r ∈ d.runOf i run, r.dealt = false ∧ Owned i run d r
/-- The invariant within a step of the run. -/
structure Mid (d : Desk π test) : Prop where
  rest : ∀ j ∉ C, ∀ run', (j, run') ≠ (i, run) → Local j run' d
  here : ∀ r ∈ d.runOf i run, Owned i run d r ∧ (r.dealt = true → r.trail ≠ [])
  firsts : ∀ l ∉ C, ∀ b, .inl ([], b) ∈ d.board.signed l → ∃ run s, d.first (l, run) = some (b, s)
  live : ∀ x ∈ d.register.live, d.board.Certified x
  loaded : ∀ j ∉ C, ∀ x, (d.game.state j).2 x ≠ none → x ∈ d.register.live
variable {C z i run}
theorem Owned.mono {d d' : Desk π test} {r} (h : Owned i run d r) (f : d'.first (i, run) = d.first (i, run))
    (s : ∀ l, d.board.signed l ⊆ d'.board.signed l) : Owned i run d' r :=
  let ⟨b, c, e, p, q⟩ := h; ⟨b, c, f.trans e, p, fun t => ⟨(q t).1, fun l => s l ((q t).2 l)⟩⟩
theorem Local.mono {d d' : Desk π test} (h : Local i run d) (v : d'.view (i, run) = d.view (i, run)) (r : d'.runOf i run = d.runOf i run)
    (f : d'.first (i, run) = d.first (i, run)) (s : ∀ l, d.board.signed l ⊆ d'.board.signed l) : Local i run d' :=
  ⟨by rw [v, r]; exact h.1, fun x hx => ⟨(h.2 x (r ▸ hx)).1, (h.2 x (r ▸ hx)).2.mono f s⟩⟩
theorem local_of {d : Desk π test} (h : Sane C z d) (hi : i ∉ C) (run) : Local i run d :=
  ⟨h.view i hi run, fun r hr => ⟨h.idle i hi run r hr, h.own i hi run r hr⟩⟩
theorem mid_of {d : Desk π test} (h : Sane C z d) (hi : i ∉ C) (run) : Mid C i run d :=
  ⟨fun _ hj run' _ => local_of h hj run', fun r hr => ⟨h.own i hi run r hr, by simp [h.idle i hi run r hr]⟩, h.firsts, h.live, h.loaded⟩
/-- Changes that leave runs, views, first messages and honest signatures as they are. -/
theorem Mid.congr {d d' : Desk π test} (h : Mid C i run d) (v : d'.view = d.view) (g : d'.game.state = d.game.state) (f : d'.first = d.first)
    (s : ∀ l, d.board.signed l ⊆ d'.board.signed l) (s' : ∀ l ∉ C, d'.board.signed l = d.board.signed l) (l : d'.register.live = d.register.live) : Mid C i run d' := by
  have r (j run') : d'.runOf j run' = d.runOf j run' := by rw [Desk.runOf, g]; rfl
  exact ⟨fun j hj run' e => (h.rest j hj run' e).mono (by rw [v]) (r ..) (by rw [f]) s, fun x hx => ⟨(h.here x (r .. ▸ hx)).1.mono (by rw [f]) s, (h.here x (r .. ▸ hx)).2⟩,
    fun j hj b a => f ▸ h.firsts j hj b (s' j hj ▸ a), fun x a j => s j (h.live x (l ▸ a) j), fun j hj x a => l ▸ h.loaded j hj x (g ▸ a)⟩
theorem enter_sub (d : Desk π test) (a l) : d.board.signed l ⊆ (d.enter C a).board.signed l := by
  show _ ⊆ if l ∈ C then insert (a l) (d.board.signed l) else d.board.signed l
  split_ifs; exacts [Set.subset_insert .., .rfl]
theorem enter_honest (d : Desk π test) (a) {l} (h : l ∉ C) : (d.enter C a).board.signed l = d.board.signed l := if_neg h
theorem signedAfter_sub (S : Party Γ.ρ → Set (Item Γ.ρ)) (y l) : S l ⊆ signedAfter i S y l := by
  cases y <;> try exact .rfl
  by_cases e : l = i
  · subst e; simp only [signedAfter, update_self]; exact Set.subset_insert ..
  · simp only [signedAfter, update_of_ne e]; exact .rfl
theorem mem_signedAfter {S : Party Γ.ρ → Set (Item Γ.ρ)} {y l a} (h : a ∈ signedAfter i S y l) : a ∈ S l ∨ l = i ∧ y = .signed a := by
  cases y <;> try exact .inl h
  by_cases e : l = i
  · subst e; simp only [signedAfter, update_self] at h; exact h.symm.imp_right fun h => ⟨rfl, by rw [h]⟩
  · simp only [signedAfter, update_of_ne e] at h; exact .inl h
theorem step_one {t : Trail Γ.ρ} (h : t ≠ []) (es) : Trail.step (t ++ [es]) 1 = Trail.step t 1 := by
  cases t; exacts [absurd rfl h, rfl]

/-- After an inner step, given the new public state of the run and the new first messages. -/
theorem Mid.after {d d' : Desk π test} {x} {r : Stepped Γ test} (h : Mid C i run d) (did : Did i run x (d.game.state i) d.board.signed r d'.board.signed)
    (state : d'.game.state = update d.game.state i r.2) (v : ∀ y ≠ (i, run), d'.view y = d.view y) (f : ∀ y, d.first y ≠ none ∨ y ≠ (i, run) → d'.first y = d.first y)
    (live : ∀ a, a ∈ d'.register.live ↔ a ∈ d.register.live ∨ r.1.1 = .loaded a) (cert : ∀ a, r.1.1 = .loaded a → d.board.Certified a)
    (new : ∀ b, r.1.1 = .signed (.inl ([], b)) → ∃ s, d'.first (i, run) = some (b, s))
    (here : ∀ y ∈ (r.2.1 run).1, Owned i run d' y ∧ (y.dealt = true → y.trail ≠ [])) : Mid C i run d' := by
  have s (l) : d.board.signed l ⊆ d'.board.signed l := did.signed ▸ signedAfter_sub _ _ l
  refine ⟨fun j hj run' e => (h.rest j hj run' e).mono (v _ e) ?_ (f _ (.inr e)) s, fun y hy => here y ?_, fun l hl b a => ?_,
    fun x a l => s l (((live x).1 a).elim (h.live x) (cert x) l), fun j hj x a => (live x).2 ?_⟩
  · rw [Desk.runOf, state]
    by_cases q : j = i
    · subst q; rw [update_self, did.others run' fun q => e (by rw [q])]; rfl
    · rw [update_of_ne q]; rfl
  · simpa only [Desk.runOf, state, update_self] using hy
  · rcases mem_signedAfter (did.signed ▸ a) with a | ⟨rfl, a⟩
    · obtain ⟨run', c, e⟩ := h.firsts l hl b a
      exact ⟨run', c, (f _ (.inl (by simp [e]))).trans e⟩
    · exact ⟨run, new b a⟩
  · rw [state] at a
    by_cases q : j = i
    · subst q; rw [update_self] at a; exact (did.loaded x a).imp_left (h.loaded j hj x)
    · rw [update_of_ne q] at a; exact .inl (h.loaded j hj x a)
/-- What the input needs of the run. -/
def Fit (i : Party Γ.ρ) (run : ℕ) (d : Desk π test) (t : Trail Γ.ρ) : Command (types₅ Γ) ⊕ In₅ Γ → Prop
  | .inl (.keygen ..) => False
  | .inr (.seal _) | .inr .last => True
  | .inr (.next es) => ∀ r ∈ d.runOf i run, r.trail ≠ [] ∧ (r.trail.length = 6 → t = r.trail ++ [es])
  | _ => Local i run d
/-- All runs are in order. -/
def Whole (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (run : ℕ) (d : Desk π test) : Prop := Mid C i run d ∧ Local i run d
theorem Mid.acted {d d' : Desk π test} {x t o r} (h : Mid C i run d) (fit : Fit i run d t x) (a : Acted i run x t d o d' r) : Whole C i run d' := by
  have s (l) : d.board.signed l ⊆ d'.board.signed l := a.did.signed ▸ signedAfter_sub _ _ l
  have f := a.calm.first
  have now : d'.runOf i run = (r.2.1 run).1 := by rw [Desk.runOf, a.state, update_self]
  suffices g : (∀ x, r.1.1 = .loaded x → d.board.Certified x) ∧ (∀ b, r.1.1 ≠ .signed (.inl ([], b))) ∧
      viewAfter x t (d.view (i, run)) r.1.1 = (r.2.1 run).1.map (fun r => (r.trail, r.ident)) ∧ ∀ y ∈ (r.2.1 run).1, y.dealt = false ∧ Owned i run d y by
    have own (y) (hy : y ∈ (r.2.1 run).1) : Owned i run d' y := (g.2.2.2 y hy).2.mono (by rw [f]) s
    exact ⟨h.after a.did a.state (fun y e => by rw [a.view, update_of_ne e]) (fun _ _ => by rw [f]) a.live g.1 (fun b e => absurd e (g.2.1 b))
      fun y hy => ⟨own y hy, by simp [(g.2.2.2 y hy).1]⟩, by rw [a.view, update_self, now, g.2.2.1], fun y hy => ⟨(g.2.2.2 y (now ▸ hy)).1, own y (now ▸ hy)⟩⟩
  have turn := a.did.turn
  have hold := h.here
  rw [Desk.runOf] at hold
  generalize r.1.1 = y at turn ⊢
  generalize (r.2.1 run).1 = new at turn ⊢
  have same (l : Local i run d) (q : viewAfter x t (d.view (i, run)) .quiet = d.view (i, run))
      (e : new = d.runOf i run ∧ (y = .quiet ∨ ∃ o, y = .inner o)) : (∀ x, y = .loaded x → d.board.Certified x) ∧ (∀ b, y ≠ .signed (.inl ([], b))) ∧
      viewAfter x t (d.view (i, run)) y = new.map (fun r => (r.trail, r.ident)) ∧ ∀ y ∈ new, y.dealt = false ∧ Owned i run d y := by
    obtain ⟨rfl, rfl | ⟨_, rfl⟩⟩ := e
    · exact ⟨nofun, nofun, q.trans l.1, l.2⟩
    · exact ⟨nofun, nofun, l.1, l.2⟩
  rcases x with (_ | _ | _ | _ | _) | (es | tag | _ | _)
  · exact fit.elim
  iterate 4 exact same fit rfl turn
  · obtain ⟨rfl, rfl⟩ | ⟨r₀, hr, -, -, -, ⟨e, -⟩ | ⟨ne, ⟨a', r'⟩, ⟨tr, dl, post⟩, rfl, rfl⟩⟩ := turn
    · exact ⟨nofun, nofun, rfl, nofun⟩
    · exact absurd e (fit r₀ hr).1
    · obtain ⟨b, c, e, -, q⟩ := (hold r₀ hr).1
      dsimp only at tr dl post
      have own : ∀ y ∈ some r', y.dealt = false ∧ Owned i run d y := fun y hy => by
        cases hy; exact ⟨dl, b, c, e, by simp [tr], fun _ => by rw [tr, step_one ne]; exact q ne⟩
      obtain ⟨rfl, id, l⟩ | ⟨x, rfl, id, l⟩ := post
      · exact ⟨nofun, fun b e => by simp at e, by simp [viewAfter, tr, id], own⟩
      · exact ⟨nofun, nofun, by simp [viewAfter, tr, id, (fit r₀ hr).2 (by simpa using l)], own⟩
  · obtain ⟨rfl, rfl⟩ | ⟨r₀, hr, dl, rfl, rfl⟩ := turn
    · exact ⟨nofun, nofun, rfl, nofun⟩
    · obtain ⟨⟨b, c, e, -, q⟩, ne⟩ := hold r₀ hr
      exact ⟨nofun, fun b e => ne dl (by simp at e; exact e.1), rfl, fun y hy => by cases hy; exact ⟨rfl, b, c, e, fun t => absurd t (ne dl), q⟩⟩
  · obtain ⟨rfl, rfl | ⟨x, -, rfl, c⟩⟩ := turn
    · exact ⟨nofun, nofun, rfl, nofun⟩
    · exact ⟨fun _ e => by cases e; exact c, nofun, rfl, nofun⟩
  · exact same fit rfl turn
theorem Mid.acting {d : Desk π test} {x t} (h : Mid C i run d) (fit : Fit i run d t x) : Leaves (fun r => Whole C i run r.2) (acting C n Qr 0 z i run x t d) :=
  lv_mono (acting_zero C n Qr z i run x t d) fun _ ⟨_, a⟩ => h.acted fit a
/-- The first part of step 2. -/
theorem Mid.dealt {d d' : Desk π test} {es o} (h : Mid C i run d) (t : ∀ r ∈ d.runOf i run, r.trail = []) (a : Ran i run (.inr (.next es)) d o d') : Mid C i run d' := by
  obtain ⟨⟨g, o, rfl, -⟩, r, -, did, state, -⟩ := a
  have s (l) : d.board.signed l ⊆ _ := did.signed ▸ signedAfter_sub _ _ l
  have q : r.1.1 = .quiet ∧ ∀ y ∈ (r.2.1 run).1, Owned i run d y ∧ (y.dealt = true → y.trail ≠ []) := by
    obtain ⟨e, n⟩ | ⟨r₀, hr, sg, own, -, ⟨tr, e, n⟩ | ⟨ne, -⟩⟩ := did.turn
    · exact ⟨e, by simp [n]⟩
    · obtain ⟨b, c, f, p, -⟩ := (h.here r₀ hr).1
      refine ⟨e, fun y hy => ?_⟩
      rw [n] at hy; cases hy
      exact ⟨⟨b, c, f, nofun, fun _ => ⟨own.trans (p tr).1, fun l => tr ▸ sg l⟩⟩, fun _ => nofun⟩
    · exact absurd (t r₀ hr) ne
  exact h.after did state (fun _ _ => rfl) (fun _ _ => rfl) (by simp [q.1]) (by simp [q.1]) (by simp [q.1]) fun y hy => ⟨(q.2 y hy).1.mono rfl s, (q.2 y hy).2⟩
theorem Mid.dealing {d : Desk π test} {es} (h : Mid C i run d) (t : ∀ r ∈ d.runOf i run, r.trail = []) :
    Leaves (fun r => Whole C i run r.2) (dealing C n Qr 0 z i run es d) :=
  lv_bind (play_zero C n Qr z i run _ d) fun _ a => lv_seq _ fun _ => lv_seq _ fun _ =>
    Mid.acting n Qr ((h.dealt t a).congr rfl rfl rfl (fun _ => .rfl) (fun _ _ => rfl) rfl) trivial
theorem Mid.reading {d : Desk π test} {t es} (h : Mid C i run d) (e : ∀ r ∈ d.runOf i run, r.trail.length = 1) :
    Leaves (fun r => Whole C i run r.2) (reading C n Qr 0 z i run t es d) :=
  lv_seq _ fun _ => lv_seq _ fun _ => Mid.acting n Qr (h.congr rfl rfl rfl (fun _ => .rfl) (fun _ _ => rfl) rfl) fun r hr =>
    ⟨fun q => by simpa [q] using e r hr, fun q => by have := e r hr; omega⟩

end Glaze.Game.Generated.Seal.Keeping
