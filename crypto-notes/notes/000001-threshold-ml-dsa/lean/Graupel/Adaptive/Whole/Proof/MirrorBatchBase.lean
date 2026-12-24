import Graupel.Adaptive.Whole.Proof.MirrorFrame
/-! # Steps that touch no attempt -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows)
variable {E : Evaluator}

/-- The run is no signing run. -/
def Plain : Run E → Prop | .opened .. | .told .. => False | _ => True
theorem put_self (s : State E) (r X) : (s.put r X).run r = X := update_self ..
theorem put_ne (s : State E) {r r'} (X) (h : r' ≠ r) : (s.put r X).run r' = s.run r' := update_of_ne h ..
theorem store_self (s : State E) (d Y) : (s.store d Y).batch d = some Y := update_self ..
theorem store_ne (s : State E) {d d'} (Y) (h : d' ≠ d) : (s.store d Y).batch d' = s.batch d' := update_of_ne h ..
theorem input_start {p : Secrets} {x₀ t} (h : input p x₀ = some (.start t)) : x₀ = .inl (.other (.inl t)) := by
  unfold Graupel.input at h; split at h <;> first | (split_ifs at h <;> cases h) | cases h
  · rfl
  · rename_i a _; exact (a _ rfl).elim
namespace World
variable {G : World E} {l l' : List (HashInput E)} {w w' : G.Log'} {m m' : Memory E}
theorem fill_put (j : Party) (s : State E) (r X) : (G.fill j s).put r (G.fillRun j X) = G.fill j (s.put r X) := by
  simp only [fill, State.put]
  exact congrArg (State.mk _ · _) (funext fun r' => (apply_update (fun _ => G.fillRun j) ..).symm)
theorem fill_store (j : Party) (s : State E) (d Y) : (G.fill j s).store d (G.fillBatch j d Y) = G.fill j (s.store d Y) := by
  simp only [fill, State.store]
  exact congrArg (State.mk _ _) (funext fun d' => (apply_update (fun d => Option.map (G.fillBatch j d)) s.batch d (some Y) d').symm)
theorem fill_run (j : Party) (s : State E) (r) : (G.fill j s).run r = G.fillRun j (s.run r) := rfl
theorem fill_batch (j : Party) (s : State E) (d) : (G.fill j s).batch d = (s.batch d).map (G.fillBatch j d) := rfl
theorem fill_sec (j : Party) (s : State E) : (G.fill j s).secrets = G.sec j := rfl
/-- The link after a step that leaves run with no signing state. -/
theorem Link.change {j s s' fx fx' run} (h : G.Link w l m j s fx) (sw : w.events ⊆ w'.events) (sl : l ⊆ l') (g : Grows m m')
    (runs : ∀ r ≠ run, s'.run r = s.run r) (plain : Plain (s'.run run))
    (slots : ∀ r ≠ run, ∀ z ∈ runString (s.run r), m'.slot j z = m.slot j z ∧ z ∉ runString (s'.run run))
    (coin : ∀ t z tid o c, s'.run run = .coinCommitted t z tid o c → tid = G.P.tid t ∧ ∃ no, m'.slot j z = some ⟨t, no, c, none, none⟩)
    (listed : ∀ t z tid o L, s'.run run = .coinOpened t z tid o L → tid = G.P.tid t ∧ On (· ∈ t.signers) L ∧
      ∃ no c, m'.slot j z = some ⟨t, no, c, some L, none⟩)
    (kept : ∀ B, (m.bound j B).isSome → m'.tries j B = m.tries j B ∧ fx' (B.rid G.P) = fx (B.rid G.P))
    (bound : ∀ B, (m'.bound j B).isSome → s'.batch (B.rid G.P) ≠ none)
    (committed : ∀ rid t kept, s'.batch rid = some (.committed t kept) → s.batch rid = some (.committed t kept) ∨
      ∃ B ∈ fx' rid, ∃ z ∈ m'.bound j B, rid = B.rid G.P ∧ t = B.t ∧
        ∀ a, kept a = (m'.tries j B a).fixed.map (fun f => (⟨z, f.1, 0, 0⟩, f.2)) ∧ (m'.tries j B a).asked = none)
    (ready : ∀ rid t view x kept, s'.batch rid = some (.ready t view x kept) → s.batch rid = some (.ready t view x kept) ∨
      ∃ B ∈ fx' rid, ∃ z ∈ m'.bound j B, rid = B.rid G.P ∧ t = B.t ∧
        view = G.F.hash (.bodies rid x) ∧ .bodies rid x ∈ l' ∧ ∀ a, ∀ k ∈ kept a, ∃ f ∈ (m'.tries j B a).fixed, k = ⟨z, f.1, 0, 0⟩ ∧
          (m'.tries j B a).asked = none ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 j = some f.2) : G.Link w' l' m' j s' fx' := by
  have other {r X} (e : s'.run r = X) (n : ¬ Plain X) : s.run r = X := by
    by_cases c : r = run
    · subst c; exact (n (e ▸ plain)).elim
    · exact (runs r c).symm.trans e
  have use {r d a} (u : Uses (s'.run r) d a) : Uses (s.run r) d a := by
    rw [other rfl fun p => by revert u p; cases s'.run r <;> simp [Uses, Plain]]; exact u
  refine ⟨fun r t z tid o c e => ?_, fun r t z tid o L e => ?_, fun r r' z u u' => ?_, bound, fun rid t k e => ?_,
    fun rid t view x k e => ?_, fun r t rid view μ x k e => ?_, fun r t rid view live e => ?_, fun r r' d a u u' => h.uses r r' d a (use u) (use u')⟩
  · by_cases q : r = run
    · subst q; exact coin _ _ _ _ _ e
    · rw [runs r q] at e; rw [(slots r q z (by rw [e]; rfl)).1]; exact h.coin _ _ _ _ _ _ e
  · by_cases q : r = run
    · subst q; exact listed _ _ _ _ _ e
    · rw [runs r q] at e; rw [(slots r q z (by rw [e]; rfl)).1]; exact h.listed _ _ _ _ _ _ e
  · by_cases q : r = run <;> by_cases q' : r' = run
    · exact q.trans q'.symm
    · subst q; rw [runs r' q'] at u'; exact ((slots r' q' z u').2 u).elim
    · subst q'; rw [runs r q] at u; exact ((slots r q z u).2 u').elim
    · rw [runs r q] at u; rw [runs r' q'] at u'; exact h.strings r r' z u u'
  · refine (committed rid t k e).elim (fun e => ?_) id
    obtain ⟨B, u, z, v, rfl, e2, e3⟩ := h.committed rid t k e
    obtain ⟨a, b⟩ := kept B (Option.isSome_of_mem v)
    exact ⟨B, b ▸ u, z, g.bound _ _ _ v, rfl, e2, a ▸ e3⟩
  · refine (ready rid t view x k e).elim (fun e => ?_) id
    obtain ⟨B, u, z, v, rfl, e2, e3, e4, e5⟩ := h.ready rid t view x k e
    obtain ⟨a, b⟩ := kept B (Option.isSome_of_mem v)
    exact ⟨B, b ▸ u, z, g.bound _ _ _ v, rfl, e2, e3, sl e4, a ▸ e5⟩
  · obtain ⟨W, msg, u, z, v, rfl, e2, e3, e4, e5, e6, e7⟩ := h.opened r t rid view μ x k (other e id)
    obtain ⟨a, b⟩ := kept _ (Option.isSome_of_mem v)
    exact ⟨W, msg, b ▸ u, z, g.bound _ _ _ v, rfl, e2, e3, e4, e5, e6.mono sw, a ▸ e7⟩
  · obtain ⟨W, msg, o, u, v, rfl, e2, e3, e4, e5, ⟨x, e6⟩, e7⟩ := h.told r t rid view live (other e id)
    obtain ⟨a, b⟩ := kept _ v
    obtain ⟨z, v⟩ := Option.isSome_iff_exists.1 v
    refine ⟨W, msg, o, b ▸ u, Option.isSome_of_mem (g.bound _ _ _ v), rfl, e2, e3, sl e4, e5.mono sw, ⟨x, sw e6⟩, fun y k q => ?_⟩
    obtain ⟨y', f1, f2⟩ := e7 y k q
    exact ⟨y', g.live f1, a ▸ f2⟩
/-- Another run does not hold the string of this one. -/
theorem Link.other {j s fx run z} (h : G.Link w l m j s fx) (e : z ∈ runString (s.run run)) {r} (n : r ≠ run) {z'}
    (u : z' ∈ runString (s.run r)) : z' ≠ z := fun q => n (h.strings r run z' u (q ▸ e))
theorem Link.slot {j s fx r z} (h : G.Link w l m j s fx) (u : z ∈ runString (s.run r)) : (m.slot j z).isSome := by
  cases e : s.run r <;> rw [e] at u <;> cases u
  · obtain ⟨-, _, q⟩ := h.coin _ _ _ _ _ _ e; exact Option.isSome_of_mem q
  · obtain ⟨-, -, _, _, q⟩ := h.listed _ _ _ _ _ _ e; exact Option.isSome_of_mem q
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {γ γ' : Gate.Record} {i run x₀ x z}
theorem Starts.sub (_ : G.Starts s h m γ i run x₀ x z) (o n) : h.log.events ⊆ (h.log.add (.step i run x₀ o n)).events :=
  List.subset_cons_self ..
theorem Starts.hashed (S : G.Starts s h m γ i run x₀ x z) {y} (u : y ∈ hashes (G.code i) (stepWith (G.fill i (h.state i)) run x z)) :
    y ∈ hashed' s i run x₀ x z := List.mem_append_left _ (S.rel.state i ▸ u)
/-- A step that changes no attempt and no note. -/
theorem Starts.quiet (S : G.Starts s h m γ i run x₀ x z) {out : Output} {s' : State E}
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) = ((out, s', noting h.notes i run x z), m', γ'))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (out, G.fill i s')) (same : s'.secrets = (h.state i).secrets)
    (low : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m' γ') (only : Only i m m') (tries : m'.tries = m.tries)
    (settled : m'.settled = m.settled) (next : m'.next = m.next ∨ ∃ t, x = .start t ∧ m'.next = m.next + t.extra + 1)
    (strings : ∀ y, (m'.slot i y).isSome → (m.slot i y).isSome ∨
      y = z ∧ (h.state i).run run = .idle ∧ ∃ t d o c, s'.run run = .coinCommitted t z d o c)
    (noted : ∀ d u v, out ≠ .openers d u v)
    (link : G.Link (h.log.add (.step i run x₀ out (notes out))) (hashed' s i run x₀ x z) m' i s' (h.notes.fixed i)) :
    G.Ends s h m γ i run x₀ x z :=
  S.ends runs real same low (S.rel.tidy.keep S.rel.low.good only.grows only.marked settled fun _ _ _ => by rw [took, tries]) only rfl
    (fun _ _ => rfl) ⟨List.Subset.refl _, fun B a u => S.rel.tries i B a (tries ▸ u)⟩
    ⟨List.Subset.refl _, fun B a W u => S.rel.views i B a W (by rw [took, ← tries]; exact u)⟩ next strings
    (fun d u v e => (noted d u v e).elim) link (fun _ _ _ u => .inl (tries ▸ u)) fun _ _ _ u => .inl (tries ▸ u)
/-- A refusal. -/
theorem Starts.refuse (S : G.Starts s h m γ i run x₀ x z)
    (runs : thin G.P (h.state i) (noting h.notes i run x z) run x z = pure (.refused, h.state i, noting h.notes i run x z))
    (real : stepWith (G.fill i (h.state i)) run x z = pure (.refused, G.fill i (h.state i))) : G.Ends s h m γ i run x₀ x z :=
  S.quiet (out := .refused) (s' := h.state i) (by rw [runs]; rfl) (by rw [real]; rfl) rfl S.low (.refl ..) rfl rfl (.inl rfl) (fun _ => .inl) nofun
    (S.link.frame (S.sub ..) hashed_sub rfl rfl rfl)
/-- The run stops, and the memory changes at most at the slot of its string. -/
theorem Starts.stop (S : G.Starts s h m γ i run x₀ x z)
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) =
      ((.dropped, (h.state i).put run .idle, noting h.notes i run x z), m', γ'))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (.dropped, (G.fill i (h.state i)).put run .idle))
    (low : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m' γ') (only : Only i m m') (tries : m'.tries = m.tries)
    (settled : m'.settled = m.settled) (bound : m'.bound = m.bound) (next : m'.next = m.next) {y} (own : y ∈ runString ((h.state i).run run))
    (slot : ∀ y', y' ≠ y → m'.slot i y' = m.slot i y') : G.Ends s h m γ i run x₀ x z := by
  refine S.quiet runs (real.trans (congrArg _ (fill_put i _ run .idle))) rfl low only tries settled (.inl next) (fun y' u => .inl ?_) nofun
    (S.link.change (run := run) (S.sub ..) hashed_sub only.grows (fun _ => put_ne _ _) (by rw [put_self]; trivial)
      (fun r n y' u => ⟨slot y' (S.link.other own n u), by rw [put_self]; nofun⟩) (by rw [put_self]; nofun) (by rw [put_self]; nofun)
      (fun _ _ => ⟨by rw [tries], rfl⟩) (bound ▸ S.link.bound) (fun _ _ _ => .inl) fun _ _ _ _ _ => .inl)
  by_cases c : y' = y
  exacts [c ▸ S.link.slot own, slot y' c ▸ u]
end World
end Graupel.Falls.Mirror
