import ExactSeeds.SlotRuns.Proof.LuckPaths
import ExactSeeds.SlotRuns.Proof.LuckPi
/-! The potential under calm steps and offers. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

variable {σ σ' : ℕ → Option X.G.Dg} {D D' : X.G.Dg → Lot}
theorem merge_congr {h : Held X.ρ} (s : ∀ b, source m σ D b = source m' σ' D' b)
    (p : ∀ x : Name, source m σ D x.1 ≠ none → partsAt m x = partsAt m' x) : merge m h σ D = merge m' h σ' D' := by
  simp only [merge, ← s, Held.mk.injEq, true_and, and_true]
  funext x
  rcases e : source m σ D x.1 with _ | l
  · rfl
  · simp only [Option.map_some, Option.getD_some, p x (by simp [e])]
theorem steps_after {u v} (w : ReflTransGen (X.Steps T) u v) : X.After u v := by
  induction w with
  | refl => exact .refl
  | tail _ s ih => exact ih.tail s.follows
theorem source_ne {b} (h : source m σ D b ≠ none) : σ b ≠ none := fun e => h (by simp [source, e])
/-- The event reads the draws of ripe offers only. -/
theorem Lucky.congr (l : Lucky μ m st T D) (h : ∀ g, (∃ b, Ripe m st g b) → D g = D' g) : Lucky μ m st T D' := by
  obtain ⟨σ, p, n⟩ := l
  refine ⟨σ, p, ?_⟩
  have : merge m st.values σ D = merge m st.values σ D' := merge_congr (fun b => by
    unfold source
    split_ifs with c
    · rcases p b with e | ⟨g, e, q⟩
      · simp [e, c]
      · simp [e, h g ⟨b, q⟩]
    · rfl) fun _ _ => rfl
  rwa [guess, ← this]
theorem mean_lucky {P P' : X.G.Dg → PMF Lot} (h : ∀ g, (∃ b, Ripe m st g b) → P g = P' g) :
    mean (Subgaussian.pi P) (fun D => ind (Lucky μ m st T D)) = mean (Subgaussian.pi P') fun D => ind (Lucky μ m st T D) :=
  mean_pi_congr _ h fun _ _ e => ind_congr ⟨(·.congr e), (·.congr fun g q => (e g q).symm)⟩

theorem phi_start : Phi μ m st (fun _ => none) = 0 :=
  (mean_ind_eq_zero _ _).2 fun _ _ ⟨_, _, n⟩ => n fun _ _ _ _ _ t => by cases t
theorem phi_le_one : Phi μ m st T ≤ 1 := mean_ind_le_one _ _
theorem phi_safe (h : ¬ X.Safe m T (X.vals μ m st)) : Phi μ m st T = 1 := by
  refine le_antisymm phi_le_one (le_mean _ fun D _ => (ind_pos ⟨m.digest, fun _ => .inl rfl, ?_⟩).ge)
  have s (b) : source m m.digest D b = none := by
    unfold source
    split_ifs with c
    · simp [c]
    · rfl
  have : guess μ m st.values m.digest D = X.vals μ m st := by
    simp only [guess, vals, merge, s, Option.map_none, Option.getD_none]
    congr 1
  rwa [this]

theorem Calm.ripe (c : Calm m st m' st') {g b} (q : Ripe m' st' g b) : Ripe m st g b := by
  obtain ⟨d, j, y, o, rfl⟩ := q
  exact ⟨c.digest ▸ d, (c.offers g y o).2 j, y, (c.offers g y o).1, rfl⟩
theorem Calm.req {T₀} (c : Calm m st m' st') (G : Ground m st T₀) {b} (j : Joined X.C st b) : m'.reqs[b]? = m.reqs[b]? := by
  obtain ⟨r, e, -⟩ := j
  rw [← G.reqs] at e
  rw [e, c.reqs b r e]
theorem phi_calm {T₀} (G : Ground m st T₀) (c : Calm m st m' st') (T) : Phi μ m' st' T ≤ Phi μ m st T := by
  refine (mean_lucky (P' := lots m st.values) fun g ⟨b, q⟩ => ?_).le.trans ?_
  · refine mean_ind_mono _ fun D _ ⟨σ, p', n⟩ => ?_
    have p : Picks m st σ := fun b => (p' b).imp (fun e => c.digest ▸ e) fun ⟨g, e, q⟩ => ⟨g, e, c.ripe q⟩
    refine ⟨σ, p, fun s => n fun u e y l t q k => ?_⟩
    have l' : X.Leads (picked m σ) T u := l.mono (fun _ _ => id) (fun _ _ => id) fun b h => (c.req G (p.joined G h)).symm
    refine s u e y l' t q ?_
    rcases c.known with k' | k'
    · have : merge m' st.values σ D = merge m st.values σ D := merge_congr (fun b => by simp only [source, c.digest]) fun x h => by
        simp only [partsAt, c.req G (p.joined G (source_ne h))]
      simpa only [guess, c.values, this, Mem.streams, k'] using k
    · refine (luck_congr l'.grown t fun a ha => ?_).1 k
      obtain ⟨r, _, g, nm, -, w⟩ := l'
      have hr : u.req = r := after_req (steps_after w)
      rw [hr] at ha
      refine absurd ?_ (nm.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem ha))).2
      rcases p (r.attempts[a]).1 with e | ⟨g, -, -, -, y, o, -⟩
      · exact e.trans ((G.known k').2 _)
      · simp [(G.known k').1 g] at o
  · obtain ⟨-, j, y, o, rfl⟩ := q
    have := c.offers g y o
    simp only [lots, o, this.1, Option.bind_some, c.values, c.req G (this.2 j)]

theorem phi_offer (G : Ground m st T) (_k : m.known ≠ none) {g} (n : ¬ X.ClashDraw m T g) (y) :
    Phi μ (m.offer g y) st T ≤ Phi μ m st T := by
  have fresh : m.offers g = none := by_contra fun h => n (.inr (.inl h))
  refine le_of_le_of_eq ?_ (mean_lucky (P := lots (m.offer g y) st.values) fun g' ⟨b, _, _, y', o, _⟩ => ?_)
  swap
  · have : g' ≠ g := fun e => by simp [e, fresh] at o
    simp only [lots, Mem.offer, update_of_ne this]
  refine mean_ind_mono _ fun D _ ⟨σ, p', bad⟩ => ?_
  let τ (b : ℕ) : Option X.G.Dg := if σ b = some g then none else σ b
  have nd (b) : m.digest b ≠ some g := fun e => n (.inl ⟨b, e⟩)
  have p : Picks m st τ := fun b => by
    by_cases c : σ b = some g
    · rcases p' b with e | ⟨_, -, q, -⟩
      · exact absurd (e.symm.trans c) (nd b)
      · exact .inl ((if_pos c).trans q.symm)
    · rw [show τ b = σ b from if_neg c]
      refine (p' b).imp id fun ⟨g', e, d, j, y', o, h⟩ => ⟨g', e, d, j, y', ?_, h⟩
      have : g' ≠ g := fun q => c (q ▸ e)
      simpa only [Mem.offer, update_of_ne this] using o
  refine ⟨τ, p, fun s => bad fun u e z ⟨r, pl, g₀, nm, root, w⟩ t q l => ?_⟩
  have apart (x) (hx : x ∈ r.attempts ++ r.gates) : σ x.1 ≠ some g := fun c =>
    n (.inr (.inr ⟨_, by rw [root]; simp, by simpa [Mem.naming] using nm.1, by simpa [Mem.naming] using nm.2.1,
      (picked (m.offer g y) σ).tag x, by
        simp only [Mem.naming, ← List.map_append]; exact List.mem_map_of_mem hx, by simp [Mem.tag, c]⟩))
  obtain ⟨nm', e1, e2⟩ := root_congr (m' := picked m τ) (pl := pl) nm fun x hx => ⟨if_neg (apart x hx), rfl⟩
  rw [← e2] at w
  rw [← e1] at root
  have l' : X.Leads (picked m τ) T u := ⟨r, pl, g₀, nm', root, w⟩
  refine s u e z l' t q ((luck_congr l'.grown t ?_).2 l)
  refine alike_of G p nm' (steps_after w) (fun x hx => ?_) fun x hx => ?_
  · have c : σ x.1 ≠ some g := by
      rcases hx with d | ⟨x', hx', h⟩
      · rw [p'.digest d]; exact nd _
      · exact h ▸ apart x' hx'
    have : source m τ D x.1 = source (m.offer g y) σ D x.1 := by simp only [source, τ, if_neg c]; rfl
    simp only [merge, this, partsAt, Mem.offer, and_self]
  · have hx' := List.mem_append_left r.gates hx
    have c : ((picked m τ).tag x).1 ≠ g := by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (nm.2.2.2.1 x hx').2
      have hd : σ x.1 = some d := hd
      simp only [Mem.tag, τ, if_neg (apart x hx'), hd, Option.getD_some]
      exact fun h => apart x hx' (h ▸ hd)
    funext U
    simp only [Streams.mix, Mem.offer, Mem.streams, Option.getD_some, if_neg c]
end ExactSeeds.SlotRuns.Proof.Setup
