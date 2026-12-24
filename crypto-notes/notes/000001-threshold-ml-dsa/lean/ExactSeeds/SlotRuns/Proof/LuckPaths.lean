import ExactSeeds.SlotRuns.Proof.LuckDefs
import ExactSeeds.SlotRuns.Proof.Check
import ExactSeeds.SlotRuns.Proof.Facts
import ExactSeeds.SlotRuns.Proof.Sums
/-! What a path reads under a choice of digests. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (Joined Going reqOf)
open Protocol (partsOf)
open scoped ENNReal
variable {X : Setup} {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {T : X.Tb}

variable {σ : ℕ → Option X.G.Dg} {D : X.G.Dg → Lot} {r : RunReq X.Γ.N} {b : ℕ} {u : X.G.Sight} {pl : X.G.Plan}
theorem Picks.digest (p : Picks m st σ) (h : m.digest b ≠ none) : σ b = m.digest b := (p b).resolve_right fun ⟨_, _, q⟩ => h q.1
theorem Picks.joined (p : Picks m st σ) (G : Ground m st T) (h : σ b ≠ none) : Joined X.C st b :=
  (p b).elim (fun e => G.joined b (e ▸ h)) fun ⟨_, _, q⟩ => q.2.1
/-- The root of a path reads the digests and requests of the batches that it names. -/
theorem root_congr (n : X.Named m r) (h : ∀ x ∈ r.attempts ++ r.gates, m'.digest x.1 = m.digest x.1 ∧ m'.reqs[x.1]? = m.reqs[x.1]?) :
    X.Named m' r ∧ m'.naming r pl = m.naming r pl ∧ ∀ g, m'.first r pl g = m.first r pl g := by
  have tag (x) (hx : x ∈ r.attempts ++ r.gates) : m'.tag x = m.tag x := by simp only [Mem.tag, (h x hx).1]
  refine ⟨⟨n.1, n.2.1, n.2.2.1, fun y hy => ⟨(n.2.2.2.1 y hy).1, (h y hy).1 ▸ (n.2.2.2.1 y hy).2⟩, fun y hy => ?_⟩, ?_, fun g => ?_⟩
  · rw [(h y (List.mem_append_left _ hy)).2]; exact n.2.2.2.2 y hy
  · unfold Mem.naming
    rw [List.map_congr_left fun x hx => tag x (List.mem_append_left _ hx),
      List.map_congr_left fun x hx => tag x (List.mem_append_right _ hx)]
  · unfold Mem.first
    congr 1
    funext a
    rcases e : r.attempts[a]? with _ | x
    · rfl
    · have hx := List.mem_append_left r.gates (List.mem_of_getElem? e)
      simp only [Option.bind_some, Option.map_some, tag x hx, (h x hx).2]
/-- Two lists of values agree on the batches of `S`. -/
def SameOn (S : ℕ → Prop) (h h' : Held X.ρ) : Prop := ∀ x : Name, S x.1 →
  h.kept x = h'.kept x ∧ h.fresh x = h'.fresh x ∧ h.gate x = h'.gate x ∧ h.parts x = h'.parts x ∧ h.slot x = h'.slot x
/-- A path reads the batches that it names and batches that went on. -/
theorem alike_of (G : Ground m st T) (p : Picks m st σ) (n : X.Named (picked m σ) r) {g} (w : X.After ((picked m σ).first r pl g) u)
    {h' : Held X.ρ} {t t' : X.G.Streams}
    (a : SameOn (fun b => m.digest b ≠ none ∨ ∃ x ∈ r.attempts ++ r.gates, x.1 = b) (merge m st.values σ D) h')
    (k : ∀ x ∈ r.attempts, t.mask ((picked m σ).tag x) = t'.mask ((picked m σ).tag x)) :
    Alike u ⟨Wire.value X.A X.s (merge m st.values σ D), t⟩ ⟨Wire.value X.A X.s h', t'⟩ := by
  intro i l
  have hr : u.req = r := after_req w
  rw [hr] at l
  obtain ⟨e1, e2, e3, e4⟩ := after_names w i
  obtain ⟨x, e⟩ : ∃ x, r.attempts[i]? = some x := ⟨_, List.getElem?_eq_getElem l⟩
  have hx := List.mem_of_getElem? e
  have hx' := List.mem_append_left r.gates hx
  replace e1 : (u.seen i).name = x := by rw [e1]; simp only [Mem.first, e, Option.getD_some]
  replace e2 : (u.seen i).kept = (partsAt m x).1 := by rw [e2]; simp only [Mem.first, e, Option.bind_some, partsAt]
  replace e3 : (u.seen i).fresh = (partsAt m x).2 := by rw [e3]; simp only [Mem.first, e, Option.bind_some, partsAt]
  replace e4 : (u.seen i).tag = (picked m σ).tag x := by rw [e4]; simp only [Mem.first, e, Option.map_some, Option.getD_some]
  have hσ : σ x.1 ≠ none := (n.2.2.2.1 x hx').2
  obtain ⟨q, hq, lq⟩ := n.2.2.2.2 x hx
  replace hq : m.reqs[x.1]? = some q := hq
  have mem : partsAt m x ∈ q.attempts := by
    simp only [partsAt, hq, Option.bind_some, List.getElem?_eq_getElem lq, Option.getD_some]
    exact List.getElem_mem lq
  have part (κ) (y) (hy : y ∈ partsOf q κ) : m.digest y.1 ≠ none ∨ ∃ x ∈ r.attempts ++ r.gates, x.1 = y.1 := by
    by_cases c : y.1 = x.1
    exacts [.inr ⟨x, hx', c.symm⟩, .inl (G.carried _ q κ (p.joined G hσ) hq y hy c)]
  have s2 := part .kept _ (List.mem_map_of_mem mem)
  have s3 := part .fresh _ (List.mem_map_of_mem mem)
  have own : (merge m st.values σ D).parts x = partsAt m x := by
    by_cases c : m.digest x.1 = none
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hσ
      simp only [merge, source, c, hd, if_true, Option.map_some, Option.getD_some]
    · simp only [merge, source, c, if_false, Option.map_none, Option.getD_none, G.parts x c]
  have all (y : Name) (o : some y.1 = none ∨ ∃ z ∈ (u.seen i).name :: (u.seen i).kept :: (u.seen i).fresh :: u.req.gates,
      some y.1 = some z.1) : m.digest y.1 ≠ none ∨ ∃ x ∈ r.attempts ++ r.gates, x.1 = y.1 := by
    obtain ⟨z, hz, c⟩ := o.resolve_left (by simp)
    rw [Option.some.inj c]
    simp only [List.mem_cons, e1, e2, e3, hr] at hz
    rcases hz with rfl | rfl | rfl | hz
    exacts [.inr ⟨_, hx', rfl⟩, s2, s3, .inr ⟨_, List.mem_append_right _ hz, rfl⟩]
  refine ⟨fun c y ⟨o, top⟩ => ?_, by rw [e4]; exact k x hx⟩
  cases c <;> cases y
  case two.top y _ _ _ | long.scaled y _ _ =>
    obtain rfl : y = x := (top y rfl).trans e1
    have a1 := (a y (.inr ⟨y, hx', rfl⟩)).2.2.2.1
    simp only [Wire.value, Held.nonce, ← a1, own, (a _ s2).1, (a _ s3).2.1]
  all_goals first
    | rfl
    | (have := a _ (all _ o); simp only [Wire.value, this])
end ExactSeeds.SlotRuns.Proof.Setup
