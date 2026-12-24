import ExactSeeds.SlotRuns.Proof.StepPlainOrder
import ExactSeeds.SlotRuns.Proof.Sums
/-! Such a step keeps the values too, if it changes nothing that a batch which went on or passed has fixed. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Outer
open Classical Finset Function Common Engine Relation Setup
open ExactSeeds.Proof (hintOf HasSent Has Keeps Reach Going Passed Extends honest_online IsAttempt low_shape reqOf)
variable {X : Setup} {p p' : X.Pub} {u v : X.G.Sight} {j : X.G.H} {μ : X.G.Streams} {pend : X.Pend}

/-- Two states of the values agree on the name `x`. -/
def Agree (h h' : Held X.ρ) (x : Name) : Prop :=
  h'.kept x = h.kept x ∧ h'.fresh x = h.fresh x ∧ h'.gate x = h.gate x ∧ h'.parts x = h.parts x ∧ h'.slot x = h.slot x
/-- Values, masks, pads and named points of earlier batches stay. -/
structure Still (p p' : X.Pub) : Prop where
  values : ∀ x, Going p.st x.1 → Agree p.st.values p'.st.values x
  errors : p'.st.errors = p.st.errors
  masks : ∀ b (x : X.G.Tag), p.m.digest b = some x.1 →
    p.m.streams.mask x = p'.m.streams.mask x ∧ p.m.streams.blind x = p'.m.streams.blind x
  pads : ∀ b, p.m.passed b → (p.m.streams.pad = p'.m.streams.pad ∧ p.m.streams.verdict = p'.m.streams.verdict ∧
    p.m.streams.cover = p'.m.streams.cover) ∧
    ∀ c w, Wire.batch c w = none ∨ Wire.batch c w = some b → ∀ l, p.m.named l c w = p'.m.named l c w

theorem tag_batch {m : X.Mem} {T : X.Tb} {a} (h : X.Leads m T u) (l : a < u.req.attempts.length) :
    ∃ b, m.digest b = some (u.seen a).tag.1 := by
  obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 (h.named.2.2.2.1 _ (List.mem_append_left _ (List.getElem_mem l))).2
  exact ⟨_, e.trans (by rw [(h.seen (List.getElem?_eq_getElem l)).2.1, Mem.tag, e]; rfl)⟩
theorem has_attempt {st : X.St} {cap E T} (h : Reach X.Γ X.C cap E T st) {r} (k : Has st j r) : r.attempts ≠ [] := by
  induction h generalizing r with
  | start x => obtain ⟨_, m, -⟩ := k; simp [Protocol.State.start] at m
  | step _ n _ ih =>
    obtain ⟨x, m, rfl⟩ := k
    obtain ⟨i, m⟩ := List.getElem?_of_mem m
    rcases (n.move j).req_back m with ⟨z, a, b⟩ | ⟨r, a, -, -, rfl⟩
    · exact ih ⟨z, List.mem_of_getElem? a, b.1.symm⟩
    · exact a.2.2.2.2.1
/-- The nonce of an attempt of a batch that went on stays. -/
theorem nonce_same {st : X.St} {cap E T} (h : Reach X.Γ X.C cap E T st) (f : Filled st) {z : Held X.ρ}
    (s : ∀ x, Going st x.1 → Agree st.values z x) {r a} (k : Has st j r) (m : a ∈ r.attempts) : z.nonce a = st.values.nonce a := by
  obtain ⟨ps, ⟨q, hq, l⟩, d⟩ := ((h.runs j).has k).attempt a m
  have g := h.batches.passed ps
  have e := f.parts a q g hq
  rw [List.getD_eq_getElem _ _ l] at e
  have a1 := ((h.items j).part (k := .kept) (y := q.attempts[a.2].1) d ps ⟨q, hq, by simp [Protocol.partsOf, l]⟩).2
  have a2 := ((h.items j).part (k := .fresh) (y := q.attempts[a.2].2) d ps ⟨q, hq, by simp [Protocol.partsOf, l]⟩).2
  rw [Held.nonce, Held.nonce, (s a g).2.2.2.1, e, (s _ (h.batches.passed a1)).1, (s _ (h.batches.passed a2)).2.1]

section Alike
variable (o : Order p pend) (f : Filled p.st) (s : Still p p') (l : p.Leads u) (k : p.said u.g j)
include o l k
theorem has_at : Has p.st j u.req := (o.of_said l k).2.1.hasRun
include f s
theorem Still.alike : Alike u (X.vals μ p.m p.st) (X.vals μ p'.m p'.st) := fun a ha => by
  have ps := (o.parts f l (has_at o l k) ha).2
  refine ⟨fun c w r => ?_, ?_⟩
  · have ag (x : Name) (e : Wire.batch c w = some x.1) : Agree p.st.values p'.st.values x := by
      obtain n | ⟨y, m, n⟩ := r.1 <;> rw [e] at n
      · cases n
      · exact s.values x (o.reach.batches.passed ((o.passed _).1 (Option.some.inj n ▸ ps y m)))
    rcases c with _ | _ | _ <;> cases w <;> simp only [vals, Wire.value] <;>
      first
      | rw [(ag _ rfl).2.2.2.2]
      | rw [(ag _ rfl).1]
      | rw [(ag _ rfl).2.1]
      | rw [(ag _ rfl).2.2.1]
      | skip
    all_goals rw [r.2 _ rfl, nonce_same o.reach f s.values (has_at o l k) (List.mem_of_getElem? (l.grown.name ha))]
  · obtain ⟨b, e⟩ := tag_batch l ha
    simp only [vals, Streams.mix, (s.masks b _ e).1]
theorem Still.own : X.own μ p.m p.st u j = X.own μ p'.m p'.st u j := by
  have h := has_at o l k
  have z := List.length_pos_iff.2 (has_attempt o.reach h)
  refine own_congr l.grown (s.alike o f l k) (fun a ha => ⟨fun c w r => ?_, ?_⟩)
    (s.pads _ ((o.parts f l h z).2 _ List.mem_cons_self)).1
  · have ps := (o.parts f l h ha).2
    obtain n | ⟨y, m, n⟩ := r.1
    · exact (s.pads _ (ps _ List.mem_cons_self)).2 c w (.inl n)
    · exact (s.pads _ (ps y m)).2 c w (.inr n)
  · obtain ⟨b, e⟩ := tag_batch l ha
    exact (s.masks b _ e).2
end Alike

theorem Calm.tied {st st' : X.St} {L x W} (c : Calm p p') (s : Still p p') (t : Tied μ p st L x W) (o : Order p pend)
    (said : ∀ g j, x.sent g j ≠ none → p.said g j) (maced : ∀ g j, x.macs g j ≠ none → p.maced g j)
    (same : st' = { p'.st with errors := st'.errors, seen := st'.seen }) (filled : Filled p'.st)
    (safe : X.Safe p'.m p'.T (X.vals μ p'.m p'.st)) : Tied μ p' st' L x W where
  same := same
  filled := filled
  safe := safe
  fair := t.fair
  sent := t.sent
  data u j y l e := by
    have k := said u.g j (by rw [← t.sent, e]; simp)
    have l := c.old o l k
    rw [← s.own o t.filled l k]; exact t.data u j y l e
  macs u j l r := by
    by_cases e : x.macs u.g j = none
    · rw [e, (t.macsNone _ _).2 e]; rfl
    · obtain ⟨q, pl, h, d, -⟩ := o.maced _ _ (maced _ _ e)
      have l' : p.Leads (p.m.first q pl u.g) := ⟨q, pl, _, (o.named j q h).1, d, .refl⟩
      have := Leads.unique c.tidy (c.leads l') l rfl
      exact t.macs u j (this ▸ l') r
  macsNone := t.macsNone
  record u a y d := by
    have d := c.done_old o d
    obtain ⟨j, k⟩ := d.2.2.1
    rw [← truth_congr d.1.grown (s.alike o t.filled d.1 k) d.2.1]; exact t.record u a y d
  blank n y h := t.blank n y fun u a d => h u a (c.done d)
  vault tag y h := let ⟨u, a, d, e⟩ := t.vault tag y h; ⟨u, a, c.done d, e⟩
  errors n side h := let ⟨u, a, d, e⟩ := t.errors n side (s.errors ▸ h); ⟨u, a, c.whole d, e⟩
  shift u a side w e d k := let ⟨a, b⟩ := t.shift u a side (c.whole_old o w) e d k; ⟨s.errors ▸ a, c.keeps.seen b⟩
  mark u a side w e k := c.keeps.seen (t.mark u a side (c.whole_old o w) e k)
  low r v a g e n k := by
    have n : Protocol.Sent X.Γ X.C p.st r v := fun j a b => c.hasSent (n j a b)
    obtain ⟨j, m, hj⟩ := honest_online X.fits.profile X.corrupt_le k
    have h : Has p.st j r := let ⟨x, a, b, _⟩ := n j m hj; ⟨x, a, b⟩
    obtain ⟨_, _, _, _, _, _, -, -, lg, la, -⟩ := low_shape e
    have e1 := nonce_same o.reach t.filled s.values h (a := r.attempts.getD a default) (by simp [la])
    have e2 := (s.values _ (o.reach.batches.passed
      (((o.reach.runs j).has h).gate (r.gates.getD g default) (by simp [lg])).2.1)).2.2.1
    have : lowOf p'.st.values r v a g = lowOf p.st.values r v a g := by unfold lowOf; rw [e1, e2]
    rw [this]; exact c.keeps.seen (t.low r v a g e n k)
  band r v a g D j e hj n := by
    have n := c.hasSent n
    have h : Has p.st j r := let ⟨x, a, b, _⟩ := n; ⟨x, a, b⟩
    obtain ⟨_, _, _, _, _, _, -, -, lg, -⟩ := ExactSeeds.Proof.shape_of e rfl
    rw [(s.values _ (o.reach.batches.passed (((o.reach.runs j).has h).gate (r.gates.getD g default) (by simp [lg])).2.1)).2.2.1]
    exact c.keeps.seen (t.band r v a g D j e hj n)
end ExactSeeds.SlotRuns.Proof.Outer
