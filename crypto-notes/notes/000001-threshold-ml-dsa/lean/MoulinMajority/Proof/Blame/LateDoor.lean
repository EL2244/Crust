import MoulinMajority.Proof.Blame.EarlyBase
import MoulinMajority.Proof.Blame.LateFrame
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} {m m' : CoordRuns G} {z : St (later G g)} {s s' : State G} {t : Task G} {o : Party G → OutputShares}
  {d : Transcript G} {j : Party G} {key : KeyInfo} {u : ℕ → Vals} {fr : Frame G} {P : Prop}

theorem CoordRuns.le_append (m : CoordRuns G) (l l' : List ℕ) : m.Le { m with prep := m.prep ++ l, online := m.online ++ l' } :=
  ⟨List.subset_append_left _ _, List.subset_append_left _ _, Subset.refl _⟩

section
variable {c c₀ : ℕ} {a₀ : OnlineRun G} (h : s.Spares (· ≠ c₀) s') (le : m.online ⊆ m'.online) (ha : s.runs[c₀]? = some a₀) (hj : a₀.party ≠ j)
include h le ha hj
theorem Rests.other {b} (h₀ : Rests o d j c b m s) : Rests o d j c b m' s' := h₀.keep h le fun e => by
  obtain ⟨-, a, h1, h2, -⟩ := h₀
  rw [e, ha] at h1; cases h1; exact hj h2
theorem Settled.other {p x} (h₀ : Settled o d j c p x m s) : Settled o d j c p x m' s' := h₀.keep h le fun e => by
  obtain ⟨-, a, h1, h2, -⟩ := h₀
  rw [e, ha] at h1; cases h1; exact hj h2
theorem Framed.other (h₀ : Framed o j fr m s) : Framed o j fr m' s' := fun y hy => (h₀ y hy).other h le ha hj
theorem Raw.other {new opens p x S} (h₀ : Raw t g o d j c new opens fr P p x m s S) : Raw t g o d j c new opens fr P p x m' s' S :=
  h₀.imp_right (Or.imp (fun h₁ => ⟨h₁.1, fun e => ⟨(h₁.2 e).1, (h₁.2 e).2.1.other h le ha hj, (h₁.2 e).2.2.other h le ha hj⟩⟩)
    fun h₁ => ⟨h₁.1, h₁.2.1.other h le ha hj, h₁.2.2.other h le ha hj⟩)
end

variable {c : Party G → ℕ} {S : Finset (Party G)}
theorem door_next {f : Outgoing G OutputShares} {f' : Party G → Outgoing G OutputShares} {k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    {b : Party G → Message G} (act : CorruptReply G) (sub : f.echo ⊆ t.parties) (hP : P)
    (shape : ∀ j ∈ t.parties \ G.corrupt, Shaped t f (f' j) j ((f' j).body (o j))) (hb : ∀ j ∈ t.parties \ G.corrupt, b j = (f' j).body (o j))
    (short : ∀ y ∈ fr, y.2.1.past.length < d.past.length)
    (flown : ∀ j ∈ t.parties \ G.corrupt, Framed o j fr m z.2.1 ∧ ∃ x, Settled o d j (c j) (.send (f' j) (k' j)) x m z.2.1)
    (hS : t.parties ⊆ S := by exact Finset.Subset.refl _) :
    let v := formReply t f.spread act b {}
    Door t g o ⟨d.task, v.broadcast :: d.past⟩ key u v (fun j => move (.online (.next (c j) v.broadcast (v.priv j)))) false false c fr P
      (fun j => k' j v.broadcast (hubEntries f v j)) m z S := by
  intro v
  have list (j) (hj : j ∈ t.parties) (i) (hi : i ∈ t.parties \ G.corrupt) : hubEntries f v j i = (b i).entry j := by
    rw [hb i hi, (shape i hi).2.2 j hj, ← hb i hi]
    cases e : f.spread <;> simp [hubEntries, v, formReply, e, (mem_sdiff.1 hi).1]
  refine (Gives.gather (μ := strict G g) (fun _ z => ∀ i ∈ t.parties \ G.corrupt, i ∈ f.echo → (i, d, (b i).entry) ∈ z.2.1.tags)
    (fun j m z => Framed o j fr m z.2.1 ∧ ∃ x, Settled o d j (c j) (.send (f' j) (k' j)) x m z.2.1)
    (fun j y m z => Raw t g o ⟨d.task, v.broadcast :: d.past⟩ j (c j) false false fr P (k' j v.broadcast (hubEntries f v j)) y.1 m z.2.1 S)
    (fun j hj m z hI hP' => Gives.visit_late (Gives.after ?_))
    (fun m m' z z' hf le hI => ⟨fun i hi e => (spares_free hf).1.1 (hI i hi e), fun j _ y h => h.free hf le⟩)
    (fun i hi e => ?_) flown).mono fun y m' z' h => ⟨h.1, .inr h.2.2⟩
  · have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.next (c j) v.broadcast (v.priv j)) z.2.1
    obtain ⟨fj, x, hc, a, ha, rfl, hd, ho, -, hl, hk, kept, -⟩ := hP'
    refine ⟨CoordRuns.le_append .., fun i hi e => sp.1.1 (hI i hi e), ?_, fun j' _ ne => ⟨fun ⟨h1, x, h2⟩ =>
      ⟨h1.other sp (List.subset_append_left _ _) ha ne.symm, x, h2.other sp (List.subset_append_left _ _) ha ne.symm⟩,
      fun _ h => h.other sp (List.subset_append_left _ _) ha ne.symm⟩⟩
    have fj' := fj.keep (m' := { m with online := m.online ++ List.Ico z.2.1.runs.length (Hop.eval g (State.answer realHooks
      (.next (c a.party) v.broadcast (v.priv a.party)) z.2.1)).2.runs.length }) sp (List.subset_append_left _ _) fun y hy _ e => by
      obtain ⟨-, a', h1, -, h2, -⟩ := fj y hy
      rw [e, ha] at h1; cases h1
      exact (short y hy).ne (by rw [← h2, hd])
    obtain ⟨e1, e2, -⟩ := shape _ hj
    have e3 : (if (f' a.party).spread then (v.priv a.party).received false else v.broadcast.list) = hubEntries f v a.party := by rw [e2]; rfl
    have tk := take_cases (tags := z.2.1.tags) (apart := fun _ => False) (r := v.broadcast) (p := v.priv a.party) hk hl
      (fun i hi => (mem_filter.1 hi).1) (by rw [e3, list _ (mem_sdiff.1 hj).1 _ hj, hb _ hj]) fun i hi hc => by
        rw [e1] at hi
        have hi' := mem_sdiff.2 ⟨sub (mem_of_mem_erase hi), hc⟩
        exact ⟨not_false, _, hI i hi' (mem_of_mem_erase hi), rfl, hd.symm, by rw [e3, list _ (mem_sdiff.1 hj).1 _ hi']⟩
    dsimp only
    rw [answer_next, ha] at fj' ⊢
    dsimp only at fj' ⊢
    rcases tk with tk | ⟨i, hi, tk⟩ <;> rw [tk] at fj' ⊢ <;> dsimp only at fj' ⊢
    · refine .inr (.inr ⟨hP, fj', ?_⟩)
      rw [e3, ← hd]
      exact settle_spec (a := a.took v.broadcast) _ (put_get ha _) kept ho (List.mem_append_left _ hc)
    · refine .inr (.inl ⟨⟨i, inter_subset_inter (erase_subset_erase _ ((e1 ▸ sub).trans hS)) (Subset.refl _) hi, rfl⟩, fun _ =>
        ⟨hP, fj', List.mem_append_left _ hc, _, put_get ha _, rfl, by rw [← hd]; rfl, ho, .inl kept⟩⟩)
  · obtain ⟨-, x, -, a, -, -, -, -, -, -, -, -, h⟩ := flown i hi
    rw [hb i hi]
    exact h ((shape i hi).1 ▸ e)

def Idle (o : Party G → OutputShares) (d : Transcript G) (j : Party G) (c : ℕ) (b : Option ReadyBatch) (m : CoordRuns G) (s : State G) : Prop :=
  Rests o d j c none m s ∨ Rests o d j c b m s
theorem door_wave {pool : ReadyBatch} (ts : List ℕ) (msg : Bytes) (hd : d.task = t)
    (rest : ∀ j ∈ t.parties \ G.corrupt, Idle o d j (c j) (some pool) m z.2.1) :
    Door t g o ⟨t, { request := (ts, msg) } :: d.past⟩ key u {} (fun j => move (.online (.sign (c j) ts msg))) true true c
      (some (c, d, { pool with image := fun τ => if τ ∈ ts then none else pool.image τ })) True
      (fun j => (fun _ => none) <$> signing t j pool ts msg) m z S := by
  refine (Gives.gather (μ := strict G g) (fun _ _ => True) (fun j m z => Idle o d j (c j) (some pool) m z.2.1)
    (fun j y m z => Raw t g o ⟨t, { request := (ts, msg) } :: d.past⟩ j y.2.2 true true
      (some (c, d, { pool with image := fun τ => if τ ∈ ts then none else pool.image τ })) True
      ((fun _ => none) <$> signing t j pool ts msg) y.1 m z.2.1 S)
    (fun j hj m z _ hP' => Gives.visit_late (Gives.after ?_))
    (fun m m' z z' hf le _ => ⟨trivial, fun j _ y h => h.free hf le⟩) trivial rest).mono fun y m' z' h => ⟨h.1, .inr h.2.2⟩
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.sign (c j) ts msg) z.2.1
  obtain ⟨hc, a, ha, rfl, hd', ho, kept⟩ : c j ∈ m.online ∧ ∃ a, z.2.1.runs[c j]? = some a ∧ a.party = j ∧ a.transcript = d ∧ a.own.2 = o j ∧
      (a.result = none ∨ a.result = some none ∨ a.result = some (some pool)) := by
    rcases hP' with ⟨hc, a, h1, h2, h3, h4, h5⟩ | ⟨hc, a, h1, h2, h3, h4, h5⟩
    · exact ⟨hc, a, h1, h2, h3, h4, h5.imp_right .inl⟩
    · exact ⟨hc, a, h1, h2, h3, h4, h5.imp_right .inr⟩
  refine ⟨CoordRuns.le_append .., trivial, ?_, fun j' _ ne => ⟨Or.imp (·.other sp (List.subset_append_left _ _) ha ne.symm)
    (·.other sp (List.subset_append_left _ _) ha ne.symm),
    fun _ h => h.other sp (List.subset_append_left _ _) ha ne.symm⟩⟩
  dsimp only
  rw [answer_wave, ha]
  dsimp only
  rcases kept with kept | kept | kept <;> rw [kept] <;> dsimp only
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  split_ifs
  swap
  · exact .inl ⟨rfl, rfl⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have fs := settle_frame (g := g) z.2.1.runs.length ((fun _ => none) <$> signing a.transcript.task a.party pool ts msg)
    (z.2.1.waved (c a.party) a pool ts msg)
  refine .inr (.inr ⟨trivial, fun y hy => ?_, ?_⟩)
  · cases hy
    refine ⟨List.mem_append_left _ hc, a.left pool ts, (fs.2.2 _ lt.ne).trans ?_, rfl, hd', ho, .inr rfl⟩
    exact (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
  · subst hd' hd
    refine settle_spec (a := a.wave ts msg) _ (waved_get ..) rfl ho (List.mem_append_right _ ?_)
    rw [fs.2.1]
    simp [State.waved]
end MoulinMajority
