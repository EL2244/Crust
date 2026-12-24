import MoulinHelped.Proof.Blame.EarlyBase
import MoulinHelped.Proof.Blame.LateFrame
open MoulinMajority
noncomputable section
namespace MoulinHelped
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

def Primed (o : Party G → OutputShares) (d : Transcript G) (j : Party G) (c : ℕ) (p : ReadyBatch) (m : CoordRuns G) (s : State G) : Prop :=
  Rests o d j c (some p) m s ∨ (j ∈ d.task.signers ∧ ∃ o₀, Rests o₀ d j c none m s)
theorem Primed.other {c c₀ : ℕ} {a₀ : OnlineRun G} {p : ReadyBatch} (h : s.Spares (· ≠ c₀) s') (le : m.online ⊆ m'.online)
    (ha : s.runs[c₀]? = some a₀) (hj : a₀.party ≠ j) (h₀ : Primed o d j c p m s) : Primed o d j c p m' s' :=
  h₀.imp (·.other h le ha hj) fun ⟨hk, o₀, h'⟩ => ⟨hk, o₀, h'.other h le ha hj⟩

theorem ReadyBatch.Covers.refl (p : ReadyBatch) : p.Covers p := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
def ReadyBatch.left (p : ReadyBatch) (ts : List ℕ) : ReadyBatch := { p with image := fun τ => if τ ∈ ts then none else p.image τ }
theorem ReadyBatch.Covers.left {p q : ReadyBatch} (h : p.Covers q) (ts : List ℕ) : (p.left ts).Covers (q.left ts) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun τ hτ => ?_⟩
  simp only [ReadyBatch.left] at hτ ⊢
  split_ifs at hτ ⊢
  · exact absurd rfl hτ
  · exact h.2.2.2 τ hτ
theorem ReadyBatch.Covers.on {p q : ReadyBatch} (h : p.Covers q) {ts : List ℕ} (hts : ∀ τ ∈ ts, p.image τ ≠ none) : q.on ts = p.on ts := by
  funext τ
  unfold ReadyBatch.on
  split_ifs with e
  · rw [h.2.2.2 τ (hts τ e)]
  · rfl
theorem signGv_congr {p q : ReadyBatch} {ts : List ℕ} {mu : Bytes} (A : p.A = q.A) (e : p.maskedKey = q.maskedKey) (ho : p.on ts = q.on ts) (j : Party G) :
    signGv t j p ts mu = signGv t j q ts mu := by
  funext z
  have : tildes p ts z.1 = tildes q ts z.1 := by unfold tildes; rw [ho]
  unfold signGv
  rw [A, e, this]
theorem Fast.Name.signing_congr {p q : ReadyBatch} {ts : List ℕ} (h : p.Covers q) (hts : ∀ τ ∈ ts, p.image τ ≠ none) (j : Party G) (msg : Bytes) :
    signing t j q ts msg = signing t j p ts msg := by
  rw [signing_eq, signing_eq]
  simp only [signGv_congr h.2.1 h.2.2.1 (h.on hts), h.2.1, h.on hts]
  rw [h.1, h.2.1]

theorem door_wave {pool : ReadyBatch} (ts : List ℕ) (msg : Bytes) (hd : d.task = t) (hts : ∀ τ ∈ ts, pool.image τ ≠ none)
    (rest : ∀ j ∈ t.parties \ G.corrupt, Primed o d j (c j) pool m z.2.1) :
    Door t g o ⟨t, { request := (ts, msg) } :: d.past⟩ key u {} (fun j => move (.online (.sign (c j) ts msg))) true true c
      (some (c, d, pool.left ts)) True (fun j => (fun _ => none) <$> signing t j pool ts msg) m z S := by
  refine (Gives.gather (μ := strict G g) (fun _ _ => True) (fun j m z => Primed o d j (c j) pool m z.2.1)
    (fun j y m z => Raw t g o ⟨t, { request := (ts, msg) } :: d.past⟩ j y.2.2 true true (some (c, d, pool.left ts)) True
      ((fun _ => none) <$> signing t j pool ts msg) y.1 m z.2.1 S)
    (fun j hj m z _ hP' => Gives.visit_late (Gives.after ?_))
    (fun m m' z z' hf le _ => ⟨trivial, fun j _ y h => h.free hf le⟩) trivial rest).mono fun y m' z' h => ⟨h.1, .inr h.2.2⟩
  have sp : z.2.1.Spares (· ≠ c j) _ := spares_answer (g := g) (.sign (c j) ts msg) z.2.1
  obtain ⟨a, ha, hs, hkept⟩ : ∃ a, z.2.1.runs[c j]? = some a ∧ a.party = j ∧ ((c j ∈ m.online ∧ a.transcript = d ∧ a.own.2 = o j ∧
      (a.result = some (some pool) ∨ ∃ q, a.result = some (some q) ∧ pool.Covers q)) ∨ a.result = none ∨ a.result = some none) := by
    rcases hP' with ⟨hc, a, h1, h2, h3, h4, h5 | h5 | ⟨p, q, hp, h5, hq⟩⟩ | ⟨-, o₀, hc, a, h1, h2, -, -, h5 | h5 | ⟨p, q, hp, -, -⟩⟩
    · exact ⟨a, h1, h2, .inr (.inl h5)⟩
    · exact ⟨a, h1, h2, .inl ⟨hc, h3, h4, .inl h5⟩⟩
    · cases hp; exact ⟨a, h1, h2, .inl ⟨hc, h3, h4, .inr ⟨q, h5, hq⟩⟩⟩
    · exact ⟨a, h1, h2, .inr (.inl h5)⟩
    · exact ⟨a, h1, h2, .inr (.inr h5)⟩
    · cases hp
  subst hs
  refine ⟨CoordRuns.le_append .., trivial, ?_, fun j' _ ne => ⟨(·.other sp (List.subset_append_left _ _) ha ne.symm),
    fun _ h => h.other sp (List.subset_append_left _ _) ha ne.symm⟩⟩
  dsimp only
  rw [answer_wave, ha]
  dsimp only
  rcases hkept with ⟨hc, hd', ho, kept⟩ | kept | kept
  rotate_left
  · rw [kept]; exact .inl ⟨rfl, rfl⟩
  · rw [kept]; exact .inl ⟨rfl, rfl⟩
  obtain ⟨q, kept, hq⟩ : ∃ q, a.result = some (some q) ∧ pool.Covers q := kept.elim (fun k => ⟨pool, k, .refl _⟩) id
  rw [kept]
  dsimp only
  split_ifs
  swap
  · exact .inl ⟨rfl, rfl⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  have fs := settle_frame (g := g) z.2.1.runs.length ((fun _ => none) <$> signing a.transcript.task a.party q ts msg)
    (z.2.1.waved (c a.party) a q ts msg)
  refine .inr (.inr ⟨trivial, fun y hy => ?_, ?_⟩)
  · cases hy
    refine ⟨List.mem_append_left _ hc, a.left q ts, (fs.2.2 _ lt.ne).trans ?_, rfl, hd', ho, .inr (.inr ⟨_, _, rfl, rfl, hq.left ts⟩)⟩
    exact (List.getElem?_append_left (by rwa [List.length_set])).trans (List.getElem?_set_self lt)
  · subst hd' hd
    rw [← Fast.Name.signing_congr hq hts]
    refine settle_spec (a := a.wave ts msg) _ (waved_get ..) rfl ho (List.mem_append_right _ ?_)
    rw [fs.2.1]
    simp [State.waved]

end MoulinHelped
