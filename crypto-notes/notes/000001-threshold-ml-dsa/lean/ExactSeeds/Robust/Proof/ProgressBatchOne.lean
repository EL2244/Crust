import ExactSeeds.Robust.Proof.ProgressBatchActs
/-! Progress: one batch is named, joined, goes on and passes. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Batch
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open Protocol (partsOf newOf)
variable {Y : Scene} {w w' w'' : Desk Y} {m m' : Y.X.Mem}

theorem cells_congr {t t' : Y.G.Streams} (e : t'.acct = t.acct) (j c) : cells (Y.μ.mix t') j c = cells (Y.μ.mix t) j c := by
  funext x
  rcases x with ⟨i, g, k | k⟩ <;> simp only [cells, Streams.mix, e]
/-- Signed summaries keep their value zero. -/
theorem Held.signs (h : Held w w') (b : Base m w) : ∀ j sm, w'.m.signed j sm → ∃ y, Y.T (.summary y) = some sm ∧ y.j = j ∧ Acc.Firm w'.m y ∧
    ∀ c, y.Δ c (w'.held j, cells (Y.μ.mix w'.m.streams) j c) = 0 := fun j sm s => by
  have k := h.kept b.known
  obtain ⟨y, e, e', f, z⟩ := b.signed j sm (h.signed ▸ s)
  exact ⟨y, e, e', k.firm f, fun c => by rw [cells_congr k.acct, ← f _ _ (k.match j), z]⟩

/-- What one batch with the request `q` and the digest `g` changes. -/
structure Made (m : Y.X.Mem) (x : Y.G.Job Y.ρ) (q : BatchReq Y.Γ.N) (g : Y.G.Dg) (w w' : Desk Y) : Prop where
  held : Held w w'
  base : Base { m with reqs := m.reqs ++ [q], digest := update m.digest m.reqs.length (some g) } w'
  drawn : (g, w.L.plan) ∈ Y.drawn
  trace : w'.L = { w.L with drawn := (g, w.L.plan) :: w.L.drawn, asked := w.L.asked ++ [(m.reqs.length, w.L.last)] }
  tl : w'.tl = w.tl
  mem : w'.m.tasks = w.m.tasks ∧ w'.m.ended = w.m.ended ∧ w'.m.trail = w.m.trail
  shown : w'.m.shown g ∧ ∀ i, w'.m.streams.mask (g, i) = x.mask i ∧ ∀ k, w'.m.streams.blind ((g, i), k) = x.blind (i, k)
  named : ∀ l c z, w'.m.named l c z = if Shares.Wire.batch c z = some m.reqs.length then x.points l c z else w.m.named l c z
  batches : w'.st.batches = w.st.batches ++ [⟨q, true, false, true⟩]
  count : w'.st.count = w.st.count + q.attempts.length
  given : w'.st.given = w.st.given
  party : ∀ j, w'.st.party j =
    if j ∈ q.prep \ Y.X.C then (joinAt (w.st.party j) m.reqs.length q).verdict m.reqs.length q true else w.st.party j
  values : ∀ z : Name, z.1 ≠ m.reqs.length → w'.st.values.kept z = w.st.values.kept z ∧ w'.st.values.fresh z = w.st.values.fresh z ∧
    w'.st.values.parts z = w.st.values.parts z

theorem batch_spec {x : Y.G.Job Y.ρ} {q : BatchReq Y.Γ.N} {z} {named : ℕ → Vec 6 ℤ} (B : Base m w) (big : 2 * Y.Γ.f + 1 ≤ #q.prep)
    (new : ∀ k, (partsOf q k).Nodup ∧ ∀ y ∈ partsOf q k, y.1 = m.reqs.length ∧ y.2 < newOf q k)
    (cap : w.st.count + q.attempts.length ≤ Y.cap) (range : ∀ g p, 0 ≤ named g p ∧ named g p ≤ Y.Γ.f * 1023)
    (run : Runs (batch Y.H Y.E m x q z named) w m' w') :
    ∃ g, m' = { m with reqs := m.reqs ++ [q], digest := update m.digest m.reqs.length (some g) } ∧ Made m x q g w w' := by
  have len : w.st.batches.length = m.reqs.length := by rw [← B.reqs, B.good.book.reqs, List.length_map]
  have unpassed : ¬ w.m.passed m.reqs.length := fun p => by
    obtain ⟨_, e, -⟩ := (B.good.book.passed _).1 p
    have := (List.getElem?_eq_some_iff.1 e).1
    omega
  have ne : (q.prep \ Y.X.C).Nonempty := by
    have a : #q.prep - #Y.X.C ≤ #(q.prep \ Y.X.C) := le_card_sdiff Y.X.C q.prep
    have b : #Y.X.C ≤ Y.Γ.f := Acc.few Y.X
    exact card_pos.1 (by omega)
  unfold batch at run
  obtain ⟨_, w₁, r₁, s₁⟩ := runs_bind.1 run
  have h₁ := held_of (runs_tell.1 r₁) B.good id
  have e₁ := ask_name (runs_tell.1 r₁)
  obtain ⟨_, w₂, r₂, s₂⟩ := runs_bind.1 s₁
  have at₁ : (w.st.batches ++ [⟨q, false, false, false⟩])[m.reqs.length]? = some ⟨q, false, false, false⟩ := by
    rw [← len]; exact List.getElem?_concat_length
  obtain ⟨h₂, off, e₂⟩ := all_join (w := w₁) (B := ⟨q, false, false, false⟩) h₁.good (by rw [e₁]; exact at₁) big
    (fun j => by rw [e₁]; exact B.joined j _ le_rfl) new r₂
  obtain ⟨y, w₃, r₃, s₃⟩ := runs_bind.1 s₂
  have a₃ := runs_tell.1 r₃
  have h₃ := held_of a₃ h₂.good id
  obtain ⟨g, rfl, e₃⟩ := ask_offer a₃ (by rw [e₂, e₁]; exact B.known)
  have suffix : (g, w.L.plan) :: w.L.drawn <:+ Y.drawn := by have := a₃.2.2; rw [e₃, e₂, e₁] at this; exact this
  have fresh : g ∉ w.L.drawn.map (·.1) := (List.nodup_cons.1 (Y.calm.single.sublist (suffix.sublist.map _))).1
  have unshown : ¬ w.m.shown g := fun s => fresh (B.shown g s)
  obtain ⟨_, w₄, r₄, s₄⟩ := runs_bind.1 s₃
  have h₄ := held_of (runs_tell.1 r₄) h₃.good id
  obtain ⟨v, ow, hv, e₄⟩ := ask_go (o := ⟨m.reqs.length, z, named, x.mask, x.blind⟩) (B := ⟨q, false, false, false⟩) (runs_tell.1 r₄)
    (by rw [e₃]; simp only [Mem.offer, update_self]) (by rw [e₃, e₂, e₁]; exact at₁) (by
      rw [e₃, e₂, e₁]
      exact ⟨rfl, big, fun j hj hc => by simp [putAll, joinAt, hj, hc], cap, range⟩)
  obtain ⟨_, w₅, r₅, s₅⟩ := runs_bind.1 s₄
  have set (D D' : Protocol.Batch Y.Γ.N) : (w.st.batches ++ [D]).set m.reqs.length D' = w.st.batches ++ [D'] := by
    rw [← len, List.set_append_right _ _ le_rfl, Nat.sub_self]; rfl
  obtain ⟨h₅, e₅⟩ := all_verdict (w := w₄) (B := ⟨q, true, false, false⟩) h₄.good
    (by rw [e₄, e₃, e₂, e₁]; dsimp only [putAll]; rw [set, ← len]; exact List.getElem?_concat_length) ⟨rfl, rfl⟩
    (fun j hj => by rw [e₄, e₃, e₂, e₁]; simp only [putAll, if_pos hj, joinAt, update_self]) ne r₅
  obtain ⟨rfl, rfl⟩ := runs_pure.1 s₅
  have h := h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  have k := h.kept B.known
  rw [e₄, e₃, e₂, e₁, Acc.judged, if_pos ⟨rfl, unpassed⟩] at e₅
  dsimp only [putAll, Mem.name, Mem.offer] at e₅ hv
  rw [set, set] at e₅
  rw [e₃, e₂, e₁] at hv
  have party (j) : w'.st.party j =
      if j ∈ q.prep \ Y.X.C then (joinAt (w.st.party j) m.reqs.length q).verdict m.reqs.length q true else w.st.party j := by
    rw [e₅]; dsimp only; split_ifs <;> rfl
  refine ⟨g, rfl, h, ⟨h.good, by rw [e₅, B.reqs], by rw [e₅, B.digest], k.known, fun l c z e => ?_, fun d s => ?_,
    ⟨k.word.trans B.streams.1, k.tally.trans B.streams.2.1, k.acct.trans B.streams.2.2⟩, B.offers, fun b d e => ?_, fun b b' d e e' => ?_,
    h.signs B, by rw [h.proved, h.signed]; exact B.proved, fun r hr a ha => ?_, fun j b l => ?_⟩, suffix.subset List.mem_cons_self, by rw [e₅], by rw [e₅],
    by rw [e₅]; exact ⟨rfl, rfl, rfl⟩, ?_, fun l c z => by rw [e₅], by rw [e₅], by rw [e₅], by rw [e₅], party, by rw [e₅]; exact hv⟩
  · rw [e₅]
    exact (if_neg (by simp [e])).trans (B.key l c z e)
  · rw [e₅] at s ⊢
    by_cases e : d = g
    · simp [e]
    · exact List.mem_cons_of_mem _ (B.shown d (by simpa [e] using s))
  · rw [e₅]
    by_cases c : b = m.reqs.length
    · subst c
      obtain rfl : g = d := by simpa using e
      simp
    · have := B.drawn b d (by simpa [c] using e)
      exact ⟨by simp; omega, List.mem_cons_of_mem _ this.2⟩
  · by_cases c : b = m.reqs.length <;> by_cases c' : b' = m.reqs.length <;> simp only [c, c', update_self, update_of_ne, ne_eq,
      not_false_eq_true, Option.some.injEq] at e e' ⊢
    · exact (fresh (e ▸ (B.drawn _ _ e').2)).elim
    · exact (fresh (e' ▸ (B.drawn _ _ e).2)).elim
    · exact B.single _ _ _ e e'
  · rw [e₅] at hr ⊢
    exact (B.started r hr a ha).imp_left fun l => by simp; omega
  · have l : m.reqs.length + 1 ≤ b := by simpa using l
    rw [party]
    split_ifs
    · simpa [Local.verdict, joinAt, update_of_ne (show b ≠ m.reqs.length by omega)] using B.joined j b (by omega)
    · exact B.joined j b (by omega)
  · rw [e₅]
    exact ⟨by simp, fun i => ⟨if_pos ⟨rfl, unshown⟩, fun _ => if_pos ⟨rfl, unshown⟩⟩⟩
end ExactSeeds.Robust.Proof.Progress.Batch
