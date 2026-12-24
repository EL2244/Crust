import ExactSeeds.Robust.Proof.ProgressBatchOne
/-! Progress: the start of the game, and the approval and the two batches of a job. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {J : Turn Y} {m m' : Y.X.Mem} {w w' : Desk Y} {u u' v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins}
  {o o' : Y.G.H → Y.G.Answer Y.ρ} {h h' : Pledge Y} {x : Y.G.Test} {j : Y.G.H}
theorem fix_rest {y} (a : Asks (.fix Y.known Y.key) Desk.start y w) : Rest (Mem.start _ _) w ∧ w.st.count = 0 := by
  have h := Batch.held_of a Acc.Good.start id
  obtain rfl := Batch.ask_fix a
  exact ⟨⟨⟨h.good, rfl, rfl, nofun, fun _ _ _ e => if_pos e, nofun, ⟨rfl, rfl, rfl⟩, fun _ => rfl, nofun, nofun, nofun, nofun, nofun,
    fun _ _ _ => rfl⟩, fun _ _ => ⟨⟨fun _ => rfl, rfl, rfl⟩, rfl, fun _ e => (e rfl).elim, nofun⟩, nofun⟩, rfl⟩
/-- The job has enough members, an admitted message and summands in range. -/
def Proper (x : Y.G.Job Y.ρ) : Prop := 2 * Y.Γ.f + 1 ≤ #x.O ∧ Y.Γ.admits x.msg ∧ ∀ g p, 0 ≤ x.named g p ∧ x.named g p ≤ Y.Γ.f * 1023
/-- The message of a job whose first batch has the number `b`. -/
def turnOf (b : ℕ) (x : Y.G.Job Y.ρ) (p : Proper x) : Turn Y where
  b := b
  r := ⟨x.msg, x.O, [(b, 0)], [(b + 1, 0)], fun _ => x.slot, fun _ => x.slot⟩
  lay := x.lay
  panel := (x.O.toList.take (Y.Γ.f + 1)).toFinset
  attempts := rfl
  gates := rfl
  slots := rfl
  large := p.1
  sub := fun _ h => mem_toList.1 (List.mem_of_mem_take (List.mem_toFinset.1 h))
  card := by
    rw [List.toFinset_card_of_nodup ((nodup_toList _).sublist (List.take_sublist ..)), List.length_take, length_toList]
    have := p.1
    omega
theorem ready {x : Y.G.Job Y.ρ} (p : Proper x) (R : Rest m w) (cap : w.st.count < Y.cap) {w₁ w₂ w₃ m₁ m₂}
    (r₁ : Runs (toAll Y.H Y.E x.O fun j => .plain (.approve j x.msg)) (w.planned (planOf Y.known Y.key x)) o w₁)
    (r₂ : Runs (batch Y.H Y.E m x ⟨x.O, none, 1, 1, 0, [((m.reqs.length, 0), (m.reqs.length, 0))]⟩ x.z 0) w₁ m₁ w₂)
    (r₃ : Runs (batch Y.H Y.E m₁ x ⟨x.O, none, 0, 0, 1, []⟩ x.z' x.named) w₂ m₂ w₃) :
    (turnOf m.reqs.length x p).Ready m₂ w₃ ∧ w₃.st.count ≤ w.st.count + 1 ∧ Later m.reqs.length w w₃ ∧
      w₃.st.values.parts (m.reqs.length, 0) = ((m.reqs.length, 0), (m.reqs.length, 0)) ∧
      w₃.L.asked = w.L.asked ++ [(m.reqs.length, x.msg), (m.reqs.length + 1, x.msg)] ∧
      m₂.reqs = m.reqs ++ [⟨x.O, none, 1, 1, 0, [((m.reqs.length, 0), (m.reqs.length, 0))]⟩, ⟨x.O, none, 0, 0, 1, []⟩] ∧
      ∀ b, m.digest b ≠ none → m₂.digest b ≠ none := by
  have B := R.base
  have B₀ : Base m (w.planned (planOf Y.known Y.key x)) :=
    ⟨B.good, B.reqs, B.digest, B.known, B.key, B.shown, B.streams, B.offers, B.drawn, B.single, B.signed, B.proved, B.started, B.joined⟩
  have ne : (x.O \ Y.X.C).Nonempty := by
    have a : #x.O - #Y.X.C ≤ #(x.O \ Y.X.C) := le_card_sdiff Y.X.C x.O
    have b : #Y.X.C ≤ Y.Γ.f := Acc.few Y.X
    have := p.1
    exact card_pos.1 (by omega)
  obtain ⟨h₁, e₁⟩ := Batch.all_approve B₀.good ne r₁
  have party₁ (j) : w₁.st.party j =
      if j ∈ x.O \ Y.X.C then { w.st.party j with approves := x.msg :: (w.st.party j).approves } else w.st.party j := by rw [e₁]; rfl
  have B₁ : Base m w₁ := by
    have s := h₁.signs B₀
    have g := h₁.good
    have joined (j b) (l : m.reqs.length ≤ b) : (w₁.st.party j).joined b = none := by
      rw [party₁]; split_ifs <;> exact B.joined j b l
    rw [e₁] at s g joined ⊢
    exact ⟨g, B.reqs, B.digest, B.known, B.key, B.shown, B.streams, B.offers, B.drawn, B.single, s, B.proved, B.started, joined⟩
  have count₁ : w₁.st.count = w.st.count := by rw [e₁]; rfl
  obtain ⟨g₁, rfl, M₁⟩ := Batch.batch_spec B₁ p.1 (fun k => by cases k <;> simp [Protocol.partsOf, Protocol.newOf])
    (by rw [count₁]; exact cap) (fun _ _ => ⟨le_rfl, by positivity⟩) r₂
  obtain ⟨g₂, rfl, M₂⟩ := Batch.batch_spec M₁.base p.1 (fun k => by cases k <;> simp [Protocol.partsOf])
    (by rw [M₁.count, count₁]; exact cap) p.2.2 r₃
  have k₂ := M₂.held.kept M₁.base.known
  have k := (h₁.trans (M₁.held.trans M₂.held)).kept B.known
  have len : w.st.batches.length = m.reqs.length := by rw [← B.reqs, B.good.book.reqs, List.length_map]
  have batches : w₃.st.batches = w.st.batches ++ [⟨⟨x.O, none, 1, 1, 0, [((m.reqs.length, 0), (m.reqs.length, 0))]⟩, true, false, true⟩,
      ⟨⟨x.O, none, 0, 0, 1, []⟩, true, false, true⟩] := by
    rw [M₂.batches, M₁.batches, e₁, List.append_assoc]; rfl
  have trace : w₃.L = { w.L with plan := planOf Y.known Y.key x, drawn := w₃.L.drawn, last := w₃.L.last, asked := w₃.L.asked } := by
    rw [M₂.trace, M₁.trace, e₁]; rfl
  have may (j) (hj : j ∈ x.O \ Y.X.C) : MayStart w₃.st j (turnOf m.reqs.length x p).r := by
    refine ⟨(mem_sdiff.1 hj).1, p.1, nofun, List.nodup_singleton _, List.nodup_singleton _, ⟨nofun, Subset.rfl⟩, ?_, ?_, ?_, p.2.1, ?_⟩
    · simp [turnOf, M₂.party, M₁.party, hj, Local.verdict, joinAt]
    · simp [turnOf, M₂.party, hj, Local.verdict, Protocol.partsOf, Protocol.newOf]
    · simp [turnOf, State.preparers, batches, ← len]
    · simp [turnOf, M₂.party, M₁.party, party₁, hj, Local.verdict, joinAt]
  have going : Going w₃.st m.reqs.length := ⟨_, by rw [batches, ← len]; simp; rfl, rfl⟩
  refine ⟨⟨M₂.base, ⟨Y.most, Y.most, List.nodup_singleton _, ?_, ?_⟩, ⟨⟨x.O, none, 1, 1, 0, [((m.reqs.length, 0), (m.reqs.length, 0))]⟩, ?_, rfl⟩, by simp [turnOf],
    ⟨_, M₁.drawn, ?_, fun j => ⟨?_, ?_, ?_, ?_, ?_⟩⟩,
    fun g => ?_, fun j z hz => ?_, fun j hj => ?_, by rw [trace]; exact fun r hr a ha => (B.started r hr a ha).1, may⟩,
    by rw [M₂.count, M₁.count, count₁]; rfl, ⟨by rewrite [M₂.given, M₁.given, e₁]; exact List.Subset.refl _, by rewrite [trace]; exact List.Subset.refl _,
    by rewrite [trace]; exact List.Subset.refl _, fun z l => ?_⟩, ?_, by rw [M₂.trace, M₁.trace, e₁]; simp [Desk.planned], by simp,
    fun b e => by simp only [update_apply]; split_ifs <;> first | exact e | nofun⟩
  · simp [turnOf]
  · simp [turnOf]
  · simp [turnOf]
  · simp [turnOf]
  · intro c z hz
    change (w₁.L.plan j).wire c z = w₃.m.named j c z
    rw [M₂.named, M₁.named, e₁]
    change (if _ then _ else _) = _
    rcases e : Shares.Wire.batch c z with _ | b
    · simpa using (B₀.key j c z e).symm
    · rcases hz b e with rfl | rfl <;> simp [turnOf]
  · have := (k₂.shown (g₁, 0) M₁.shown.1).2.1.trans (M₁.shown.2 0).1
    rw [e₁]
    simp only [Mem.store, store, this, Desk.planned, planOf]
  · intro i
    have := ((k₂.shown (g₁, 0) M₁.shown.1).2.2 i).trans ((M₁.shown.2 0).2 i)
    rw [e₁]
    simp only [Mem.store, store, this, Desk.planned, planOf]
  · rw [e₁]
    simp only [Mem.store, store, M₂.base.streams.1, Desk.planned, planOf]
  · rw [e₁]
    simp only [Mem.store, store, M₂.base.streams.2.1, Desk.planned, planOf]
  · obtain ⟨j, hj⟩ := ne
    have := M₂.base.good.book.pinned (may j hj) [x.lay] g
    unfold Mem.first Mem.tag at this ⊢
    rwa [M₂.base.reqs, M₂.base.digest] at this
  · obtain ⟨l, pin, c, lt⟩ := R.views j z hz
    refine ⟨l.mono (fun _ _ _ => id) (fun b g e => ?_) fun b e => ?_, k.pinned pin, c, lt⟩
    · have := (B.drawn b g e).1
      simp only [List.length_append, List.length_singleton]
      rwa [update_of_ne (by omega), update_of_ne (by omega)]
    · obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.1 e
      rw [List.append_assoc, List.getElem?_append_left (B.drawn b g e).1]
  · have M := R.mirror j hj
    have tasks : w₃.m.tasks = w.m.tasks := by rw [M₂.mem.1, M₁.mem.1, e₁]; rfl
    have trail : w₃.m.trail = w.m.trail := by rw [M₂.mem.2.2, M₁.mem.2.2, e₁]; rfl
    have tl : w₃.tl = w.tl := by rw [M₂.tl, M₁.tl, e₁]; rfl
    have runs : (w₃.st.party j).runs = (w.st.party j).runs ∧ (w₃.st.party j).audits = (w.st.party j).audits := by
      rw [M₂.party, M₁.party, party₁]
      split_ifs <;> exact ⟨rfl, rfl⟩
    refine ⟨⟨fun au => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [Desk.own, tasks, trail, tl, runs.1, runs.2]
    exacts [M.counted.tasks au, M.counted.runs, trace ▸ M.counted.opened, M.trail, M.seats, M.audits]
  · have a := M₁.values z l.ne
    have b := M₂.values z (by simp; omega)
    rw [e₁] at a
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩
  · exact M₂.base.good.book.parts (m.reqs.length, 0) ⟨x.O, none, 1, 1, 0, [((m.reqs.length, 0), (m.reqs.length, 0))]⟩ going
      (by rw [reqOf, batches, ← len]; simp)
end ExactSeeds.Robust.Proof.Progress
