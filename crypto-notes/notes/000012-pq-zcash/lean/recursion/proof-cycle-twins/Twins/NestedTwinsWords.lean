import Twins.UnfoldingLastStep
/-! Nested twins, and TVLast given the words of the last node, with the end AlwaysLast. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D0 : L T}
/-- c sits in a slot of words that TVLast accepts on logged calls -/
def AccLast (S : Sys T) (b : Com T) (D : L T) (c : Node T) : Prop :=
  ∃ i rk w Rs A', run (get D) (S.TVLast b i rk w Rs) = some A' ∧ c ∈ w.kids
theorem TVLast_soundE (H : S.SoundBoth b) (k : S.Keys D) (h : Free S.Ev D) {i rk w Rs A'}
    (r : run (get D) (S.TVLast b i rk w Rs) = some A') : ∀ c ∈ w.kids, S.AccC b D c := by
  simp only [TVLast, run_bind_some, run_test] at r
  obtain ⟨l, a, _, f, _, ⟨e, t⟩, v⟩ := r
  have s : ∀ c ∈ w.kids, S.Semi D c ((get l c).getD (S.zero, [])) := fun c m => ⟨vers_ok a c m, by
    cases q : S.leaf c.id with
    | true => exact ⟨by simp [H.noclaim _ _ _ q], by simp [q]⟩
    | false => exact foldout H.toBase k h e (fun c hc => ⟨by simpa using (List.mem_filter.1 hc).2,
        vers_ok a c (List.mem_filter.1 hc).1⟩) f t c (by simp [m, q])⟩
  obtain ⟨-, Y, y1, y2, y3⟩ := visitBoth_rawE H k h (fun j m => let ⟨c, m, e⟩ := List.mem_map.1 m; ⟨c, _, s c m, e.symm⟩) v
  exact fun c m => ⟨⟨_, s c m⟩, _, shown_seenE H k h, _, s c m, Y, fun j y => let ⟨n, x, e, f⟩ := y2 j y
    ⟨⟨x, f⟩, y3 _ (List.mem_toFinset.2 (List.mem_map.2 ⟨_, get_mem e, rfl⟩)) n⟩, y1 _ (List.mem_map.2 ⟨c, m, rfl⟩)⟩

theorem Settled.accG (H : S.Sound) (k : S.Keys D) (h : Free S.Ev D) {u} (x : S.Settled D u) : S.AccG D u :=
  ⟨x.imp fun _ => And.left, S.Settled D, x, fun _ _ y _ => let ⟨W, z, f, c⟩ := y.step H k h
    ⟨W, f.tab, f.valid.imp fun _ a => ⟨a.1, a.2.1⟩, fun q m => let ⟨v, a, o, _⟩ := f.gates q m
      ⟨v, h.get_mono (older_suffix D z) _ _ a, o⟩, fun y m => (c y m).1⟩⟩
variable [Fintype T.V] [Nonempty T.V] {J α : Type} [Fintype J] {fam : T.PD → J} {p εf : ℝ} {ε : J → ℝ} {t : J → ℕ}
  {a Q : ℕ} {P : P T α} (R : S.RareRows fam p ε t εf a) (K : S.Keys D0) (f : Free S.EvLast D0) (s : S.Upto S.EvLast P D0 Q)
include R K f s
/-- **Nested twins**: the end AlwaysLast for AccN. -/
theorem nested_twins_end (H : S.Sound) (N : S.Nested) : pr P D0 (fun E => ¬ S.AlwaysLast S.AccN D0 E) ≤ kapRows p ε t εf a Q + Q * p :=
  (pr_mono fun _ _ _ n g => n (.of H.toBase K g fun _ _ k h _ ⟨_, x⟩ =>
    (Settled.of_TVn H N k (freeLast h) x).accG H k (freeLast h))).trans (eventLast_le R f s)
/-- TV is given the words of the last node -/
theorem twin_words (H : S.SoundBoth b) : pr P D0 (fun E => ¬ S.AlwaysLast (S.AccLast b) D0 E) ≤ kapRows p ε t εf a Q + Q * p :=
  (pr_mono fun _ _ _ n g => n (.of H.toBase K g fun _ _ k h _ ⟨_, _, _, _, _, x, m⟩ =>
    (TVLast_soundE H k (freeLast h) x _ m).accG H k (freeLast h))).trans (eventLast_le R f s)
end LazyTwins.Sys
