import Refine.SeedEngine.Proof.Apart.Close
/-! # The plans of the builder are laid apart -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Laid
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The blocks that the regions of a stream fill, copies apart. -/
def filled (l : List Region) (u : Use) : ℕ := ((l.filter fun H => H.copy = none ∧ H.stream = u).map fun H => blocksOf H.unit H.len.val).sum
theorem filled_snoc (l : List Region) (G : Region) (u : Use) :
    filled (l ++ [G]) u = filled l u + if G.copy = none ∧ G.stream = u then blocksOf G.unit G.len.val else 0 := by
  unfold filled
  rw [List.filter_append, List.map_append, List.sum_append]
  split <;> simp [*]
theorem placed_apart (l : List Region) (hl : ∀ G ∈ l, unitBytes G.unit ≤ 8) (h : (l.map fun G => G.len.val + 1).sum < 2 ^ 32) :
    (∀ r < l.length, (placed l)[r]!.copy = none → endOf (placed l)[r]! ≤ filled (placed l) (placed l)[r]!.stream) ∧
    (∀ r r', r < r' → r' < l.length → (placed l)[r]!.stream = (placed l)[r']!.stream → (placed l)[r]!.copy = none → (placed l)[r']!.copy = none →
      endOf (placed l)[r]! ≤ (placed l)[r']!.start.val) ∧
    ∀ r < l.length, ∀ i ∈ (placed l)[r]!.copy, i.val < r → (placed l)[r]!.start = (placed l)[i.val]!.start := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l G ih =>
    rw [List.map_append, List.sum_append] at h
    have hl' := fun G hG => hl G (List.mem_append_left _ hG)
    obtain ⟨h1, h2, h3⟩ := ih hl' (by omega)
    obtain ⟨e1, e3, -⟩ := placed_all l
    have w : (word (filled (placed l) G.stream)).val = filled (placed l) G.stream :=
      word_val (by have := blocksIn'_le hl' G.stream; have : filled (placed l) G.stream = _ := e3 G.stream; omega)
    obtain ⟨H, e, s1, s2, s3⟩ : ∃ H : Region, placed (l ++ [G]) = placed l ++ [H] ∧ H.stream = G.stream ∧
        (H.copy = none → H.start.val = filled (placed l) G.stream) ∧ ∀ i ∈ H.copy, H.start = (placed l)[i.val]!.start := by
      refine ⟨_, placed_snoc l G, rfl, fun o => ?_, fun i o => ?_⟩
      · rw [show G.copy = none from o]; exact w
      · rw [show G.copy = some i from o]; rfl
    have old : ∀ r < l.length, (placed l ++ [H])[r]! = (placed l)[r]! := fun r hr => getElem!_snoc_lt _ (e1 ▸ hr)
    have new : (placed l ++ [H])[l.length]! = H := by rw [← e1, getElem!_snoc]
    rw [e, List.length_append, List.length_singleton]
    refine ⟨fun r hr => ?_, fun r r' a b => ?_, fun r hr => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
      · rw [old r hr, filled_snoc]
        exact fun o => (h1 r hr o).trans (Nat.le_add_right ..)
      · rw [new, filled_snoc]
        intro o
        rw [if_pos ⟨o, rfl⟩, endOf, s2 o, s1]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
      · rw [old r (a.trans b), old r' b]; exact h2 r r' a b
      · rw [old r a, new]
        intro x y z
        rw [s2 z, ← s1, ← x]; exact h1 r a y
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
      · rw [old r hr]
        intro i hi a
        rw [old _ (a.trans hr)]; exact h3 r hr i hi a
      · rw [new]
        intro i hi a
        rw [old _ a]; exact s3 i hi

theorem masking (s : Step) (U : ℕ) : InFamily (famOf s) U ↔ Masking s U := by
  unfold famOf Masking
  cases s.kind <;> simp [InFamily]
theorem Fresh.drawnOver {P : Plan} {w u y} {S : ℕ → Prop} (h : Fresh P w u y) (e : ∀ U, InFamily y U ↔ S U) : DrawnOver P w u S := by
  obtain ⟨a, r, i, b, d, e1, e2, e3⟩ := h
  exact ⟨a, r, i, b, d, e1, e2, e3 ▸ e⟩

theorem _root_.Refine.SeedEngine.Batch.Proof.laidApart_holds : LaidApart := by
  intro c n h P e
  obtain ⟨run, -⟩ := finish_ok h e
  obtain ⟨no, -⟩ := id (finish_some e)
  obtain rfl : (closed c).plan = P := by unfold finish at e; split at e; exacts [Option.some.inj e, nomatch e]
  have p := checked_lay (ok := True) h fun _ => no
  have s := (staged h).inv.1
  unfold closed at *
  generalize checked (weigh (linked (opening c))) = d at *
  have rl : (settle d).plan.regions.val.length = d.plan.regions.val.length := settle_length s
  have o : Over d.plan (settle d).plan := ⟨⟨le_rfl, fun _ _ => rfl⟩, ⟨rl.ge, fun r hr => by
    rw [settle_region s hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩, List.prefix_rfl⟩
  have q : Lay True (settle d).plan := p.grow o (fun r a b => by omega) (fun _ a => .inl a) (fun _ a => .inl a) rfl
  obtain ⟨-, a2, a3⟩ := placed_apart d.plan.regions.val (fun G hG => by
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hG
    exact Proof.region_eq hr ▸ (s.regions r hr).1.2) (by have := s.sums.2.1; have := s.small; omega)
  have sr := settle_regions s
  rw [show d.plan.regions.val.map (restream id) = d.plan.regions.val from List.map_id _] at sr
  rw [← sr, ← rl] at a2 a3
  generalize (settle d).plan = P at *
  refine ⟨a2, fun r hr i hi => ?_, fun w hw r a e => ?_, fun t ht a ha => (q.masks t ht a ha).imp (·.drawnOver (masking t)) ?_,
    fun f hf a ha => ((q.folds f hf).1 a ha).drawnOver fun _ => .rfl, fun f hf => ?_, fun l i hi => ?_⟩
  · obtain ⟨b, ⟨t1, t2, t3, t4, t5, t6, t7, t8, -⟩, z⟩ := q.copies r hr i hi
    exact ⟨⟨b, t1, t2, t3, t4, t5, t6, t7, a3 r hr i hi b, t8⟩, z⟩
  · have k := (run.plain.nodes w hw).2.2.2.2
    rw [e] at k
    exact ⟨k.1, k.2.1, fun w' hw' lt a' e' => run.draw.order w w' r a a' lt hw' e e'⟩
  · rintro ⟨kept, -, b, e, y⟩
    obtain ⟨-, r, i, k, e1, lt, e2⟩ := y trivial
    refine ⟨kept, b, r, i, k, e, e1, e2, ?_⟩
    exact ((((run.draw.units _ lt).resolve_left (by simp [e2])).resolve_left (by simp [e2])).resolve_left (by simp [e2])).elim
      (·.2.1 (by simp [e2])) (·.2.1)
  · obtain ⟨-, b, i, b1, b2⟩ := q.folds f hf
    exact ⟨b.drawnOver fun _ => .rfl, i, b1, fun w hw => let ⟨_, r, x, _, y⟩ := b2 w hw; ⟨r, x, y⟩⟩
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 l
    obtain ⟨-, a, b1, b2⟩ := q.coins x e i hi
    rw [coinPlace, e]
    exact ⟨_, b1, vec_nil, a, rfl, b2.drawnOver fun _ => .rfl⟩

end Refine.SeedEngine.Batch.Build.Laid
