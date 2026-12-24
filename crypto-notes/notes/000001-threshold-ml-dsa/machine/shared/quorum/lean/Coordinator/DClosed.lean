import Coordinator.DGood
/-! think draws all that follows. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {K K' : Nat → Prop} {a : Bytes}
attribute [local irreducible] decode valsRead readQ under asm pickSeed evalH

theorem cl_cond (hs : SOk s) (v : PartySlotWf s D i h) (c : h.ent (2 + j) ≠ none) :
    j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0]) := by
  cases j with
  | zero => exact ⟨hs.n.1, (v.chain.2.2.2.2 c).2.1, .inl rfl⟩
  | succ m =>
    obtain ⟨l, e⟩ := v.deep m (by rwa [show 2 + (m + 1) = 3 + m by omega] at c)
    have am := (v.keys m l).2.1
    rw [show 1 + (m + 1) = 2 + m by omega]
    exact ⟨am.2.elim (·.2) fun z => absurd (by rw [e]; rfl) z.1, am.1, .inr e⟩
theorem cl_pass (a : Thinks o s D D' K) (i : Place) : (D'.partySlot i).pass = (D.partySlot i).pass :=
  congrArg (·.2.2.2.2.2.2.2.2.2.2.2.2.1) (a.ctl.2 i)
theorem cl_other (hs : SOk s) (hX : X.Nodup ∧ 2 * s.f < X.length) (i : Place) : ∃ u ∈ X, u ≠ i := Classical.byContradiction fun n => by
  have := hX.1.length_le_of_subset (l₂ := [i]) fun u m => List.mem_singleton.2 (Classical.byContradiction fun z => n ⟨u, m, z⟩)
  have := hs.f.1; have := hX.2
  simp only [List.length_singleton] at *; omega
theorem cl_gz (i : Place) : ((gather o s D).partySlot i).z = (D.partySlot i).z := by
  unfold gather
  dsimp only
  split
  · rfl
  split
  · unfold PhaseCoord.brand; dsimp only; split <;> rfl
  · rfl
  · rfl
variable (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D)
include F w t
theorem cl_rows (am : Aim s D j) (c : CalmV o s V (s.S.foldl (fun D l => row o s D j l) D))
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) (hi : i ∈ X) (e : (D.partySlot i).ent (2 + j) ≠ none)
    (p : ∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true) : j < ((s.S.foldl (fun D l => row o s D j l) D).partySlot i).keys.length := by
  have m := (hX.2.2 i hi).1
  obtain ⟨A, B, z⟩ := List.append_of_mem m
  have sA : A ⊆ s.S := z ▸ List.subset_append_left ..
  have sB : B ⊆ s.S := fun u y => z ▸ List.mem_append_right _ (List.mem_cons_of_mem _ y)
  have q : s.S.foldl (fun D l => row o s D j l) D =
      B.foldl (fun D l => row o s D j l) (row o s (A.foldl (fun D l => row o s D j l) D) j i) :=
    (congrArg (List.foldl (fun D l => row o s D j l) D) z).trans (by rw [List.foldl_append, List.foldl_cons])
  rw [q] at c ⊢
  have a1 := rows_thinks w am sA
  have a2 := row_thinks a1.wf (a1.grow.aim am) m
  have a3 := rows_thinks a2.wf (a2.grow.aim (a1.grow.aim am)) sB
  exact Nat.lt_of_lt_of_le (row_finds F a1.wf (rows_true F w t am sA (c.mono (a2.grow.trans a3.grow))) (a1.grow.aim am) hX hi
    ((a1.grow.partySlot i).ent_ne e) fun u y n => ((a1.grow.partySlot i).marks j u).1 (p u y n)) (a3.grow.partySlot i).keys.length_le
theorem cl_eq (c : j < s.n ∧ D.C (1 + j) ≠ none ∧ (j = 0 ∨ val D (1 + j) 0 = [0])) (e : (sift s D (2 + j)).C (2 + j) ≠ none) :
    level o s D j = { sift s D (2 + j) with chalIx := 6, done := true } ∨ ∃ G, Thinks o s D G (fun _ => False) ∧ True' o s hon V G ∧ Aim s G j ∧
      level o s D j = s.S.foldl (fun D l => row o s D j l) G := by
  have a := sift_bit w c
  have g := chalIx_true F a.wf (sift_true F w t (by omega)) e
  have g' := chalIx_thinks a.wf (by have := F.sheet.n.2.1; omega) e
  unfold level
  rw [if_neg (by rw [t.chalIx.1]; exact fun z => z.elim nofun fun z => z ⟨c.1, Option.isSome_iff_ne_none.2 c.2.1, c.2.2⟩)]
  dsimp only at g g' ⊢
  rw [if_neg e, if_neg fun z => g.1.elim z.1 (·.elim z.2.1 z.2.2)]
  split
  · exact .inl rfl
  · next z => exact .inr ⟨_, a.trans (g'.2 g.1 z).1, g.2.2, (g'.2 g.1 z).2, rfl⟩
theorem cl_after (a : Thinks o s (level o s D j) D' K) (hK : ¬ K (2 + j)) (hj : j < 3) (c : CalmV o s V D')
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) : ((∀ i ∈ X, (D'.partySlot i).ent (2 + j) ≠ none) → D'.C (2 + j) ≠ none) ∧
    ∀ i ∈ X, (D'.partySlot i).ent (2 + j) ≠ none → (∀ u ∈ X, u ≠ i → (D'.partySlot i).pass j u = true) → D'.chalIx = 6 ∨ j < (D'.partySlot i).keys.length := by
  have b := level_thinks w hj
  have en : ∀ i, (D'.partySlot i).ent (2 + j) = (D.partySlot i).ent (2 + j) := fun i => (a.ent i _ hK).trans (b.ent i _ (by omega))
  simp only [en, cl_pass a, cl_pass b]
  refine ⟨fun e => a.grow.ne ?_, fun i hi e p => ?_⟩
  · obtain ⟨i, hi, -⟩ := cl_other F.sheet ⟨hX.1, hX.2.1⟩ 0
    have cd := cl_cond F.sheet (w.partySlot i (hX.2.2 i hi).1) (e i hi)
    have y := sift_finds F w t (k := 2 + j) (by omega) hX e
    rcases cl_eq F w t cd y with z | ⟨G, g1, -, g3, z⟩ <;> rw [z]
    · exact y
    · exact (rows_thinks g1.wf g3 fun _ m => m).grow.ne g3.1
  · obtain ⟨u, hu, ne⟩ := cl_other F.sheet ⟨hX.1, hX.2.1⟩ i
    have v := w.partySlot i (hX.2.2 i hi).1
    have cd := cl_cond F.sheet v e
    rcases cl_eq F w t cd ((sift_bit w cd).grow.ne (v.marks j u (.inl (p u hu ne))).2.2.2.2) with z | ⟨G, g1, g2, g3, z⟩
    · have y : (level o s D j).chalIx = 6 := by rw [z]
      exact .inl ((a.grow.chalIx.1 (by omega)).trans y)
    · refine .inr (Nat.lt_of_lt_of_le ?_ (a.grow.partySlot i).keys.length_le)
      have c' := c.mono a.grow
      rw [z] at c' ⊢
      exact cl_rows F g1.wf g2 g3 c' hX hi ((g1.grow.partySlot i).ent_ne e) fun u y n => ((g1.grow.partySlot i).marks j u).1 (p u y n)
omit F w t in
theorem think_closed (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : CalmV o s V (think o s D))
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) : Closed (think o s D) X := by
  have a0 := (peels_thinks (X := s.S) w fun _ m => m).1
  have k0 := sift_zero a0.wf
  obtain ⟨i, hi, -⟩ := cl_other F.sheet ⟨hX.1, hX.2.1⟩ 0
  have m := (hX.2.2 i hi).1
  have pk := think_pick F.sheet w
  have ea := fun z u (hu : u ∈ X) => good_early w (a0.trans (k0.mono nofun)) z (hX.2.2 u hu).1
  rw [think_eq] at c pk ⊢
  dsimp only at c pk ⊢
  have t0 := fun c => peels_true (X := s.S) F w t (fun _ m => m) c
  generalize s.S.foldl (peel o s) D = A at *
  split
  · next z =>
    rw [if_pos z] at c
    have no := fun u hu j y => (good_two (j := j) (k0.wf.partySlot u (hX.2.2 u hu).1) y).1 (ea z u hu).2.1
    have v := k0.wf.partySlot i m
    exact ⟨fun e => sift_finds F a0.wf (t0 (c.mono k0.grow)) (by omega) hX fun u y => k0.ent u 0 id ▸ e u y,
      fun e => absurd (ea z i hi).1 (e i hi), fun j e => (no i hi j (e i hi)).elim, fun j u hu _ e => (no u hu j e).elim,
      fun e => (no i hi 0 (v.keys 0 (by rw [(v.z (e i hi)).2]; omega)).1).elim, fun u hu e => absurd e (ea z u hu).2.2⟩
  next z =>
  rw [if_neg z] at c pk
  replace pk := pk z
  replace z := (a0.grow.trans k0.grow).ne z
  obtain ⟨a1, p⟩ := lead_thinks k0.wf z
  have t1 := fun c => lead_true F k0.wf (sift_true (k := 0) F a0.wf (t0 (CalmV.mono c k0.grow)) (by omega)) z
  replace z := p.1
  generalize lead o s (sift s A 0) = E at *
  have a2 := sift_one a1.wf p
  have a3 := level_thinks (j := 0) a2.wf (by omega)
  have a4 := level_thinks (j := 1) a3.wf (by omega)
  have a5 := level_thinks (j := 2) a4.wf (by omega)
  have a6 := gather_thinks a5.wf
  have b5 := (a5.mono (K' := (5 ≤ ·)) fun _ e => by omega).trans (a6.mono nofun)
  have b4 := (a4.mono (K' := (4 ≤ ·)) fun _ e => by omega).trans (b5.mono fun _ e => by omega)
  have b3 := (a3.mono (K' := (3 ≤ ·)) fun _ e => by omega).trans (b4.mono fun _ e => by omega)
  have b2 := (a2.mono (K' := (3 ≤ ·)) nofun).trans b3
  have n := F.sheet.n
  replace t1 := t1 (c.mono (a1.grow.trans b2.grow))
  have t2 := sift_true (k := 1) F a1.wf t1 (by omega)
  have t3 := level_true F a2.wf t2 (c.mono b4.grow)
  have t4 := level_true F a3.wf t3 (c.mono b5.grow)
  have t5 := level_true F a4.wf t4 (c.mono a6.grow)
  have l0 := cl_after F a2.wf t2 b4 (by omega) (by omega) c hX
  have l1 := cl_after F a3.wf t3 b5 (by omega) (by omega) c hX
  have l2 := cl_after F a4.wf t4 a6 id (by omega) c hX
  refine ⟨fun _ => b2.grow.ne z, fun e => b3.grow.ne (sift_finds F a1.wf t1 (by omega) hX fun u y => b2.ent u 1 (by omega) ▸ e u y),
    fun j e => ?_, fun j u hu y e p => ?_, fun e => gather_finds F a5.wf t5 hX fun u y => cl_gz (o := o) (s := s) u ▸ e u y, fun _ _ _ => pk⟩
  · have := (cl_cond F.sheet (a6.wf.partySlot i m) (e i hi)).1
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact l0.1 e
    · exact l1.1 e
    · exact l2.1 e
  · have := (a6.wf.up.2 j y).1
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact l0.2 u hu e p
    · exact l1.2 u hu e p
    · exact l2.2 u hu e p
end Threshold.Moulin.Out
