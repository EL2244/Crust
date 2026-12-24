import LargeTables.Proof.Wire.Moves.StreamsDefs

/-! # Calls of Hash and tests keep the relation -/
noncomputable section
namespace LargeTables.Wire.Moves.Streams
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (Reads)
open LargeTables.Wire.Rare (cell_run)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {α β : Type} {B : Rec R} {U : Set (KeyAt p)} {M M' : Mem R} {T T' K K' : Cells R}

theorem Rel.first : Rel (R := R) C C' {} ∅ {} {} (fun _ => none) fun _ => none :=
  ⟨fun _ _ => rfl, ⟨rfl, rfl, rfl⟩, fun _ _ => by rw [if_neg (notMem_empty _)], fun _ _ _ => by rw [if_neg fun h => notMem_empty _ h.1],
    fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ => (if_neg fun h => h.1).symm, fun _ _ _ _ => (if_neg fun h => h.1).symm, fun _ _ _ _ => rfl⟩
theorem probed_plain {c : Cell R} (h : Probed c) : Plain c := by rcases c with _ | _ | _ | _ <;> first | trivial | exact h.elim
theorem Rel.probes (X) (h : Rel C C' B U M M' T T') (a : ∀ c, Probed c → K c = K' c) (b : ∀ c, ¬ Probed c → K c = T c ∧ K' c = T' c) (g : Grows T K) :
    Rel C C' { B with cleared := X } U M M' K K' := by
  have := h.move (K := K) (K' := K') ⟨fun c x => by
    by_cases y : Probed c
    exacts [a c y, (b c y).1.trans ((h.off c x).trans (b c y).2.symm)], fun c x => (b c fun y => x (probed_plain y)).1, g⟩
  exact ⟨this.1, this.2, this.3, this.4, this.5, this.6, this.7, this.8, this.9⟩
theorem Rel.reads (h : Rel C C' B U M M' T T') {q : OnCells R α} (r : Reads Plain q) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel C C' B U M M' r.2 r'.2) 1 0 (law q T) (law q T') :=
  (near_on r h.off).mono (fun _ _ k => ⟨k.1, h.move k.2.1⟩) le_rfl le_rfl
theorem reads_true (l : List (KeyAt p × R.K)) : Reads Plain (allTrue l) := by
  induction l with
  | nil => trivial
  | cons g l ih => exact ⟨trivial, fun _ => ih.bind fun _ => trivial⟩
theorem law_cell {c : Cell R} {x} (e : T c = some x) (f : c.Val → OnCells R α) : law (cell c >>= f) T = law (f x) T := by
  rw [law, lawWith_seq, cell_run, ro_some _ e, PMF.pure_bind]
/-- A call on one open key that is drawn. -/
theorem one_key {S : Side R} {z : Hash R} {c : KeyAt p} {k x : R.K} (g : guesses z = [(c, k)]) (s : Shaped z) (u : c ∈ S.opened)
    (e : T (.table (.key c.use c.view c.pos c.owner)) = some x) : law (second C C' (.hash z) S) T =
      law (if k = x then (fun y => (uncast z y, S)) <$> cell (.spot (spotOf z)) else (·, S) <$> cell (.table (.hash z))) T := by
  simp only [second, if_pos s, g, List.find?_cons, u, not_true, decide_false, List.find?_nil, allTrue, bind_assoc, pure_bind, and_true, keyCell]
  exact law_cell (c := .table (.key c.use c.view c.pos c.owner)) e _
theorem shut_key {S : Side R} {z : Hash R} {c : KeyAt p} {k : R.K} (g : guesses z = [(c, k)]) (u : c ∉ S.opened) : Reads Plain (second C C' (.hash z) S) := by
  simp only [second, g, List.find?_cons, u, not_false_iff, decide_true]
  split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
/-- The call at a spot with one key. -/
theorem at_spot {S : Side R} (h : Rel C C' B S.opened M M' T T') {z : Hash R} {c : KeyAt p} {k : R.K} (g : guesses z = [(c, k)]) (s : Shaped z)
    (drawn : c ∈ S.opened → T (.table (.key c.use c.view c.pos c.owner)) ≠ none ∧ T (.spot (spotOf z)) ≠ none)
    (set : M'.set z = if c ∈ S.opened ∧ T (.table (.key c.use c.view c.pos c.owner)) = some k then (T (.spot (spotOf z))).map (uncast z) else none) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel C C' B S.opened M M' r.2 r'.2) 1 0 (law (hashC C C' z M S) T) (law (hashC C C' z M' S) T') := by
  rw [hashC, hashC, h.mem.2.2, set]
  by_cases u : c ∈ S.opened
  · obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 (drawn u).1
    obtain ⟨y, e'⟩ := Option.ne_none_iff_exists'.1 (drawn u).2
    by_cases a : k = x
    · rw [if_pos ⟨u, a ▸ e⟩, e', Option.elim_none, one_key g s u e, if_pos a, ← bind_pure_comp, law_cell e']
      exact Coupled.pure ⟨rfl, h⟩
    · rw [if_neg fun b => a (Option.some.inj (b.2.symm.trans e)), Option.elim_none, one_key g s u e, one_key g s u ((h.off (.table (.key c.use c.view c.pos c.owner)) trivial).symm.trans e), if_neg a]
      exact h.reads ⟨trivial, fun _ => trivial⟩
  · rw [if_neg fun b => u b.1]
    exact h.reads (shut_key (C := C) (C' := C') g u)
theorem Rel.hash {S : Side R} (z : Hash R) (G : Good C B S.opened) (h : Rel C C' B S.opened M M' T T') :
    Coupled (fun r r' => r.1 = r'.1 ∧ Rel C C' B S.opened M M' r.2 r'.2) 1 0 (law (hashC C C' z M S) T) (law (hashC C C' z M' S) T') := by
  cases z with
  | wrap v j k =>
    refine at_spot h rfl trivial (fun u => ⟨h.drawnW v j u, ?_⟩) ((h.setW v j k).trans (if_congr .rfl Option.map_id'.symm rfl))
    have s := G.keys _ u
    have := h.wrap v j
    rw [if_pos ((G.opened v s.2.2).1 s.1)] at this
    obtain ⟨_, _, _, _, -, -, -, e⟩ := this
    exact fun x => nomatch e.symm.trans x
  | lock v i j k =>
    refine at_spot h rfl trivial (fun u => ⟨h.drawnL v i j u, ?_⟩) ((h.setL v i j k).trans (if_congr .rfl Option.map_id'.symm rfl))
    have s := G.keys _ u
    have := h.lock v i j
    rw [if_pos ⟨s.2.1 s.1, s.2.2.1⟩] at this
    obtain ⟨_, _, -, e⟩ := this
    exact fun x => nomatch e.symm.trans x
  | body v i j k =>
    rw [hashC, hashC, h.mem.2.2, h.setB]
    refine h.reads ?_
    simp only [Option.elim_none, second]
    split_ifs
    · split
      · exact ⟨trivial, fun _ => trivial⟩
      · exact (reads_true _).bind fun _ => by split_ifs <;> exact ⟨trivial, fun _ => trivial⟩
    · exact ⟨trivial, fun _ => trivial⟩

end LargeTables.Wire.Moves.Streams
