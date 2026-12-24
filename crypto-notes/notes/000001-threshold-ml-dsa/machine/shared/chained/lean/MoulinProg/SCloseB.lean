import MoulinProg.SCloseA
/-! Facts for the entry handed. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
namespace Cl
variable {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {pub sec : Vec}
theorem handed_still {inp msg : Bytes} (h : State eng W U o P pub sec) (c : rd pub 0 ≠ 2 ∧ rd pub 0 ≠ 3) : call o U P .handed inp msg = still P := by
  rcases h.1 with h | ⟨_, h⟩
  · exact h.2.2 ..
  unfold call
  dsimp only
  split
  · rfl
  split
  · refine if_pos fun y => ?_
    rcases h with h | h | h | ⟨_, _, _, h | h⟩
    · have := h.2.2.2.fresh.2.2.2.2.1; omega
    · omega
    · omega
    · obtain ⟨_, _, g⟩ := h.2
      obtain ⟨_, _, _, x, l, _⟩ := g.batch
      have := y.2.2.2.1
      rw [x, Option.getD_some] at this; omega
    · exact absurd h.1 ‹_›
  · rfl
theorem awake (h : State eng W U o P pub sec) (c : rd pub 0 = 2 ∨ rd pub 0 = 3) :
    Pub eng W U P pub sec ∧ Live U P pub sec ∧ (∃ rid, Keyed U P rid pub sec) ∧ (P.hd.kind = .batch → ¬ P.t.dead P.i ∧
      (P.cs.getD []).length < (U.par P.hd).k + 9 ∧ (P.i ∈ (U.par P.hd).S ∨ P.round < (U.par P.hd).k + 8)) := by
  rcases h.1 with h | ⟨p, h | ⟨_, l, _, rid, J, k, r⟩ | ⟨_, l, _, rid, cs, k, r⟩ | h⟩
  · omega
  · omega
  · refine ⟨p, l, ⟨rid, k⟩, fun b => ⟨by rw [r.state.2.1]; decide, by rw [r.state.1]; exact Nat.succ_pos _, ?_⟩⟩
    refine Classical.or_iff_not_imp_left.2 fun s => ?_
    have nr : ¬ (U.par P.hd).kind = .reshare := fun e => by rw [show (U.par P.hd).kind = .batch from b] at e; cases e
    have q : (U.par P.hd).pk := Classical.byContradiction fun q => s (by
      have := p.adm.me; rwa [Par.places, p.adm.ok.N_nil nr q, List.append_nil] at this)
    have := r.round
    rw [Par.stop, if_neg nr, if_pos ⟨q, s⟩] at this
    omega
  · refine ⟨p, l, ⟨rid, k⟩, fun b => ⟨by rw [r.keeps.2.1]; decide, ?_, .inl ?_⟩⟩
    · have := r.post.len
      rw [b] at this
      rw [r.post.cs_eq, Option.getD_some]; omega
    · refine Classical.byContradiction fun s => r.keeps.1.2 ⟨Classical.byContradiction fun q => s ?_, s⟩
      have nr : ¬ (U.par P.hd).kind = .reshare := fun e => by rw [show (U.par P.hd).kind = .batch from b] at e; cases e
      have := p.adm.me; rwa [Par.places, p.adm.ok.N_nil nr q, List.append_nil] at this
  · omega
theorem call_handed {inp msg : Bytes} (a : P.dead = false) : call o U P .handed inp msg =
    if inp.length = 48 * (peers U P.hd P.i P.round).length then handed o U P fun j => cut inp (48 * (peers U P.hd P.i P.round).idxOf j) 48
    else still P := by
  unfold call
  exact if_neg (by rw [a]; decide)
/-- The first place of G with q, or 256. -/
def firstOf (q : Place → Bool) (G : List Place) : Nat := ((G.find? q).map (·.val)).getD 256
theorem firstOf_snoc (q : Place → Bool) (G : List Place) (j : Place) :
    firstOf q (G ++ [j]) = if firstOf q G < 256 then firstOf q G else if q j then j.val else 256 := by
  unfold firstOf
  rw [List.find?_append]
  cases G.find? q with
  | some x => exact (if_pos x.isLt).symm
  | none => by_cases c : q j = true <;> simp [c]
theorem others_succ {R : Par} {i : Place} {k : Nat} (hk : k < R.places.length) : (span R 0 (k + 1)).filter (· ≠ i) =
    (span R 0 k).filter (· ≠ i) ++ if R.places[k] = i then [] else [R.places[k]] := by
  rw [span_succ hk, List.filter_append]; split <;> simp [*]
theorem idx_next {R : Par} {i : Place} {k n : Nat} (nd : R.places.Nodup) (hk : k < R.places.length) (hn : k < n) (e : R.places[k] ≠ i) :
    ((span R 0 n).filter (· ≠ i)).idxOf R.places[k] = ((span R 0 k).filter (· ≠ i)).length ∧
      ((span R 0 k).filter (· ≠ i)).length < ((span R 0 n).filter (· ≠ i)).length := by
  have s : span R 0 n = span R 0 (k + 1) ++ (R.places.drop (k + 1)).take (n - (k + 1)) := by
    simp only [span, List.drop_zero]; rw [← List.take_add]; congr 1; omega
  have m : R.places[k] ∉ (span R 0 k).filter (· ≠ i) := fun m => by
    have := (Pl.mem_take_iff (List.getElem_mem hk) k).1 (List.mem_filter.1 m).1
    rw [nd.idxOf_getElem k hk] at this; omega
  rw [s, List.filter_append, others_succ hk, if_neg e, List.append_assoc, List.idxOf_append, if_neg m]
  simp
end Cl
end Threshold.JPf
