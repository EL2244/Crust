import Coordinator.DGoal
import Coordinator.DClosed
/-! A holder outside X that answers in time owes a claim or moves on. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' : PhaseCoord} {i u : Place} {X Z : List Place}
  {j k n : Nat} {a : Bytes} {late : Bool} {b : Bat}

/-- The slot of i holds a claim on a view tag or a term from Z, or on the echo tags of all of X. -/
def Owes (X Z : List Place) (h : PartySlot) : Prop := (∃ u ∈ Z, h.said 0 u = true ∨ ∃ j, h.said (3 + j) u = true) ∨
  ∃ k, k < 2 ∧ ∀ u ∈ X, h.said (1 + k) u = true ∧ (h.last = 3 + k → h.gave u = true)
theorem ow_same {h h' : PartySlot} (e : h'.said = h.said ∧ h'.last = h.last ∧ h'.gave = h.gave) (c : Owes X Z h) : Owes X Z h' := by
  unfold Owes at c ⊢
  rw [e.1, e.2.1, e.2.2]; exact c
theorem ow_said {h : PartySlot} (hn : n < 2) : (answer o s D h i k a).said (1 + n) = h.said (1 + n) ∨
    k = 3 + n ∧ (answer o s D h i k a).said (1 + n) = h.gave := by
  have z : ∀ g, upd h.said 0 g (1 + n) = h.said (1 + n) := fun g => th_off _ _ (by omega)
  have un : (unsealed o s D h i a).said (1 + n) = h.said (1 + n) := by
    unfold unsealed
    dsimp only
    repeat' split
    all_goals try first | rfl | exact z _
    generalize hx : unlock o s _ i (a.drop 16) = x
    cases x with
    | none => rfl
    | some x => rcases unlock_cases hx with ⟨_, _, rfl⟩ | rfl <;> exact z _
  have co : (content o D h a).said (1 + n) = h.said (1 + n) := by
    rcases content_cases (o := o) (D := D) (h := h) a with ⟨z, y⟩ | y <;> rw [y] <;> rfl
  unfold answer
  dsimp only
  generalize unsealed o s D h i a = x at un
  generalize content o D h a = y at co
  split
  · split
    · by_cases q : k = 3 + n
      · exact .inr ⟨q, by rw [show k - 2 = 1 + n by omega]; exact th_upd ..⟩
      · exact .inl (th_off _ _ (by omega))
    · exact .inl rfl
  repeat' split
  all_goals first | exact .inl rfl | exact .inl un | exact .inl co | exact .inl (th_off _ _ (by omega))
theorem ow_left (g : Grow D D') (c : ∃ u ∈ Z, (D.partySlot i).said 0 u = true ∨ ∃ j, (D.partySlot i).said (3 + j) u = true) : Owes X Z (D'.partySlot i) :=
  let ⟨u, m, c⟩ := c
  .inl ⟨u, m, c.imp ((g.partySlot i).marks 0 u).2.1 fun ⟨j, y⟩ => ⟨j, (((g.partySlot i).marks j u).2.2 y).1⟩⟩
theorem Owes.take (w : Wf o s D) (hi : i ∈ s.S) (c : Owes X Z (D.partySlot i)) : Owes X Z ((take o s D u a).partySlot i) := by
  rcases id c with l | ⟨k, hk, y⟩
  · exact ow_left (take_wf w).2 l
  unfold Out.take
  dsimp only
  split
  · exact c
  by_cases e : i = u
  case neg => rw [put_ne e]; exact c
  subst e
  rw [put_self]
  have f := (tw_fix (o := o) (s := s) (D := D) (h := { D.partySlot i with opn := 0 }) (i := i) (k := (D.partySlot i).opn) (a := a)).1
  simp only [PartySlot.fix, Prod.mk.injEq] at f
  refine .inr ⟨k, hk, fun v m => ?_⟩
  rw [f.2.2.1, f.2.2.2.2.2.2.1]
  refine ⟨?_, (y v m).2⟩
  rcases ow_said (o := o) (s := s) (D := D) (h := { D.partySlot i with opn := 0 }) (i := i) (k := (D.partySlot i).opn) (a := a) hk with z | ⟨q, z⟩ <;> rw [z]
  · exact (y v m).1
  · exact (y v m).2 (((w.partySlot i hi).opn.2.2.2.1 (by omega) (by omega)).trans q)
theorem Owes.think (w : Wf o s D) (c : Owes X Z (D.partySlot i)) : Owes X Z ((mark s (think o s D) late).partySlot i) := by
  obtain ⟨x, e, -⟩ := (mark_eq (s := s) (D := Out.think o s D) (late := late)).2 i
  have k := (think_thinks w).ctl.2 i
  simp only [PartySlot.ctl, Prod.mk.injEq] at k
  rw [e]
  exact ow_same ⟨k.2.2.2.2.2.2.2.2.2.2.2.1, k.2.2.1, k.2.2.2.2.2.2.2.2.2.2.1⟩ c
theorem Owes.act (w : Wf o s D) (hi : i ∈ s.S) (nm : ∀ u ∈ X, (D.partySlot u).named = false) (e : Acted s D D' late) (c : Owes X Z (D.partySlot i)) :
    Owes X Z (D'.partySlot i) := by
  have tn := e.turn i hi
  generalize D'.partySlot i = h' at tn
  cases tn with
  | ring =>
    refine c.imp_right fun ⟨k, hk, y⟩ => ⟨k, hk, fun u m => ⟨(y u m).1, fun st => ?_⟩⟩
    have st : stage (D.partySlot i) = 3 + k := st
    have z := ((w.partySlot i hi).said u).2 k hk (y u m).1
    show offer s D i u = true
    unfold offer
    refine decide_eq_true ⟨z.1, ?_⟩
    rw [st, if_neg (by omega), if_neg (by omega), show 3 + k - 3 = k by omega]
    exact decide_eq_true ⟨by simp [nm u m], pg_some z.2.1⟩
  | _ => exact c
theorem Owes.dialed (lk : Place → Nat) (c : Owes X Z (D.partySlot i)) : Owes X Z ((dialed s D lk).partySlot i) := by
  obtain ⟨x, y, e, -⟩ := act_dialed (s := s) (D := D) lk i
  rw [e]; exact c
/-- After think, key polynomials whose terms from X have passed have their key, or their owner is named. -/
def RowShut (X : List Place) (D : PhaseCoord) (i : Place) : Prop := ∀ j, D.C (2 + j) ≠ none → (D.partySlot i).ent (2 + j) ≠ none →
  (∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true) → (D.partySlot i).named = true ∨ D.chalIx = 6 ∨ j < (D.partySlot i).keys.length
section
variable (hs : SOk s) (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) (hi : i ∈ s.S) (w : Wf o s D)
include hX hi w
attribute [local irreducible] decode tryKey in
theorem ow_row (am : Aim s D j) (e : (D.partySlot i).ent (2 + j) ≠ none) (p : ∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true) :
    ((row o s D j i).partySlot i).named = true ∨ j < ((row o s D j i).partySlot i).keys.length := by
  have le := (good_two (w.partySlot i hi) e).2.1
  unfold row
  dsimp only
  split
  · next c => exact Classical.or_iff_not_imp_left.2 fun y => Classical.byContradiction fun z => c ⟨⟨y, pg_some e⟩, by omega⟩
  next c =>
  have c := (Classical.not_not.1 c).2
  rw [if_pos (Nat.lt_of_lt_of_le hX.2.1 (hX.1.length_le_of_subset fun u m => List.mem_filter.2 ⟨(hX.2.2 u m).1,
    decide_eq_true (if y : u = i then .inl y else .inr (p u m y))⟩)), put_self]
  generalize decode ptP _ _ _ _ _ = x
  cases q : x.bind fun c => tryKey o s D (D.partySlot i) j (c 0) with
  | none => exact .inl rfl
  | some y =>
    obtain ⟨_, -, q⟩ := Option.bind_eq_some_iff.1 q
    refine .inr ?_
    rw [Option.getD_some, (tryKey_wf (w.partySlot i hi) w am e c q).2.2.2.1, List.length_append, c]
    exact Nat.lt_succ_self _
theorem ow_rows (am : Aim s D j) (e : (D.partySlot i).ent (2 + j) ≠ none) (p : ∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true) :
    let E := s.S.foldl (fun D l => row o s D j l) D; (E.partySlot i).named = true ∨ j < (E.partySlot i).keys.length := by
  obtain ⟨A, B, z⟩ := List.append_of_mem hi
  have sA : A ⊆ s.S := z ▸ List.subset_append_left ..
  have sB : B ⊆ s.S := fun u y => z ▸ List.mem_append_right _ (List.mem_cons_of_mem _ y)
  have q : s.S.foldl (fun D l => row o s D j l) D =
      B.foldl (fun D l => row o s D j l) (row o s (A.foldl (fun D l => row o s D j l) D) j i) :=
    (congrArg (List.foldl (fun D l => row o s D j l) D) z).trans (by rw [List.foldl_append, List.foldl_cons])
  dsimp only
  rw [q]
  have a1 := rows_thinks w am sA
  have a2 := row_thinks a1.wf (a1.grow.aim am) hi
  have a3 := rows_thinks a2.wf (a2.grow.aim (a1.grow.aim am)) sB
  exact (ow_row hX hi a1.wf (a1.grow.aim am) ((a1.grow.partySlot i).ent_ne e) fun u y n => ((a1.grow.partySlot i).marks j u).1 (p u y n)).imp
    (a3.grow.partySlot i).flags.1 fun y => Nat.lt_of_lt_of_le y (a3.grow.partySlot i).keys.length_le
include hs
theorem ow_level {K : Nat → Prop} (a : Thinks o s (level o s D j) D' K) (hK : ¬ K (2 + j)) (hj : j < 3) (nv : D'.void = false)
    (e : (D'.partySlot i).ent (2 + j) ≠ none) (p : ∀ u ∈ X, u ≠ i → (D'.partySlot i).pass j u = true) :
    (D'.partySlot i).named = true ∨ D'.chalIx = 6 ∨ j < (D'.partySlot i).keys.length := by
  have b := level_thinks w hj
  rw [a.ent i _ hK, b.ent i _ (by omega)] at e
  rw [cl_pass a, cl_pass b] at p
  obtain ⟨u, hu, ne⟩ := cl_other hs ⟨hX.1, hX.2.1⟩ i
  have v := w.partySlot i hi
  have cd := cl_cond hs v e
  have y := sift_bit w cd
  have c := y.grow.ne (v.marks j u (.inl (p u hu ne))).2.2.2.2
  have g := chalIx_thinks y.wf hj c
  have nl : ¬ (level o s D j).void = true := fun z => by rw [a.grow.flags.2.2 z] at nv; cases nv
  have nd : ¬ D.void = true := fun z => nl (b.grow.flags.2.2 z)
  suffices k : ((level o s D j).partySlot i).named = true ∨ (level o s D j).chalIx = 6 ∨ j < ((level o s D j).partySlot i).keys.length from
    k.imp (a.grow.partySlot i).flags.1 (.imp (fun z => (a.grow.chalIx.1 (by omega)).trans z) fun z => Nat.lt_of_lt_of_le z (a.grow.partySlot i).keys.length_le)
  unfold level at nl ⊢
  rw [if_neg fun z => z.elim nd fun z => z ⟨cd.1, pg_some cd.2.1, cd.2.2⟩] at nl ⊢
  dsimp only at g nl ⊢
  rw [if_neg c] at nl ⊢
  split
  · next z => rw [if_pos z] at nl; exact absurd rfl nl
  next z =>
  split
  · exact .inr (.inl rfl)
  next q =>
  obtain ⟨g1, g2⟩ := g.2 (Classical.byContradiction fun y => z ⟨fun x => y (.inl x), fun x => y (.inr (.inl x)), fun x => y (.inr (.inr x))⟩) q
  have r := (y.grow.trans g1.grow).partySlot i
  exact (ow_rows hX hi g1.wf g2 (r.ent_ne e) fun u m n => (r.marks j u).1 (p u m n)).imp_right .inr
theorem ow_tail (nv : (gather o s (level o s (level o s (level o s D 0) 1) 2)).void = false) :
    RowShut X (gather o s (level o s (level o s (level o s D 0) 1) 2)) i := fun j y e p => by
  have a3 := level_thinks (j := 0) w (by omega)
  have a4 := level_thinks (j := 1) a3.wf (by omega)
  have a5 := level_thinks (j := 2) a4.wf (by omega)
  have a6 := gather_thinks a5.wf
  have b5 := (a5.mono (K' := (5 ≤ ·)) fun _ e => by omega).trans (a6.mono nofun)
  have b4 := (a4.mono (K' := (4 ≤ ·)) fun _ e => by omega).trans (b5.mono fun _ e => by omega)
  have := (a6.wf.up.2 j y).1
  have := hs.n.2.1
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact ow_level hs hX hi w b4 (by omega) (by omega) nv e p
  · exact ow_level hs hX hi a3.wf b5 (by omega) (by omega) nv e p
  · exact ow_level hs hX hi a4.wf a6 id (by omega) nv e p
end
theorem think_row (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : CalmV o s V (think o s D))
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) (hi : i ∈ s.S) : RowShut X (mark s (think o s D) late) i := by
  suffices k : RowShut X (think o s D) i by
    obtain ⟨G, n, e, z⟩ := act_mark (s := s) (D := think o s D) (late := late)
    obtain ⟨x, y⟩ := z i
    unfold RowShut
    rw [e]
    dsimp only
    rw [y]
    exact k
  have nv := (think_true F w t c).chalIx.1
  have a0 := (peels_thinks (X := s.S) w fun _ m => m).1
  have k0 := sift_zero a0.wf
  have ea := fun z => good_early w (a0.trans (k0.mono nofun)) z hi
  rw [think_eq] at nv ⊢
  dsimp only at nv ⊢
  split
  · next z => exact fun j _ e => absurd (ea z).2.1 (good_two (k0.wf.partySlot i hi) e).1
  · next z =>
    rw [if_neg z] at nv
    obtain ⟨a1, p⟩ := lead_thinks k0.wf ((a0.grow.trans k0.grow).ne z)
    exact ow_tail F.sheet hX hi (sift_one a1.wf p).wf nv
end Threshold.Moulin.Out.F
