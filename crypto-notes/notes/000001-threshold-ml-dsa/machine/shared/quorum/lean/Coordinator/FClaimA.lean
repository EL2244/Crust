import Coordinator.FPit
import Coordinator.DForm
/-! An owner of a claim has sent its first message, and the bytes of claims. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {D D' : PhaseCoord} {i u : Place} {X Z : List Place}
  {j k n : Nat} {a : Bytes} {late : Bool}
variable {t t' : Pit}

def Own (s : Sheet) (D : PhaseCoord) : Prop := ∀ i ∈ s.S, ∀ k u, (D.partySlot i).said k u = true → (D.partySlot i).m1 ≠ none
theorem own_take (w : Wf o s D) (c : Own s D) : Own s (take o s D u a) := fun i hi k v y => by
  refine Classical.byContradiction fun n => ?_
  have m : (D.partySlot i).m1 = none := Classical.byContradiction fun z => n (db_ne ((take_wf w).2.partySlot i).m1 z)
  refine c i hi k v ?_ m
  unfold take at y
  dsimp only at y
  split at y
  · exact y
  next z =>
  by_cases e : i = u
  case neg => rwa [put_ne e] at y
  subst e
  have q := w.partySlot i hi
  have o1 : (D.partySlot i).opn = 1 := Classical.byContradiction fun x => by
    have o0 : (D.partySlot i).opn ≠ 0 := fun x => z (.inr (.inr (.inl x)))
    by_cases e : (D.partySlot i).opn = 6
    · exact q.first (k := 0) (.inr (by rw [(q.opn.2.2.2.2.2.2 e).1.2]; omega)) m
    have a := q.opn.2.2.2.1 (by omega) (by have := q.opn.1; omega)
    by_cases y : (D.partySlot i).last = 2
    · exact q.last.2.2.1 y m
    · exact q.chain.1 (db_stage.1 (by have := q.last.2.1; omega)) m
  rw [put_self, o1] at y
  unfold answer at y
  dsimp only at y
  rw [if_neg (show ¬ (1 = 3 ∨ 1 = 4) by decide), if_pos rfl] at y
  repeat' split at y
  all_goals exact y
theorem own_move (hs : SOk s) (f : Form o s t) (mv : Moved o U s hon X t t') (c : Own s t.D) : Own s t'.D := by
  have g := (form_move hs f mv).2.1
  rcases mv with rfl | ⟨u, a, e, -⟩ | ⟨late, N, lk, e⟩
  · exact c
  · exact e.D ▸ own_take f.wf c
  refine fun i hi k u y => db_ne (g.partySlot i).m1 (c i hi k u ?_)
  obtain ⟨_, _, si, -⟩ := act_dialed (s := s) (D := N) lk i
  rw [e.D.1, si] at y
  rcases e.how with ⟨-, rfl⟩ | ⟨-, ac⟩
  · exact y
  · rw [← ((mid_facts (late := late) f.wf f.quiet).2.2.2.2.2.2.2 i).1.2.2.2.2.2.2.1, ← (ac.partySlot i).1.2.2.2.2.2.2.2.2.1]
    exact y
theorem own_from (hs : SOk s) : ∀ (l : List Move) {t : Pit}, Form o s t → Own s t.D → Own s (l.foldl (Pit.move o U s hon X) t).D
  | [], _, _, c => c
  | m :: l, _, f, c => own_from hs l (form_move hs f (move_cases hs f m)).1 (own_move hs f (move_cases hs f m) c)
theorem own_run (hs : SOk s) (l : List Move) : Own s (l.foldl (Pit.move o U s hon X) (.start s P)).D :=
  own_from hs l form_start fun _ _ _ _ => nofun
theorem picks_ne (w : Wf o s D) (hs : SOk s) (g : D.chalIx < 6) : D.picks ≠ [] :=
  ((w.picks (.inl (w.known g).2.1)).some hs).resolve_left (by omega)

theorem cl_split (c : Said s D i u k) (nm : Y) (fp : Bytes) : let st := stOf o s D i u k nm fp
    (st.name = nm ∧ st.i = i ∧ st.j = u ∧ st.fp = fp) ∧ claim o s D i u k = encTy st.ty ++ st.tau ++ tkOf D i u k ∧
    (¬ k < 3 → (encTy st.ty ++ st.tau).length = 117) ∧ ∃ x r, encTy st.ty = x :: r ∧ (x = 3 ↔ ¬ k < 3) := by
  unfold Said at c
  unfold claim stOf tkOf
  dsimp only
  rw [if_neg (not_not_intro c)]
  split
  · next e => rw [if_pos (by omega), List.append_nil]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by omega, _, _, rfl, by omega⟩
  split
  · next e => rw [if_pos (by omega), List.append_nil]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by omega, _, _, rfl, by omega⟩
  split
  · next e => rw [if_pos (by omega), List.append_nil]; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by omega, _, _, rfl, by omega⟩
  rw [if_neg (by omega)]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun _ => ?_, _, _, rfl, by omega⟩
  simp only [encTy, List.length_append, List.length_cons, length_bytesOf, Moulin.length_encP, term, PB.Alg.tab_len, List.length_nil, lenP]
theorem claim_nil : claim o s D i u k ≠ [] ↔ Said s D i u k := by
  refine ⟨fun c => Classical.byContradiction fun n => c (if_pos n), fun c => ?_⟩
  obtain ⟨-, e, -, x, r, y, -⟩ := cl_split (o := o) c default []
  rw [e, y]
  exact List.cons_ne_nil _ _
/-- The bytes of a claim, with and without the ticket. -/
theorem claim_eq (c : Said s D i u k) (nm : Y) {fp : Bytes} (hf : fp.length = 64) : let st := stOf o s D i u k nm fp; let x := claim o s D i u k
    (st.name = nm ∧ st.i = i ∧ st.j = u ∧ st.fp = fp) ∧ 5 :: bytesOf nm ++ [i.val, u.val] ++ fp ++ x = encClaim st ++ tkOf D i u k ∧
    5 :: bytesOf nm ++ [i.val, u.val] ++ fp ++ x.take (x.length - if x.head? = some 3 then 32 else 0) = encClaim st ∧
    (tkOf D i u k).length = if (encClaim st ++ tkOf D i u k)[131]? = some 3 then 32 else 0 := by
  intro st x
  obtain ⟨⟨e1, e2, e3, e4⟩, e, -, y, r, z, h3⟩ := cl_split (o := o) c nm fp
  have en : encClaim st = 5 :: bytesOf nm ++ [i.val, u.val] ++ fp ++ (encTy st.ty ++ st.tau) := by
    rw [encClaim, ← List.append_assoc, show st.name = nm from e1, show st.i = i from e2, show st.j = u from e3, show st.fp = fp from e4]
  have ex : x = encTy st.ty ++ st.tau ++ tkOf D i u k := e
  refine ⟨⟨e1, e2, e3, e4⟩, by rw [en, ex]; exact (List.append_assoc ..).symm, ?_, ?_⟩
  · have hd : x.head? = some y := by rw [ex, show encTy st.ty = y :: r from z]; rfl
    have tl : (tkOf D i u k).length = if some y = some 3 then 32 else 0 := by
      unfold tkOf
      split
      · next v => rw [if_neg fun q => h3.1 (Option.some.inj q) v]; rfl
      · next v => rw [if_pos (congrArg some (h3.2 v))]; exact PB.Alg.tab_len ..
    rw [en, hd, ← tl, ex, List.length_append, Nat.add_sub_cancel, List.take_left]
  · have n : (5 :: bytesOf nm ++ [i.val, u.val] ++ fp).length = 131 := by
      simp only [List.length_append, List.length_cons, length_bytesOf, hf, List.length_nil]
    rw [en, List.append_assoc, List.getElem?_append_right (Nat.le_of_eq n), n, show encTy st.ty = y :: r from z, tkOf]
    show _ = if some y = some 3 then 32 else 0
    split
    · next v => rw [if_neg fun q => h3.1 (Option.some.inj q) v]; rfl
    · next v => rw [if_pos (congrArg some (h3.2 v))]; exact PB.Alg.tab_len ..
end Threshold.Moulin.Out.F
