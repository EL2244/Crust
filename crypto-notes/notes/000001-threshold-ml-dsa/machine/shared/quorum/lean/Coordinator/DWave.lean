import Coordinator.DProg
/-! A wave at which the good holders have answered moves each of them on. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes}
variable {Z : List Place} {n : Nat}

/-- The call that moves i from n to n + 1 is due. -/
def Owed (s : Sheet) (X Z : List Place) (D : PhaseCoord) (i : Place) (n : Nat) : Prop :=
  let h := D.partySlot i
  if n ≤ 6 then Due s D i ∧ Told X Z { h with opn := stage h, out := stage h, last := stage h, chk := h.keys.length, gave := offer s D i } i n
  else keyed D h ∧ h.ended = false ∧ h.opn = 0 ∧ if n = 7 then D.done = false ∧ h.z = none ∧
    2 * s.f < (s.S.filter fun i => keyed D (D.partySlot i) ∧ ¬ (D.partySlot i).named).length else D.done = true
theorem wv_chalIx (hs : SOk s) (w : Wf o s D) (ns : ¬ Stop s D) : D.chalIx ≠ 6 := fun e => by
  have := w.chalIx
  exact ns (.inr ⟨by rcases this with c | c | c | c <;> first | exact c.2.1 | omega, hs.n.2.2 _ (by omega)⟩)
theorem wv_sign (w : Wf o s D) (c : D.chalIx < 6) : val D (2 + D.chalIx / 2) 0 ≠ [0] := fun e => by
  have := w.chalIx
  have z : val D (2 + D.chalIx / 2) 0 = [if D.chalIx % 2 = 0 then 1 else -1] := by rcases this with c | c | c | c <;> first | exact c.2 | omega
  rw [z] at e
  have e := (List.cons.inj e).1
  have := Hon.g_one
  split at e <;> grind
section
variable (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (C : Crew s hon V X Z D) (cl : Closed D X) (ns : ¬ Stop s D)
include F w t C cl ns
theorem wv_level (hj : j ≤ 3) (hi : i ∈ X) (r : Reach X D i (4 + j)) : keyed D (D.partySlot i) ∨ (D.partySlot i).ent (2 + j) ≠ none := by
  have m := C.good.2.2 i hi
  have q := w.partySlot i m.1
  cases j with
  | zero => exact .inr r
  | succ j =>
  unfold Reach at r
  dsimp only at r
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 + (j + 1) - 5 = j by omega] at r
  have lt : keyed D (D.partySlot i) ∨ j < (D.partySlot i).keys.length := by
    rcases r with r | r | r
    · exact .inl r
    · exact .inr r
    refine .inr ((cl.row j i hi ?_ r.1 r.2).resolve_left (wv_chalIx F.sheet w ns))
    have := pg_count (p := fun u => (D.partySlot i).pass j u) (L := X) C.good.1 hi fun u a b => ⟨a, r.2 u a b⟩
    obtain ⟨u, hu⟩ := List.exists_mem_of_length_pos (l := X.filter fun u => (D.partySlot i).pass j u) (by have := C.good.2.1; have := F.sheet.f.1; omega)
    exact (q.marks j u (.inl (List.mem_filter.1 hu).2)).2.2.2.2
  refine lt.elim .inl fun lt => ?_
  by_cases e : j + 1 < (D.partySlot i).keys.length
  · exact .inr (q.keys _ e).1
  obtain ⟨-, ⟨-, a | a⟩, b⟩ := q.keys j lt
  · refine .inr ?_
    rw [show 2 + (j + 1) = 3 + j by omega]
    exact (b a.1).resolve_right (by rw [pg_named t m.1 m.2]; nofun)
  · exact .inl ⟨a.2.1, by omega⟩
theorem wave (ov : D.over = false) (id : ∀ i ∈ X, (D.partySlot i).opn = 0 ∨ D.done = true ∧ (D.partySlot i).ended = true) (hn : 1 ≤ n ∧ n ≤ 8)
    (r : ∀ i ∈ X, Reach X D i n) (z : n = 1 → ∀ u ∈ Z, (D.partySlot u).m1 ≠ none) (hi : i ∈ X) : Reach X D i (n + 1) ∨ Owed s X Z D i n := by
  refine Classical.or_iff_not_imp_left.2 fun no => ?_
  have m := C.good.2.2 i hi
  have q := w.partySlot i m.1
  have nm : ∀ u ∈ X, (D.partySlot u).named = false := fun u hu => pg_named t (C.good.2.2 u hu).1 (C.good.2.2 u hu).2
  have lt := (C.prompt i hi).1
  have big := C.good.2.1
  have tr := fun x => no (told_reach F w t C ov hi (id i hi) (pg_pick F w t cl ns hi) x)
  have dn : n = 8 → D.done = true := fun e => Classical.byContradiction fun c => c (cl.z fun u hu => by
    have := r u hu; rw [e] at this; exact this.2.resolve_right c)
  have nk : n ≤ 6 → ¬ keyed D (D.partySlot i) := fun a b => no (keyed_reach q b (by omega))
  have en : (D.partySlot i).ended = false := Bool.eq_false_iff.2 fun e => by
    obtain ⟨a, b, -⟩ := pg_ended q ov lt (nm i hi) e
    obtain c | rfl | rfl : n ≤ 6 ∨ n = 7 ∨ n = 8 := by omega
    · exact nk c b
    · exact tr ⟨rfl, a⟩
    · exact no ⟨dn rfl, a⟩
  have op : (D.partySlot i).opn = 0 := (id i hi).resolve_right fun c => by rw [en] at c; cases c.2
  have pe : ∀ {L : List Place}, L ⊆ s.S → ∀ u ∈ L, u ≠ i → u ∈ s.peers i := fun a u b c => mem_peers.2 ⟨a b, c⟩
  have xs : X ⊆ s.S := fun u hu => (C.good.2.2 u hu).1
  have low : n ≤ 3 → stage (D.partySlot i) = n + 1 → (∀ u ∈ (if n = 1 then Z else X), u ≠ i → offer s D i u = true) →
      (n ≠ 1 → D.C (n + 1 - 3) ≠ none) → Owed s X Z D i n := fun a st off kn => by
    unfold Owed Told
    rw [if_pos (by omega), if_neg (by omega), if_pos a]
    refine ⟨⟨op, by simp [nm i hi], by simp [lt], by simp [en], nk (by omega), ?_⟩, st, off⟩
    rw [st, if_neg (by omega)]
    refine ⟨Classical.byContradiction fun c => tr ?_, ?_⟩
    · unfold Told
      rw [if_neg (by omega), if_pos a]
      exact ⟨Classical.byContradiction fun y => c (.inl y), fun u x y => Classical.byContradiction fun v => c (.inr ⟨u, off u x y, v⟩)⟩
    · split
      · rw [if_pos (by omega)] at off
        exact pg_wide C.wide.1 C.wide.2.1 C.wide.2.2.1 off
      · rw [if_neg (by omega)] at off
        have := pg_count (p := offer s D i) (L := s.S) C.good.1 hi fun u x y => ⟨xs x, off u x y⟩
        exact ⟨pg_some (kn (by omega)), by omega⟩
  obtain rfl | rfl | rfl | ⟨j, hj, rfl⟩ | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 ∨ (∃ j, j ≤ 2 ∧ n = 4 + j) ∨ n = 7 ∨ n = 8 := by
    by_cases c : 4 ≤ n ∧ n ≤ 6
    · exact .inr (.inr (.inr (.inl ⟨n - 4, by omega, by omega⟩)))
    · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 8 := by omega
      rcases this with c | c | c | c | c <;> simp [c]
  · have st : stage (D.partySlot i) = 2 := if_pos (Classical.byContradiction no)
    exact low (by omega) st (fun u x y => by
      unfold offer; simp only [st, if_true]; exact decide_eq_true ⟨pe C.wide.2.1 u x y, pg_some (z rfl u x)⟩) fun c => absurd rfl c
  · have e0 : ∀ u ∈ X, (D.partySlot u).ent 0 ≠ none := fun u hu =>
      ((w.partySlot u (xs hu)).chain.2.2.1 (r u hu)).resolve_right (by rw [nm u hu]; nofun)
    have st : stage (D.partySlot i) = 3 := (if_neg (r i hi)).trans (if_pos (Classical.byContradiction no))
    exact low (by omega) st (fun u x y => by
      unfold offer; refine decide_eq_true ⟨pe xs u x y, ?_⟩
      rw [st, if_neg (by omega), if_neg (by omega)]; exact decide_eq_true ⟨by simp [nm u x], pg_some (e0 u x)⟩) fun _ => cl.zero e0
  · have st : stage (D.partySlot i) = 4 := (if_neg (q.chain.2.2.2.1 (r i hi)).1).trans ((if_neg (r i hi)).trans (if_pos (Classical.byContradiction no)))
    exact low (by omega) st (fun u x y => by
      unfold offer; refine decide_eq_true ⟨pe xs u x y, ?_⟩
      rw [st, if_neg (by omega), if_neg (by omega)]; exact decide_eq_true ⟨by simp [nm u x], pg_some (r u x)⟩) fun _ => cl.one r
  · have lv := fun u hu => wv_level F w t C cl ns (j := j) (i := u) (by omega) hu (r u hu)
    have ei := (lv i hi).resolve_left (nk (by omega))
    unfold Reach at no
    dsimp only at no
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 + j + 1 - 5 = j by omega] at no
    have ln : (D.partySlot i).keys.length = j := by
      have : ¬ j < (D.partySlot i).keys.length := fun c => no (.inr (.inl c))
      cases j with
      | zero => omega
      | succ j => have := (q.deep j (by rw [show 3 + j = 2 + (j + 1) by omega]; exact ei)).1; omega
    have below : ∀ v, v ≤ j → (D.partySlot i).ent (2 + v) ≠ none := fun v a => if c : v = j then c ▸ ei else (q.keys v (by omega)).1
    have all : ∀ u ∈ X, (D.partySlot u).ent (2 + j) ≠ none := fun u hu => (lv u hu).elim (fun c => ((w.partySlot u (xs hu)).keys j (by
      refine Classical.byContradiction fun y => wv_sign w c.1 (q.deep _ ?_).2
      rw [show 3 + D.chalIx / 2 = 2 + (D.chalIx / 2 + 1) by omega]
      exact below _ (by have := c.2; omega))).1) fun c => c
    have e2 : (D.partySlot i).ent 2 ≠ none := below 0 (by omega)
    have e1 := (q.chain.2.2.2.2 e2).1
    have st : stage (D.partySlot i) = 5 := (if_neg (q.chain.2.2.2.1 e1).1).trans ((if_neg e1).trans (if_neg e2))
    have gv : ∀ u ∈ X, u ≠ i → gives D i j u := fun u x y =>
      ⟨y, ⟨by simp [nm u x], pg_some (all u x)⟩, by simp [pg_tick F w t m (C.good.2.2 u x)]⟩
    have off : ∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true ∨ offer s D i u = true := fun u x y => Classical.or_iff_not_imp_left.2 fun v => by
      unfold offer; refine decide_eq_true ⟨pe xs u x y, ?_⟩
      rw [st, ln, if_neg (by omega), if_pos rfl]; exact decide_eq_true ⟨gv u x y, v⟩
    unfold Owed Told
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 + j - 4 = j by omega]
    refine ⟨⟨op, by simp [nm i hi], by simp [lt], by simp [en], nk (by omega), ?_⟩, st, ln, off⟩
    rw [if_pos st, ln]
    refine ⟨pg_some (cl.bit j all), Classical.byContradiction fun c => no (.inr (.inr ⟨ei, fun u x y => (off u x y).resolve_right fun v =>
      c (List.length_pos_of_mem (List.mem_filter.2 ⟨xs x, v⟩))⟩)), Nat.lt_of_lt_of_le big (C.good.1.length_le_of_subset fun u x =>
        List.mem_filter.2 ⟨xs x, decide_eq_true (if y : u = i then .inl y else .inr (.inr (gv u x y)))⟩)⟩
  · have all : ∀ u ∈ X, keyed D (D.partySlot u) := fun u hu => (wv_level F w t C cl ns (j := 3) (by omega) hu (r u hu)).resolve_right fun c => by
      obtain ⟨a, b⟩ := (w.partySlot u (xs hu)).deep 2 c
      obtain ⟨-, ⟨-, y | y⟩, -⟩ := (w.partySlot u (xs hu)).keys 2 a
      · have := F.sheet.n.2.1; omega
      · rw [b] at y; exact y.1 rfl
    exact ⟨all i hi, en, op, Bool.eq_false_iff.2 fun c => no ⟨all i hi, .inr c⟩, Classical.byContradiction fun c => no ⟨all i hi, .inl c⟩,
      Nat.lt_of_lt_of_le big (C.good.1.length_le_of_subset fun u x => List.mem_filter.2 ⟨xs x, decide_eq_true ⟨all u x, by simp [nm u x]⟩⟩)⟩
  · exact ⟨(r i hi).1, en, op, dn rfl⟩
end
end Threshold.Moulin.Out
