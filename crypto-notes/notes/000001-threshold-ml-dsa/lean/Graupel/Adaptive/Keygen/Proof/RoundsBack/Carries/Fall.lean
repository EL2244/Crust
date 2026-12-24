import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Order
/-! # The pads carry the move: a fall -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Padded Public View honest lead)
open Graupel.Keygen.Links (Tools)
open Wire (note)
open Back.Gather.Carry (lead_spec honest_insert)
open Plays (mem_honest)
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public} {o : Padded} {h : Party}
  {ν m : Tallies} {G : Spot Λ → Padded} {u : Stage Λ} {a b : Sheet Λ U} {i j : Party}

/-! ## One pad takes its value -/
theorem shift_one {z : Spot Λ} (pair : Pair G a b) (there : b.1 (.inr (.inl z)) ≠ none) :
    ∃ b', lawWith (sheets U) (shifted N (z, G z) : Lower Λ T N F Unit) b = .pure ((), b') ∧ Pair (update G z 0) a b' ∧ Later P (· = z) b b' := by
  obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 there
  refine ⟨(update b.1 (.inr (.inl z)) (some (plus (G z) x)), b.2), ?_, ⟨fun c => ?_, fun c n => ?_, pair.low⟩,
    later_update _ _ fun c q _ => by cases q; rfl⟩
  · rw [shifted, lawWith_seq, note, lawWith_call, read_some e, PMF.pure_bind, note, lawWith_call, sheets_write]; rfl
  · dsimp only
    by_cases q : c = z
    · subst q; rw [update_self, update_self, pair.pairs, e, Option.map_some, Option.map_some, plus_zero]
    · rw [update_of_ne q, update_of_ne fun n => q (by cases n; rfl)]; exact pair.pairs c
  · exact (pair.others c n).trans (update_of_ne (n z) ..).symm
theorem pad_eq (r k : Party) (ι) : u.pad o r k ι = (u.read r ι).map fun z => (spot u.desk.vault.store r k (key ι) z.1, pay o u ι z.2) := rfl
variable (o u i j) in
/-- One of i and j has read the pad z for round ι, and p is to be added. -/
def Has (ι : ℕ) (z : Spot Λ) (p : Padded) : Prop := u.pad o i j ι = some (z, p) ∨ u.pad o j i ι = some (z, p)
theorem Has.round {ι ι' z p p'} (q : ι ∈ [23, 25, 26, 27, 28, 29, 30]) (q' : ι' ∈ [23, 25, 26, 27, 28, 29, 30]) (x : Has o u i j ι z p)
    (x' : Has o u i j ι' z p') : ι = ι' := by
  have one {ι z p} (x : Has o u i j ι z p) : ∃ r k d, z.2 = (r, k, .pad (key ι) d) := by
    rcases x with x | x <;> rw [pad_eq, Option.map_eq_some_iff] at x <;> obtain ⟨y, -, x⟩ := x <;> cases x <;> exact ⟨_, _, _, spot_input ..⟩
  obtain ⟨_, _, _, e⟩ := one x; obtain ⟨_, _, _, e'⟩ := one x'
  have := e.symm.trans e'
  simp only [Prod.mk.injEq, Keygen.Links.Use.pad.injEq] at this
  exact key_inj q q' this.2.2.1
variable (N o u i j) in
def turn (ι : ℕ) : Lower Λ T N F Unit := do
  (u.pad o i j ι).elim (pure ()) (shifted N)
  ((u.pad o j i ι).filter fun z => (u.pad o i j ι).map (·.1) ≠ some z.1).elim (pure ()) (shifted N)
theorem turn_law {ι} (pair : Pair G a b) (pads : ∀ z p, Has o u i j ι z p → IsPad z)
    (owed : ∀ z p, Has o u i j ι z p → G z = p ∧ b.1 (.inr (.inl z)) ≠ none) :
    ∃ b', lawWith (sheets U) (turn N o u i j ι) b = .pure ((), b') ∧ Pair (fun z => if ∃ p, Has o u i j ι z p then 0 else G z) a b' ∧
      Later P (fun z => ∃ p, Has o u i j ι z p) b b' := by
  unfold turn Has at *
  generalize u.pad o i j ι = x at *
  generalize u.pad o j i ι = x' at *
  have same {G G' : Spot Λ → Padded} {b'} (e : Pair G a b') (q : ∀ z, G' z = G z) : Pair G' a b' := funext q ▸ e
  rcases x with _ | ⟨z, p⟩ <;> rcases x' with _ | ⟨z', p'⟩
  · exact ⟨b, rfl, same pair fun z => if_neg (by simp), .refl⟩
  · obtain ⟨rfl, there⟩ := owed z' p' (.inr rfl)
    obtain ⟨b', e, v, w⟩ := shift_one (P := P) pair there
    refine ⟨b', e, same v fun c => ?_, w.mono fun c q => by subst q; exact ⟨_, .inr rfl⟩⟩
    simp only [update_apply, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, false_or, exists_and_left, exists_eq', exists_eq, and_true, eq_comm]
  · obtain ⟨rfl, there⟩ := owed z p (.inl rfl)
    obtain ⟨b', e, v, w⟩ := shift_one (P := P) pair there
    refine ⟨b', by rw [lawWith_seq, Option.elim_some, e, PMF.pure_bind]; rfl, same v fun c => ?_, w.mono fun c q => by subst q; exact ⟨_, .inl rfl⟩⟩
    simp only [update_apply, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, or_false, exists_and_left, exists_eq', exists_eq, and_true, eq_comm]
  obtain ⟨rfl, there⟩ := owed z p (.inl rfl)
  obtain ⟨e', there'⟩ := owed z' p' (.inr rfl)
  obtain ⟨b', e, v, w⟩ := shift_one (P := P) pair there
  rw [lawWith_seq, Option.elim_some, e, PMF.pure_bind]
  by_cases q : z = z'
  · subst q
    refine ⟨b', by rw [Option.filter_some, if_neg (by simp)]; rfl, same v fun c => ?_, w.mono fun c q => by subst q; exact ⟨_, .inl rfl⟩⟩
    simp only [update_apply, Option.some.injEq, Prod.mk.injEq, exists_or, exists_and_left, exists_eq', exists_eq, and_true, or_self, eq_comm]
  obtain ⟨b'', f, v', w'⟩ := shift_one (P := P) v (w.keeps z' (pads z' p' (.inr rfl)) there')
  rw [update_of_ne (Ne.symm q), e'] at f
  refine ⟨b'', by rw [Option.filter_some, if_pos (by simpa using q)]; exact f, same v' fun c => ?_,
    (w.mono fun c q => by subst q; exact ⟨_, .inl rfl⟩).trans (w'.mono fun c q => by subst q; exact ⟨_, .inr rfl⟩)⟩
  simp only [update_apply, Option.some.injEq, Prod.mk.injEq, exists_or, exists_and_left, exists_eq', exists_eq, and_true, eq_comm]
  by_cases x : z = c <;> by_cases x' : z' = c <;> simp only [x, x', if_true, if_false, or_true, true_or, or_self]
theorem turns_law (pads : ∀ ι z p, Has o u i j ι z p → IsPad z) : ∀ (L : List ℕ) {G : Spot Λ → Padded} {b : Sheet Λ U}, L.Nodup →
    (∀ ι ∈ L, ι ∈ [23, 25, 26, 27, 28, 29, 30]) → Pair G a b → (∀ ι ∈ L, ∀ z p, Has o u i j ι z p → G z = p ∧ b.1 (.inr (.inl z)) ≠ none) →
    ∃ b', lawWith (sheets U) (L.forM (turn N o u i j)) b = .pure ((), b') ∧ Pair (fun z => if ∃ ι ∈ L, ∃ p, Has o u i j ι z p then 0 else G z) a b' ∧
      Later P (fun z => ∃ ι ∈ L, ∃ p, Has o u i j ι z p) b b'
  | [], G, b, _, _, pair, _ => ⟨b, rfl, ⟨fun z => by rw [if_neg (by simp)]; exact pair.pairs z, pair.others, pair.low⟩, .refl⟩
  | ι :: L, G, b, nodup, sub, pair, owed => by
    obtain ⟨b₁, e₁, v₁, w₁⟩ := turn_law (P := P) pair (pads ι) (owed ι List.mem_cons_self)
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨b₂, e₂, v₂, w₂⟩ := turns_law pads L nodup (fun κ q => sub κ (List.mem_cons_of_mem _ q)) v₁ fun κ q z p x => by
      obtain ⟨y₁, y₂⟩ := owed κ (List.mem_cons_of_mem _ q) z p x
      exact ⟨(if_neg fun ⟨p', x'⟩ => new ((x.round (sub κ (List.mem_cons_of_mem _ q)) (sub ι List.mem_cons_self) x') ▸ q)).trans y₁,
        w₁.keeps z (pads κ z p x) y₂⟩
    refine ⟨b₂, by rw [List.forM, lawWith_seq, e₁, PMF.pure_bind]; exact e₂, (funext fun z => ?_ : _ = fun z => _) ▸ v₂,
      (w₁.mono fun z q => ⟨ι, List.mem_cons_self, q⟩).trans (w₂.mono fun z ⟨κ, q, x⟩ => ⟨κ, List.mem_cons_of_mem _ q, x⟩)⟩
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases x : ∃ κ ∈ L, ∃ p, Has o u i j κ z p <;> by_cases x' : ∃ p, Has o u i j ι z p <;> simp only [x, x', if_true, if_false, or_true, true_or, or_self]

/-! ## The fall of party i -/
def fell (u : Stage Λ) (i : Party) : Stage Λ := { u with desk := { u.desk with fallen := insert i u.desk.fallen } }
theorem Sound.fell {l : Back.Gather.Low U} (s : Sound P u l) : Sound P (fell u i) l :=
  { s with out := fun j => (s.out j).trans (subset_insert ..) }
/-- What is owed after the fall, if G' is 0 on the pads of i and G elsewhere. -/
theorem Owes.fell {G' : Spot Λ → Padded} {S : Spot Λ → Prop} {b' : Sheet Λ U} (owes : Owes N o ν m G u b.1) (sound : Sound P u b.2)
    (later : Later P S b b') (same : ∀ r k : Party, r ≠ i → k ≠ i → NetBack.Carry.step N i u.desk.fallen m (min r k, max r k) = m (min r k, max r k))
    (own : ∀ z, S z → ∃ r k ι d v, Mark N u z r k ι d v ∧ (r = i ∨ k = i))
    (zero : ∀ z r k ι d v, Mark N u z r k ι d v → r = i ∨ k = i → G' z = 0) (rest : ∀ z, ¬ S z → G' z = G z) :
    Owes N o ν (NetBack.Carry.step N i u.desk.fallen m) G' (fell u i) b'.1 := by
  have shown {z r k ι d v} (x : Mark N u z r k ι d v) (q : r = i ∨ k = i) : Wire.Shown (insert i u.desk.fallen) (.inl z) :=
    x.cell ▸ (shown_iff ((sound.out r).trans (subset_insert ..)) x.ne ..).2 (q.imp (fun e => mem_insert.2 (.inl e)) fun e => mem_insert.2 (.inl e))
  refine ⟨fun z r k ι d v x => ?_, fun z n => ?_⟩
  · obtain ⟨r₁, r₂⟩ := honest_insert.1 x.first
    obtain ⟨k₁, k₂⟩ := honest_insert.1 x.second
    obtain ⟨y₁, y₂⟩ := owes.owed z r k ι d v ⟨r₁, k₁, x.ne, x.round, x.read, x.cell⟩
    have far : ¬ S z := fun s => by
      obtain ⟨_, _, _, _, _, x', q⟩ := own z s
      have := shown x' q
      rw [x.cell] at this
      exact ((shown_iff (w := u.desk.vault.store) ((sound.out r).trans (subset_insert ..)) x.ne ..).1 this).elim (mem_honest.1 x.first).2 (mem_honest.1 x.second).2
    exact ⟨by rw [rest z far, y₁, gap, gap, same r k r₂ k₂]; rfl, later.keeps z (x.cell ▸ spot_pad ..) y₂⟩
  · by_cases q : ∃ r k ι d v, Mark N u z r k ι d v
    · obtain ⟨r, k, ι, d, v, x⟩ := q
      have q : r = i ∨ k = i := by_contra fun c => n r k ι d v ⟨honest_insert.2 ⟨x.first, fun e => c (.inl e)⟩,
        honest_insert.2 ⟨x.second, fun e => c (.inr e)⟩, x.ne, x.round, x.read, x.cell⟩
      exact ⟨zero z r k ι d v x q, fun _ c => (c (shown x q)).elim⟩
    · obtain ⟨y₁, y₂⟩ := owes.free z fun r k ι d v x => q ⟨r, k, ι, d, v, x⟩
      have far : ¬ S z := fun s => let ⟨r, k, ι, d, v, x, _⟩ := own z s; q ⟨r, k, ι, d, v, x⟩
      refine ⟨(rest z far).trans y₁, fun p c => (later.pads z p far).trans (y₂ p fun s => c ?_)⟩
      exact s.imp_right (Or.imp mem_insert_of_mem mem_insert_of_mem)
theorem handing_law (hi : i ∈ honest N u.desk.fallen) (s : NetBack.Carry.Stream N h ν (insert i u.desk.fallen) (NetBack.Carry.step N i u.desk.fallen m))
    (sound : Sound P u b.2) (pair : Pair G a b) (owes : Owes N o ν m G u b.1) : ∃ b' G', lawWith (sheets U) (u.handing N o i : Lower Λ T N F Unit) b =
      .pure ((), b') ∧ b'.2 = b.2 ∧ Pair G' a b' ∧ Owes N o ν (NetBack.Carry.step N i u.desk.fallen m) G' (fell u i) b'.1 := by
  have gone {r k : Party} (q : r = i ∨ k = i) : gap ν (NetBack.Carry.step N i u.desk.fallen m) (min r k, max r k) = 0 :=
    gap_shown s (q.imp (fun e => mem_insert.2 (.inl e)) fun e => mem_insert.2 (.inl e))
  unfold Stage.handing
  dsimp only
  by_cases q : i ≠ lead N u.desk.fallen
  · have still : NetBack.Carry.step N i u.desk.fallen m = m := if_neg q
    refine ⟨b, G, by rw [if_pos q]; rfl, rfl, pair, owes.fell (S := fun _ => False) sound .refl (fun _ _ _ _ => by rw [still]) nofun
      (fun z r k ι d v x c => ?_) fun _ _ => rfl⟩
    rw [(owes.owed _ _ _ _ _ _ x).1, ← still, gone c, zero_smul]
  rw [if_neg q]
  set j := lead N (insert i u.desk.fallen)
  obtain ⟨hj, ne⟩ := honest_insert.1 (lead_spec s.safe).1
  have lt : i < j := lt_of_le_of_ne (not_not.1 q ▸ (lead_spec hj).2) ne.symm
  have next : NetBack.Carry.step N i u.desk.fallen m = update m (i, j) (m (i, j) + 1) := if_pos (not_not.1 q)
  have one : gap ν m (i, j) = 1 := by
    have := gone (r := i) (k := j) (.inl rfl)
    rw [min_eq_left lt.le, max_eq_right lt.le, next, gap, update_self] at this
    unfold gap; omega
  have mark {ι z p} (t : ι ∈ [23, 25, 26, 27, 28, 29, 30]) (x : Has o u i j ι z p) :
      ∃ r k d v, Mark N u z r k ι d v ∧ (r = i ∨ k = i) ∧ (min r k, max r k) = (i, j) ∧ p = pay o u ι v := by
    rcases x with x | x <;> rw [pad_eq, Option.map_eq_some_iff] at x <;> obtain ⟨⟨d, v⟩, e, x⟩ := x <;> cases x
    · exact ⟨i, j, d, v, ⟨hi, hj, ne, t, e, rfl⟩, .inl rfl, by rw [min_eq_left lt.le, max_eq_right lt.le], rfl⟩
    · exact ⟨j, i, d, v, ⟨hj, hi, ne.symm, t, e, rfl⟩, .inr rfl, by rw [min_eq_right lt.le, max_eq_left lt.le], rfl⟩
  obtain ⟨b', e, v, w⟩ := turns_law (P := P) (i := i) (j := j) (o := o) (u := u) (fun ι z p x => by
      rcases x with x | x <;> rw [pad_eq, Option.map_eq_some_iff] at x <;> obtain ⟨_, -, x⟩ := x <;> cases x <;> exact spot_pad ..)
    [23, 25, 26, 27, 28, 29, 30] (by decide) (fun _ => id) pair fun ι t z p x => by
      obtain ⟨r, k, d, v, x', -, e, f⟩ := mark t x
      obtain ⟨y₁, y₂⟩ := owes.owed _ _ _ _ _ _ x'
      exact ⟨by rw [y₁, e, one, one_smul, f], y₂⟩
  refine ⟨b', _, e, v.low.symm.trans pair.low, v, owes.fell sound w (fun r k r₁ k₁ => ?_) (fun z ⟨ι, t, p, x⟩ => ?_)
    (fun z r k ι d v x c => ?_) fun z n => if_neg n⟩
  · rw [next, update_of_ne fun c => ?_]
    have := (Prod.mk.inj c).1
    rcases le_total r k with l | l
    exacts [r₁ (min_eq_left l ▸ this), k₁ (min_eq_right l ▸ this)]
  · obtain ⟨r, k, d, v, x, c, -⟩ := mark t x; exact ⟨r, k, ι, d, v, x, c⟩
  · split_ifs with t
    · rfl
    have far : (min r k, max r k) ≠ (i, j) := fun e => t ⟨ι, x.round, pay o u ι v, by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      rcases le_total r k with l | l
      · rw [min_eq_left l] at e₁; rw [max_eq_right l] at e₂; subst e₁ e₂; exact .inl (by rw [pad_eq, x.read, x.cell]; rfl)
      · rw [min_eq_right l] at e₁; rw [max_eq_left l] at e₂; subst e₁ e₂; exact .inr (by rw [pad_eq, x.read, x.cell]; rfl)⟩
    have := gone c
    rw [next, gap, update_of_ne far] at this
    rw [(owes.owed _ _ _ _ _ _ x).1, gap, this, zero_smul]
end Graupel.Adaptive.Keygen.RoundsBack.Carry
