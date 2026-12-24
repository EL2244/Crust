import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Speak
/-! # The pads carry the move: what is left to move on each pad -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Padded Public View honest)
open Graupel.Keygen.Whole.Order (Grows)
open Graupel.Keygen.Links (Tools Peer Views signed)
open Wire (Vault Store Notes turned)
open Back.Gather (Low known)
open NetBack.Carry (tally extra)
open Plays (mem_honest)
abbrev Tallies := Party × Party → ℕ
variable {Λ : Tools} {T N : ℕ} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public} {o : Padded} {h : Party}
  {ν m : Tallies} {G : Spot Λ → Padded} {u u' : Stage Λ} {a b b' : Sheet Λ U}

def gap (ν m : Tallies) (p : Party × Party) : ℤ := (ν p : ℤ) - m p
/-- What the move and the offset add to a padded value. -/
def pay (o : Padded) (u : Stage Λ) (ι : ℕ) (v : View) : Padded := NetBack.added (u.move.getD 0) ι v + if ι = 23 then o else 0
variable (P) in
/-- The order of a run. -/
structure Sound (u : Stage Λ) (l : Low U) : Prop where
  me : ∀ j, (u.desk.seats j).me = j
  idle : u.move = none → ∀ j, (u.desk.seats j).round = 21
  blank : ∀ j, (u.desk.seats j).round = 21 ∨ (u.desk.seats j).round = 22 → (u.desk.seats j).view = .start ∧ ∀ ι, u.read j ι = none
  out : ∀ j, u.desk.vault.store.2 j ⊆ u.desk.fallen
  now : ∀ j, 23 ≤ (u.desk.seats j).round → (u.desk.seats j).round ≤ 31 →
    Views (known P l) (u.desk.seats j).hist.2 (u.desk.seats j).round (u.desk.seats j).view
  reads : ∀ j ι d v, u.read j ι = some (d, v) → (ι ≤ 31 → Views (known P l) d.2 ι v) ∧ ((u.desk.seats j).round = 0 ∨ ι ≤ (u.desk.seats j).round)
  unvowed : ∀ j, 21 ≤ (u.desk.seats j).round → (u.desk.seats j).round ≤ 29 → u.desk.vault.store.1.vowed j = none
theorem Sound.mono {l l' : Low U} (s : Sound P u l) (g : Grows (known P l) (known P l')) : Sound P u l' :=
  { s with now := fun j x y => (s.now j x y).mono g, reads := fun j ι d v q => ⟨fun x => ((s.reads j ι d v q).1 x).mono g, (s.reads j ι d v q).2⟩ }
variable (N) in
/-- Party r has read the pad z with j in round ι on the view v, and both are honest. -/
structure Mark (u : Stage Λ) (z : Spot Λ) (r j : Party) (ι : ℕ) (d : Λ.Hist) (v : View) : Prop where
  (first : r ∈ honest N u.desk.fallen) (second : j ∈ honest N u.desk.fallen) (ne : j ≠ r) (round : ι ∈ [23, 25, 26, 27, 28, 29, 30])
  (read : u.read r ι = some (d, v)) (cell : z = spot u.desk.vault.store r j (key ι) d)
variable (N o ν m G) in
structure Owes (u : Stage Λ) (n : Notes Λ) : Prop where
  owed : ∀ z r j ι d v, Mark N u z r j ι d v → G z = gap ν m (min r j, max r j) • pay o u ι v ∧ n (.inr (.inl z)) ≠ none
  free : ∀ z, (∀ r j ι d v, ¬ Mark N u z r j ι d v) → G z = 0 ∧ (IsPad z → ¬ Wire.Shown u.desk.fallen (.inl z) → n (.inr (.inl z)) = none)
theorem Owes.flat {n} (w : Owes N o ν m G u n) (c) (p : ¬ IsPad c) : G c = 0 := (w.free c fun _ _ _ _ _ k => p (k.cell ▸ spot_pad ..)).1
theorem spot_input (w : Store Λ) (i j ι d) : (spot w i j ι d).2 = (min i j, max i j, .pad ι d) := turned_input ..
theorem key_inj {ι ι' : ℕ} (q : ι ∈ [23, 25, 26, 27, 28, 29, 30]) (q' : ι' ∈ [23, 25, 26, 27, 28, 29, 30]) (e : key ι = key ι') : ι = ι' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at q q'
  unfold key at e; split_ifs at e <;> omega
theorem top_of {ι : ℕ} (q : ι ∈ [23, 25, 26, 27, 28, 29, 30]) : ι ≤ 31 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at q; omega
theorem either {C : Finset Party} {i j : Party} : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
  rcases le_total i j with q | q
  · rw [min_eq_left q, max_eq_right q]
  · rw [min_eq_right q, max_eq_left q, or_comm]
/-- A pad shows exactly if one of its pair has fallen. -/
theorem shown_iff {C : Finset Party} {w : Store Λ} {i j : Party} (out : w.2 i ⊆ C) (ne : j ≠ i) (ι d) :
    Wire.Shown C (.inl (spot w i j ι d)) ↔ i ∈ C ∨ j ∈ C := by
  have lt : min i j < max i j := min_lt_max.2 ne.symm
  unfold spot turned
  split_ifs with q
  · exact iff_of_true (.inl lt) (either.1 (q.imp (out ·) (out ·)))
  · exact (or_iff_right lt.not_gt).trans either
theorem gap_shown {C : Finset Party} (s : NetBack.Carry.Stream N h ν C m) {i j : Party} (q : i ∈ C ∨ j ∈ C) : gap ν m (min i j, max i j) = 0 :=
  sub_eq_zero.2 (congrArg _ (s.shown _ (either.2 q)))
/-- A state with the same records, names and fallen parties. -/
theorem Owes.still (w : Owes N o ν m G u b.1) (read : u'.read = u.read) (move : u'.move = u.move) (fallen : u'.desk.fallen = u.desk.fallen)
    (names : u'.desk.vault.store.1.names = u.desk.vault.store.1.names) (out : u'.desk.vault.store.2 = u.desk.vault.store.2)
    (later : Later P (fun _ => False) b b') : Owes N o ν m G u' b'.1 := by
  have iff (z r j ι d v) : Mark N u' z r j ι d v ↔ Mark N u z r j ι d v := by
    have : spot u'.desk.vault.store r j (key ι) d = spot u.desk.vault.store r j (key ι) d := by unfold spot; rw [names, out]
    exact ⟨fun k => ⟨fallen ▸ k.first, fallen ▸ k.second, k.ne, k.round, read ▸ k.read, this ▸ k.cell⟩,
      fun k => ⟨fallen ▸ k.first, fallen ▸ k.second, k.ne, k.round, read ▸ k.read, this ▸ k.cell⟩⟩
  refine ⟨fun z r j ι d v k => ?_, fun z n => ?_⟩
  · obtain ⟨x, y⟩ := w.owed z r j ι d v ((iff ..).1 k)
    exact ⟨by rw [x, pay, pay, move], later.keeps z (k.cell ▸ spot_pad ..) y⟩
  · obtain ⟨x, y⟩ := w.free z fun r j ι d v k => n r j ι d v ((iff ..).2 k)
    exact ⟨x, fun p s => (later.pads z p id).trans (y p (fallen ▸ s))⟩

/-! ## A message of party i in round ι, on the history d, the view v and the store w -/
section
variable {i : Party} {ι : ℕ} {d : Λ.Hist} {v : View} {w : Store Λ}
variable (N o ν m G u w i ι d v) in
def raised (z : Spot Λ) : Padded := if Near N w i ι d z then gap ν m (z.2.1, z.2.2.1) • pay o u ι v else G z
variable (s : NetBack.Carry.Stream N h ν u.desk.fallen m) (sound : Sound P u b.2) (owes : Owes N o ν m G u b.1) (hi : i ∈ honest N u.desk.fallen)
  (out : w.2 i ⊆ u.desk.fallen) (view : ι ≤ 31 → Views (known P b.2) d.2 ι v)
include s sound owes hi out view
theorem raised_same (z) (p : b.1 (.inr (.inl z)) ≠ none) : raised N o ν m G u i ι d v w z = G z := by
  unfold raised
  split_ifs with q
  swap; · rfl
  obtain ⟨round, j, peer, rfl⟩ := q
  rw [spot_input]
  by_cases k : ∃ r j' ι' d' v', Mark N u (spot w i j (key ι) d) r j' ι' d' v'
  · obtain ⟨r, j', ι', d', v', k⟩ := k
    have e := (spot_input w i j (key ι) d).symm.trans ((congrArg Prod.snd k.cell).trans (spot_input ..))
    simp only [Prod.mk.injEq, Keygen.Links.Use.pad.injEq] at e
    obtain ⟨e₁, e₂, e₃, rfl⟩ := e
    obtain rfl := key_inj round k.round e₃
    rw [(owes.owed _ _ _ _ _ _ k).1, e₁, e₂, ((view (top_of round)).unique ((sound.reads _ _ _ _ k.read).1 (top_of round))).2]
  · obtain ⟨x, y⟩ := owes.free _ fun r j' ι' d' v' q => k ⟨r, j', ι', d', v', q⟩
    rw [x, gap_shown s ((shown_iff out peer.2 ..).1 (by_contra fun n => p (y (spot_pad ..) n))), zero_smul]
theorem raised_pair (e : Pair G a b) : Pair (raised N o ν m G u i ι d v w) a b := by
  refine ⟨fun z => (e.pairs z).trans ?_, e.others, e.low⟩
  rcases q : b.1 (.inr (.inl z)) with _ | y
  · rfl
  · rw [raised_same s sound owes hi out view z (by rw [q]; nofun)]
theorem raised_owes (fresh : u.read i ι = none) (read : u'.read = update u.read i (update (u.read i) ι (some (d, v)))) (move : u'.move = u.move)
    (fallen : u'.desk.fallen = u.desk.fallen) (names : u'.desk.vault.store.1.names = w.1.names) (outs : u'.desk.vault.store.2 = w.2)
    (old : ∀ r ι', u.read r ι' ≠ none → w.1.names r = u.desk.vault.store.1.names r ∧ w.2 r = u.desk.vault.store.2 r)
    (later : Later P (Near N w i ι d) b b') (there : ∀ z, Near N w i ι d z → b'.1 (.inr (.inl z)) ≠ none) :
    Owes N o ν m (raised N o ν m G u i ι d v w) u' b'.1 := by
  have now (r j ι' d') : spot u'.desk.vault.store r j ι' d' = spot w r j ι' d' := by unfold spot; rw [names, outs]
  have was {r ι' y} (q : u.read r ι' = some y) (j κ d') : spot w r j κ d' = spot u.desk.vault.store r j κ d' := by
    obtain ⟨x, y⟩ := old r ι' (by rw [q]; nofun)
    unfold spot; rw [x, y]
  have other {r ι'} (n : ¬ (r = i ∧ ι' = ι)) : u'.read r ι' = u.read r ι' := by
    rw [read]
    by_cases q : r = i
    · subst q; rw [update_self, update_of_ne fun c => n ⟨rfl, c⟩]
    · rw [update_of_ne q]
  have paid (ι' v') : pay o u' ι' v' = pay o u ι' v' := by rw [pay, pay, move]
  refine ⟨fun z r j ι' d' v' k => ?_, fun z n => ?_⟩
  · by_cases q : r = i ∧ ι' = ι
    · obtain ⟨rfl, rfl⟩ := q
      have e := k.read
      rw [read, update_self, update_self] at e
      cases e
      have near : Near N w r ι' d z := ⟨k.round, j, ⟨(mem_honest.1 k.second).1, k.ne⟩, k.cell.trans (now ..)⟩
      refine ⟨?_, there z near⟩
      rw [raised, if_pos near, k.cell, spot_input, paid]
    · have e := (other q).symm.trans k.read
      obtain ⟨x, y⟩ := owes.owed z r j ι' d' v' ⟨fallen ▸ k.first, fallen ▸ k.second, k.ne, k.round, e, k.cell.trans ((now ..).trans (was e ..))⟩
      exact ⟨by rw [raised_same s sound owes hi out view z y, x, paid], later.keeps z (k.cell ▸ spot_pad ..) y⟩
  · obtain ⟨x, y⟩ := owes.free z fun r j ι' d' v' k => n r j ι' d' v' ⟨fallen ▸ k.first, fallen ▸ k.second, k.ne, k.round,
      (other (by rintro ⟨rfl, rfl⟩; cases fresh.symm.trans k.read)).trans k.read, k.cell.trans ((now ..).trans (was k.read ..)).symm⟩
    by_cases q : Near N w i ι d z
    · obtain ⟨round, j, peer, e⟩ := id q
      have down : j ∈ u.desk.fallen := by_contra fun c => n i j ι d v ⟨fallen ▸ hi, fallen ▸ mem_honest.2 ⟨peer.1, c⟩, peer.2, round,
        by rw [read, update_self, update_self], e.trans (now ..).symm⟩
      refine ⟨by rw [raised, if_pos q, e, spot_input, gap_shown s (.inr down), zero_smul], fun _ c => (c ?_).elim⟩
      rw [fallen, e]; exact (shown_iff out peer.2 ..).2 (.inr down)
    · exact ⟨by rw [raised, if_neg q, x], fun p c => (later.pads z p q).trans (y p (fallen ▸ c))⟩
omit sound owes out view in
theorem raised_sum (round : ι ∈ [23, 25, 26, 27, 28, 29, 30]) :
    ∑ j, signed i j (if Peer N i j then raised N o ν m G u i ι d v w (spot w i j (key ι) d) else 0) = extra N h u.desk.fallen i • pay o u ι v := by
  rw [← s.sums i hi, ← NetBack.Carry.signed_tally, Back.Gather.Carry.signed]
  refine sum_congr rfl fun j _ => ?_
  by_cases p : Peer N i j
  · rw [if_pos p, if_pos (show j.val < N ∧ j ≠ i from p), raised, if_pos ⟨round, j, p, rfl⟩, spot_input]; rfl
  · rw [if_neg p, if_neg (show ¬ (j.val < N ∧ j ≠ i) from p), signed, neg_zero, ite_self]
end
end Graupel.Adaptive.Keygen.RoundsBack.Carry
