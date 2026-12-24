import Graupel.Adaptive.Keygen.Proof.NetBack.Carries.Later
/-! # The pads that carry the move: a reply in key generation -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack.Carry
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Padded View Reply Message Halves Public Reads honest lead)
open Graupel.Keygen.Whole.Mirror (map_same bind_same)
open Graupel.Keygen.Whole.Order (take_range)
open Net (Seat)
open Back.Gather (Low low offing Ans closes closes_still offing_reply via_views law_of_reads reads_of_mem take_gentle known)
open Back.Gather.Carry (Host pads pads_left signed signed_check bind_one Flow)
open Pads (Edge Cover)
open Plays (step_none step_some)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {h : Seat N} {U : Back.Under T N F}
  {P : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {p : Bool} {Δ : Keygen.Whole.Held} {c c' : Cover} {k k' : Desk D}
  {μ : Party × Party → Padded} {ν m : Counts}

variable (h p) in
def weight (C : Finset Party) (a : Party) : ℤ := if p then extra N h.party C a else 0
variable (h o p Δ) in
/-- The layers and the parties in the cell (c, k) and in the run that carries the move (c', k'). p says that a session has passed. -/
structure Tie (c c' : Cover) (k k' : Desk D) : Prop where
  plain : c.moved = 0 ∧ c.adds = 0
  adds : c'.adds = Back.carrier N o
  round : c'.round = c.round
  view : c'.view = c.view
  fallen : c'.fallen = c.fallen
  same : k.fallen = c.fallen
  desk : ∃ y, k' = { k with run := { k.run with held := y } } ∧ ∀ a ∈ honest N c.fallen, y a = k.run.held a + weight h p c.fallen a • Δ
  check : ∀ a ∈ honest N c.fallen, 30 ≤ c.round a → c.check a = c'.check a + weight h p c.fallen a • (c.view a).check Δ
  early : p = false → ∀ a, k.run.round a = 21 ∧ c.round a = 22 ∧ c.view a = .start ∧ k.run.sent a 22 = none
  sync : p = true → ∀ a, 22 ≤ k.run.round a → k.run.round a ≤ 31 → c.round a = k.run.round a ∧ c.view a = k.run.view a
/-- The results of a step, by whether it gives a message. -/
theorem after_cases {C s i x O u v} : let y := Plays.after T N C loads u s i x O v
    y.2.held = s.held ∧ (∀ a, a ≠ i → y.2.round a = s.round a ∧ y.2.view a = s.view a) ∧
    ((y.1.bind Sum.getLeft? = none ∧ (y.2.round i = 0 ∨ y.2.round i = 32)) ∨
      (y.1.bind Sum.getLeft?).isSome ∧ s.round i ≠ 31 ∧ y.2.round i = s.round i + 1 ∧ y.2.view i = v) := by
  unfold Plays.after
  split_ifs with a a'
  · exact ⟨by simp, fun j n => by simp [Run.view, update_of_ne n], .inl ⟨rfl, .inr (update_self ..)⟩⟩
  · exact ⟨by simp, fun j n => ⟨by simp [update_of_ne n], (Plays.send_view_other T N C _ _ _ _ _ n).trans (by simp [Run.view])⟩,
      .inr ⟨rfl, a', by simp, Plays.send_view T N C ..⟩⟩
  · exact ⟨rfl, fun j n => by simp [Run.view, update_of_ne n], .inl ⟨rfl, .inl (update_self ..)⟩⟩
theorem take_check {v v' : View} {x q t} (e : v.take 30 x = some q) (r : Reads t q v') : v'.check Δ = v.check Δ := by
  cases x <;> cases e
  cases (show _ = v' from r); rfl
theorem covered_both {i : Party} {ι : ℕ} {v : View} {e : ℤ} {x u : Padded} (m : Message) (plain : c.adds = 0)
    (sum : x + (if i = h.party then o else 0) = c'.adds c'.fallen i) (check : ι = 31 → c.check i = c'.check i + e • v.check Δ) :
    Pads.covered c i ι (u + ((if ι = 23 then x else 0) + e • added Δ ι v)) (if i = h.party then Back.Gather.shifted o ι m else m) =
      Pads.covered c' i ι u { m with padded := m.padded + e • v.share Δ 0 0 ι } := by
  have one : (if i = h.party then Back.Gather.shifted o ι m else m) =
      { m with padded := m.padded + if ι = 23 then (if i = h.party then o else 0) else 0 } := by
    unfold Back.Gather.shifted; split_ifs <;> first | rfl | rw [add_zero]
  rw [one]
  refine congrArg (fun y => ({ m with padded := y } : Message)) ?_
  show m.padded + _ + (if _ then _ else if _ then (0, 0, 0, c.check i) else _ + if _ then c.adds _ _ else 0) = _
  rw [plain, ← sum]
  generalize (if i = h.party then o else 0) = y
  by_cases q : ι = 24 ∨ ι = 30
  · have : v.share Δ 0 0 ι = 0 := by rcases q with rfl | rfl <;> rfl
    rw [if_pos q, if_pos q, if_neg (by omega), this, smul_zero]
  rw [if_neg q, if_neg q]
  by_cases q' : ι = 31
  · rw [if_pos q', if_pos q', check q', if_neg (by omega), add_zero, add_assoc, q']
    refine congrArg (_ + ·) (Prod.ext (by simp [View.share]) (Prod.ext (by simp [View.share]) (Prod.ext (by simp [View.share]) ?_)))
    exact add_comm ..
  rw [if_neg q', if_neg q', added, if_neg fun e => q (.inr e)]
  show _ = m.padded + _ + _
  generalize e • v.share Δ 0 0 ι = z
  generalize m.padded = a
  split_ifs
  · rw [Pi.zero_apply, Pi.zero_apply]; abel
  · abel
variable (h o p Δ μ ν) in
/-- The results of one call of the layer in both games. -/
def Went {α : Type} (C : Finset Party) (g : Party × Party → Padded) (r r' : (α × Cover) × Kept × Desk D × Low U) : Prop :=
  r.1.1 = r'.1.1 ∧ Tie h o p Δ r.1.2 r'.1.2 r.2.2.1 r'.2.2.1 ∧ Apart μ ν Δ r.2.1 r'.2.1 ∧ r.2.2.2 = r'.2.2.2 ∧
    r.1.2.fallen = C ∧ r'.1.2.moved = g
theorem own_none {i x O u} {l : Low U} (e : i ∉ honest N k.fallen ∨ (k.run.view i).take (k.run.round i) x = none) :
    own loads h U P d b o (.inl (.reply i x O u)) (k, l) = .pure (none, k, l) := by
  rw [own, offing_reply]
  split_ifs with a
  · rw [step_none O (e.resolve_left (not_not.2 a))]
    erw [pure_bind]
    rw [closes_still rfl]
    exact PMF.pure_map ..
  · exact PMF.pure_map ..
theorem own_some {i x O u q v} {l : Low U} (a : i ∈ honest N k.fallen) (e : (k.run.view i).take (k.run.round i) x = some q)
    (r : Reads (known P l) q v) : own loads h U P d b o (.inl (.reply i x O u)) (k, l) =
      (lawWith (low U) (closes h.party d b o true k i (Plays.after T N k.fallen loads u k.run i x O v)) l).map fun r => (r.1.1, r.1.2.2, r.2) := by
  rw [own, offing_reply, if_neg (not_not.2 a), step_some O e, via_map, via_views, lawWith_seq, lawWith_map, law_of_reads r,
    PMF.pure_map, PMF.pure_bind]
set_option maxRecDepth 8000 in
theorem reply_both (zero : o.2.2.2 = 0) (flow : Flow N h.party o μ c.fallen c'.moved) (stream : p = true → Stream N h.party ν c.fallen m)
    (tie : Tie h o p Δ c c' k k') {tb tb'} (apart : Apart μ ν Δ tb tb') (l : Low U) (i x O u) :
    Coupled (Went h o p Δ μ ν c.fallen c'.moved) 1 0
      (lawWith (pads (own loads h U P d b o)) (Pads.answer T N D F Cover.fell (.inl (.inl (.reply i x O u))) c) (tb, k, l))
      (lawWith (moving (taken m Δ) (own loads h U P d b 0)) (Pads.answer T N D F (Back.carry N o) (.inl (.inl (.reply i x O u))) c') (tb', k', l)) := by
  simp only [Pads.answer, tie.round, tie.view]
  rcases e : (c.view i).take (c.round i) x with _ | q
  · exact Coupled.pure ⟨rfl, tie, apart, rfl, rfl, rfl⟩
  simp only [Option.elim_some]
  rw [lawWith_seq, lawWith_seq, views_law (o := o) _ (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl,
    views_law (o := 0) (moving (taken m Δ) (own loads h U P d b 0)) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, PMF.bind_map, PMF.bind_map]
  refine bind_same _ fun ⟨v, l⟩ hv => ?_
  have reads := (reads_of_mem (take_gentle e) hv).1
  dsimp only [comp_apply] at reads ⊢
  rw [lawWith_seq, lawWith_seq]
  refine bind_one (total_both (m := m) tie.plain.1 i (c.round i + 1) v (t := (k, l)) (t' := (k', l)) ⟨apart, rfl, rfl⟩) ?_
  rintro ⟨_, tb, _⟩ ⟨w, tb', _⟩ ⟨rfl, apart, rfl, rfl⟩
  dsimp only at apart ⊢
  rw [lawWith_map, lawWith_map, Pads.game, Pads.game, lawWith_call, lawWith_call, moving, pads_left, pads_left, PMF.map_comp, PMF.map_comp]
  obtain ⟨y, rfl, held⟩ := tie.desk
  by_cases go : i ∈ honest N k.fallen ∧ (k.run.view i).take (k.run.round i) x ≠ none
  swap
  · have stop := (not_and_or.1 go).imp_right not_not.1
    rw [own_none stop, own_none (k := { k with run := { k.run with held := y } }) stop, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, tie, apart, rfl, rfl, rfl⟩
  obtain ⟨q', e'⟩ := Option.ne_none_iff_exists'.1 go.2
  have range := take_range e'
  obtain rfl : p = true := by_contra fun n => by have := (tie.early (Bool.eq_false_iff.2 n) i).1; omega
  obtain ⟨r₁, r₂⟩ := tie.sync rfl i range.1 range.2
  obtain rfl : q = q' := Option.some.inj (e.symm.trans (by rw [r₁, r₂, e']))
  have hi : i ∈ honest N c.fallen := tie.same ▸ go.1
  have count : tally N ν m i = weight h true c.fallen i := (stream rfl).sums i hi
  have pad : (w + ((if c.round i + 1 = 23 then signed N (μ - c'.moved) i else 0) + tally N ν m i • added Δ (c.round i + 1) v)).2.2.2 =
      w.2.2.2 + weight h true c.fallen i • (added Δ (c.round i + 1) v).2.2.2 := by
    have : (if c.round i + 1 = 23 then signed N (μ - c'.moved) i else 0).2.2.2 = 0 := by
      split_ifs; exacts [signed_check (fun p => sub_eq_zero.2 (flow.check p)) i, rfl]
    rw [count]
    exact congrArg (_ + ·) ((congrArg (· + _) this).trans (zero_add _))
  rw [own_some go.1 e' reads, own_some (k := { k with run := { k.run with held := y } }) go.1 e' reads, PMF.map_comp, PMF.map_comp,
    after_held (held i hi) (u := (w + ((if c.round i + 1 = 23 then signed N (μ - c'.moved) i else 0) +
      tally N ν m i • added Δ (c.round i + 1) v)).2.2.2) fun q => by rw [pad, r₁, q]; rfl]
  obtain ⟨keep, others, cases⟩ := after_cases (T := T) (N := N) (loads := loads) (C := k.fallen) (s := k.run) (i := i) (x := x) (O := O) (v := v)
    (u := (w + ((if c.round i + 1 = 23 then signed N (μ - c'.moved) i else 0) + tally N ν m i • added Δ (c.round i + 1) v)).2.2.2)
  generalize Plays.after T N k.fallen loads _ k.run i x O v = z at keep others cases ⊢
  obtain ⟨a, s⟩ := z
  dsimp only at keep others cases
  have sync (j) (n : j ≠ i) (l₁ : 22 ≤ s.round j) (l₂ : s.round j ≤ 31) : c.round j = s.round j ∧ c.view j = s.view j := by
    rw [(others j n).1] at l₁ l₂ ⊢; rw [(others j n).2]; exact tie.sync rfl j l₁ l₂
  have last (l' : Low U) : Went h o true Δ μ ν c.fallen c'.moved
      ((((a.bind Sum.getLeft?).map fun m => if i = h.party then Back.Gather.shifted o (s.round h.party) m else m).elim (none, c) fun m' =>
        (some (Pads.covered c i (c.round i + 1) (w + ((if c.round i + 1 = 23 then signed N (μ - c'.moved) i else 0) +
          tally N ν m i • added Δ (c.round i + 1) v)) m'), { c with
          round := update c.round i (c.round i + 1), view := update c.view i v
          check := if c.round i + 1 = 30 then update c.check i (w + ((if c.round i + 1 = 23 then signed N (μ - c'.moved) i else 0) +
            tally N ν m i • added Δ (c.round i + 1) v)).2.2.2 else c.check })), tb, { k with run := s }, l')
      (((((a.map (Sum.map (fun m => { m with padded := m.padded + weight h true c.fallen i • v.share Δ 0 0 (k.run.round i + 1) }) id)).bind
        Sum.getLeft?).map fun m => if i = h.party then Back.Gather.shifted 0 (s.round h.party) m else m).elim (none, c') fun m' =>
        (some (Pads.covered c' i (c.round i + 1) w m'), { c' with
          round := update c.round i (c.round i + 1), view := update c.view i v
          check := if c.round i + 1 = 30 then update c'.check i w.2.2.2 else c'.check })), tb',
        { k with run := { s with held := y } }, l') := by
    have desk : ∃ y', ({ k with run := { s with held := y } } : Desk D) = { ({ k with run := s } : Desk D) with run := { s with held := y' } } ∧
        ∀ j ∈ honest N c.fallen, y' j = s.held j + weight h true c.fallen j • Δ := ⟨y, rfl, keep ▸ held⟩
    rcases cases with ⟨none, stop⟩ | ⟨some, ne, round, view⟩
    · rcases a with _ | m | m <;> cases none
      all_goals
        refine ⟨rfl, { tie with desk := desk, early := nofun, sync := fun _ j l₁ l₂ => ?_ }, apart, rfl, rfl, rfl⟩
        by_cases n : j = i
        · subst n; dsimp only at l₁ l₂; omega
        · exact sync j n l₁ l₂
    rcases a with _ | m | m <;> cases some
    dsimp only [Option.map_some, Option.bind_some, Option.elim_some, Sum.getLeft?, Sum.map_inl]
    have flat (ι) (m : Message) : (if i = h.party then Back.Gather.shifted 0 ι m else m) = m := by
      unfold Back.Gather.shifted
      split_ifs <;> first | rfl | exact congrArg (fun p => ({ m with padded := p } : Message)) (add_zero _)
    refine ⟨congrArg Option.some ?_, ⟨tie.plain, tie.adds, rfl, rfl, tie.fallen, tie.same, desk, fun j hj l => ?_, nofun,
      fun _ j l₁ l₂ => ?_⟩, apart, rfl, rfl, rfl⟩
    · rw [flat, ← r₁, ← count, show (if i = h.party then Back.Gather.shifted o (s.round h.party) m else m) =
        if i = h.party then Back.Gather.shifted o (c.round i + 1) m else m from ite_congr rfl (fun q => by rw [← q, round, r₁]) fun _ => rfl]
      refine covered_both m tie.plain.2 ((flow.sums i hi).trans (by rw [tie.adds, tie.fallen])) fun q => ?_
      rw [count, take_check (by rw [← e, show c.round i = 30 by omega]) reads]
      exact tie.check i hi (by omega)
    · dsimp only at hj l ⊢
      by_cases n : j = i
      · subst n
        rw [update_self] at l ⊢
        by_cases q : c.round j + 1 = 30
        · rw [if_pos q, if_pos q, update_self, update_self, pad, q]; rfl
        · rw [if_neg q, if_neg q, take_check (by rw [← e, show c.round j = 30 by omega]) reads]
          exact tie.check j hi (by omega)
      · rw [update_of_ne n] at l ⊢
        by_cases q : c.round i + 1 = 30
        · rw [if_pos q, if_pos q, update_of_ne n, update_of_ne n]; exact tie.check j hj l
        · rw [if_neg q, if_neg q]; exact tie.check j hj l
    · dsimp only at l₁ l₂ ⊢
      by_cases n : j = i
      · subst n; rw [update_self, update_self, round, view, r₁]; exact ⟨rfl, rfl⟩
      · rw [update_of_ne n, update_of_ne n]; exact sync j n l₁ l₂
  unfold closes
  dsimp only
  by_cases q : k.run.handle.isNone ∧ s.handle.isSome
  · rw [if_pos q, if_pos q, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    exact map_same _ fun r _ => last r.2
  · rw [if_neg q, if_neg q, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure (last l)
end Graupel.Adaptive.Keygen.NetBack.Carry
