import Graupel.Adaptive.Keygen.Witness.NetPlan
/-! # The last rounds on the lattice engine: one round of the coordinator, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open Graupel.Keygen.Whole (Held View Reply Message Point honest follows)
open Graupel.Keygen.Whole.Relay (Path Said uploaders mem_uploaders mem_honest sure_each sure_pos sure_neg)
open Graupel.Release (Entry)
open Moulin.Engine (Crs)

/-! ## The state of one party -/
/-- The path, the rows of the honest parties, the values that are taken off their points, and the view of each round. -/
structure Walk where (ρ : Path) (h : Party → Held) (x : Party → Point) (v : ℕ → View)
variable (T N : ℕ) (C : Finset Party) (W : Walk)
/-- Party j has sent in round ι. -/
structure Has (s : Keygen.Run) (j : Party) (ι : ℕ) : Prop where
  round : s.round j = ι
  sent : ∀ κ, s.sent j κ = if 23 ≤ κ ∧ κ ≤ ι then some (W.v κ) else none
  given : s.given j = if 24 ≤ ι then (W.ρ.base N C).dealing T N C j else W.ρ.x j
  extra : 25 ≤ ι → s.extra j = -W.x j
  vow : 30 ≤ ι → s.vow j = (W.v 30).check (W.h j)
  own : 31 ≤ ι → s.own j = honest N C
/-- What no step changes. -/
structure Same (s : Keygen.Run) : Prop where
  (draws : s.draws = W.ρ.f) (held : s.held = W.h) (given : ∀ j ∉ honest N C, s.given j = W.ρ.x j)
/-- All honest parties have sent in round ι, and some in the next round. -/
structure Mid (ι : ℕ) (s : Keygen.Run) : Prop extends Same N C W s where
  has : ∀ j ∈ honest N C, Has T N C W s j ι ∨ Has T N C W s j (ι + 1)
/-- The reply r to round ι fixes the points, the added value or the set of commitments of party i as the path says. -/
def Notes (ι : ℕ) (i : Party) (O : Finset Party) (r : Reply) : Prop := ∀ s, Same N C W s → Has T N C W s i ι →
  let s' := s.note T N C i O r
  (s'.given i = if 24 ≤ ι + 1 then (W.ρ.base N C).dealing T N C i else W.ρ.x i) ∧ (25 ≤ ι + 1 → s'.extra i = -W.x i) ∧
    (31 ≤ ι + 1 → s'.own i = honest N C)
variable {T N C W} {s : Keygen.Run} {i j : Party} {ι κ : ℕ} {O : Finset Party} {r : Reply} {v : View}
theorem note_fixed : let s' := s.note T N C i O r
    s'.draws = s.draws ∧ s'.held = s.held ∧ s'.round = s.round ∧ s'.sent = s.sent ∧ s'.vow = s.vow := by
  cases r <;> first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | (simp only [Keygen.Run.note]; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
theorem note_other (ne : j ≠ i) : let s' := s.note T N C i O r
    s'.given j = s.given j ∧ s'.extra j = s.extra j ∧ s'.own j = s.own j := by
  cases r <;> simp only [Keygen.Run.note, update_of_ne ne, and_self]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩
theorem Has.note (h : Has T N C W s j κ) (ne : j ≠ i) : Has T N C W (s.note T N C i O r) j κ := by
  obtain ⟨-, -, a, b, c⟩ := note_fixed (s := s) (T := T) (N := N) (C := C) (i := i) (O := O) (r := r)
  obtain ⟨d, e, f⟩ := note_other (s := s) (T := T) (N := N) (C := C) (O := O) (r := r) ne
  exact ⟨a ▸ h.round, b ▸ h.sent, d ▸ h.given, e ▸ h.extra, c ▸ h.vow, f ▸ h.own⟩
theorem Has.send (h : Has T N C W s j κ) (ne : j ≠ i) : Has T N C W (s.send T N C 0 i ι v).2 j κ := by
  refine ⟨(update_of_ne ne ..).trans h.round, fun k => (congrFun (update_of_ne ne ..) k).trans (h.sent k), h.given, h.extra,
    fun l => Eq.trans ?_ (h.vow l), h.own⟩
  show (if ι = 30 then update s.vow i _ else s.vow) j = _
  split_ifs
  exacts [update_of_ne ne .., rfl]
theorem Same.note (h : Same N C W s) (hi : i ∈ honest N C) : Same N C W (s.note T N C i O r) :=
  ⟨note_fixed.1.trans h.draws, note_fixed.2.1.trans h.held,
    fun j m => (note_other fun (e : j = i) => m (e ▸ hi)).1.trans (h.given j m)⟩
theorem Has.next (h : Has T N C W s i ι) (b : Same N C W s) (low : 22 ≤ ι) (n : Notes T N C W ι i O r) :
    Has T N C W ((s.note T N C i O r).send T N C 0 i (ι + 1) (W.v (ι + 1))).2 i (ι + 1) := by
  obtain ⟨-, held, -, sent, vow⟩ := note_fixed (s := s) (T := T) (N := N) (C := C) (i := i) (O := O) (r := r)
  obtain ⟨n₁, n₂, n₃⟩ := n s b h
  refine ⟨update_self .., fun k => (congrFun (update_self ..) k).trans ?_, n₁, n₂, fun l => ?_, n₃⟩
  · rw [sent, update_apply, h.sent]
    split_ifs <;> first | rfl | omega | simp_all
  · show (if ι + 1 = 30 then update _ i _ else _) i = _
    split_ifs with e
    · rw [update_self, held, b.held, e, add_zero]
    · rw [vow]; exact h.vow (by omega)
theorem Has.view (h : Has T N C W s i ι) (start : W.v 22 = .start) (low : 22 ≤ ι) : s.view i = W.v ι := by
  rw [Keygen.Run.view, h.round, h.sent]
  split_ifs
  · rfl
  · rw [show ι = 22 by omega, start]; rfl
theorem Mid.echo (h : Mid T N C W ι s) (low : 23 ≤ ι) : s.Echo N C ι (W.v ι) := fun j m => by
  rcases h.has j m with a | a <;> rw [a.sent, if_pos (by omega)]
theorem Mid.dealt (h : Mid T N C W ι s) (low : 24 ≤ ι) (m : j ∈ honest N C) : s.given j = (W.ρ.base N C).dealing T N C j := by
  rcases h.has j m with a | a <;> rw [a.given, if_pos (by omega)]
/-- The points of the fallen uploaders are taken off. -/
theorem points_eq (room : T ≤ N) (off : ∀ i, W.x i = ∑ j ∈ C with j.val < T, W.ρ.x j i) (b : Same N C W s)
    (given : ∀ j ∈ honest N C, s.given j = (W.ρ.base N C).dealing T N C j) (extra : s.extra i = -W.x i) :
    s.points T i = W.ρ.point T N C i := by
  have split : ({j | j.val < T} : Finset Party) = uploaders T N C ∪ {j ∈ C | j.val < T} := by
    ext j
    simp only [mem_union, mem_uploaders, mem_honest, mem_filter, mem_univ, true_and]
    by_cases m : j ∈ C <;> simp [m]
    omega
  have apart : Disjoint (uploaders T N C) {j ∈ C | j.val < T} :=
    disjoint_left.2 fun j a b => (mem_honest.1 (mem_uploaders.1 a).1).2 (mem_filter.1 b).1
  rw [Keygen.Run.points, split, sum_union apart, extra, off, sum_congr rfl fun j m => congrFun (given j (mem_uploaders.1 m).1) i,
    sum_congr (s₂ := {j ∈ C | j.val < T}) rfl fun j m => congrFun (b.given j fun u => (mem_honest.1 u).2 (mem_filter.1 m).1) i,
    add_assoc, add_neg_cancel, add_zero]
  rfl
/-- The share that party i sends in round ι. -/
def Walk.share (W : Walk) (T : ℕ) (i : Party) (ι : ℕ) :=
  (W.v ι).share (W.h i) (if i.val < T then (W.ρ.f i).own else 0) (if i = 0 then 1 else 0) ι
theorem said_send (hi : i ∈ honest N C) (b : Same N C W s) (given : ι = 24 → s.given i = (W.ρ.base N C).dealing T N C i)
    (points : ι = 29 → s.points T i = (W.ρ.base N C).points T N C i) :
    Said T N C (W.ρ.base N C) ι (W.v ι) i (s.send T N C 0 i ι (W.v ι)).1 ∧ (s.send T N C 0 i ι (W.v ι)).1.padded = W.share T i ι := by
  have e : i ∈ uploaders T N C ↔ i.val < T := mem_uploaders.trans (and_iff_right hi)
  have f : (W.ρ.base N C).draws = W.ρ.f := rfl
  unfold Keygen.Run.send Walk.share
  dsimp only
  rw [b.draws, b.held]
  generalize View.share _ _ _ _ _ = y
  split_ifs with h₁ h₂ h₃ <;> refine ⟨?_, rfl⟩ <;> constructor <;> simp_all

/-! ## Single answers -/
variable {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {σ : Crs (Base N)} {g : Fixed N}
variable (T N D F c) in
abbrev State := World N × (host T N (fun _ => True) D F c).S
variable (T N D F c n σ) in
abbrev answers := answer T N (fun _ => True) D F c n σ
theorem sure_later {α : Type} {p : Keygen.Code α} {P} (h : Sure (fun z => g (.inl z)) p P) : Sure g (later N p) P := h.via fun _ => rfl
theorem sure_asks {α : Type} {p : Keygen.Whole.Code α} {P : α → Prop} (h : Sure g.views p P) (u : State T N D F c) :
    Sure g ((asks T N D F p).serve (answers T N D F c n σ) u) fun y => P y.1 ∧ y.2 = u := by
  obtain ⟨w, ω, s, k, l⟩ := u
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask z k ih =>
    rcases z with z | z
    exacts [sure_bind.2 (sure_map.2 (sure_later (sure_pos trivial (ih _ h)))), ih _ h]
variable {w : World N} {ω : Party → D.Ω} {k : Config (scheme F T N)} {l : List Entry} {v' : View}
theorem sure_other {P} (fell : fallen T N F k = C) (hi : i ∉ honest N C) (h : P (none, w, ω, s, k, l)) :
    Sure g (answers T N D F c n σ (.base (.reply i r O 0)) (w, ω, s, k, l)) P :=
  sure_map.2 (sure_later (sure_pos (fell ▸ hi) h))
theorem sure_step {P} (fell : fallen T N F k = C) (hi : i ∈ honest N C) (hr : s.round i = ι) (hv : s.view i = v)
    (hx : Keygen.Whole.Relay.Moves g.views v ι r v') (ht : s.Passes T N C (fun _ => True) i O v v' ι)
    (sends : ι ≠ 31 → let y := (s.note T N C i O r).send T N C 0 i (ι + 1) v'; P (some y.1, w, ω, y.2, k, l))
    (stores : ι = 31 → let p := (s.note T N C i O r).secrets T N i v'
      P (none, w, ω, { s.note T N C i O r with round := update (s.note T N C i O r).round i 32 },
        ⟨{ k.log with pub := p.table }, update k.state i (holding p), ()⟩, l)) :
    Sure g (answers T N D F c n σ (.base (.reply i r O 0)) (w, ω, s, k, l)) P := by
  obtain ⟨p, e, hp⟩ := hx
  refine sure_map.2 (sure_later (sure_neg (not_not.2 (fell ▸ hi)) (sure_map.2 ?_)))
  unfold Keygen.Run.step
  simp only [hr, hv, e, fell, Option.elim_some]
  refine sure_map.2 (Sure.mono (hp.via (by rintro (_ | _) <;> rfl)) ?_)
  rintro _ rfl
  rw [if_neg (not_not.2 ht)]
  by_cases h : ι = 31
  · rw [if_pos h]; exact stores h
  · rw [if_neg h]; exact sends h
variable {x : Party → Reply}
theorem sure_view {P} (h : Keygen.Whole.Relay.Moves g.views v ι r v') (u : State T N D F c) (m : Party → Message) (hP : P ((v', m), u)) :
    Sure g ((asks T N D F ((v.take ι r).getD (pure v)) >>= fun y => pure (y, m)).serve (answers T N D F c n σ) u) P := by
  obtain ⟨p, e, hp⟩ := h
  rw [e]
  exact sure_serve_bind.2 ((sure_asks hp u).mono fun y e => by rw [e.1, e.2]; exact hP)
theorem below_iff (hi : j ≠ i) : j.val < i.val + 1 ↔ j.val < i.val := by have := Fin.val_ne_of_ne hi; omega

/-! ## A round -/
variable (T N C W) in
/-- All honest parties wait for the reply to round ι. -/
def Ready (ι : ℕ) (s : Keygen.Run) : Prop := Same N C W s ∧ ∀ j ∈ honest N C, Has T N C W s j ι
/-- All honest parties take their replies and send in the next round. -/
theorem sure_round (room : T ≤ N) (off : ∀ i, W.x i = ∑ j ∈ C with j.val < T, W.ρ.x j i) (none_added : W.ρ.e = 0)
    (start : W.v 22 = .start) (fell : fallen T N F k = C) (low : 22 ≤ ι) (hι : ι ≠ 31) (hs : Ready T N C W ι s)
    (moves : ∀ j, Keygen.Whole.Relay.Moves g.views (W.v ι) ι (x j) (W.v (ι + 1))) (notes : ∀ j, Notes T N C W ι j O (x j))
    (pass : ∀ s, Mid T N C W ι s → ∀ j ∈ honest N C, Has T N C W s j ι → s.Passes T N C (fun _ => True) j O (W.v ι) (W.v (ι + 1)) ι) :
    Sure g ((deliver T N D F O ι (W.v ι) x).serve (answers T N D F c n σ) (w, ω, s, k, l)) fun y => ∃ s' m,
      y = ((W.v (ι + 1), m), w, ω, s', k, l) ∧ Ready T N C W (ι + 1) s' ∧
      ∑ j, (m j).padded = ∑ j ∈ honest N C, W.share T j (ι + 1) ∧ ∀ j, Said T N C (W.ρ.base N C) (ι + 1) (W.v (ι + 1)) j (m j) := by
  let I (a : ℕ) (u : State T N D F c) : Prop := ∃ s, u = (w, ω, s, k, l) ∧ Same N C W s ∧
    ∀ j ∈ honest N C, Has T N C W s j (if j.val < a then ι + 1 else ι)
  let P (i : Party) (m : Option Message) (_ : State T N D F c) : Prop :=
    Said T N C (W.ρ.base N C) (ι + 1) (W.v (ι + 1)) i (m.getD ⟨0, 0, 0, 0, 0⟩) ∧
      (m.getD ⟨0, 0, 0, 0, 0⟩).padded = if i ∈ honest N C then W.share T i (ι + 1) else 0
  refine sure_serve_bind.2 ((sure_each (I := I) (P := P) ?_ ⟨s, rfl, hs.1, hs.2⟩).mono ?_)
  · rintro i _ ⟨s, rfl, same, now⟩
    erw [serve_call]
    by_cases hi : i ∈ honest N C
    swap
    · exact sure_other fell hi ⟨⟨s, rfl, same, fun j m => by simpa only [below_iff fun (e : j = i) => hi (e ▸ m)] using now j m⟩,
        ⟨Keygen.Whole.Relay.said_none hi, (if_neg hi).symm⟩, fun _ _ _ => id⟩
    have me := now i hi
    rw [if_neg (lt_irrefl _)] at me
    have mid : Mid T N C W ι s := ⟨same, fun j m => by have := now j m; split_ifs at this; exacts [.inr this, .inl this]⟩
    have next := me.next same low (notes i)
    have said := said_send (T := T) (ι := ι + 1) hi (same.note (T := T) (O := O) (r := x i) hi)
      (fun e => next.given.trans (if_pos e.ge)) fun e => (points_eq room off (same.note hi) (fun j m => by
        by_cases u : j = i
        · exact u ▸ next.given.trans (if_pos (by omega))
        · exact (note_other u).1.trans (mid.dealt (by omega) m)) (next.extra (by omega))).trans (by
          rw [Keygen.Whole.Run.points, show (W.ρ.base N C).extra = 0 from none_added]; exact (add_zero _).symm)
    refine sure_step fell hi me.round (me.view start low) (moves i) (pass s mid i hi me) (fun _ =>
      ⟨⟨_, rfl, ⟨(same.note hi).draws, (same.note hi).held, (same.note hi).given⟩, fun j m => ?_⟩,
        ⟨said.1, said.2.trans (if_pos hi).symm⟩, fun _ _ _ => id⟩) fun e => absurd e hι
    by_cases e : j = i
    · subst e; rw [if_pos (Nat.lt_succ_self _)]; exact next
    · simp only [below_iff e]; exact ((now j m).note e).send e
  rintro ⟨m, _⟩ ⟨⟨s', rfl, same, now⟩, said⟩
  refine sure_view (moves 0) _ _ ⟨s', _, rfl, ⟨same, fun j h => by have := now j h; rwa [if_pos j.isLt] at this⟩, ?_,
    fun j => (said j).1⟩
  · rw [sum_congr rfl fun j _ => (said j).2, sum_ite_mem, univ_inter]
/-- All honest parties take the last reply and store. -/
theorem sure_store (some : (honest N C).Nonempty) (fell : fallen T N F k = C) (hs : Ready T N C W 31 s)
    (check : ∑ j with j.val < N, (if j ∈ honest N C then (W.v 30).check (W.h j) else (W.v 31).commits j) = 0) :
    Sure g ((deliver T N D F O 31 (W.v 31) fun _ => .store 0 0).serve (answers T N D F c n σ) (w, ω, s, k, l)) fun y =>
      y.1.1 = W.v 31 ∧ y.2.2.2.1.handle.isSome ∧ y.2.2.2.2.1.log = { k.log with pub := (W.v 31).table } ∧ y.2.2.2.2.2 = l := by
  let I (a : ℕ) (u : State T N D F c) : Prop := u.2.2.2.1.log.events = k.log.events ∧ u.2.2.2.2 = l ∧ ∀ j ∈ honest N C,
    u.2.2.1.sent j 31 = W.v 31 ∧ u.2.2.1.own j = honest N C ∧ u.2.2.1.vow j = (W.v 30).check (W.h j) ∧
      if j.val < a then u.2.2.1.handle.isSome ∧ u.2.2.2.1.log.pub = (W.v 31).table else u.2.2.1.round j = 31
  have moves : Keygen.Whole.Relay.Moves g.views (W.v 31) 31 (.store 0 0) (W.v 31) := ⟨_, rfl, rfl⟩
  refine sure_serve_bind.2 ((sure_each (I := I) (P := fun _ _ _ => True) ?_ (s := (w, ω, s, k, l)) ⟨rfl, rfl, fun j m =>
    have a := hs.2 j m; ⟨(a.sent 31).trans (if_pos (by omega)), a.own le_rfl, a.vow (by omega), (if_neg (Nat.not_lt_zero _)).mpr a.round⟩⟩).mono ?_)
  · rintro i ⟨w, ω, s, k', l'⟩ ⟨events, rfl, now⟩
    have fell' : fallen T N F k' = C := fell ▸ filter_congr fun j _ => by rw [Log.Corrupt, Log.Corrupt, show k'.log.events = _ from events]
    erw [serve_call]
    by_cases hi : i ∈ honest N C
    swap
    · exact sure_other fell' hi ⟨⟨events, rfl, fun j m => by simpa only [below_iff fun (e : j = i) => hi (e ▸ m)] using now j m⟩,
        trivial, fun _ _ _ => id⟩
    obtain ⟨sent, own, -, me⟩ := now i hi
    rw [if_neg (lt_irrefl _)] at me
    dsimp only at sent own me now
    have handle : (s.note T N C i O (.store 0 0)).handle.isSome := by
      simp only [Keygen.Run.note]; split_ifs with e
      exacts [e, rfl]
    refine sure_step fell' hi me (by rw [Keygen.Run.view, me, sent]; rfl) moves
      ⟨fun j m => (now j m).1, fun j m => (now j m).2.1.trans own.symm, ?_⟩ (fun e => absurd rfl e) fun _ =>
        ⟨⟨events, rfl, fun j m => ?_⟩, trivial, fun _ _ _ => id⟩
    · rw [own, ← check]
      exact sum_congr rfl fun j _ => if_ctx_congr .rfl (fun m => (now j m).2.2.1) fun _ => rfl
    obtain ⟨-, -, round, sent', vow⟩ := note_fixed (s := s) (T := T) (N := N) (C := C) (i := i) (O := O) (r := .store 0 0)
    have own' : (s.note T N C i O (.store 0 0)).own = s.own := by simp only [Keygen.Run.note]; split_ifs <;> rfl
    obtain ⟨a, b, d, e⟩ := now j m
    refine ⟨sent' ▸ a, own' ▸ b, vow ▸ d, ?_⟩
    split_ifs with lt
    · exact ⟨handle, rfl⟩
    · have ne : j ≠ i := fun u => lt (u ▸ Nat.lt_succ_self _)
      rw [if_neg (mt (below_iff ne).2 lt)] at e
      exact (update_of_ne ne ..).trans (round ▸ e)
  rintro ⟨m, u⟩ ⟨⟨events, rest, now⟩, -⟩
  obtain ⟨j, hj⟩ := some
  have last := (if_pos j.isLt).mp (now j hj).2.2.2
  exact sure_view moves _ _ ⟨rfl, last.1, congrArg₂ Log.mk last.2 events, rest⟩
end Graupel.Adaptive.Keygen.Net.Control
