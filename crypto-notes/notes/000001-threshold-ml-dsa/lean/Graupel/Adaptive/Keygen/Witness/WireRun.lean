import Graupel.Adaptive.Keygen.Witness.WireStore
import Graupel.Adaptive.Keygen.Proof.Step
/-! # Real messages with falls: a whole run of the relay, for fixed answers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind)
open Graupel.Keygen.Whole (honest)
open Graupel.Keygen.Links (Tools Ring Seat Order)
open Graupel.Keygen.Links.Relay (Walk)
open Graupel.Adaptive.Keygen.Control (Quiet)
open _root_.Graupel.Adaptive.Keygen.One (mem_fallen fallen_corrupt signing_corrupt)
variable {Λ : Tools} {E : Evaluator} {F : Primitives E} {g : (z : Cell Λ) → z.Ans} {W : Walk Λ} {α β : Type}

variable (g W F) in
/-- Each result of the coordinator's program meets P. -/
def Plays (p : Player Λ W.T W.N F α) (u : Stage Λ W.T W.N F) (P : α → Stage Λ W.T W.N F → Prop) : Prop :=
  Sure g (p.serve (answer Λ W.T W.N (fun _ => True) F) u) fun r => P r.1 r.2
theorem Plays.mono {p u} {P P' : α → _ → Prop} (h : Plays F g W p u P) (l : ∀ a u, P a u → P' a u) : Plays F g W p u P' :=
  Sure.mono h fun _ => l _ _
theorem Plays.bind {p u} {f : α → Player Λ W.T W.N F β} {P P'} (h : Plays F g W p u P) (l : ∀ a u, P a u → Plays F g W (f a) u P') :
    Plays F g W (p >>= f) u P' := sure_serve_bind.2 (h.mono l)
theorem Plays.map {p u} {f : α → β} {P} (h : Plays F g W p u fun a => P (f a)) : Plays F g W (f <$> p) u P := h.bind fun _ _ => id
variable (W) in
/-- The seat and the ring hold what a says of party i. -/
def Holds (i : Party) (a : Keygen.Links.Relay.Spot Λ) (s : Seat Λ) (w : Ring Λ) : Prop :=
  s = a.seat ∧ (a.seat.round ≠ 22 → w.names i = W.names i) ∧ w.vowed i = a.vowed
variable (W) in
/-- The parties of D have fallen, and the others are as A says. -/
structure At (D : Finset Party) (A : Party → Keygen.Links.Relay.Spot Λ) (u : Stage Λ W.T W.N F) : Prop where
  fallen : fallen W.T W.N F u.2.2.2.1 = D
  quiet : Quiet u.2.2.2.1.log
  out : u.2.2.1.2 = fun _ => ∅
  honest : ∀ i, i.val < W.N → i ∉ D → Holds W i (A i) (u.2.1 i) u.2.2.1.1 ∧ ∀ p ∈ (A i).kept,
    (u.2.2.2.1.state i : State E × List (State E)).1.secrets = p ∧ u.2.2.2.1.log.pub = (W.view 32).table
theorem At.congr {D A A'} {u : Stage Λ W.T W.N F} (h : At W D A u) (e : ∀ i, i.val < W.N → A' i = A i) : At W D A' u :=
  ⟨h.fallen, h.quiet, h.out, fun i l n => e i l ▸ h.honest i l n⟩
variable (W) in
/-- The board holds party i as a says if it has fallen. -/
def Kept (D : Finset Party) (i : Party) (a : Keygen.Links.Relay.Spot Λ) (x : Option (Seat Λ × Store Λ × Secrets)) : Prop :=
  if i.val < W.N ∧ i ∈ D then ∃ y ∈ x, Holds W i a y.1 y.2.1.1 ∧ y.2.1.2 = fun _ => ∅ else x = none
/-- The walk has the fixed answers, one name for all keys, and nothing cut. -/
structure Fits (g : (z : Cell Λ) → z.Ans) (W : Walk Λ) : Prop where
  (g : W.g = pull g) (names : W.names = fun _ _ => default) (mark : W.mark = fun _ => False) (pads : W.pads = True)
theorem Fits.runs (f : Fits g W) {p : Keygen.Links.Steps Λ α} {w P} (h : W.Runs p w P) :
    Sure (pull g) (p.serve (Keygen.Links.below Λ W.N ∅) w) fun r => P r.1 r.2 := by
  rwa [Keygen.Links.Relay.Store.Runs, f.mark, f.pads, Keygen.Links.Relay.cutting_none, Keygen.Links.Relay.via_lower, f.g] at h
theorem seen {i : Party} {u : Stage Λ W.T W.N F} (m : i ∈ fallen W.T W.N F u.2.2.2.1) (z) (e : Mine i z) :
    Sure g ((seeing Λ W.T W.N F (place z)).serve (answer Λ W.T W.N (fun _ => True) F) u) (· = (g (place z), u)) := by
  obtain ⟨b, s, w, c, l⟩ := u
  rcases z with ((z | z) | z) | z
  · exact sure_bind.2 (Keygen.Whole.Relay.sure_pos trivial rfl)
  · rfl
  · rfl
  · have : Shown (fallen W.T W.N F c) z := by
      rcases z with ⟨⟨_, _, _⟩, _⟩ | z
      · exact Or.imp_right (Or.imp (fun e => by rwa [mem_singleton.1 e]) fun e => by rwa [mem_singleton.1 e]) e
      · cases z <;> exact mem_singleton.1 e ▸ m
    exact sure_bind.2 (Keygen.Whole.Relay.sure_pos this rfl)
section
variable (f : Fits g W) {D A} {b : Board Λ} {u : Stage Λ W.T W.N F} (h : At W D A u) {i : Party} {o : Order Λ}
include f h
theorem plays_order {m a} (kept : Kept W D i (A i) (b i)) (me : (A i).seat.me = i) (form : D = ∅ ∨ ∃ p x t, o = .reply p x t)
    (does : if i.val < W.N then W.Does W.T (W.view 32).table i o (A i) m a else m = {}) :
    Plays F g W (order Λ W.T W.N F b i o) u fun r u' => r.1 = m ∧ Kept W D i a r.2 ∧ At W D (update A i a) u' := by
  have calm (p x t) : Keygen.Links.Trim.Calm (Own i) ((A i).seat.step W.T W.N (fun _ => True) (.reply p x t)) := by
    have := own_step (T := W.T) (N := W.N) (A i).seat (fun _ => True) p x t
    rwa [me] at this
  have other {j} (e : j ≠ i) : update A i a j = A j := update_of_ne e ..
  by_cases hi : i.val < W.N
  swap
  · obtain ⟨_, s, w, c, l⟩ := u
    rw [if_neg hi] at does
    rw [order, show b i = none from (if_neg fun e => hi e.1).mp kept]
    exact sure_bind.2 (Keygen.Whole.Relay.sure_pos (fun m => hi (mem_filter.1 m).2.1)
      ⟨does.symm, (if_neg fun e => hi e.1).mpr rfl, h.congr fun j l => other fun e => hi (e ▸ l)⟩)
  rw [if_pos hi] at does
  by_cases m : i ∈ D
  · obtain ⟨⟨s, ⟨w, x⟩, k⟩, e, ⟨rfl, names, vowed⟩, rfl⟩ := (if_pos ⟨hi, m⟩).mp kept
    obtain ⟨p, x, t, rfl⟩ := form.resolve_left (ne_empty_of_mem m)
    rw [order, Option.mem_def.1 e]
    refine Plays.map (Sure.mono (sure_running (A := Mine i) (seen (h.fallen ▸ m)) (fun _ => trivial) (G := Own i) (fun x c => ⟨.inl rfl, fun w => ?_⟩)
      (calm p x t) (f.runs (does w names vowed))) ?_)
    · cases x <;> first | exact c.elim | exact ⟨trivial, fun _ => trivial⟩ | exact (show _ = i from c) ▸ mine_answer _ w
    rintro ⟨⟨y, w', x'⟩, _⟩ ⟨⟨⟨e₁, e₂, -⟩, -, names', vowed', -⟩, out, rfl⟩
    exact ⟨e₁, (if_pos ⟨hi, m⟩).mpr ⟨_, rfl, ⟨e₂, fun _ => names', vowed'⟩, out⟩, h.fallen, h.quiet, h.out,
      fun j l n => other (j := j) (fun e => n (e ▸ m)) ▸ h.honest j l n⟩
  obtain ⟨_, s, ⟨w, x⟩, c, l⟩ := u
  obtain ⟨⟨seat, names, vowed⟩, -⟩ := h.honest i hi m
  obtain rfl : x = fun _ => ∅ := h.out
  have fell : fallen W.T W.N F c = D := h.fallen
  rw [order, show b i = none from (if_neg fun e => m e.2).mp kept]
  refine sure_bind.2 (Keygen.Whole.Relay.sure_neg (not_not.2 (mem_filter.2 ⟨mem_univ _, hi, fell ▸ m⟩)) (sure_map.2 ?_))
  rw [show s i = (A i).seat from seat]
  have run := f.runs (does w names vowed)
  refine (form.elim (fun n => sure_real (G := fun _ => True) (fun _ _ => .inl (fell.trans n)) (calm_true _) run)
    fun ⟨p, x, t, e⟩ => sure_real (G := Own i) (fun x c => .inr (by cases x <;> first | exact c.elim | nofun)) (e ▸ calm p x t) run).mono ?_
  rintro ⟨⟨y, k, s'⟩, w', x'⟩ ⟨⟨⟨e₁, e₂, e₃⟩, table, names', vowed', frame⟩, out⟩
  refine ⟨e₁, (if_neg fun e => m e.2).mpr rfl, ?_, ?_, out, fun j lt n => ?_⟩
  · cases k <;> exact fell
  · cases k <;> exact h.quiet
  · by_cases q : j = i
    · subst q
      rw [update_self]
      refine ⟨⟨(update_self ..).trans e₂, fun _ => names', vowed'⟩, fun p m => ?_⟩
      obtain rfl : k = some p := e₃.trans m
      exact ⟨congrArg (fun x : State E × List (State E) => x.1.secrets) (update_self j _ c.state), table p rfl⟩
    · rw [other q]
      obtain ⟨⟨a₁, a₂, a₃⟩, a₄⟩ := h.honest j lt n
      refine ⟨⟨(update_of_ne q ..).trans a₁, fun n => (frame j q).1.trans (a₂ n), (frame j q).2.trans a₃⟩, fun p m => ?_⟩
      cases k with
      | none => exact a₄ p m
      | some k => exact ⟨(congrArg (fun x : State E × List (State E) => x.1.secrets) (update_of_ne q _ c.state)).trans (a₄ p m).1, table k rfl⟩
theorem plays_round {A' m} {o : Party → Order Λ} (kept : ∀ i, Kept W D i (A i) (b i)) (me : ∀ i, (A i).seat.me = i)
    (form : D = ∅ ∨ ∀ i, ∃ p x t, o i = .reply p x t)
    (does : ∀ i, if i.val < W.N then W.Does W.T (W.view 32).table i (o i) (A i) (m i) (A' i) else m i = {}) :
    Plays F g W (each 128 fun i => order Λ W.T W.N F b i (o i)) u fun r u' =>
      (fun i => (r i).1) = m ∧ (∀ i, Kept W D i (A' i) (r i).2) ∧ At W D A' u' := by
  refine Sure.mono (Keygen.Whole.Relay.sure_each (I := fun k u => At W D (fun j => if j.val < k then A' j else A j) u)
    (P := fun i r _ => r.1 = m i ∧ Kept W D i (A' i) r.2) (fun i u h => ?_) h) fun r e =>
      ⟨funext fun i => (e.2 i).1, fun i => (e.2 i).2, e.1.congr fun i _ => (if_pos i.isLt).symm⟩
  have e : (if i.val < i.val then A' i else A i) = A i := if_neg (lt_irrefl _)
  refine Sure.mono (plays_order f h (a := A' i) (by rw [e]; exact kept i) (by rw [e]; exact me i) (form.imp_right fun x => x i)
    (by rw [e]; exact does i)) fun r x =>
    ⟨x.2.2.congr fun j _ => ?_, ⟨x.1, x.2.1⟩, fun _ _ _ => id⟩
  by_cases c : j = i
  · rw [c, update_self, if_pos (Nat.lt_succ_self _)]
  · rw [update_of_ne c]; exact if_congr (by have := Fin.val_ne_of_ne c; omega) rfl rfl
end

/-! ## Falls -/
variable (when : Party → ℕ)
/-- The parties that fall up to round ι, and those among them that fall in this round and come before k. -/
def down (N ι k : ℕ) : Finset Party := {j | j.val < N ∧ 23 ≤ when j ∧ (when j < ι ∨ when j = ι ∧ j.val < k)}
theorem mem_down {N ι k} {j : Party} : j ∈ down when N ι k ↔ j.val < N ∧ 23 ≤ when j ∧ (when j < ι ∨ when j = ι ∧ j.val < k) := by
  simp only [down, mem_filter, mem_univ, true_and]
theorem down_next (N ι) : down when N ι 128 = down when N (ι + 1) 0 := Finset.ext fun j => by
  have := j.isLt; simp only [mem_down]; omega
variable {when}
theorem plays_falls (f : Fits g W) {ι} (low : 23 ≤ ι) (high : ι ≤ 32) (skip : ∀ j, when j ≠ 30) (few : #(falling W.N when) < W.T) {b : Board Λ}
    {u : Stage Λ W.T W.N F} (h : At W (down when W.N ι 0) (W.spot ι) u) (kept : ∀ i, Kept W (down when W.N ι 0) i (W.spot ι i) (b i)) :
    Plays F g W (falls Λ W.T W.N F when ι b) u fun r u' => At W (down when W.N ι 128) (W.spot ι) u' ∧ ∀ i,
      Kept W (down when W.N ι 128) i (W.spot ι i) (r i) ∧ (i.val < W.N → when i = ι → ∀ p ∈ (W.spot ι i).kept, ∃ y ∈ r i, y.2.2 = p) := by
  refine Sure.mono (Keygen.Whole.Relay.sure_each (I := fun k u => At W (down when W.N ι k) (W.spot ι) u) (P := fun i r _ =>
    Kept W (down when W.N ι 128) i (W.spot ι i) r ∧ (i.val < W.N → when i = ι → ∀ p ∈ (W.spot ι i).kept, ∃ y ∈ r, y.2.2 = p))
    (fun i u h => ?_) h) fun r e => e
  by_cases c : when i ≠ ι ∨ W.N ≤ i.val
  · rw [if_pos c]
    have e : down when W.N ι (i + 1) = down when W.N ι i := Finset.ext fun j => by
      by_cases q : j = i
      · simp only [mem_down, q]; omega
      · have := Fin.val_ne_of_ne q; simp only [mem_down]; omega
    refine ⟨e ▸ h, ⟨(if_congr ?_ rfl rfl).mp (kept i), fun _ _ => by omega⟩, fun _ _ _ => id⟩
    simp only [mem_down]; omega
  rw [if_neg c]
  obtain ⟨_, s, w, k, l⟩ := u
  have new : i ∉ down when W.N ι i := by rw [mem_down]; omega
  have e : down when W.N ι (i + 1) = insert i (down when W.N ι i) := Finset.ext fun j => by
    by_cases q : j = i
    · simp only [mem_insert, mem_down, q, true_or, iff_true]; omega
    · have := Fin.val_ne_of_ne q; simp only [mem_insert, mem_down, q, false_or]; omega
  have fell : fallen W.T W.N F k = _ := h.fallen
  have room : #(fallen W.T W.N F k) + 1 < W.T := by
    rw [fell, ← card_insert_of_notMem new, ← e]
    exact (card_le_card fun j m => mem_filter.2 ⟨mem_univ _, by rw [mem_down] at m; omega⟩).trans_lt few
  obtain ⟨⟨seat, names, vowed⟩, held⟩ := h.honest i (by omega) new
  refine sure_bind.2 (Keygen.Whole.Relay.sure_neg (by omega) ?_)
  rw [signing_corrupt, if_pos ⟨room, fell ▸ new⟩]
  refine ⟨⟨(fallen_corrupt k i).trans (by rw [e, fell]), fun x m => (List.mem_cons.1 m).elim (⟨i, ·⟩) (h.quiet x), h.out,
    fun j lt n => h.honest j lt fun m => n (e ▸ mem_insert_of_mem m)⟩, ⟨(if_pos ⟨by omega, mem_down when |>.2 (by have := i.isLt; omega)⟩).mpr
      ⟨_, rfl, ⟨seat, fun _ => f.names ▸ rfl, ?_⟩, rfl⟩, fun _ _ p m => ⟨_, rfl, (held p m).1⟩⟩, fun _ _ _ => id⟩
  have := skip i
  show (if (s i).round < 30 then none else some ((s i).vow, (s i).opening)) = if ι < 30 then none else some (W.vowOf i)
  rw [show s i = W.seat ι i from seat]
  refine if_ctx_congr .rfl (fun _ => rfl) fun n => congrArg some (Prod.ext (if_neg n) (if_neg (by omega)))
end Graupel.Adaptive.Keygen.Wire.Control
