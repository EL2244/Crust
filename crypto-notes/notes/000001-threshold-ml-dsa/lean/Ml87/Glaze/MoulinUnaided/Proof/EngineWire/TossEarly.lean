import Ml87.Glaze.MoulinUnaided.Proof.EngineWire.TossHide
-- A copy of `MoulinUnaided.Proof.EngineWire.TossEarly`, cut to what is used here, with no constant changed.
/-! # A read of `G` that nobody sees changes nothing -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses
open Common Common.Channels Classical Function Finset
open scoped ENNReal
variable {P : Plan} {α β : Type}

/-- The state with other tables for values and matrices, and other records of the simulator. -/
def State.with (z : State P) (u : State P) : State P := { z with toss := u.toss, crs := u.crs, opened := u.opened, done := u.done }
/-- The step reads commitments alone. -/
structure Apart (p : State P → PMF (α × State P)) : Prop where
  eq : ∀ z u (F : α × State P → ℝ≥0∞), mean (p (z.with u)) F = mean (p z) fun y => F (y.1, y.2.with u)
theorem Apart.self {p : State P → PMF (α × State P)} (h : Apart p) (z F) : mean (p z) F = mean (p z) fun y => F (y.1, y.2.with z) :=
  h.eq z z F
theorem apart_total (s : P.S) (k r) (l : List P.Id) (m) : Apart (total s k r l m) := by
  induction l generalizing m with
  | nil => exact ⟨fun z u F => by simp only [total, mean_pure]⟩
  | cons j l ih =>
    refine ⟨fun z u F => ?_⟩
    simp only [total, hash, mean_bind, mean_map]
    refine mean_congr _ fun y _ => ?_
    split_ifs
    · exact (ih _).eq { z with com := y.2 } u F
    · rw [mean_pure, mean_pure]; rfl
theorem apart_commit (s : P.S) (j) : Apart (hostA (.commit s j)) := ⟨fun z u F => by
  simp only [hostA, host, show (z.with u).vowed = z.vowed from rfl]
  rcases z.vowed (s, j) with _ | c
  · by_cases l : j ∈ P.late s
    · simp only [l, not_true, or_false, Bool.false_eq_true, if_false, mean_map]; rfl
    · simp only [l, not_false_eq_true, or_true, if_true, vow, hash, mean_bind, mean_map]; rfl
  · simp only [mean_pure]⟩
theorem apart_reveal (s : P.S) (j k) : Apart (hostA (.reveal s j k)) := ⟨fun z u F => by
  simp only [hostA, show (z.with u).vowed = z.vowed from rfl]
  rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩ <;> simp only [mean_pure, mean_bind, mean_map] <;> rfl⟩
theorem apart_com (s : P.S) (j r) : Apart (hash (.commit s j r)) := ⟨fun z u F => by simp only [hash, mean_map]; rfl⟩

/-- The step commutes with a read at `x`. -/
structure Swaps (x : Hash P) (p : State P → PMF (α × State P)) : Prop where
  eq : ∀ z (F : α × State P → ℝ≥0∞), mean (hash x z) (fun a => mean (p a.2) F) =
    mean (p z) fun y => mean (hash x y.2) fun a => F (y.1, a.2)
def Hash.Late : Hash P → Prop | .commit .. => False | _ => True
theorem Apart.swaps {p : State P → PMF (α × State P)} (h : Apart p) {x : Hash P} (hx : x.Late) : Swaps x p := ⟨fun z F => by
  rw [h.self]
  cases x with
  | commit => cases hx
  | toss s m =>
    simp only [hash, mean_map]
    exact (mean_congr _ fun a _ => h.eq z { z with toss := a.2 } F).trans (mean_comm ..)
  | crs m =>
    simp only [hash, mean_map]
    exact (mean_congr _ fun a _ => h.eq z { z with crs := a.2 } F).trans (mean_comm ..)⟩
theorem swaps_hash {x : Hash P} (hx : x.Late) (y : Hash P) : Swaps x (hash y) := by
  cases y with
  | commit s j r => exact (apart_com s j r).swaps hx
  | toss s m =>
    cases x with
    | commit => cases hx
    | toss s' m' => exact ⟨fun z F => by
        simp only [hash, mean_map]; exact value_comm (s', m') (s, m) fun _ b T => F (b, { z with toss := T })⟩
    | crs m' => exact ⟨fun z F => by simp only [hash, mean_map]; exact mean_comm ..⟩
  | crs m =>
    cases x with
    | commit => cases hx
    | toss s' m' => exact ⟨fun z F => by simp only [hash, mean_map]; exact mean_comm ..⟩
    | crs m' => exact ⟨fun z F => by
        simp only [hash, mean_map]; exact value_comm m' m fun _ b T => F (b, { z with crs := T })⟩
theorem Swaps.bind {x : Hash P} {p : State P → PMF (α × State P)} (f : α → State P → PMF (β × State P)) (hp : Swaps x p)
    (hf : ∀ a, Swaps x (f a)) : Swaps x fun z => (p z).bind fun y => f y.1 y.2 := ⟨fun z F => by
  simp only [mean_bind]
  exact (hp.eq z fun y => mean (f y.1 y.2) F).trans (mean_congr _ fun y _ => (hf y.1).eq y.2 F)⟩
theorem Swaps.pure {x : Hash P} (a : α) : Swaps x fun z => .pure (a, z) := ⟨fun z F => by simp only [mean_pure]⟩
theorem Swaps.congr {x : Hash P} {p q : State P → PMF (α × State P)} (h : Swaps x q) (e : ∀ z, p z = q z) : Swaps x p := funext e ▸ h
theorem swaps_expand {x : Hash P} (hx : x.Late) (s m) : Swaps x (expand s m) := by
  refine (Swaps.bind (fun (v : P.V) z => if P.seeded s then (hash (.crs m) z).map fun u => (some (v, u.1), u.2)
    else .pure (some (v, default), z)) (swaps_hash hx (.toss s m)) fun v => ?_).congr fun _ => by rw [expand]
  by_cases h : P.seeded s
  · exact (Swaps.bind (fun (u : P.U) z => .pure (some (v, u), z)) (swaps_hash hx (.crs m)) fun _ => .pure _).congr fun _ => if_pos h
  · exact (Swaps.pure _).congr fun _ => if_neg h
theorem swaps_host {x : Hash P} (hx : x.Late) (c : Call P) : Swaps x (hostA c) := by
  cases c with
  | G y => exact swaps_hash hx y
  | commit s j => exact (apart_commit s j).swaps hx
  | reveal s j k => exact (apart_reveal s j k).swaps hx
  | read s k r =>
    refine (Swaps.bind (fun (y : Option P.M) z => y.elim (.pure (none, z)) fun m => expand s m z) ((apart_total s k r _ 0).swaps hx)
      fun y => ?_).congr fun _ => by rw [hostA, plainRead]
    cases y; exacts [.pure _, swaps_expand hx ..]
theorem early {x : Hash P} (hx : x.Late) (A : Prog (Call P) (Call.Ans P) Prop) (z : State P) :
    mean (hash x z) (fun a => win hostA A a.2) = win hostA A z := by
  have := kernel_eq hostA hostA (fun z => (hash x z).map Prod.snd) (fun _ => True)
    (fun c z _ => ⟨fun F => by simp only [mean_map]; exact (swaps_host hx c).eq z F, fun _ _ => trivial⟩) A ind (t := z) trivial
  rwa [mean_map] at this
theorem early_expand (A : Prog (Call P) (Call.Ans P) Prop) (s m) (z : State P) :
    mean (expand s m z) (fun a => win hostA A a.2) = win hostA A z := by
  rw [expand, mean_bind, ← early (x := .toss s m) trivial]
  refine mean_congr _ fun v _ => ?_
  split_ifs
  · rw [mean_map]; exact early (x := .crs m) trivial A v.2
  · rw [mean_pure]
/-- The state with other records of the simulator. -/
def State.notes (z : State P) (o : P.S × P.Id → Option P.κ) (d : P.S → Option (P.κ × P.V × P.U)) : State P := { z with opened := o, done := d }
theorem host_notes (c : Call P) (z : State P) (o d) (F : Call.Ans P c × State P → ℝ≥0∞) :
    mean (hostA c (z.notes o d)) F = mean (hostA c z) fun y => F (y.1, y.2.notes o d) := by
  have apart {α : Type} {p : State P → PMF (α × State P)} (h : Apart p) (z : State P) (F : α × State P → ℝ≥0∞) :
      mean (p (z.notes o d)) F = mean (p z) fun y => F (y.1, y.2.notes o d) := (h.eq z (z.notes o d) F).trans (h.self z fun y => F (y.1, y.2.notes o d)).symm
  cases c with
  | G x => cases x <;> simp only [hostA, host, hash, mean_map] <;> rfl
  | commit s j => exact apart (apart_commit s j) z F
  | reveal s j k => exact apart (apart_reveal s j k) z F
  | read s k r =>
    simp only [hostA, plainRead, mean_bind]
    refine (apart (apart_total ..) z _).trans (mean_congr _ fun y _ => ?_)
    rcases y with ⟨_ | m, y⟩
    · simp only [Option.elim, mean_pure]
    · simp only [Option.elim, expand, hash, mean_bind, mean_map]
      refine mean_congr _ fun v _ => ?_
      split_ifs <;> simp only [mean_map, mean_pure] <;> rfl
theorem win_notes (A : Prog (Call P) (Call.Ans P) Prop) (z : State P) (o d) : win hostA A (z.notes o d) = win hostA A z := by
  induction A generalizing z with
  | ret a => simp only [win_ret]
  | draw p k ih => simp only [win_draw, ih]
  | ask x k ih => simp only [win_ask, host_notes, ih]
theorem hopB (A : Prog (Call P) (Call.Ans P) Prop) (z : State P) : win hostA A z = win hostB A z := by
  induction A generalizing z with
  | ret a => simp only [win_ret]
  | draw p k ih => simp only [win_draw, ih]
  | ask x k ih =>
    simp only [win_ask, ← ih]
    cases x with
    | reveal s j k' =>
      simp only [hostA, hostB]
      rcases z.vowed (s, j) with _ | ⟨c, _ | r⟩
      case some.none =>
        simp only [mean_bind, mean_map]
        refine mean_congr _ fun r _ => mean_congr _ fun pad _ => ?_
        have e := (win_notes (k r) (z.set s j c r pad) (update z.opened (s, j) (some k')) z.done).symm
        split_ifs
        · rw [mean_map]
          exact e.trans ((early_expand (k r) s _ _).symm.trans (mean_congr _ fun y _ => (win_notes (k r) y.2 y.2.opened _).symm))
        · rw [mean_pure]; exact e
      all_goals rfl
    | _ => rfl
end MoulinUnaided.EngineWire.Tosses
