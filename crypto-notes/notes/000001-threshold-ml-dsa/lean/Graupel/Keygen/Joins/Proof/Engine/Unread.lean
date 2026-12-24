import Graupel.Keygen.Joins.Proof.Engine.Step
import Graupel.Keygen.Whole.Proof.Unread
/-! # Key generation before any later game: shares that a run does not read before the last message of a round -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Runs
open Classical Finset Function Common _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Whole.Order Unread
open Late (seen)
open scoped ENNReal
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop}
variable {D α : Type} {F : After D α} {w w' : Held} {lift : Party → RQ}
/-- The named shares, and the state of key generation without its padded messages. -/
def known (u : Stage F) : Option Names × Run := (u.1, { u.2.1 with pads := 0 })
/-- The answer and the state of the game after a step with the result y. -/
def post (lift : Party → RQ) (i : Party) (κ : ℕ) (d : D) (n : Option Names) (g : Rest F)
    (y : Option (Message ⊕ Secrets) × Run) : Option Message × Stage F :=
  (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 }, raisedNote T N C F (lift i) i κ d y g)
theorem fixed_post (i : Party) (x : Reply) (d n s g) : fixed T N C loads F w lift (.inl (.inr (.inr (i, x, d)))) (n, s, g) =
    if i ∉ honest N C then pure (none, n, s, g) else
      post (T := T) (N := N) (C := C) lift i (s.round i) d n g <$> (holds s (handed N C (n.getD 0) w)).step T N C loads i x := rfl
theorem known_post (i κ d n g) (s : Run) (h : Party → Held) (m : Message) (p : Party → ℕ → Padded) :
    known (post (F := F) (T := T) (N := N) (C := C) lift i κ d n g (some (.inl m), holds { s with pads := p } h)).2 =
      (n, { s with held := 0, pads := 0 }) := rfl
theorem post_holds (i κ d n g o) (s : Run) (h h' : Party → Held) :
    post (F := F) (T := T) (N := N) (C := C) lift i κ d n g (o, holds s h) = post (T := T) (N := N) (C := C) lift i κ d n g (o, holds s h') := by
  rcases o with _ | _ | _ <;> rfl
/-- The last message of round ι shows the shares, and a message of another round shows them only through their sum. -/
theorem post_seen {ι ι' : ℕ} {i : Party} (κ d n g) (s : Run) (h h' : Party → Held) (v : View) (u : Padded)
    (hw : ι' ≠ ι → (∀ j ∈ honest N C, j ≠ i → (s.sent j ι').isSome) → ∀ j, (holds s h).share T j v ι' = (holds s h').share T j v ι') :
    let y (h : Party → Held) := (holds s h).send T N C i ι' v u
    seen (fun u : Stage F => Sent N C ι u.2.1) known (post (T := T) (N := N) (C := C) lift i κ d n g (some (.inl (y h).1), (y h).2)) =
      seen (fun u : Stage F => Sent N C ι u.2.1) known (post (T := T) (N := N) (C := C) lift i κ d n g (some (.inl (y h').1), (y h').2)) := by
  intro y
  by_cases op : Sent N C ι (s.send T N C i ι' v u).2
  · simp only [y, send_holds]
    unfold seen
    rw [if_pos (by exact op), if_pos (by exact op), known_post, known_post]
  have same : Order.padded T N C (holds s h) i ι' v u = Order.padded T N C (holds s h') i ι' v u := by
    unfold Order.padded
    refine if_ctx_congr Iff.rfl (fun all => ?_) fun _ => rfl
    have all' : Sent N C ι' (s.send T N C i ι' v u).2 := fun j hj => by
      have := congrArg Option.isSome (all j hj)
      rwa [Option.isSome_map] at this
    refine congrArg (· - _) (sum_congr rfl fun j _ => hw (fun e => op (e ▸ all')) (fun k hk ne => ?_) j)
    have := all' k hk
    rwa [send_sent, update_of_ne ne] at this
  simp only [y, send_holds, same]
  rw [post_holds _ _ _ _ _ _ _ h h']
theorem fixed_seen {ι : ℕ} (x : Call F ⊕ Names) (u : Stage F) (hw : Agree T N C w w' ι u.1 u.2.1) :
    seen (fun u : Stage F => Sent N C ι u.2.1) known <$> fixed T N C loads F w lift x u =
      seen (fun u : Stage F => Sent N C ι u.2.1) known <$> fixed T N C loads F w' lift x u := by
  obtain ⟨n, s, g⟩ := u
  rcases x with (m | z | ⟨i, x, d⟩) | σ
  · rw [fixed_move, fixed_move]
  · rw [fixed_stream, fixed_stream]
  swap
  · rw [fixed_name, fixed_name]
  rw [fixed_post, fixed_post]
  refine (apply_ite ..).trans (Eq.trans (if_ctx_congr Iff.rfl (fun _ => rfl) fun hi => ?_) (apply_ite ..).symm)
  have e : ∀ h j v ι, (holds (s.note i x) h).share T j v ι = (holds s h).share T j v ι := fun _ _ _ _ => by cases x <;> rfl
  unfold holds at e
  unfold Agree Run.holding at hw
  dsimp only at hw
  generalize handed N C (n.getD 0) w = h at *
  generalize handed N C (n.getD 0) w' = h' at *
  refine (Functor.map_map ..).trans (Eq.trans ?_ (Functor.map_map ..).symm)
  refine step_holds _ s h h' i x (fun _ _ => congrArg _ (post_holds ..)) fun v u => post_seen _ d n g _ h h' v u fun ne all j => ?_
  rw [note_sent] at all
  exact (e ..).trans ((hw i (not_not.1 hi) ne all j v).trans (e ..).symm)

/-! ## Whole runs -/
variable (T N C loads F) in
/-- The host of a run on the sum w of all shares, over the random oracles. -/
abbrev served (w : Held) (lift : Party → RQ) := under (ro dist) (fixed T N C loads F w lift)
theorem served_seen {ι : ℕ} (x : Call F ⊕ Names) (u : Stage F × Answers) (hw : Agree T N C w w' ι u.1.1 u.1.2.1) :
    (served T N C loads F w lift x u).map (seen (fun u => Sent N C ι u.1.2.1) fun u => (known u.1, u.2)) =
      (served T N C loads F w' lift x u).map (seen (fun u => Sent N C ι u.1.2.1) fun u => (known u.1, u.2)) := by
  have e : ∀ w, (served T N C loads F w lift x u).map (seen (fun u => Sent N C ι u.1.2.1) fun u => (known u.1, u.2)) =
      (lawWith (ro dist) (seen (fun u : Stage F => Sent N C ι u.2.1) known <$> fixed T N C loads F w lift x u.1) u.2).map
        fun y => y.1.elim (fun k => .inl (k, y.2)) fun r => .inr (r.1, r.2, y.2) := fun w => by
    rw [served, under, lawWith_map, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [comp_apply, seen]
    split_ifs <;> rfl
  rw [e, e, fixed_seen x u.1 hw]
variable (T N C loads) in
/-- The order of a run, and the rounds before the shares are named. -/
def Good (w : Held) (u : Stage F × Answers) : Prop :=
  Orderly T N C loads (u.1.2.1.holding N C u.1.1 w) u.2 ∧ (u.1.1 = none → ∀ j, u.1.2.1.round j = 21)
/-- The state u' keeps the named shares, the views on which parties sent and the answers of the state u. -/
def Afterwards (u u' : Stage F × Answers) : Prop :=
  (∀ σ, u.1.1 = some σ → u'.1.1 = some σ) ∧ (∀ j ι v, u.1.2.1.sent j ι = some v → u'.1.2.1.sent j ι = some v) ∧ Grows u.2 u'.2
theorem good_step (H : Orders) (fit : Fit T N C) (x : Call F ⊕ Names) (u : Stage F × Answers) (hu : Good T N C loads w u) :
    ∀ r ∈ (served T N C loads F w lift x u).support, Good T N C loads w r.2 := fun r hr =>
  let ⟨a, b, _⟩ := (H T N C loads D α F fit).2.1 w lift x u hu.1 hu.2 r hr; ⟨a, b⟩
theorem later_step (x : Call F ⊕ Names) (u : Stage F × Answers) (hu : Good T N C loads w u) :
    ∀ r ∈ (served T N C loads F w lift x u).support, Afterwards u r.2 := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨hm, hg⟩ := moved hy
  refine and_assoc.1 ⟨?_, hg⟩
  dsimp only
  generalize y.1.2.1 = n, y.1.2.2.1 = s at hm
  cases hm with
  | still => exact ⟨fun _ => id, fun _ _ _ => id⟩
  | named σ h => exact ⟨fun _ e => by simp [h] at e, fun _ _ _ => id⟩
  | step i x z hi h =>
    refine ⟨fun _ => id, fun j ι v e => ?_⟩
    cases h with
    | sent v' a h hι hp =>
      show (Run.send T N C _ _ _ _ a).2.sent j ι = _
      rw [send_sent, note_sent]
      by_cases hj : j = i
      · subst hj
        have := (hu.1.range j ι v e).2.2.2
        have := h.range
        rw [update_self, update_of_ne (by omega)]
        exact e
      · rw [update_of_ne hj]; exact e
    | _ => exact e
theorem later_run (H : Orders) (fit : Fit T N C) {β : Type} (p : Prog _ _ β) {u : Stage F × Answers}
    (hu : Good T N C loads w u) :
    ∀ r ∈ (lawWith (served T N C loads F w lift) p u).support, Good T N C loads w r.2 ∧ Afterwards u r.2 :=
  lawWith_inv (Inv := fun u' => Good T N C loads w u' ∧ Afterwards u u') (fun x u' h r hr =>
    let ⟨a, b, c⟩ := later_step x u' h.1 r hr
    ⟨good_step H fit x u' h.1 r hr, fun σ e => a σ (h.2.1 σ e), fun j ι v e => b j ι v (h.2.2.1 j ι v e), h.2.2.2.trans c⟩)
    p ⟨hu, fun _ => id, fun _ _ _ => id, .refl _⟩
/-- Once all honest parties have sent in a round, the named shares and the view of that round stay. -/
theorem Afterwards.fixed (fit : Fit T N C) {u u' : Stage F × Answers} (h : Afterwards u u') (hu : Good T N C loads w u) {ι : ℕ}
    (op : Sent N C ι u.1.2.1) : u'.1.1 = u.1.1 ∧ u'.1.2.1.at N C ι = u.1.2.1.at N C ι := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (op _ (lead_mem fit))
  refine ⟨?_, by rw [Run.at, Run.at, h.2.1 _ _ _ hv, hv]⟩
  rcases e : u.1.1 with _ | σ
  · have a := hu.1.range _ _ _ hv
    have b : (u.1.2.1.holding N C u.1.1 w).round (lead N C) = 21 := hu.2 e _
    omega
  · exact h.1 σ e
theorem settled (H : Orders) (fit : Fit T N C) {u : Stage F × Answers} (hu : Good T N C loads w u)
    (st : u.1.2.1.stored.isSome) : Settled T N C (u.1.2.1.holding N C u.1.1 w) u.2 (u.1.2.1.at N C 31) :=
  (H T N C loads D α F fit).2.2.2 _ _ hu.1 st
theorem good_start (H : Orders) (fit : Fit T N C) (L : Lead) (R : Others) (t : Answers) :
    Good T N C loads w (F := F) ((none, L.start N C R, firstRest F), t) :=
  ⟨(H T N C loads D α F fit).1 L R w t, fun _ _ => rfl⟩
/-- A test of the last state of key generation, as a mean over the run of the adversary alone. -/
theorem mean_outcome (A : Adversary T N C loads F) (t : Answers) (L : Lead) (ω : Fin 4 → Coin) (R : Others) (ψ : Run → ℝ≥0∞) :
    mean (outcome T N C loads F A t L ω R lift) (fun r => ψ r.2) =
      mean (lawWith (served T N C loads F (L.whole ω R) lift) (A ()) ((none, L.start N C R, firstRest F), t))
        fun r => ψ (r.2.1.2.1.holding N C r.2.1.1 (L.whole ω R)) := by
  rw [outcome, mean_map, program, mean_lawWith_seq]
  refine (mean_lawWith_serve ..).trans (mean_congr _ fun r _ => (mean_lawWith_seq ..).trans ?_)
  exact (mean_congr _ fun _ _ => mean_lawWith_pure ..).trans (mean_const _ (ψ _))
end Graupel.Keygen.Whole.Joins.Runs
