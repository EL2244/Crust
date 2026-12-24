import Rime.Mldsa87.Proof.BoxJoinRel
import Rime.Mldsa87.Proof.BoxJoinStep
noncomputable section
namespace Rime.Mldsa87.Box.Join
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Core.Join (fixed_bind fixed_pure fixed_map fixed_sample)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {α β : Type} (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
  (g : (z : Sp W) → SV W Cn z)
def StepOk (x : Call ρ W) : Prop := ∀ (s : Front ρ W (Wait ρ W)) (u : Right ρ W) (F : x.Reply × Front ρ W (Wait ρ W) → ℝ≥0∞)
  (F' : x.Reply × Right ρ W → ℝ≥0∞), Rel C' O g s u → (∀ r s', Dead s' → F (r, s') = 0) →
  (∀ r s' u', Rel C' O g s' u' → F (r, s') ≤ F' (r, u')) →
  mean (fixed g (waiting C' O cellGet x s)) F ≤ mean (fixed g (rightHost C' O x u)) F'
theorem lawWith_map' (t : Ideal.State ρ W.qC) {γ δ : Type} (f : γ → δ) (p : Y ρ W γ) :
    lawWith (RH C' O g) (f <$> p) t = (lawWith (RH C' O g) p t).map fun r => (f r.1, r.2) := by
  rw [← bind_pure_comp, Rime.Core.Join.lawWith_bind]; rfl
theorem ans_f (y : Bytes) (t : Ideal.State ρ W.qC) : RH C' O g (.inl (.f y)) t = PMF.pure (hashAt g y, t) := rfl
theorem ans_gm (h : B 55) (t : Ideal.State ρ W.qC) : RH C' O g (.inl (.gm h)) t = PMF.pure (g (.inr (.gm h)), t) := rfl
theorem ans_digits (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K) (t : Ideal.State ρ W.qC) :
    RH C' O g (.inl (.digits tk mu k)) t = PMF.pure ((t.slots tk).elim 0 fun _ => (seedAt g (tk, mu) k).1, t) := by
  rw [RH_box]
  show fixed (gI g) ((·, t) <$> Ideal.reading O .first t.slots (.digits tk mu k)) = _
  rcases e : t.slots tk with _ | d <;> simp only [Ideal.reading, e] <;> rfl
theorem ans_offset (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K) (t : Ideal.State ρ W.qC) :
    RH C' O g (.inl (.offset tk mu k)) t = PMF.pure ((t.slots tk).elim (Classical.arbitrary _) fun _ => (seedAt g (tk, mu) k).2, t) := by
  rw [RH_box]
  show fixed (gI g) ((·, t) <$> Ideal.reading O .first t.slots (.offset tk mu k)) = _
  rcases e : t.slots tk with _ | d <;> simp only [Ideal.reading, e] <;> rfl
theorem mean_right (x : Call ρ W) (u : Right ρ W) (F' : x.Reply × Right ρ W → ℝ≥0∞) (P : PMF (x.Reply × Right ρ W))
    (hlaw : lawWith (RH C' O g) (ih C' O x u.1) u.2 = P.map fun v => ((v.1, v.2.1), v.2.2)) :
    mean (fixed g (rightHost C' O x u)) F' = mean P F' := by
  rw [right_eq, mean_map, hlaw, mean_map]
theorem mean_right_pure (x : Call ρ W) (u : Right ρ W) (F' : x.Reply × Right ρ W → ℝ≥0∞) (v : x.Reply) (u' : Right ρ W)
    (hlaw : lawWith (RH C' O g) (ih C' O x u.1) u.2 = PMF.pure ((v, u'.1), u'.2)) :
    mean (fixed g (rightHost C' O x u)) F' = F' (v, u') := by
  rw [mean_right C' O g x u F' (PMF.pure (v, u')) (by rw [hlaw, PMF.pure_map]), mean_pure]
theorem mean_left_pure (x : Call ρ W) (s : Front ρ W (Wait ρ W)) (F : x.Reply × Front ρ W (Wait ρ W) → ℝ≥0∞) (v : x.Reply)
    (s' : Front ρ W (Wait ρ W)) (h : fixed g (waiting C' O cellGet x s) = PMF.pure (v, s')) :
    mean (fixed g (waiting C' O cellGet x s)) F = F (v, s') := by rw [h, mean_pure]
theorem pure_le {a : α} {b : β} {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞} (h : F a ≤ F' b) : mean (PMF.pure a) F ≤ mean (PMF.pure b) F' := by
  rw [mean_pure, mean_pure]; exact h
theorem step_f (y : Bytes) : StepOk C' O g (.f y) := by
  intro s u F F' h _ le
  rw [mean_left_pure C' O g _ s F (hashAt g y) s rfl, mean_right_pure C' O g _ u F' (hashAt g y) u (PMF.pure_bind _ _)]
  exact le _ _ _ h
theorem step_gm (hh : B 55) : StepOk C' O g (.gm hh) := by
  intro s u F F' h _ le
  rw [mean_left_pure C' O g _ s F (g (.inr (.gm hh))) s rfl, mean_right_pure C' O g _ u F' _ u (PMF.pure_bind _ _)]
  exact le _ _ _ h
theorem Rel.slots_iff {s : Front ρ W (Wait ρ W)} {u : Right ρ W} (h : Rel C' O g s u) (tk : Fin W.qC) :
    (u.2.slots tk).isSome = (s.book.slots tk).isSome := by
  cases e : s.book.slots tk with
  | none => rw [h.noslot tk e]; rfl
  | some a => obtain ⟨i, S, -, e'⟩ := h.slots tk a e; rw [e']; rfl
theorem Rel.book_slots {s : Front ρ W (Wait ρ W)} {u : Right ρ W} (h : Rel C' O g s u) : u.1.book.slots = s.book.slots := by
  rw [h.book]
theorem step_ct (tk : Fin W.qC) (mu : Dig) : StepOk C' O g (.ct tk mu) := by
  intro s u F F' h _ le
  have e : (u.1.book.slots tk).isSome = (s.book.slots tk).isSome := by rw [Rel.book_slots C' O g h]
  by_cases c : (s.book.slots tk).isSome
  · rw [mean_left_pure C' O g _ s F (g (.inl (tk, mu))) s (by show fixed g ((common C' _ s).via route) = _; simp only [common, c]; rfl),
      mean_right_pure C' O g _ u F' (g (.inl (tk, mu))) u (by
        show lawWith (RH C' O g) ((·, u.1) <$> overIdeal (fun tk => (u.1.book.slots tk).isSome) (.ct tk mu)) u.2 = _
        simp only [overIdeal, e, c, if_true]; exact PMF.pure_bind _ _)]
    exact le _ _ _ h
  · rw [mean_left_pure C' O g _ s F 0 s (by show fixed g ((common C' _ s).via route) = _; simp only [common, c]; rfl),
      mean_right_pure C' O g _ u F' 0 u (by
        show lawWith (RH C' O g) ((·, u.1) <$> overIdeal (fun tk => (u.1.book.slots tk).isSome) (.ct tk mu)) u.2 = _
        simp only [overIdeal, e, c]; rfl)]
    exact le _ _ _ h
theorem step_digits (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K) : StepOk C' O g (.digits tk mu k) := by
  intro s u F F' h _ le
  have e : (u.2.slots tk).elim 0 (fun _ => (seedAt g (tk, mu) k).1) =
      if (s.book.slots tk).isSome then (seedAt g (tk, mu) k).1 else 0 := by
    rw [← Rel.slots_iff C' O g h]; cases u.2.slots tk <;> rfl
  rw [mean_left_pure C' O g _ s F (if (s.book.slots tk).isSome then (seedAt g (tk, mu) k).1 else 0) s
      (by show fixed g ((common C' _ s).via route) = _; simp only [common]; split_ifs <;> rfl),
    mean_right_pure C' O g _ u F' _ u ((congrArg (PMF.bind · _) (ans_digits C' O g tk mu k u.2)).trans (PMF.pure_bind _ _)), e]
  exact le _ _ _ h
theorem step_offset (tk : Fin W.qC) (mu : Dig) (k : Fin ρ.K) : StepOk C' O g (.offset tk mu k) := by
  intro s u F F' h _ le
  have e : (u.2.slots tk).elim (Classical.arbitrary _) (fun _ => (seedAt g (tk, mu) k).2) =
      if (s.book.slots tk).isSome then (seedAt g (tk, mu) k).2 else Classical.arbitrary _ := by
    rw [← Rel.slots_iff C' O g h]; cases u.2.slots tk <;> rfl
  rw [mean_left_pure C' O g _ s F (if (s.book.slots tk).isSome then (seedAt g (tk, mu) k).2 else Classical.arbitrary _) s
      (by show fixed g ((common C' _ s).via route) = _; simp only [common]; split_ifs <;> rfl),
    mean_right_pure C' O g _ u F' _ u ((congrArg (PMF.bind · _) (ans_offset C' O g tk mu k u.2)).trans (PMF.pure_bind _ _)), e]
  exact le _ _ _ h
theorem step_tries : StepOk C' O g .tries := by
  intro s u F F' h _ le
  rw [mean_left_pure C' O g _ s F _ _ rfl, mean_right_pure C' O g _ u F' (if s.asked then none else some s.k.r)
    ({ u.1 with asked := true }, u.2) (by rw [← h.asked, ← h.r]; rfl)]
  exact le _ _ _ { h with asked := rfl }
end Rime.Mldsa87.Box.Join
