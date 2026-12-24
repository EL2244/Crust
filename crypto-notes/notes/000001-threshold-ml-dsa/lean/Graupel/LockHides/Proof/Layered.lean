import Graupel.LockHides.Proof.Layer
/-! # The games as runs of that layer -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {σ : Type} {S : Setting} (G : Table S) (new : Bool)
def low : (y : Below S) → ℕ × Written S → PMF (y.Ans × ℕ × Written S)
  | .inr z, t => .pure (G (.inl z), t)
  | .inl (.ask k), t => .pure ((t.2 k).getD (G (.inr k)), t)
  | .inl (.set p), t => if t.1 < S.cap ∧ ∀ x, (p.map fun z => x ∈ z.1) True ≤ .ofReal mass then
      p.bind fun z => (unif (Fin z.1.length → Family)).map fun y =>
        (some z, t.1 + 1, if new then Redraw.write t.2 z.1 y else t.2)
    else .pure (none, t)
def layered (ans : Answer σ) (x : Call S) (s : (Attempts S Family × σ) × ℕ × Written S) :
    PMF (x.Reply × (Attempts S Family × σ) × ℕ × Written S) :=
  (lawWith (low G new) ((asking ans).serve x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem fixed_second {α : Type} (q : Prog (Label S) (fun _ => Family) α) :
    fixed G (second q) = told (fun k => .pure (G (.inr k))) q := by
  rw [second, fixed_told, told_via]; simp only [told_call]
theorem avg_push {α β : Type} (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : avg (p.map f) φ = avg p fun a => φ (f a) := avg_map ..
theorem val_congr {Q α : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞}
    (e : ∀ x s, h x s = h' x s) (e' : ∀ a s, fin a s = fin' a s) (p : Prog Q R α) (s : σ) :
    Hop.val h fin p s = Hop.val h' fin' p s := by rw [funext₂ e, funext₂ e']
theorem has_set (start : PMF σ) (ans : Answer σ) (B : Caller (Call.Reply S)) :
    Has ((Redraw.game Family new S.cap mass).chance ((layer start ans).run B))
      fun G => worth (start.map fun s => ((.start, s), 0, fun _ => none)) (layered G new ans) B := by
  unfold Redraw.game Hop.box
  rw [comp_on, chance_on]
  refine ⟨_, rfl, fun G => (fixed_play ..).trans ?_⟩
  refine (congrArg (avg · _) (?_ : _ = start.map fun s => ((), (.start, s), 0, fun _ => none))).trans ?_
  · exact (PMF.bind_pure_comp ..)
  refine (avg_push ..).trans (Eq.trans ?_ (avg_push ..).symm)
  refine congrArg _ (funext fun s => ?_)
  refine val_congr (fun x s => ?_) (fun b s => ?_) _ _
  · refine (fixed_map ..).trans (congrArg _ ((fixed_serve ..).trans (congrArg (lawWith · _ _) ?_)))
    funext y t
    rcases y with (k | p) | z
    · refine (fixed_second ..).trans ((told_map ..).trans ?_)
      simp only [low]
      cases t.2 k <;> simp only [Option.elim, told_call, told_pure, PMF.pure_map, Option.getD]
    · refine (fixed_second ..).trans ?_
      simp only [low]
      split_ifs <;> rfl
    · rfl
  · exact (congrArg (fun c => PMF.pure c true) (by simp)).trans (pure_true b)
theorem low_ask (k : Label S) (t) : lawWith (low G new) (askKey k) t = .pure ((t.2 k).getD (G (.inr k)), t) := with_call ..
theorem low_set (fits : S.Fits) (τ : S.Attempt) {n : ℕ} (h : n < S.cap) (T : Written S) :
    lawWith (low G new) (setKeys τ) (n, T) = (values S).bind fun w => (unif (Fin 16 → Family)).map fun o =>
      (some ((List.finRange 16).map fun j => (τ, S.hash (w j)), w), n + 1,
        if new then T.put (fun j => (τ, S.hash (w j))) o else T) := by
  refine (with_call ..).trans ((if_pos ⟨h, room fits τ⟩).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun w => ?_))))
  cases new
  · simp only [comp_def, Bool.false_eq_true, if_false, PMF.map, PMF.bind_const]
  · exact unif_write T _ fun T => (some ((List.finRange 16).map fun j => (τ, S.hash (w j)), w), n + 1, T)
theorem low_arm (x w t) : lawWith (low G new) ((S.select x w).via fun z => call (Sum.inr z)) t = (armed G x w).map (·, t) :=
  with_via _ (fun _ => with_call ..) _
def dressed (s : Attempts S Unit × σ) : (Attempts S Family × σ) × ℕ × Written S :=
  ((s.1.dress fun τ c _ _ => G (.inr (τ, c)), s.2), s.1.count, fun _ => none)
theorem layered_false (fits : S.Fits) (ans : Answer σ) (x : Call S) (s : Attempts S Unit × σ) :
    layered G false ans x (dressed G s) = ((bare G ans).serve x s).map fun r => (r.1, dressed G r.2) := by
  obtain ⟨t, s⟩ := s
  unfold layered dressed
  rcases x with (z | c) | ⟨τ, x⟩ | ⟨τ, q⟩
  · simp only [serve_ora, asking, bare, with_map, with_call, low, pmf_map, PMF.pure_map]; rfl
  · simp only [serve_ora, asking, bare, with_map, low_ask, pmf_map, PMF.pure_map]; rfl
  · by_cases h : t.Opens τ
    swap; · simp only [serve_late _ h, serve_late _ (mt dress_opens.1 h), with_pure, pmf_pure, PMF.pure_map]
    rw [serve_opens _ h, serve_opens _ (dress_opens.2 h)]
    simp only [asking, bare, with_bind, with_map, low_set G false fits τ h.2, low_arm, pmf_bind, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, comp_def, Option.elim_some, Bool.false_eq_true, if_false, PMF.bind_const]
    refine congrArg _ (funext fun w => congrArg _ (funext fun b => ?_))
    cases b <;> simp only [Rules.after, with_pure, with_map, low_ask, pmf_pure, pmf_map, PMF.pure_map, Option.getD_none,
      dress_mark (fun _ _ => rfl)] <;> rfl
  · by_cases h : t.Waits τ
    swap; · simp only [serve_idle _ h, serve_idle _ (mt dress_waits.1 h), with_pure, pmf_pure, PMF.pure_map]
    obtain ⟨c, a, e, h⟩ := h
    rw [serve_ready _ h, serve_ready _ (dress_ready h)]
    simp only [asking, bare, with_map, with_sample, pmf_map, PMF.map_comp, comp_def, dress_close]; rfl
def moved (s : Attempts S Family × σ × Written S) : (Attempts S Family × σ) × ℕ × Written S := ((s.1, s.2.1), s.1.count, s.2.2)
theorem layered_true (fits : S.Fits) (ans : Answer σ) (x : Call S) (s : Attempts S Family × σ × Written S) :
    layered G true ans x (moved s) = ((middle G ans).serve x s).map fun r => (r.1, moved r.2) := by
  obtain ⟨t, s, T⟩ := s
  unfold layered moved
  rcases x with (z | c) | ⟨τ, x⟩ | ⟨τ, q⟩
  · simp only [serve_ora, asking, middle, with_map, with_call, low, pmf_map, PMF.pure_map]; rfl
  · simp only [serve_ora, asking, middle, with_map, low_ask, pmf_map, PMF.pure_map]; rfl
  · by_cases h : t.Opens τ
    swap; · simp only [serve_late _ h, with_pure, pmf_pure, PMF.pure_map]
    rw [serve_opens _ h, serve_opens _ h]
    simp only [asking, middle, with_bind, with_map, low_set G true fits τ h.2, low_arm, pmf_bind, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, comp_def, Option.elim_some, if_true]
    refine congrArg _ (funext fun w => (PMF.bind_comm ..).trans (Eq.trans (congrArg _ (funext fun b => ?_)) (PMF.bind_comm ..)))
    cases b with
    | none => simp only [Rules.after, with_pure, pmf_pure, PMF.pure_map]; rfl
    | some a =>
      simp only [Rules.after, with_map, low_ask, pmf_map, PMF.pure_map, PMF.map_comp, comp_def]
      exact put_again T (fun j => (τ, S.hash (w j))) a.pick _ fun F T =>
        (some (w, some a), (t.mark τ (.ready (S.hash (w a.pick)) a F), s), t.count + 1, T)
  · by_cases h : t.Waits τ
    swap; · simp only [serve_idle _ h, with_pure, pmf_pure, PMF.pure_map]
    obtain ⟨c, a, e, h⟩ := h
    rw [serve_ready _ h, serve_ready _ h]
    simp only [asking, middle, with_map, with_sample, pmf_map, PMF.map_comp, comp_def]; rfl
theorem has_unset (fits : S.Fits) (start : PMF σ) (ans : Answer σ) (B : Caller (Call.Reply S)) :
    Has ((Redraw.game Family false S.cap mass).chance ((layer start ans).run B))
      fun G => worth (start.map fun s => (.start, s)) (bare G ans).serve B :=
  (has_set false start ans B).congr fun G => by
    rw [worth, worth, avg_map, avg_map]
    exact congrArg _ (funext fun s => val_proj (fin := fun b _ => indB b) (dressed G) (fun _ _ => rfl)
      (layered_false G fits ans) (B ()) (.start, s))
theorem has_middle (fits : S.Fits) (start : PMF σ) (ans : Answer σ) (B : Caller (Call.Reply S)) :
    Has ((Redraw.game Family true S.cap mass).chance ((layer start ans).run B))
      fun G => worth (start.map fun s => (.start, s, fun _ => none)) (middle G ans).serve B :=
  (has_set true start ans B).congr fun G => by
    rw [worth, worth, avg_map, avg_map]
    exact congrArg _ (funext fun s => val_proj (fin := fun b _ => indB b) moved (fun _ _ => rfl)
      (layered_true G fits ans) (B ()) (.start, s, fun _ => none))
end Graupel.Lock
