import Graupel.Adaptive.Statement.Centre
import Graupel.LockHides.Proof.Top
/-! # The games with bare centres, as runs of one layer

The steps are those of `Graupel.LockHides.Proof`, for the other type of answer. -/
noncomputable section
namespace Graupel.Adaptive.Centre
open Classical Function Common Common.Hop Graupel.Lock
open scoped ENNReal
section
variable {Q σ E : Type} {R : Q → Type} (a : (x : Q) → PMF (R x)) {S : Setting}
def Rules.told (C : Rules S (Prog Q R) σ E) : Rules S PMF σ E :=
  ⟨fun s z => Lock.told a (C.read s z), fun τ s => Lock.told a (C.opens τ s), fun x w => Lock.told a (C.select x w),
    fun k b s => Lock.told a (C.picked k b s), fun k b e q s => Lock.told a (C.answer k b e q s)⟩
theorem told_code (C : Rules S (Prog Q R) σ E) (x : Call S) (s : Attempts S E × σ) :
    told a (C.serve x s) = (C.told a).serve x s := by
  obtain ⟨t, s⟩ := s
  cases x with
  | oracle z => exact told_map ..
  | challenge τ x =>
    simp only [Rules.serve]
    split
    · split_ifs
      · refine (told_bind ..).trans (congrArg _ (funext fun w => (told_bind ..).trans (congrArg _ (funext fun b => ?_))))
        cases b
        · rfl
        · exact told_map ..
      · rfl
    · rfl
  | lock τ q =>
    simp only [Rules.serve]
    split
    · exact told_map ..
    · rfl
def worth (start : PMF σ) (h : (x : Call S) → σ → PMF (x.Reply × σ)) (B : Caller (Call.Reply S)) : ℝ≥0∞ :=
  avg start fun s => Hop.val h (fun b _ => indB b) (B ()) s
end
section
variable {S : Setting} {M : Type → Type _} [Monad M] {σ E E' : Type} (C : Rules S M σ E) {t : Attempts S E} {τ : S.Attempt}
def Rules.after (t : Attempts S E) (τ : S.Attempt) (w : (Fin 16 → S.Value) × σ) :
    Option Picked → M (Option ((Fin 16 → S.Value) × Option Picked) × Attempts S E × σ)
  | none => pure (some (w.1, none), t.mark τ .over, w.2)
  | some a => (fun e => (some (w.1, some a), t.mark τ (.ready (S.hash (w.1 a.pick)) a e.1), e.2)) <$>
      C.picked (τ, S.hash (w.1 a.pick)) a w.2
theorem serve_ora (z : Lock.Oracle S) (s) : C.serve (.oracle z) s = (·, s) <$> C.read s.2 z := rfl
theorem serve_opens (h : t.Opens τ) (x s) :
    C.serve (.challenge τ x) (t, s) = C.opens τ s >>= fun w => C.select x w.1 >>= C.after t τ w := by
  simp only [Rules.serve, h.1, if_pos h.2]; rfl
theorem serve_late (h : ¬ t.Opens τ) (x s) : C.serve (.challenge τ x) (t, s) = pure (none, t, s) := by
  simp only [Rules.serve]
  split
  · exact if_neg fun c => h ⟨‹_›, c⟩
  · rfl
theorem serve_ready {c a e} (h : t.stage τ = .ready c a e) (q s) :
    C.serve (.lock τ q) (t, s) = (fun y => (some y, t.close τ, s)) <$> C.answer (τ, c) a e q s := by
  simp only [Rules.serve, h]; rfl
theorem serve_idle (h : ¬ t.Waits τ) (q s) : C.serve (.lock τ q) (t, s) = pure (none, t, s) := by
  simp only [Rules.serve]
  split
  · exact (h ⟨_, _, _, ‹_›⟩).elim
  · rfl
end
variable {σ σ' : Type} {S : Setting} (G : Lock.Table S)
abbrev Answer (S : Setting) (σ : Type) := Picked → Family → (q : Request) → σ → PMF (Fin q.n → Fine S.N)
def bare (ans : Answer S σ) : Rules S PMF σ Unit where
  read _ z := .pure (look G (fun _ => none) z)
  opens _ s := (values S).map (·, s)
  select := armed G
  picked _ _ s := .pure ((), s)
  answer k a _ q s := ans a (G (.inr k)) q s
def middle (ans : Answer S σ) : Rules S PMF (σ × Written S) Family where
  read s z := .pure (look G s.2 z)
  opens τ s := (values S).bind fun w => (unif (Fin 16 → Family)).map fun o => (w, s.1, s.2.put (fun j => (τ, S.hash (w j))) o)
  select := armed G
  picked k _ s := (unif Family).map fun F => (F, s.1, update s.2 k (some F))
  answer _ a F q s := ans a F q s.1
variable (S) in
def outcome (s : ℕ) : Answer S (Fin 5 → LockSecret) := fun a F q D =>
  if ∃ k ∈ lead (a.delta q.v') (a.rejected q.v'), turn k < s then unif _
  else masked S q (Lock.mask (fun j => F (lockTag j q.v')) D (a.delta q.v') (a.rejected q.v'))
theorem has_boxed (T : Tables) (start : PMF σ) {answer : Label S → Picked → (q : Request) → σ → GameCode S (Fin q.n → Fine S.N)} {ans : Answer S σ}
    (h : ∀ G k a q s, told (fun z => .pure (look G (fun _ => none) z)) (answer k a q s) = ans a (G (.inr k)) q s)
    (B : Caller (Call.Reply S)) : Has ((game S start answer).chance B)
      fun G => worth (start.map fun s => (.start, s)) (bare G ans).serve B := by
  rw [game, chance_on]
  refine (has_cells T _).congr fun G => ?_
  rw [← fixed_told, fixed_play, fixed_told, told_map, told_sample, worth, avg_map, avg_map]
  refine congrArg _ (funext fun s => ?_)
  simp only [fixed_told, told_code, told_pure, pure_true, comp_def]
  simp only [Rules.told, told_call, told_map, told_sample, told_via, told_pure, h]
  rfl
theorem bare_proj {ans : Answer S σ} {ans' : Answer S σ'} (π : σ' → σ) (h : ∀ a F q s, ans a F q (π s) = ans' a F q s)
    (x : Call S) (s : Attempts S Unit × σ') :
    (bare G ans).serve x (s.1, π s.2) = ((bare G ans').serve x s).map fun r => (r.1, r.2.1, π r.2.2) := by
  obtain ⟨t, s⟩ := s
  cases x with
  | oracle z => simp only [Rules.serve, bare, pmf_map, PMF.pure_map]
  | challenge τ x =>
    simp only [Rules.serve, bare]
    split
    · split_ifs
      · simp only [pmf_bind, PMF.bind_map, PMF.map_bind, comp_def]
        refine congrArg _ (funext fun w => congrArg _ (funext fun b => ?_))
        cases b <;> simp only [pmf_pure, pmf_map, PMF.pure_map]
      · simp only [pmf_pure, PMF.pure_map]
    · simp only [pmf_pure, PMF.pure_map]
  | lock τ q =>
    simp only [Rules.serve, bare]
    split
    · simp only [pmf_map, PMF.map_comp, h, comp_def]
    · simp only [pmf_pure, PMF.pure_map]
theorem outcome_five (a F q D) :
    (if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _) = outcome S 5 a F q D := by
  unfold outcome
  cases h : lead (a.delta q.v') (a.rejected q.v') with
  | none =>
    rw [if_pos (lead_none.1 h), if_neg (by simp)]
    exact congrArg _ (funext fun x => ((level a q.v').2.2 h _ _ x).symm)
  | some k =>
    rw [if_neg fun e => by simp [lead_none.2 e] at h, if_pos ⟨k, rfl, (by decide : ∀ k, turn k < 5) k⟩]
theorem has_real (T : Tables) (law) (B : Caller (Call.Reply S)) : Has ((real S law).chance B)
    fun G => worth (law.map fun s => (.start, s)) (bare G (outcome S 0)).serve B :=
  has_boxed T law (fun G k a q D => by
    simp only [told_bind, told_each, told_call, told_sample, each_pmf_pure, PMF.pure_bind, outcome]
    exact (if_neg (by simp)).symm) B
theorem has_ideal (T : Tables) (B : Caller (Call.Reply S)) : Has ((ideal S).chance B)
    fun G => worth (secrets.map fun s => (.start, s)) (bare G (outcome S 5)).serve B := by
  refine (has_boxed T (pure ()) (ans := fun a _ q _ => if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _)
    (fun G k a q s => told_sample ..) B).congr fun G => ?_
  rw [worth, worth, avg_map, avg_map, pmf_pure, avg_pure]
  refine (avg_const secrets _).symm.trans (congrArg _ (funext fun D => ?_))
  exact val_proj (fin := fun b _ => indB b) (fun s : Attempts S Unit × (Fin 5 → LockSecret) => (s.1, ())) (fun _ _ => rfl)
    (bare_proj G (ans := fun a _ q _ => if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _)
      (ans' := outcome S 5) (fun _ => ()) fun a F q D => outcome_five a F q D) (B ()) (.start, D)
def asking (ans : Answer S σ) : Rules S (Prog (Below S) Below.Ans) σ Family where
  read _ := fun | .inl z => call (Sum.inr z) | .inr c => (· c.2) <$> askKey c.1
  opens τ s := (fun z => (z.elim (values S).support_nonempty.some Prod.snd, s)) <$> setKeys τ
  select x w := (S.select x w).via fun z => call (Sum.inr z)
  picked k _ s := (·, s) <$> askKey k
  answer _ a F q s := sample (ans a F q s)
def layer (start : PMF σ) (ans : Answer S σ) :
    Layer Unit (Call.Reply S) Bool Unit (Redraw.Call.Reply (X := Label S) (S := Fin 16 → S.Value) Family) Bool :=
  ⟨Attempts S Family × σ, S.Other, S.Ans, S.law, fun _ => (fun s => ((), .start, s)) <$> sample start, (asking ans).serve,
    fun b _ => pure b⟩
variable (new : Bool)
def layered (ans : Answer S σ) (x : Call S) (s : (Attempts S Family × σ) × ℕ × Written S) :
    PMF (x.Reply × (Attempts S Family × σ) × ℕ × Written S) :=
  (lawWith (Lock.low G new) ((asking ans).serve x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem has_set (start : PMF σ) (ans : Answer S σ) (B : Caller (Call.Reply S)) :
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
  · refine (fixed_map ..).trans (congrArg _ ((Lock.fixed_serve ..).trans (congrArg (lawWith · _ _) ?_)))
    funext y t
    rcases y with (k | p) | z
    · refine (fixed_second ..).trans ((told_map ..).trans ?_)
      simp only [Lock.low]
      cases t.2 k <;> simp only [Option.elim, told_call, told_pure, PMF.pure_map, Option.getD]
    · refine (fixed_second ..).trans ?_
      simp only [Lock.low]
      split_ifs <;> rfl
    · rfl
  · exact (congrArg (fun c => PMF.pure c true) (by simp)).trans (pure_true b)
theorem layered_false (fits : S.Fits) (ans : Answer S σ) (x : Call S) (s : Attempts S Unit × σ) :
    layered G false ans x (dressed G s) = ((bare G ans).serve x s).map fun r => (r.1, dressed G r.2) := by
  obtain ⟨t, s⟩ := s
  unfold layered dressed
  rcases x with (z | c) | ⟨τ, x⟩ | ⟨τ, q⟩
  · simp only [serve_ora, asking, bare, with_map, with_call, Lock.low, pmf_map, PMF.pure_map]; rfl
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
theorem layered_true (fits : S.Fits) (ans : Answer S σ) (x : Call S) (s : Attempts S Family × σ × Written S) :
    layered G true ans x (Lock.moved s) = ((middle G ans).serve x s).map fun r => (r.1, Lock.moved r.2) := by
  obtain ⟨t, s, T⟩ := s
  unfold layered Lock.moved
  rcases x with (z | c) | ⟨τ, x⟩ | ⟨τ, q⟩
  · simp only [serve_ora, asking, middle, with_map, with_call, Lock.low, pmf_map, PMF.pure_map]; rfl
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
theorem has_unset (fits : S.Fits) (start : PMF σ) (ans : Answer S σ) (B : Caller (Call.Reply S)) :
    Has ((Redraw.game Family false S.cap mass).chance ((layer start ans).run B))
      fun G => worth (start.map fun s => (.start, s)) (bare G ans).serve B :=
  (has_set false start ans B).congr fun G => by
    rw [worth, worth, avg_map, avg_map]
    exact congrArg _ (funext fun s => val_proj (fin := fun b _ => indB b) (dressed G) (fun _ _ => rfl)
      (layered_false G fits ans) (B ()) (.start, s))
theorem has_middle (fits : S.Fits) (start : PMF σ) (ans : Answer S σ) (B : Caller (Call.Reply S)) :
    Has ((Redraw.game Family true S.cap mass).chance ((layer start ans).run B))
      fun G => worth (start.map fun s => (.start, s, fun _ => none)) (middle G ans).serve B :=
  (has_set true start ans B).congr fun G => by
    rw [worth, worth, avg_map, avg_map]
    exact congrArg _ (funext fun s => val_proj (fin := fun b _ => indB b) Lock.moved (fun _ _ => rfl)
      (layered_true G fits ans) (B ()) (.start, s, fun _ => none))
end Graupel.Adaptive.Centre
