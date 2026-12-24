import AllLive.Proof.Tools.Fix
import AllLive.Proof.Tools.Leaves
import Common.Tools.Mean
/-! # A search for rare values that starts from a table with entries -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function MeasureTheory
open scoped ENNReal
variable {I Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The entries of `T` answer with no call. -/
def filled (T : Tab V) (z : Z) : Prog Z V (V z) := (T z).elim (call z) pure
theorem lazy_filled (T : Tab V) (p : Prog Z V α) : lazy ν p T = lazy ν (p.via (filled T)) fun _ => none := by
  have main (T' : Tab V) : lazy ν p (fun z => (T z).or (T' z)) = lazy ν (p.via (filled T)) T' := by
    induction p generalizing T' with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext fun b => ih b T')
    | ask z k ih =>
      show _ = lazy ν (filled T z >>= fun y => (k y).via (filled T)) T'
      cases h : T z with
      | some y => rw [lazy_ask_some k (v := y) (by rw [h]; rfl), filled, h]; exact ih y T'
      | none =>
        rw [filled, h]
        show _ = lazy ν (.ask z fun y => (k y).via (filled T)) T'
        cases h' : T' z with
        | some y => rw [lazy_ask_some k (v := y) (by rw [h, h']; rfl), lazy_ask_some _ h']; exact ih y T'
        | none =>
          rw [lazy_ask_none k (by rw [h, h']; rfl), lazy_ask_none _ h']
          refine congrArg _ (funext fun y => Eq.trans (congrArg _ (funext fun z' => ?_)) (ih y _))
          by_cases e : z' = z
          · subst e; simp [h]
          · simp [update_of_ne e]
  simpa using main fun _ => none
theorem lazyT_keeps {c : Z → Bool} {p : Prog Z V α} (h : p.Calls c 0) (T : Tab V) :
    ∀ r ∈ (lazyT ν p T).support, ∀ z, c z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr z _; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hb
  | ask z k ih =>
    intro r hr z' hz
    have n : z' ≠ z := by rintro rfl; have := h.1; simp [hz] at this
    have h' (y) : (k y).Calls c 0 := by simpa using h.2 y
    cases e : T z with
    | some y => rw [lazyT_ask_some k e] at hr; exact ih y (h' y) T r hr z' hz
    | none =>
      rw [lazyT_ask_none k e] at hr
      obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hr
      rw [ih y (h' y) _ r hy z' hz, update_of_ne n]
theorem lazy_le₃ [∀ z, Countable (V z)] (p p₁ p₂ p₃ : Prog Z V Bool)
    (h : ∀ g, fixed g p true ≤ fixed g p₁ true + fixed g p₂ true + fixed g p₃ true) : lazy ν p (fun _ => none) true ≤
      lazy ν p₁ (fun _ => none) true + lazy ν p₂ (fun _ => none) true + lazy ν p₃ (fun _ => none) true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, e] at h ⊢
  refine (lintegral_mono h).trans (le_of_eq ?_)
  rw [lintegral_add_right _ (measurable_fixed p₃ indB), lintegral_add_right _ (measurable_fixed p₂ indB)]

/-! ## A host with a log of its own watched calls -/
variable (o : Q → Bool) (watch : Z → Bool) (rare : (z : Z) → Set (V z))
def Found (l : Seen V) : Prop := ∃ a ∈ l, a.2 ∈ rare a.1
def logHost (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (s : σ × Seen V) : Prog Z V (R x × σ × Seen V) :=
  if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1 else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger watch) s.2
def logLast (l : α → σ → Prog Z V Bool) (a : α) (s : σ × Seen V) : Prog Z V Bool :=
  (fun r => decide (Found rare r.2)) <$> (l a s.1).serve (logger watch) s.2
theorem logger_filled {T : Tab V} (hT : ∀ z, watch z → T z = none) (p : Prog Z V β) (l : Seen V) :
    (p.serve (logger watch) l).via (filled T) = (p.via (filled T)).serve (logger watch) l := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask z k ih =>
    show (filled T z >>= fun y => ((k y).serve (logger watch) (if watch z then ⟨z, y⟩ :: l else l)).via (filled T)) =
      (filled T z >>= fun y => (k y).via (filled T)).serve (logger watch) l
    unfold filled
    cases h : T z with
    | none => exact congrArg (Prog.ask z) (funext fun y => ih y _)
    | some y =>
      have : watch z = false := by by_contra w; rw [hT z (by simpa using w)] at h; cases h
      simp only [this]; exact ih y l
theorem search_le {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {T : Tab V} (hT : ∀ z, watch z → T z = none)
    (ora : ∀ x s, o x → ∃ z, ∃ m : V z → R x, h x s = (·, s) <$> (m <$> call z)) {w : ℕ}
    (own : ∀ x s, ¬ o x → Law.Calls watch (h x s) w) (last : ∀ a s, Law.Calls watch (l a s) w) {ε : ℝ} (ε0 : 0 ≤ ε)
    (small : ∀ z, watch z → (ν z).toOuterMeasure (rare z) ≤ .ofReal ε) {A : I → Prog Q R α} {v : Gains} {M : ℕ}
    (hv : v.Bounds o A) (hs : Sends o A M) (i : I) (s : σ) :
    lazy ν ((A i).serve (logHost o watch h) (s, []) >>= fun r => logLast watch rare l r.1 r.2) T true ≤
      .ofReal (max 0 (v.search 1 (w * (M + 2)) ε)) := by
  let Γ : Game I R α := .on ν (pure (i, s)) (fun x s => (h x s).via (filled T)) fun a s => (l a s).via (filled T)
  have c {γ : Type} {p : Prog Z V γ} (hp : Law.Calls watch p w) : Law.Calls (onSide watch) (lower (p.via (filled T))) w := by
    have a : Law.Calls watch (p.via (filled T)) (1 * w) := calls_via hp fun z => by
      unfold filled; cases T z <;> [exact calls_call _ (by simp); trivial]
    have b := calls_via (c' := onSide (Q' := Empty) watch) (r := fun z => (call (Sum.inr z) : Prog _ (Two Nothing V) _)) (k := 1) a
      fun z => calls_call _ (by simp)
    rw [one_mul, one_mul] at b; exact b
  have key := (collides _ _ _ _ Γ o watch A).2 v 1 (w * (M + 2)) (fun x s m => ?_) hv |>.2 rare ε ε0 small
    ((owns _ _ _ _ _ _ _ _ Γ o _ A M hs).1 (fun _ => True) w ⟨fun _ => trivial, fun x s m _ => spends_of (c (own x s m)) (leaves_true _),
      fun a s _ => c (last a s)⟩)
  · refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal key)
    refine Eq.trans ?_ ((ofReal_chance _ A).trans (congrArg (lazy _ · _ true) (play_on ..))).symm
    rw [lazy_filled, Common.via_bind, Common.via_serve]
    refine congrArg (lazy ν · _ true) (congrArg₂ (· >>= ·) (congrArg (Prog.serve · (A i) (s, []))
      (funext fun x => funext fun t => ?_)) (funext fun r => ?_))
    · simp only [logHost, Γ, Game.on, raise_lower, Common.via_ite, Common.via_map, logger_filled watch hT]; rfl
    · simp only [logLast, Γ, Game.on, raise_lower, Common.via_map, logger_filled watch hT]; rfl
  · obtain ⟨z, f, e⟩ := ora x s m
    refine ⟨lower (V := V) (f <$> filled T z), ?_, fun k => ?_⟩
    · show lower ((h x s).via (filled T)) = _
      rw [e, Common.via_map, Common.via_map, Common.via_call]; exact Common.via_map ..
    · unfold filled
      cases T z <;> [exact ⟨le_rfl, fun _ => trivial⟩; trivial]

/-! ## Two hosts that agree until a rare value is found -/
variable {o watch rare} (g : (z : Z) → V z)
theorem fix_logger (p : Prog Z V β) (l : Seen V) : (fixed g (p.serve (logger watch) l)).map Prod.fst = fixed g p ∧
    ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, Found rare l → Found rare r.2 := by
  induction p generalizing l with
  | ret a => exact ⟨PMF.pure_map .., fun r hr f => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact f⟩
  | draw q k ih =>
    refine ⟨(PMF.map_bind ..).trans (congrArg _ (funext fun b => (ih b l).1)), fun r hr => ?_⟩
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (ih b l).2 r hb
  | ask z k ih =>
    refine ⟨(ih _ _).1, fun r hr ⟨a, m, f⟩ => (ih _ _).2 r hr ⟨a, ?_, f⟩⟩
    split_ifs <;> simp [m]
theorem val_le_found {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} (Inv : σ → Prop)
    (keep : ∀ x s, Inv s → ∀ r ∈ (fixed g (h' x s)).support, Inv r.2)
    (step : ∀ x s, Inv s → fixed g (h x s) = fixed g (h' x s) ∨ ¬ o x ∧ ∀ t, ∀ r ∈ (fixed g ((h' x s).serve (logger watch) t)).support,
      Found rare r.2) (p : Prog Q R α) (s : σ) (t : Seen V) (hs : Inv s) :
    fixed g (p.serve h s >>= fun r => l r.1 r.2) true ≤ fixed g (p.serve h' s >>= fun r => l r.1 r.2) true +
      fixed g (p.serve (logHost o watch h') (s, t) >>= fun r => logLast watch rare l r.1 r.2) true := by
  simp only [fixed_run]
  have fst (x s t) : (fixed g (logHost o watch h' x (s, t))).map (fun r => (r.1, r.2.1)) = fixed g (h' x s) := by
    unfold logHost; split_ifs
    · rw [fix_map, PMF.map_comp]; exact PMF.map_id _
    · rw [fix_map, PMF.map_comp, ← (fix_logger (watch := watch) (rare := rare) g (h' x s) t).1]; rfl
  have sure (p : Prog Q R α) (s : σ × Seen V) (f : Found rare s.2) : 1 ≤ val (fun x s => fixed g (logHost o watch h' x s))
      (fun a s => fixed g (logLast watch rare l a s) true) p s := by
    induction p generalizing s with
    | ret a =>
      rw [val_ret, logLast, fix_map, map_true, ← avg_const (fixed g ((l a s.1).serve (logger watch) s.2)) 1]
      exact avg_le_avg fun r hr => by simp [indB, (fix_logger g _ _).2 r hr f]
    | draw q k ih => rw [val_draw, ← avg_const q 1]; exact avg_le_avg fun b _ => ih b s f
    | ask x k ih =>
      rw [val_ask, ← avg_const (fixed g (logHost o watch h' x s)) 1]
      refine avg_le_avg fun r hr => ih _ _ ?_
      unfold logHost at hr
      split_ifs at hr <;> rw [fix_map, PMF.mem_support_map_iff] at hr <;> obtain ⟨y, hy, rfl⟩ := hr
      · exact f
      · exact (fix_logger g _ _).2 y hy f
  induction p generalizing s t with
  | ret a => simp only [val_ret]; exact le_self_add
  | draw q k ih => simp only [val_draw, Hop.avg_eq_mean, ← mean_add]; exact mean_mono _ fun b _ => ih b s t hs
  | ask x k ih =>
    rcases step x s hs with e | ⟨m, e⟩
    · simp only [val_ask]
      rw [e, ← fst x s t, Hop.avg_map, Hop.avg_map]
      simp only [Hop.avg_eq_mean, ← mean_add]
      exact mean_mono _ fun r hr => ih _ _ _ (keep x s hs (r.1, r.2.1) (by rw [← fst x s t, PMF.mem_support_map_iff]; exact ⟨r, hr, rfl⟩))
    · refine le_trans ?_ le_add_self
      refine (val_le_falls (fun _ => 1) (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => (avg_const ..).le) _ _).trans ?_
      rw [val_ask, ← avg_const (fixed g (logHost o watch h' x (s, t))) 1]
      refine avg_le_avg fun r hr => sure _ _ ?_
      rw [logHost, if_neg m, fix_map, PMF.mem_support_map_iff] at hr
      obtain ⟨y, hy, rfl⟩ := hr; exact e t y hy
end AllLive.Proof
