import Graupel.Adaptive.Whole.Proof.Natural
/-! # The routines of the games on single attempts, under a judgement -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open scoped ENNReal
variable {I Q Q' Z σ τ τ' α β : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {E : Evaluator}

theorem Judge.mapL (j : Judge R R') {α' : Type} {w} {p : Prog Q R α} {p' : Prog Q' R' β} {f : α → α'} {mid} {post : α' → β → j.W → Prop}
    (h : j.J w p p' mid) (k : ∀ a b w', mid a b w' → post (f a) b w') : j.J w (f <$> p) p' post := by
  simpa only [id_map] using j.map (f' := id) h k
theorem Judge.mapR (j : Judge R R') {β' : Type} {w} {p : Prog Q R α} {p' : Prog Q' R' β} {f : β → β'} {mid} {post : α → β' → j.W → Prop}
    (h : j.J w p p' mid) (k : ∀ a b w', mid a b w' → post a (f b) w') : j.J w p (f <$> p') post := by
  simpa only [id_map] using j.map (f := id) h k
namespace Judge.Still
variable {j : Judge R R'} {T : ℕ → j.W → Prop} {c u : ℕ} (less : ∀ k k' w, k ≤ k' → T k' w → T k w)
include less
theorem via {r : (z : Z) → Prog Q R (V z)} {r'} (h : ∀ z, j.Still T 0 (r z) (r' z)) (p : Prog Z V α) : j.Still T 0 (p.via r) (p.via r') := by
  induction p with
  | ret a => exact .pure less a
  | draw d f ih => exact fun k w t => j.draw d fun a _ => ih a k w t
  | ask z f ih => exact (h z).bind (c' := 0) ih
theorem each0 {n : ℕ} {f : Fin n → Prog Q R α} {f'} (h : ∀ i, j.Still T 0 (f i) (f' i)) : j.Still T 0 (Common.each n f) (Common.each n f') :=
  Still.each (c := 0) less h
attribute [local irreducible] Common.each
theorem among {X G : Type} [AddCommGroup G] {r : X × Party × Party → Prog Q R G} {r'} (h : ∀ z, j.Still T 0 (r z) (r' z)) (x S i) :
    j.Still T 0 (Up.among r x S i) (Up.among r' x S i) := by
  unfold Up.among
  exact (each0 less fun _ => by split_ifs <;> first | exact (h _).map _ | exact h _ | exact .pure less _).map _
section
open Wide
variable (P : Setting E) {read : (z : Place) → Prog Q R z.Ans} {read' : (z : Place) → Prog Q' R' z.Ans} (hr : ∀ z, j.Still T c (read z) (read' z))
  {up : (z : Top) → Prog Q R (z.Ans engine)} {up' : (z : Top) → Prog Q' R' (z.Ans engine)} (hu : ∀ z, j.Still T u (up z) (up' z)) (v : RQ)
include hr
theorem nonce (y : At E) : j.Still T (2 * c) (y.nonce P read v) (y.nonce P read' v) :=
  Still.mono less (c := 0 + c + c) ((hr _).bind fun _ => (hr _).bind fun _ => .pure less _) (by omega)
omit less in
theorem value (y : Live E) : j.Still T c (y.value P read v) (y.value P read' v) := (hr _).map _
include hu
theorem lock (y : Live E) (v' l') : j.Still T (5 * u + 2 * c) (y.lock P read up v v' l') (y.lock P read' up' v v' l') :=
  Still.mono less (c := 0 + c + c + 5 * u) ((multipliers less hu _ _ _).bind fun _ => (hr _).bind fun _ => (hr _).bind fun _ => .pure less _) (by omega)
theorem response (y : Live E) (v' l') : j.Still T (u + 4 * c) (y.response P read up v v' l') (y.response P read' up' v v' l') :=
  Still.mono less (c := 0 + u + c + c + 2 * c)
    ((nonce less P hr v _).bind fun _ => (hr _).bind fun _ => (hr _).bind fun _ => (hu _).bind fun _ => .pure less _) (by omega)
theorem worth (m : Memory E) (x i) : j.Still T (5 * u + 4 * c) (m.worth P read up v x i) (m.worth P read' up' v x i) := by
  cases x <;> refine .elim (.pure less _) fun _ => .map _ ?_
  · exact (nonce less P hr v _).mono less (by omega)
  · exact (value P hr v _).mono less (by omega)
  · exact (lock less P hr hu v _ _ _).mono less (by omega)
  · exact (response less P hr hu v _ _ _).mono less (by omega)
omit hr hu
variable {stream : Stem × Digest → Prog Q R (Digest × Rounded)} {stream' : Stem × Digest → Prog Q' R' (Digest × Rounded)}
  (hs : ∀ z, j.Still T 0 (stream z) (stream' z)) (s : Commit.State (seals caps engine))
include hs
theorem behind (st d) : j.Still T 0 (behind s stream st d) (behind s stream' st d) := by
  unfold Wide.behind; split_ifs; exacts [.pure less _, hs _]
theorem due (m : Memory E) (kept tid L pieces) : j.Still T 0 (m.due P s stream kept tid L pieces) (m.due P s stream' kept tid L pieces) := by
  unfold Memory.due
  split; · exact .pure less _
  split; · exact .pure less _
  exact .ite (.map _ (each0 less fun _ => .ite (behind less hs s _ _) (.pure less _))) (.pure less _)
end
section
variable {S : Commit.Setup} (s : Commit.State S) {cell : Commit.Cell S → Prog Q R (Commit.Value S)}
  {cell' : Commit.Cell S → Prog Q' R' (Commit.Value S)} (h : ∀ z, j.Still T 0 (cell z) (cell' z))
theorem lot (first g st masked) : j.Still T 0 (s.lot first g st masked) (s.lot first g st masked) := by
  unfold Commit.State.lot
  split; swap; · exact .pure less _
  exact .ite ((Still.sample (c := 0) less _).bind fun _ => (Still.sample (c := 0) less _).bind (c' := 0) fun _ => .pure less _) (.pure less _)
theorem opens (g x) : j.Still T 0 (s.opens g x) (s.opens g x) := by
  unfold Commit.State.opens
  split; exacts [.map _ (.sample less _), .pure less _]
include h
theorem read (st seed) : j.Still T 0 (s.read cell st seed) (s.read cell' st seed) := by
  unfold Commit.State.read; cases s.place st seed; exacts [.pure less _, h _]
theorem test (guard st d seed) : j.Still T 0 (s.test cell guard st d seed) (s.test cell' guard st d seed) :=
  .ite (.pure less _) (.map _ (read less s h _ _))
end
section
variable {cell : Gate.Cell → Prog Q R Opener} {cell' : Gate.Cell → Prog Q' R' Opener} (h : ∀ z, j.Still T 0 (cell z) (cell' z))
include h
theorem ask (s : Gate.State) (d i κ a) : j.Still T 0 (s.ask cell d i κ a) (s.ask cell' d i κ a) :=
  .ite (.elim (h _) fun _ => .pure less _) (h _)
theorem send (s : Gate.State) (d i S I) : j.Still T 0 (s.send cell d i S I) (s.send cell' d i S I) := by
  unfold Gate.State.send; dsimp only
  split_ifs
  · exact Still.bind (c := 0) (c' := 0) (.map _ (.sample less _)) fun _ => .map _ (.sample less _)
  · exact Still.bind (c := 0) (c' := 0) (.map _ (each0 less fun _ => .ite (.map _ (ask less h s _ _ _ _)) (.pure less _)))
      fun _ => .map _ (.sample less _)
theorem late (x s) : j.Still T 0 (Gate.lateHost cell x s) (Gate.lateHost cell' x s) := by
  cases x <;> simp only [Gate.lateHost]
  exacts [.map _ (ask less h s _ _ _ _), .sample less _, send less h s _ _ _ _, .pure less _]
end
theorem gateReal {value : Gate.Edge → Prog Q R Key} {value'} (hv : ∀ z, j.Still T 0 (value z) (value' z))
    {mask : _ → Prog Q R Opener} {mask'} (hm : ∀ z, j.Still T 0 (mask z) (mask' z)) (x s) :
    j.Still T 0 (Gate.realHost value mask x s) (Gate.realHost value' mask' x s) := by
  cases x
  · exact .map _ (hm _)
  · exact .map _ (hv _)
  · exact (each0 less fun _ => .ite (.map _ (hv _)) (.pure less _)).bind (c' := 0) fun _ =>
      (each0 less fun _ => .ite (.map _ (hv _)) (.pure less _)).bind (c' := 0) fun _ =>
      (each0 less fun _ => .ite (.map _ (hm _)) (.pure less _)).bind (c' := 0) fun _ => .pure less _
  · exact .pure less _
section
variable {S : Pad.Setup} {cell : Pad.Cell S → Prog Q R S.G} {cell' : Pad.Cell S → Prog Q' R' S.G} (h : ∀ z, j.Still T 0 (cell z) (cell' z))
include h
theorem padReal (x s) : j.Still T 0 (Pad.realHost S cell x s) (Pad.realHost S cell' x s) := by
  cases x
  exacts [.map _ (among less h _ _ _), .map _ (each0 less fun _ => .ite (among less h _ _ _) (.pure less _)), .map _ (h _),
    .pure less _, .pure less _]
theorem padIdeal (x s) : j.Still T 0 (Pad.idealHost S cell x s) (Pad.idealHost S cell' x s) := by
  have r (z) : j.Still T 0 (s.read cell z) (s.read cell' z) := .elim (h _) fun _ => .pure less _
  cases x
  · simp only [Pad.idealHost]
    split_ifs <;> refine Still.bind (c := 0) (c' := 0) ?_ fun _ => .map _ (among less r _ _ _)
    exacts [.pure less _, .sample less _]
  · exact (Still.sample (c := 0) less _).bind (c' := 0) fun _ =>
      (each0 less fun _ => .ite (among less r _ _ _) (.pure less _)).bind (c' := 0) fun _ => .pure less _
  · exact .map _ (r _)
  · exact .pure less _
  · simp only [Pad.idealHost]
    split_ifs <;> refine Still.bind (c := 0) (c' := 0) ?_ fun _ => .map _ (.sample less _)
    exacts [.pure less _, .pure less _, .sample less _]
end
theorem toss {S : Toss.Setup} {base : S.X → Prog Q R Digest} {base'} (h : ∀ z, j.Still T 0 (base z) (base' z))
    {f : S.K → Digest → Prog Q R Digest} {f'} (hf : ∀ k u, j.Still T 0 (f k u) (f' k u)) (x s) :
    j.Still T 0 (Toss.host S base (some f) x s) (Toss.host S base' (some f') x s) := by
  rcases x with ⟨p, _ | _⟩ | _
  exacts [.map _ (h _), .map _ ((Still.sample (c := 0) less _).bind (c' := 0) fun _ => hf _ _), .map _ (.sample less _)]
end Judge.Still

/-! ## Single calls -/
section
variable {H : (x : Q) → τ → PMF (R x × τ)} {H' : (x : Q') → τ' → PMF (R' x × τ')}
/-- Two programs that give one value and keep the states below. -/
theorem still_pure {T : τ × τ' → Prop} {p : Prog Q R α} {p' : Prog Q' R' α} (a : α) (e : ∀ t, lawWith H p t = .pure (a, t))
    (e' : ∀ t, lawWith H' p' t = .pure (a, t)) : (simJudge H H').Still (fun _ => T) 0 p p' := fun _ w r F F' l => by
  rw [e, e', avg_pure, avg_pure]; exact l _ _ ⟨rfl, r⟩
/-- A private call at which two tables agree. -/
theorem side_same {T : τ × τ' → Prop} {g g' : (z : Z) → V z} (z : Z) (e : g z = g' z) :
    (simJudge (Up.beside g H) (Up.beside g' H')).Still (fun _ => T) 0 (call (Sum.inr z)) (call (Sum.inr z)) :=
  still_pure (g z) (fun _ => lawWith_call ..) fun t => (lawWith_call ..).trans (congrArg (fun v => PMF.pure (v, t)) e.symm)
/-- Two runs that are maps of one draw. -/
theorem sim_of {w : τ × τ'} {p : Prog Q R α} {p' : Prog Q' R' β} {post} {γ : Type} (d : PMF γ) (f : γ → α × τ) (f' : γ → β × τ')
    (e : lawWith H p w.1 = d.map f) (e' : lawWith H' p' w.2 = d.map f') (h : ∀ c, post (f c).1 (f' c).1 ((f c).2, (f' c).2)) :
    (simJudge H H').J w p p' post := fun F F' l => by
  rw [e, e', avg_map, avg_map]; exact avg_le_avg fun c _ => l _ _ (h c)
theorem still_count {w : Q → ℕ} {p : Prog Q R α} {c : ℕ} {φ : ℕ} (h : Whole.Costs w p c) :
    (countJudge w).Still (fun k n => φ + k ≤ n) c p p :=
  fun k n l => spent_of h (leaves_true _) (by omega) fun a m _ v => ⟨a, rfl, by omega⟩
theorem Spent.mono {w : Q → ℕ} {p : Prog Q R α} {n P P'} (h : Spent w p n P) (k : ∀ a m, P a m → P' a m) : Spent w p n P' := by
  simpa only [bind_pure] using h.bind (f := pure) k
/-- A count reads the first program alone. -/
theorem count_any {w : Q → ℕ} {p : Prog Q R α} {c k n : ℕ} (h : (countJudge w).Still (· ≤ ·) c p p) (l : k + c ≤ n) {p' : Prog Q R β}
    {post : α → β → ℕ → Prop} (u : ∀ a m, k ≤ m → ∃ b, post a b m) : (countJudge w).J n p p' post :=
  Spent.mono (h k n l) fun a m ⟨_, e⟩ => u a m e.2
/-- A program on private calls alone, under any host below. -/
theorem lawWith_side (g : (z : Z) → V z) (H : (x : Q) → τ → PMF (R x × τ)) (p : Prog Z V α) (t : τ) :
    lawWith (Up.beside g H) (p.via fun z => call (Sum.inr z)) t = (fixed g p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | draw d f ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih => exact (PMF.pure_bind ..).trans (ih _)
/-- A fixed table as a host with no state. -/
def flat (g : (z : Z) → V z) (z : Z) (_ : Unit) : PMF (V z × Unit) := .pure (g z, ())
theorem lawWith_flat (g : (z : Z) → V z) (p : Prog Z V α) : lawWith (flat g) p () = (fixed g p).map (·, ()) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, ()) a).symm
  | draw d f ih => exact (congrArg d.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z f ih => exact (PMF.pure_bind ..).trans (ih _)
variable {Z₀ : Type} {V₀ : Z₀ → Type} {g₀ : (z : Z₀) → V₀ z} {g : (z : Z) → V z}
/-- A call of a box on the left is the box's own code. -/
theorem sim_left {h : (x : Q) → τ → Prog Z V (R x × τ)} {x : Q} {t t'} {p' : Prog Q' R' β} {post : R x → β → τ × τ' → Prop}
    (u : (simJudge (flat g) H').J ((), t') (h x t) p' fun a b w => post a.1 b (a.2, w.2)) :
    (simJudge (Up.beside g₀ fun x t => fixed g (h x t)) H').J (t, t') (call (Sum.inl x)) p' post := fun F F' l => by
  have := u (fun a => F a.1) F' fun a b r => l _ _ r
  rw [lawWith_flat, avg_map] at this
  rw [lawWith_call]; exact this
/-- The same on the right. -/
theorem sim_right {h : (x : Q') → τ' → Prog Z V (R' x × τ')} {x : Q'} {t t'} {p : Prog Q R α} {post : α → R' x → τ × τ' → Prop}
    (u : (simJudge H (flat g)).J (t, ()) p (h x t') fun a b w => post a b.1 (w.1, b.2)) :
    (simJudge H (Up.beside g₀ fun x t => fixed g (h x t))).J (t, t') p (call (Sum.inl x)) post := fun F F' l => by
  have := u F (fun a => F' a.1) fun a b r => l _ _ r
  rw [lawWith_flat, avg_map] at this
  rw [lawWith_call]; exact this
theorem box_fix (ν : (z : Z) → PMF (V z)) (s : σ) (h : (x : Q) → σ → Prog Z V (R x × σ)) (ok : σ → Prop) (g) :
    (box ν s h ok).fix g = ⟨σ, .pure ((), s), fun x t => fixed g (h x t), fun b t => indB (b && decide (ok t))⟩ := by
  refine (Up.fix_on ..).trans ?_
  unfold Up.Fix.on
  congr 1; funext b t; exact (avg_true _).symm.trans (avg_pure ..)
theorem indB_le {a b : Bool} (h : a → b) : indB a ≤ indB b := by revert h; cases a <;> cases b <;> simp [indB]
end

/-! ## Games as layers over nothing, and games from a later start -/
/-- Nothing below. -/
def bottom : Up.Fix Unit Nothing Bool := ⟨Unit, .pure ((), ()), fun e => e.elim, fun b _ => indB b⟩
theorem lawWith_bottom (g : (z : Z) → V z) (p : Prog (Empty ⊕ Z) (Two Nothing V) α) :
    lawWith (Up.beside g bottom.host) p () = (fixed g (raise p)).map (·, ()) := by
  exact (congrArg (lawWith _ · ()) (lower_raise p)).symm.trans (lawWith_side g bottom.host (raise p) ())
theorem val_bottom (Γ : Game I R α) (g) (p : Prog Q R α) (s) :
    val (Γ.fix g).host (Γ.fix g).fin p s = val (bottom.under Γ g).host (bottom.under Γ g).fin p (s, ()) := by
  induction p generalizing s with
  | ret a =>
    refine (val_ret ..).trans (Eq.trans ?_ (val_ret ..).symm)
    exact (avg_true _).symm.trans ((avg_map _ (·, ()) fun r => indB r.1).symm.trans (congrArg (avg · _) (lawWith_bottom g _).symm))
  | draw d f ih => exact (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask x f ih =>
    refine (val_ask ..).trans (Eq.trans ?_ (val_ask ..).symm)
    refine Eq.trans ?_ (Up.avg_under bottom Γ g x s () _).symm
    refine Eq.trans ?_ ((congrArg (avg · _) (lawWith_bottom g _)).trans (avg_map ..)).symm
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem fix_bottom (Γ : Game I R α) (g) (A) : (Γ.fix g).worth A = (bottom.under Γ g).worth A := by
  refine Eq.trans ?_ (Up.first_under bottom Γ g _).symm
  refine Eq.trans ?_ (avg_pure ..).symm
  refine Eq.trans ?_ ((congrArg (avg · _) (lawWith_bottom g _)).trans (avg_map ..)).symm
  exact congrArg _ (funext fun y => val_bottom Γ g _ _)
/-- Reads the table T first. -/
def ahead (T : Tab V) : (y : Q ⊕ Z) → Prog (Q ⊕ Z) (Two R V) (Two R V y)
  | .inl x => call (Sum.inl x)
  | .inr z => (T z).elim (call (Sum.inr z)) pure
theorem lawWith_ahead (T : Tab V) (g) (H : (x : Q) → τ → PMF (R x × τ)) (p : Prog (Q ⊕ Z) (Two R V) α) (t) :
    lawWith (Up.beside g H) (p.via (ahead T)) t = lawWith (Up.beside (cover T g) H) p t := by
  rw [lawWith_via]
  congr 1; funext y t; rcases y with x | z
  · exact lawWith_call ..
  · simp only [ahead, Up.beside, cover]; cases T z; exacts [lawWith_call .., rfl]
variable {I' α' : Type}
/-- The layer from the state s, with the table T drawn so far. -/
def started (L : Layer I R α I' R' α') (T : Tab L.V) (i : I) (s : L.σ) : Layer I R α I' R' α' :=
  { L with first _ := pure (i, s), host x s := (L.host x s).via (ahead T), last a s := (L.last a s).via (ahead T) }
theorem started_worth (M : Up.Fix I' R' α') (L : Layer I R α I' R' α') (T i s g A) : (M.under (started L T i s) g).worth A =
    avg M.first fun y => val (M.under L (cover T g)).host (M.under L (cover T g)).fin (A i) (s, y.2) := by
  refine (Up.first_under ..).trans (congrArg _ (funext fun y => (val_ret ..).trans ?_))
  congr 1
  · funext x s; exact congrArg (PMF.map _) (lawWith_ahead T g M.host (L.host x s.1) s.2)
  · funext a s; exact congrArg (avg · fun r => M.fin r.1 r.2) (lawWith_ahead T g M.host (L.last a s.1) s.2)
theorem started_chance (Γ : Game I R α) [∀ z, Countable (Γ.V z)] (T i s A) : ENNReal.ofReal (Game.chance (started Γ T i s) A) =
    lazy Γ.ν ((A i).serve (fun x s => raise (Γ.host x s)) s >>= fun r => raise (Γ.last r.1 r.2)) T true := by
  let : ∀ z, MeasurableSpace (Γ.V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (Γ.V z) := fun _ => ⟨fun _ => trivial⟩
  refine (ofReal_chance ..).trans ((avg_true _).symm.trans ((lazy_eq_integral (V := Γ.V) ..).trans
    (Eq.trans ?_ ((avg_true _).symm.trans (lazy_eq_integral ..)).symm)))
  refine congrArg _ (funext fun g => ?_)
  rw [avg_true, avg_true]
  refine Eq.trans ?_ (fixed_run (cover T g) (fun x s => raise (Γ.host x s)) (fun a s => raise (Γ.last a s)) (A i) s).symm
  refine (Up.worth_on ..).symm.trans ((fix_bottom (started Γ T i s) g A).trans ((started_worth ..).trans ((avg_pure ..).trans ?_)))
  exact (val_bottom Γ (cover T g) (A i) s).symm
/-- A program leaves the cells that it does not call. -/
theorem lazyT_untouched (ν : (z : Z) → PMF (V z)) {b : Z → Bool} {p : Prog Z V α} (h : Law.Calls b p 0) (T : Tab V) :
    ∀ r ∈ (lazyT ν p T).support, ∀ z, b z → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact fun _ _ => rfl
  | draw d f ih =>
    intro r m; obtain ⟨c, u, v⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih c (h c u) T r v
  | ask y f ih =>
    intro r m z e
    have n : z ≠ y := by rintro rfl; simpa [e] using h.1
    have c (v) : Law.Calls b (f v) 0 := by simpa using h.2 v
    cases u : T y with
    | some v => rw [lazyT_ask_some f u] at m; exact ih v (c v) T r m z e
    | none =>
      rw [lazyT_ask_none f u] at m; obtain ⟨v, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      exact (ih v (c v) _ r m z e).trans (update_of_ne n ..)
theorem near_zero {a b e : ℝ} (h : Near a b 0 e) (e0 : 0 ≤ b + e) : a ≤ b + e :=
  (Real.sqrt_le_sqrt_iff e0).1 (by simpa [Near] using h)
end Graupel.Falls
