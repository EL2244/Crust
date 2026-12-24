import Ogive.Proof.Three.Mix
/-! # The law of code of the vault on mixed tables, and steps between games on them -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Common.Hop Three.Front
open scoped ENNReal
variable {Γ : Setting} {α β : Type}
/-- The values drawn so far. -/
abbrev Drawn (Γ : Setting) := Tab (Cell.Ans (Γ := Γ))
section
variable (ev : Bool) (sp : Cell Γ → Prop) (g : Table Γ) (T : Drawn Γ)
/-- The law of a program on cells, where the cells in sp are drawn as they are read and the others stand in g. -/
def onL (p : L Γ α) : PMF (α × Drawn Γ) := lazyT (Cell.law ev) (p.via (fixOff sp g)) T
@[simp] theorem onL_pure (a : α) : onL ev sp g T (pure a : L Γ α) = .pure (a, T) := rfl
@[simp] theorem onL_bind (p : L Γ α) (f : α → L Γ β) : onL ev sp g T (p >>= f) = (onL ev sp g T p).bind fun y => onL ev sp g y.2 (f y.1) := by
  rw [onL, Common.via_bind, lazyT_bind]; rfl
@[simp] theorem onL_map (f : α → β) (p : L Γ α) : onL ev sp g T (f <$> p) = (onL ev sp g T p).map fun y => (f y.1, y.2) := by
  rw [onL, Common.via_map, lazyT_map]; rfl
@[simp] theorem onL_sample (p : PMF α) : onL ev sp g T (sample p : L Γ α) = p.map (·, T) := rfl
theorem onL_ite (c : Prop) [Decidable c] (p q : L Γ α) : onL ev sp g T (if c then p else q) = if c then onL ev sp g T p else onL ev sp g T q := apply_ite ..
variable {sp g T}
theorem onL_off {p : L Γ α} (h : Within (¬ sp ·) p) : onL ev sp g T p = (fixed g p).map (·, T) := lazyT_off h T
theorem onL_only {p : L Γ α} (h : Only (¬ sp ·) p) : onL ev sp g T p = .pure (Hop.eval g p, T) := by rw [onL_off ev h.within, fixed_eval g h.noDraw, PMF.pure_map]
theorem onL_cell_off {z : Cell Γ} (h : ¬ sp z) : onL ev sp g T (cell z) = .pure (g z, T) := onL_only ev (only_call h)
theorem onL_cell_new {z : Cell Γ} (h : sp z) (n : T z = none) : onL ev sp g T (cell z) = (z.law ev).map fun y => (y, update T z (some y)) := by
  rw [onL, cell, via_call, fixOff_on h, lazyT_call_none n]
theorem onL_cell_old {z : Cell Γ} (h : sp z) {y : z.Ans} (n : T z = some y) : onL ev sp g T (cell z) = .pure (y, T) := by
  rw [onL, cell, via_call, fixOff_on h, lazyT_call_some n]
theorem onL_grows (p : L Γ α) : ∀ r ∈ (onL ev sp g T p).support, Ext T r.2 := grows _ _
theorem leaves_onL {P : α → Prop} {p : L Γ α} (l : Leaves P p) : ∀ r ∈ (onL ev sp g T p).support, P r.1 := leaves_of_path (leaves_via _ l)
end

/-! ## Which cells honest code reads -/
section
variable {sp : Cell Γ → Prop} {m : Mode} {A : Mat} {w : Written Γ}
/-- A call of honest code at z reads no special cell. -/
def Clear (sp : Cell Γ → Prop) (m : Mode) (A : Mat) (z : Ora .three Γ) : Prop := ∀ w, Only (¬ sp ·) (look m A w z)
theorem only_pub {z : Ora .three Γ} (h : ¬ sp (.ora z)) : Only (¬ sp ·) (pub w z) := by
  rcases z with y | x | x
  exacts [only_call h, only_elim (only_call h) fun _ _ => trivial, only_call h]
theorem clear_plain {z : Ora .three Γ} (p : Plain z) (h : ¬ sp (.ora z)) : Clear sp m A z := fun w => by rw [look_pub m A w p.1 p.2]; exact only_pub h
theorem clear_fips {y : Bytes} (h : ¬ sp (.ora (.inl y))) : Clear sp m A (.inl y) := clear_plain ⟨fun _ _ _ _ => nofun, fun _ _ => nofun⟩ h
theorem clear_pool {G pid} (h : ¬ sp (.ora (ky (.pool G pid)))) : Clear sp m A (ky (.pool G pid)) := fun _ => only_ite (fun _ => only_call h) fun _ => trivial
theorem clear_known {k pid G} {x : Use Γ} (u : Γ.u ∈ G) (h : ¬ sp (.ora (pt (.stream k pid G x)))) : Clear sp m A (pt (.stream k pid G x)) :=
  fun w => by rw [look_stream, if_pos u]; exact only_pub h
theorem clear_late {k pid G} {x : Use Γ} (h : ¬ sp (.ora (pt (.stream k pid G x)))) (h' : ¬ sp (.str pid G x)) : Clear sp .late A (pt (.stream k pid G x)) :=
  fun w => only_ite (fun _ => only_pub h) fun _ => by rw [hidden_late]; exact only_call h'
/-- In the split mode, a use other than nonce and noise. -/
theorem clear_split {k pid G} {x : Use Γ} (a : ∀ t j, x ≠ .nonce t j) (b : ∀ t j, x ≠ .noise t j) (h : ¬ sp (.ora (pt (.stream k pid G x)))) (h' : ¬ sp (.str pid G x)) :
    Clear sp .split A (pt (.stream k pid G x)) := fun w => only_ite (fun _ => only_pub h) fun _ => by
  cases x <;> first | exact only_call h' | exact absurd rfl (a _ _) | exact absurd rfl (b _ _)
theorem only_low {p : Three.Code Γ α} (h : Only (Clear sp m A) p) : Only (¬ sp ·) (low m A w p) := only_via h fun _ c => c w
theorem only_viaPub {p : Three.Code Γ α} (h : Only (fun z => ¬ sp (.ora z)) p) : Only (¬ sp ·) (p.via (pub w)) := only_via h fun _ => only_pub
/-- A call of Sec that reads no special cell, and code with such calls alone. -/
def Calm (sp : Cell Γ → Prop) (m : Mode) (A : Mat) (c : Sec Γ) : Prop := ∀ w, Only (¬ sp ·) (serveSec m A c w)
theorem within_run {p : Three.Code Γ α} (h : Only (Clear sp m A) p) : Within (Calm sp m A) (run p) :=
  within_via h.within fun _ c => within_call fun w => only_map _ (c w)
theorem within_open {p : Three.Code Γ α} (h : Only (fun z => ¬ sp (.ora z)) p) : Within (Calm sp m A) (open' p) :=
  within_via h.within fun _ c => within_call fun _ => only_map _ (only_pub c)
theorem within_under {p : C Γ α} (h : Within (Calm sp m A) p) : Within (¬ sp ·) (under m A w p) := within_serve h (fun _ s c => (c s).within) w
end

/-! ## Code of the vault -/
section
variable (ev : Bool) (sp : Cell Γ → Prop) (m : Mode) (A : Mat) (g : Table Γ) (w : Written Γ) (T : Drawn Γ)
def onT (p : C Γ α) : PMF ((α × Written Γ) × Drawn Γ) := onL ev sp g T (under m A w p)
@[simp] theorem onT_pure (a : α) : onT ev sp m A g w T (pure a : C Γ α) = .pure ((a, w), T) := rfl
@[simp] theorem onT_bind (p : C Γ α) (f : α → C Γ β) : onT ev sp m A g w T (p >>= f) = (onT ev sp m A g w T p).bind fun y => onT ev sp m A g y.1.2 y.2 (f y.1.1) := by
  rw [onT, under_bind, onL_bind]; rfl
@[simp] theorem onT_map (f : α → β) (p : C Γ α) : onT ev sp m A g w T (f <$> p) = (onT ev sp m A g w T p).map fun y => ((f y.1.1, y.1.2), y.2) := by
  rw [onT, under_map, onL_map]; rfl
@[simp] theorem onT_sample (p : PMF α) : onT ev sp m A g w T (sample p : C Γ α) = p.map fun a => ((a, w), T) := by
  rw [onT, under_sample, onL_map, onL_sample, PMF.map_comp]; rfl
theorem onT_ite (c : Prop) [Decidable c] (p q : C Γ α) :
    onT ev sp m A g w T (if c then p else q) = if c then onT ev sp m A g w T p else onT ev sp m A g w T q := apply_ite ..
theorem onT_elim (o : Option β) (p : C Γ α) (q : β → C Γ α) :
    onT ev sp m A g w T (o.elim p q) = o.elim (onT ev sp m A g w T p) fun b => onT ev sp m A g w T (q b) := by cases o <;> rfl
theorem onT_sec (c : Sec Γ) : onT (α := no_index c.Ans) ev sp m A g w T (sec c) = onL ev sp g T (serveSec m A c w) := by rw [onT, under_sec]
@[simp] theorem onT_write (l : Entries Γ) : onT ev sp m A g w T (sec (.write l)) = .pure (((), put w l), T) := onT_sec ev sp m A g w T (.write l)
@[simp] theorem onT_note (d : Hash) : onT ev sp m A g w T (sec (.note d)) = .pure (((), w), T) := onT_sec ev sp m A g w T (.note d)
theorem onT_cell (z : Cell Γ) : onT (α := no_index z.Ans) ev sp m A g w T (sec (.cell z)) = (onL ev sp g T (cell z)).map fun y => ((y.1, w), y.2) :=
  (onT_sec ev sp m A g w T (.cell z)).trans (onL_map ..)
theorem onT_low (p : Three.Code Γ α) : onT ev sp m A g w T (run p) = (onL ev sp g T (low m A w p)).map fun y => ((y.1, w), y.2) := by rw [onT, under_run, onL_map]
variable {sp m A}
theorem onT_off {p : C Γ α} (h : Within (Calm sp m A) p) : onT ev sp m A g w T p = (onG m A g w p).map (·, T) := onL_off ev (within_under h)
theorem onT_run {p : Three.Code Γ α} (h : Only (Clear sp m A) p) : onT ev sp m A g w T (run p) = .pure ((Hop.eval (seen m A g w) p, w), T) := by
  rw [onT_off ev g w T (within_run h), onG_run m A g w h.noDraw, PMF.pure_map]
theorem onT_open {p : Three.Code Γ α} (h : Only (fun z => ¬ sp (.ora z)) p) : onT ev sp m A g w T (open' p) = .pure ((Hop.eval (seenPub g w) p, w), T) := by
  rw [onT_off ev g w T (within_open h), onG_open m A g w h.noDraw, PMF.pure_map]
theorem leaves_onT {P : α → Prop} {p : C Γ α} (l : Leaves P p) : ∀ r ∈ (onT ev sp m A g w T p).support, P r.1.1 := leaves_onL ev (leaves_serve _ l w)
end

/-! ## Steps -/
variable (v : Way) (sp : Cell Γ → Prop) (g : Table Γ)
/-- The law of a step, and the chance of the verdict, on a state with the special cells drawn so far. -/
def mixedHost (x : Op Γ) (s : All Γ × Drawn Γ) : PMF (x.Reply × All Γ × Drawn Γ) := (onL v.even sp g s.2 (host v x s.1)).map fun r => (r.1.1, r.1.2, r.2)
def mixedFinal (o : Forgery) (s : All Γ × Drawn Γ) : ℝ≥0∞ := lazy (Cell.law v.even) ((final v o s.1).via (fixOff sp g)) s.2 true
theorem avg_mixedHost (x : Op Γ) (s : All Γ × Drawn Γ) (F : x.Reply × All Γ × Drawn Γ → ℝ≥0∞) : avg (mixedHost v sp g x s) F =
    avg (onT v.even sp v.mode s.1.1.2 g s.1.2.2.2.2 s.2 (answer v s.1.1 s.1.2.1 x s.1.2.2.1 s.1.2.2.2.1)) fun y =>
      F (y.1.1.1, (s.1.1, s.1.2.1, y.1.1.2.1, y.1.1.2.2, y.1.2), y.2) := by
  rw [mixedHost, host_eq, onL_map, avg_map, avg_map]; rfl
/-- The verdict reads the hash of FIPS 204 alone. -/
theorem mixedFinal_eq (h : ∀ y, ¬ sp (.ora (.inl y))) (o : Forgery) (s : All Γ × Drawn Γ) : mixedFinal v sp g o s = fixed g (final v o s.1) true := by
  have : Within (¬ sp ·) (final v o s.1) := within_map _ (within_under (m := v.mode) (A := s.1.1.2) (within_ite (fun _ => trivial) fun _ => within_ite (fun _ => trivial) fun _ =>
    within_elim trivial fun _ _ => within_open (only_bind (only_accepts h _ _ _ _) fun _ => only_bind (only_digest h _ _) fun _ => trivial)))
  rw [mixedFinal, lazy_eq_map, lazyT_off this, PMF.map_comp]; exact congrArg (· true) (PMF.map_id _)
theorem lazy_after (B : Caller Γ) (a x) : lazy (Cell.law v.even) ((after v B a x).via (fixOff sp g)) (fun _ => none) true =
    val (mixedHost v sp g) (mixedFinal v sp g) (B a) (first a x, fun _ => none) := by
  rw [after, Common.via_bind, Common.via_serve]; exact lazy_run _ (fun x s => (host v x s).via (fixOff sp g)) (fun o s => (final v o s).via (fixOff sp g)) _ _ _
variable {v sp}
theorem mixedHost_dead (x : Op Γ) {s : All Γ × Drawn Γ} (d : ¬ s.1.2.2.2.1.Fine) : mixedHost v sp g x s = .pure (junk x, s) := by
  rw [mixedHost, host_dead v x d, onL_pure, PMF.pure_map]
/-- **A simulation on mixed tables.** The laws of both games may differ on the special cells. -/
theorem hop_mixed {v v' : Way} (same : ∀ z, ¬ sp z → z.law v'.even = z.law v.even) (B : Caller Γ) (Rel : Table Γ → All Γ × Drawn Γ → All Γ × Drawn Γ → Prop)
    (start : ∀ g a x, Rel g (first a x, fun _ => none) (first a x, fun _ => none))
    (last : ∀ g o s t, Rel g s t → ¬ Lost v s.1 → ¬ Won v' t.1 → mixedFinal v sp g o s ≤ mixedFinal v' sp g o t)
    (step : ∀ g x s t F F', Rel g s t → ¬ Lost v s.1 → ¬ Won v' t.1 → Worth (Lost v ·.1) (Won v' ·.1) (Rel g) F F' →
      avg (mixedHost v sp g x s) F ≤ avg (mixedHost v' sp g x t) F') : (vaultGame Γ v).chance B ≤ (vaultGame Γ v').chance B := by
  refine hop_after fun a x => lazy_le_mixed sp same _ _ fun g => ?_
  rw [lazy_after, lazy_after]
  refine val_sim (Lost v ·.1) (Won v' ·.1) (Rel g) (fun _ _ => PMF.coe_le_one _ _) (fun y s d r hr => ?_) (fun o s d => ?_) (fun y s d r hr => ?_) (fun o s d => ?_)
    (last g) (step g) _ _ _ (start g a x)
  · rw [mixedHost_dead g y (not_fine_of_lost d), PMF.mem_support_pure_iff] at hr; exact hr ▸ d
  · show lazy _ ((final v o s.1).via _) _ _ = _
    rw [final_lost v o d, Common.via_pure, lazy_pure]; simp
  · rw [mixedHost_dead g y (not_fine_of_won d), PMF.mem_support_pure_iff] at hr; exact hr ▸ d
  · show lazy _ ((final v' o s.1).via _) _ _ = _
    rw [final_won v' o d, Common.via_pure, lazy_pure]; simp
end Ogive.Three.Proof
