import KeyMoves.Bytes.Proof.CoreFlat
import KeyMoves.Bytes.Proof.CoreNamerBase

/-! # Behind the translator the two worlds are those of the table game -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal

section
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
theorem mean_lazy_map {β : Type} (f : α → β) (p : Prog Z V α) (φ : β → ℝ≥0∞) :
    mean (lazy ν (f <$> p) fun _ => none) φ = mean (lazy ν p fun _ => none) fun b => φ (f b) := by
  rw [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]; exact mean_lawWith_map ..
def joined (u : Common.Tab V' × Common.Tab V) : Common.Tab (Two V V') | .inl z => u.2 z | .inr z => u.1 z
/-- Private random oracles beside a lazy table are one lazy table. -/
theorem mean_lazy_aside {μ : (z : Z ⊕ Z') → PMF (Two V V' z)} (h : ∀ z, μ (.inl z) = ν z) (h' : ∀ z, μ (.inr z) = ν' z) (p : Prog (Z ⊕ Z') (Two V V') α)
    (φ : α → ℝ≥0∞) : mean (lazy ν (aside ν' p) fun _ => none) φ = mean (lazy μ p fun _ => none) φ := by
  have := lawWith_abs (h := under (ro ν) (keeps ν')) (h' := ro μ) joined (fun c u => ?_) p (fun _ => none, fun _ => none)
  · rw [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map, aside]
    refine (mean_lawWith_map (ro ν) ..).trans ((mean_lawWith_serve (ro ν) (keeps ν') p _ _ fun r => φ r.1.1).trans ?_)
    rw [show joined (fun _ => none, fun _ => none) = fun _ => none from funext (by rintro (_ | _) <;> rfl)] at this
    exact ((congrArg (mean · fun r => φ r.1) this).symm.trans (mean_map ..)).symm
  rcases c with z | z
  · simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]
    rcases e : u.2 z with _ | v
    · rw [ro_put _ e, ro_put μ (show joined u (.inl z) = none from e), h, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (eq_put (by simp [joined, put]) ?_))
      rintro (y | y) ne <;> simp_all [joined, put]
    · rw [ro_some _ e, ro_some μ (show joined u (.inl z) = some v from e), PMF.pure_map]; rfl
  · rcases e : u.1 z with _ | v
    · simp only [under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp]
      rw [ro_put μ (show joined u (.inr z) = none from e), h']
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (eq_put (by simp [joined]) ?_))
      rintro (y | y) ne <;> simp_all [joined]
    · simp only [under, keeps, e, lawWith_pure, PMF.pure_map]
      rw [ro_some μ (show joined u (.inr z) = some v from e)]
end

variable {T : Sorts} {F : Frame T} (G : Scene F) {C : Picks (On T)} {α η : Type}
theorem outer_keeps (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) (p : Prog (Act (On T) ⊕ Term T) (Outer F) α) (z : η) (t) :
    (p.serve (outer h) z).serve (keeps G.law) t = (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (keeps G.law) t).serve h z := by
  induction p using Prog.induction_do generalizing z t with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, ih]
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, ih]
    rcases x with x | y
    · have : ((h x z).via readPos).serve (keeps G.law) t = (·, t) <$> h x z := by
        rw [serve_via]; simp only [readPos, serve_call, keeps, serve_still, via_self]
      simp only [outer, this, keeps, serve_map, serve_call, bind_map_left]
    · simp only [outer, readTerm, serve_map, serve_call, keeps, bind_map_left]
      split <;> simp only [serve_pure, pure_bind, serve_map, serve_sample, bind_map_left]
/-- The network behind the translator and its desk, as an environment of the table game. -/
def watcher (A : Prog (@Move T) (fun _ => @Answer T) α) : Watcher (On T) α :=
  aside G.law (Prod.fst <$> (Prod.fst <$> A.serve (Tr.move G) {}).serve (desk G) {})
theorem onTable_watch (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) (A : Prog (@Move T) (fun _ => @Answer T) Prop) (z : η) :
    (mean (lazy G.laws (A.serve (onTable G h (Tr.move G)) ({}, {}, z)) fun _ => none) fun r => ind r.1).toReal = chance (watch h z (watcher G A)) (·.1) := by
  have a : Prod.fst <$> A.serve (onTable G h (Tr.move G)) ({}, {}, z) =
      Prod.fst <$> (Prod.fst <$> (Prod.fst <$> A.serve (Tr.move G) {}).serve (desk G) {}).serve (outer h) z := by
    have b := serve_serve_pair (Tr.move G) (inner G h) A {} ({}, z)
    have c := serve_serve_pair (desk G) (outer h) (A.serve (Tr.move G) {}) {} z
    simp only [serve_map, Functor.map_map, c]
    exact (congrArg (fun p => (fun r => r.1.1) <$> p) b).trans (Functor.map_map ..) |>.symm
  rw [chance_eq_mean, ← mean_lazy_map G.laws Prod.fst _ ind, a, mean_lazy_map, ← mean_lazy_aside (fun _ => unif _) G.law (fun _ => rfl) fun _ => rfl, watch, watcher, aside, aside,
    outer_keeps]
  simp only [serve_map, Functor.map_map, mean_lazy_map]
theorem watcher_calls {o : Act (On T) → Bool} {o' : @Move T → Bool} (h : ∀ m v, (Tr.move G m v).Calls (Beg.marks o) (o' m).toNat)
    {A : Prog (@Move T) (fun _ => @Answer T) α} {q : ℕ} (hA : A.Calls o' q) : Law.Calls o (watcher G A) q := by
  have a := (Prog.Calls.serve (o' := Beg.marks o) (h := Tr.move G) (k := 1) (fun m v => by simpa using h m v) hA {}).map (f := Prod.fst)
  have b := (Prog.Calls.serve (o := Beg.marks o) (o' := Sum.elim o fun _ => false) (h := desk G) (k := 1) (fun c e => by
    rw [one_mul]
    rcases c with x | σ | _
    · exact (Prog.Calls.call (R := Outer F) (.inl x)).map
    · cases σ <;> first | exact Prog.Calls.pure .. | exact (Prog.Calls.call_zero (R := Outer F) rfl _).map
    · exact Prog.Calls.pure ..) a {}).map (f := Prod.fst)
  have c := (Prog.Calls.serve (o := Sum.elim o fun _ => false) (o' := o) (h := keeps G.law) (k := 1) (fun c t => by
    rw [one_mul]
    rcases c with x | σ
    · exact (Prog.Calls.call x).map
    · simp only [keeps]; split
      exacts [Prog.Calls.pure .., Prog.Calls.map (Prog.Calls.sample _ _)]) b fun _ => none).map (f := Prod.fst)
  simp only [one_mul] at c
  exact c.law
theorem watch_real (W : Watcher (On T) Prop) :
    chance (watch (hostT G C false) (first T) W) (·.1) = chance (watch (realOpen G.D (G.picks C)) ({}, 0) W) (·.1) := by
  have := serve_abs (fun z : Held T => (z.1.1, z.2)) (h := hostT G C false) (h' := realOpen G.D (G.picks C)) (fun x z => by
    simp only [hostT, realOpen, showing, keyed, real, host, midT, Bool.false_eq_true, if_false, OptionT.run_map, Functor.map_map]
    congr 1; funext o; cases o <;> rfl) W (first T)
  rw [chance_eq_mean, chance_eq_mean, watch, watch, ← show _ = W.serve (realOpen G.D (G.picks C)) ({}, 0) from this, mean_lazy_map]

theorem table_hop (hO : RealizesOpen) {e₁ e₂ e₃ : ℝ} (hR : ∀ π, (F.rings π).Ok e₁ e₂ e₃) (hC : PicksOk F G.P C)
    {A : Prog (@Move T) (fun _ => @Answer T) Prop} {q₁ q₂ q₃ : ℕ} (h₁ : A.Calls (Move.marks Act.opensCoin) q₁) (h₂ : A.Calls Move.weighs q₂)
    (h₃ : A.Calls (Move.marks Act.tests) q₃) : mean (lazy G.laws (tableRun G C false A) fun _ => none) (fun r => ind r.1) ≤
      mean (lazy G.laws (tableRun G C true A) fun _ => none) (fun r => ind r.1) + .ofReal (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃) := by
  have h := hO _ G.D (G.picks C) e₁ e₂ e₃ q₁ q₂ q₃ (watcher G A) (G.design_ok hR) (G.picks_ok hC) (watcher_calls G (move_coin G) h₁)
    (watcher_calls G (move_weighs G) h₂) (watcher_calls G (move_tests G) h₃)
  have pos := (abs_nonneg _).trans h
  replace h := (abs_le.1 h).2
  rw [← watch_real, show idealOpen G.D (G.picks C) = hostT G C true from rfl, ← onTable_watch, ← onTable_watch] at h
  rw [← ENNReal.ofReal_toReal (mean_ind_ne_top (lazy G.laws (tableRun G C false A) _) _), ← ENNReal.ofReal_toReal (mean_ind_ne_top (lazy G.laws (tableRun G C true A) _) _),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg pos]
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 h)

end KeyMoves.Bytes
