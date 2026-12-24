import ExactSeeds.SlotRuns.Proof.BoxHopSide
/-! The first hop, from the bound on the host of pads. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup
open scoped ENNReal
namespace Hop

section Aside
variable {Q Z α σ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α)
theorem fixed_via (g : (x : Q) → R x) (p : Prog Q R α) :
    fixed g p = fixed (Z := Empty) (V := fun _ => Unit) (fun _ => ()) (p.via fun x => pure (g x)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
/-- A private oracle above a host is an oracle beside it. -/
theorem mean_aside (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (aside ν p) s) φ = mean (lawWith (beside h (ro ν)) p (s, fun _ => none)) fun r => φ (r.1, r.2.1) := by
  have e := lawWith_abs (h := under h (keeps ν)) (h' := beside h (ro ν)) Prod.swap (fun x u => ?_) p (fun _ => none, s)
  · rw [aside, mean_lawWith_map, mean_lawWith_serve, show ((s, fun _ => none) : σ × Tab V) = Prod.swap (fun _ => none, s) from rfl,
      ← e, mean_map]
    rfl
  obtain ⟨T, s⟩ := u
  rcases x with x | z
  · simp only [under, keeps, beside, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · rcases e : T z with _ | v
    · simp only [under, keeps, beside, e, Prod.swap, ro_none ν e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · simp only [under, keeps, beside, e, Prod.swap, ro_some ν e, lawWith_pure, PMF.pure_map]
theorem calls_aside {o : Q → Bool} {n : ℕ} (h : p.Calls (Sum.elim o fun _ => false) n) : (aside ν p).Calls o n := by
  refine .map (((h.serve (k := 1) fun x T => ?_) _).mono (by omega))
  rcases x with x | z
  · exact .map ((Prog.Calls.call x).mono (by simp))
  · simp only [keeps]; split
    · trivial
    · exact .map (.sample _ _)
end Aside

variable (X : Setup) (μ w : X.G.Streams) {α : Type} (B : X.Caller α)
/-- The program with the parties over the host of pads, and with `H'` answered. -/
def padded : Prog (BoxCall X.G) BoxCall.Ans (Ends α) :=
  aside X.G.uniform ((fun y => (y.1, y.2.2.signed, y.2.2.given)) <$> B.serve (X.leftFront μ) X.leftStart.1)

theorem padded_calls {o : BoxCall X.G → Bool} {c : X.In → Bool} {n a b : ℕ} (h : B.Calls c n) (e : ∀ y, cost a b y ≤ (c y).toNat)
    (send : ∀ g j f d, o (.send g j f d) = false) (mac : ∀ g j s, o (.mac g j s) = false)
    (test : ∀ g j f d y, (o (.test g j f d y)).toNat ≤ a) (admit : ∀ g j s y, (o (.admit g j s y)).toNat ≤ b) :
    (padded X μ B).Calls o n := by
  refine calls_aside _ _ (.map (((h.serve (k := 1) fun y s => ?_) _).mono (by omega)))
  have box (x) : (X.box x).Calls (Sum.elim o fun _ => false) (o x).toNat := Prog.Calls.call (R := Left.Ans X) (Sum.inl x)
  refine (calls_front (a := a) (b := b) (side := X.boxed μ) (hash := fun y => pure (X.H y)) (·.elim) (fun z => .call_zero rfl _)
    (fun _ => trivial) (fun _ _ => quiet_memory ..) (fun _ _ _ _ => .map ((box _).mono (by simp [mac])))
    (fun _ _ _ _ _ => .map ((box _).mono (by simp [send]))) (fun _ _ _ _ _ => .map ((box _).mono (admit ..)))
    (fun _ _ _ _ _ => .map ((box _).mono (test ..))) y s).mono ?_
  simpa using e y

theorem padded_ideal (F : Ends α → ℝ≥0∞) :
    mean (lawWith (boxIdeal X.C) (padded X μ B) .start) (fun r => if r.2.foul then 1 else F r.1) =
      mean (lawWith (X.mid μ) B X.leftStart) fun r => if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.signed, r.2.1.2.given) := by
  rw [padded, mean_aside, mean_lawWith_map, mean_lawWith_serve]; rfl

theorem padded_real (up) : fixed (boxReal X.C w) (padded X μ B) = Env.closed.law (aside X.G.uniform
    ((fun y => (y.1, y.2.2.signed, y.2.2.given)) <$> B.serve (front (Q₀ := Empty) (R₀ := fun _ => Unit) up
      (fun z => call (R := Two (fun _ : Empty => Unit) Hash.Ans) (Sum.inr z)) (fun y => pure (X.H y)) X.pk
      (parties X.ρ X.C X.cap (fun y => pure (X.H y)) X.a X.s (tab μ w))) X.leftStart.1)) := by
  obtain rfl : up = (·.elim) := funext fun y => y.elim
  rw [← serve_congr (I := fun s => Honest X.C s.1) (front_congr (refuses X μ w) (agree X μ w)) (fun x s => front_honest (refuses X μ w) x s) B
    fun _ _ => rfl, fixed_via, Env.closed, Env.law_fixed]
  congr 1
  have e (x s) : front (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (fun z => call (R := Two (fun _ : Empty => Unit) Hash.Ans) (Sum.inr z))
      (fun y => pure (X.H y)) X.pk (sideVia (table X w) (X.boxed μ)) x s = (X.leftFront μ x s).via (table X w) := by
    rw [leftFront, via_front]
    congr 1
    exact funext fun y => y.elim
  rw [funext₂ e, ← via_serve, ← via_map, padded, aside, aside, via_map, via_serve, serve_via]
  congr 2; funext x T
  rcases x with x | z
  · rfl
  · simp only [table, serve_call, keeps]; split <;> rfl
end Hop

theorem hopBox_of (h : BoxLe) : HopBox := fun X E α B n hn F hF => by
  have real : mean ((World.plain X.H E).env.law (X.G.onShares X.ρ _ X.C X.cap X.a X.s B)) F =
      mean (unif X.G.Streams) fun μ => mean (unif X.G.Streams) fun w => mean (fixed (boxReal X.C w) (Hop.padded X μ B)) F := by
    rw [onShares, Env.law_sample_seq, mean_bind, Hop.mean_tab]
    refine congrArg _ (funext fun μ => congrArg _ (funext fun w => ?_))
    exact congrArg (mean · F) (Hop.padded_real X μ w B _).symm
  rw [real, add_assoc, ← mean_add_const]
  refine mean_mono _ fun μ _ => ?_
  rw [← add_assoc]
  refine (h X.Γ X.G X.C X.k ((card_le_card X.fits.corrupt).trans X.G.plus.2.le) X.fits.engine.cut X.fits.size.2 _ _ n.tests
    n.approvals ?_ ?_ F hF).trans_eq (by rw [Hop.padded_ideal X μ B F])
  · refine Hop.padded_calls X μ B (a := 1) (b := 0) hn.2.2.2.1 (fun y => ?_) (by simp) (by simp) (by simp) (by simp)
    unfold Hop.cost; split <;> simp
  · refine Hop.padded_calls X μ B (a := 0) (b := 1) hn.2.2.2.2 (fun y => ?_) (by simp) (by simp) (by simp) (by simp)
    unfold Hop.cost; split <;> simp
end ExactSeeds.SlotRuns.Proof
