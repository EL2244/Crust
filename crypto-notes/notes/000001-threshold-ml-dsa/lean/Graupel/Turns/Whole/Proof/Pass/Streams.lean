import Graupel.Proof.Release.Clear
import Graupel.Turns.Whole.Proof.Pass.Costs
import Graupel.Turns.Whole.Streams
/-! # Graupel with tokens, the count at a pass: the step to a PRF on streams -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (serve_kept map_twice map_then then_map pure_then lazy_of_fixed)
open Graupel.Out (serve_onto)
open Crew (Logs Logs.bind Logs.map logs_serve)
open Whole.OnStreams Rooted
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) (A : Adversary F Z (Forgery types))

theorem unlisted (x) (g : Conf F Z × Whole.Seen E) : (fun r => (r.1, r.2.1, ())) <$> listed F Z C ora Rooted.hidden x g =
    (Whole.toPairPrf F Z C (barred F Z (α := Unit))).host x (g.1, ()) := by
  obtain ⟨g, l⟩ := g
  dsimp only [Whole.toPairPrf, playing]
  rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
  · refine (map_twice ..).trans ((map_twice ..).trans (Eq.symm ?_))
    exact map_twice ..
  · rw [listed, hosting_step, hosting_step]
    split_ifs
    · cases input Z (g.state i : State E).secrets x
      · rfl
      simp only [Option.elim]
      erw [← serve_kept (h := fun x u => (·, u) <$> routed F C ora Rooted.hidden (approving F Rooted.hidden) _ x) fun _ => rfl,
        ← serve_onto (H := listing F C ora Rooted.hidden (g.state i : State E).secrets) (fun _ => ()) ?_ _ l]
      · refine (map_twice ..).trans (Eq.symm ?_)
        exact map_twice ..
      exact fun _ _ => map_twice ..
    · rfl
  · rfl
  · exact x.elim
theorem same : Prod.fst <$> (toPairListed F Z C).run A () = (toPairPrf F Z C).run A () := by
  refine (aside_map ..).trans (congrArg _ ((then_map ..).trans ((map_then ..).trans ((map_then ..).trans
    (Eq.trans (congrArg _ (funext fun y => ?_)) ((map_then ..).trans (map_then ..)).symm)))))
  refine Eq.trans ?_ (congrArg (· >>= _) (serve_onto (H := (toPairListed F Z C).host) (h := (toPairPrf F Z C).host)
    (fun s => ((s.1.1, ()), s.2)) (fun x s => ?_) (A y.1) ((y.2, []), [])))
  · refine (then_map ..).trans (Eq.symm ((map_then ..).trans (congrArg _ (funext fun r => Eq.symm ?_))))
    exact map_twice ..
  · exact (map_twice ..).trans (Eq.symm ((congrArg _ (unlisted F Z C x s.1).symm).trans (map_twice ..)))
theorem sizes : Leaves (fun y => SameSize y.2 ∨ Collides F y.1.2) (withCalls ((toPairListed F Z C).run A ())) := by
  have free {β : Type} (p : Prog Oracle Oracle.Ans β) : Only (·.isRight) (p.via ora) := (only_true p).via fun _ _ => only_call rfl
  refine leaves_logs (P := fun (y : Bool × Whole.Seen E) n => SameSize n ∨ Collides F y.2) (Logs.map (logs_keeps
    (P := fun (y : Bool × Whole.Seen E) m => Fitted F Z y.2 m) (m := []) ?_ _ [] (by simp)) ?_)
  · have first : Only (·.isRight) (opening F Z C fun z => ora (.inl z)) := Only.map ((only_true _).via fun _ _ => only_call rfl)
    refine Logs.bind (Logs.map (P' := fun (y : Given E × (Conf F Z × Whole.Seen E) × List Entry) m =>
      (∀ i, Held F y.2.1.2 (y.2.1.1.state i)) ∧ Fitted F Z y.2.1.2 m) (Logs.map (P' := fun (y : Given E × Conf F Z × Whole.Seen E) m =>
      (∀ i, Held F y.2.2 (y.2.1.state i)) ∧ Fitted F Z y.2.2 m)
      (((show Fitted F Z [] [] from fun _ u => by cases u).free first).leaves (leaves_opening F Z C _)) ?_) fun _ _ u => u)
      fun y m u => (logs_serve (I := fun (g : (Conf F Z × Whole.Seen E) × List Entry) m =>
        (∀ i, Held F g.1.2 (g.1.1.state i)) ∧ Fitted F Z g.1.2 m) (fun x g m h => (logs_listed x g.1 m h).map fun _ _ v => v) _ _ m u).bind
        fun r _ v => (v.2.free (free _)).map fun _ _ w => w
    rintro y m ⟨fit, ⟨-, share, s1, K, e⟩, -⟩
    exact ⟨fun i => by rw [e]; exact ⟨fun _ => trivial, fun _ => trivial⟩, fit⟩
  · rintro y n ⟨m, fit, sub⟩
    refine or_iff_not_imp_right.2 fun none k => ?_
    have apart : Apart F y.1.2 := fun a ha b hb e => by_contra fun ne => none ⟨a, ha, b, hb, ne, e⟩
    refine ⟨fun i s T T' x u u' => ?_, fun i j g g' x u u' => ?_⟩
    all_goals
      obtain ⟨t, a, rfl⟩ := fit _ (sub _ u)
      obtain ⟨t', a', rfl⟩ := fit _ (sub _ u')
      rw [a.unique apart a']
theorem ideal_lazy (D : Prog PairCall PairCall.Ans Bool) :
    (pairPrf F false).chance (fun _ => D) = (lazy PairCall.dist D (fun _ => none) true).toReal := by
  rw [pairPrf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure]
/-- A value that the last step copies from the state is read before that step. -/
theorem fixed_copied {I Q α I' Q' γ : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' (Bool × γ)) (B : I → Prog Q R α)
    (i : I') (c : L.σ → γ) (f : γ → Bool) (h : ∀ a s, Leaves (·.2 = c s) (L.last a s)) (g) :
    fixed g ((fun y => f y.2) <$> L.run B i) true = avg (fixed g (early L B i)) fun r => indB (f (c r.1.2)) := by
  rw [run_early, map_twice, then_map, fixed_bind, bind_true]
  refine congrArg _ (funext fun r => ?_)
  rw [fixed_map, map_true, ← avg_const (fixed g ((L.last r.1.1 r.1.2).serve (keeps L.ν) r.2)) (indB _)]
  have k := mem_fixed (Release.serve_leaves (keeps L.ν) (h r.1.1 r.1.2) r.2) g
  exact le_antisymm (avg_le_avg fun y m => by rw [k y m]) (avg_le_avg fun y m => by rw [k y m])
theorem collides : (lazy PairCall.dist ((fun y => decide (Collides F y.2)) <$> (toPairListed F Z C).run A ()) (fun _ => none) true).toReal ≤
    advCollision F Z C A := by
  refine le_trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_))
    ((ideal_lazy F _).symm.trans_le (Rooted.collides F Z C (barred F Z) A))
  refine (fixed_copied (toPairListed F Z C) A () (·.1.2) (fun l => decide (Collides F l)) (fun _ _ => leaves_map _ fun _ => rfl) g).trans_le
    (le_of_le_of_eq ?_ (fixed_copied (Whole.toPairListed F Z C (barred F Z)) A () (·.2) (fun l => decide (Collides F l))
      (fun _ _ => leaves_map _ fun _ => rfl) g).symm)
  have e : early (Whole.toPairListed F Z C (barred F Z (α := Forgery types))) A () =
      (fun r => ((r.1.1, r.1.2.1), r.2)) <$> early (toPairListed F Z C) A () :=
    early_recorded (Whole.toPairListed F Z C (barred F Z (α := Unit))) ..
  refine Eq.ge ((congrArg (fun p => avg (fixed g p) fun r => indB (decide (Collides F r.1.2.2))) e).trans ?_)
  erw [fixed_map, avg_map]; rfl
/-- Against streams on inputs without T and g, the ideal chance moves by the term on collisions and 2 n δ at most. -/
theorem moved_by (V : PairCall → Type) (ν₀ : (z : PairCall) → PMF (V z)) (read : (c : PairCall) → V (strip c) → c.Ans) {δ : ℝ} {n : ℕ}
    (hν : ∀ c, Close ((ν₀ (strip c)).map (read c)) (PairCall.dist c) δ) (asks : Asks ((toPairPrf F Z C).run A ()) n) (b : Bool) :
    let D := (toPairPrf F Z C).run A ()
    (lazy PairCall.dist D (fun _ => none) b).toReal ≤
      (lazy ν₀ (D.via fun c => read c <$> call (strip c)) (fun _ => none) b).toReal + advCollision F Z C A + 2 * n * δ := by
  intro D
  have pos : 0 ≤ δ := (abs_nonneg _).trans (hν ((0, 0), .inr (.approvalKey ⟨0, 0, 0, 0⟩)) fun _ => PMF.pure true)
  have o := only_pairs (no_old (C := C) (barred F Z) A)
  have one := lazy_close (fun c => Close.symm (hν c)) D n (fun _ => none) b asks
  rw [← same] at o asks
  have h := until_bad strip read _ ν₀ (fun _ => rfl) (fun y : Bool × List (Hashed E) => Collides F y.2) Prod.fst _ [] (fun _ => none)
    (fun _ => none) (leaves_only _ (only_unmap _ _ o) (S := fun y => SameSize y.2 ∨ Collides F y.1.2)
      (fun y u s t => s.resolve_left fun s => apart _ u s t) [] (by simp) (sizes F Z C A)) (by simp) (fun _ _ => rfl) (fun _ _ => rfl) b
  have two := lazy_close hν ((fun y => decide (Collides F y.2)) <$> (toPairListed F Z C).run A ()) n (fun _ => none) true
    (Law.calls_map.2 (Law.calls_map.1 asks))
  rw [same] at h
  have fin (p : PMF Bool) (b) := PMF.apply_ne_top p b
  have top : (n : ENNReal) * .ofReal δ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have all := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨fin _ _, ENNReal.add_ne_top.2 ⟨fin _ _, top⟩⟩, top⟩)
    (one.trans (add_le_add (h.trans (add_le_add le_rfl two)) le_rfl))
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨fin _ _, ENNReal.add_ne_top.2 ⟨fin _ _, top⟩⟩) top,
    ENNReal.toReal_add (fin _ _) (ENNReal.add_ne_top.2 ⟨fin _ _, top⟩), ENNReal.toReal_add (fin _ _) top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal pos, ENNReal.toReal_natCast] at all
  have := collides F Z C A
  linarith
theorem oneSize : OneSize := fun _ F Z C A => ⟨same F Z C A, sizes F Z C A, (ideal_lazy F _).trans_le (collides F Z C A)⟩
theorem onStreams : OnStreams := fun E F Z C A M V ν G read δ caps same hν => by
  have asks := asks_pairs F Z C (A := A) caps
  refine ⟨?_, asks_read read _ _ asks, only_stripped read _⟩
  have t := moved_by F Z C A V ν read hν asks true
  have f := moved_by F Z C A V ν read hν asks false
  dsimp only at t f
  rw [both_sides, both_sides] at f
  generalize (toPairPrf F Z C).run A () = D at t f ⊢
  have real : (pairPrf F true).chance (fun _ => D) = (streamPrf ν G true).chance fun _ => D.via fun c => read c <$> call (strip c) := by
    rw [pairPrf, streamPrf, chance_on, chance_on, Hop.play, Hop.play]
    simp only [serve_read F G read same]
  have ideal : (streamPrf ν G false).chance (fun _ => D.via fun c => read c <$> call (strip c)) =
      (lazy ν (D.via fun c => read c <$> call (strip c)) (fun _ => none) true).toReal := by
    rw [streamPrf, chance_on, Hop.play, pure_then, serve_kept (r := call) fun _ => rfl, via_self, map_then, bind_pure]
  unfold advantage
  rw [ideal_lazy, real, ideal, add_assoc]
  refine (abs_sub_le _ (lazy ν (D.via fun c => read c <$> call (strip c)) (fun _ => none) true).toReal _).trans (add_le_add le_rfl ?_)
  push_cast at t f
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end Graupel.Turns.Whole.Pass
