import Graupel.Adaptive.Quantum.Proof.Strong.Plan
/-! # For any verdict: values wait for the opening, and each coin is claimed when it is due -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Falls.Wide.Wait Graupel.Proof
open Graupel.Falls.Wide.Steady (Cache)
open Graupel.Falls.Wide.Steady.Claims
open scoped ENNReal
namespace WaitHop
variable {E : Evaluator} {α : Type} (g g' : (z : Table') → z.Ans) (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
theorem from_state {κ m a t b s} (k : Tied g (Steady.setting F n N κ) κ m a t b s) (v : Cache) (p) :
    let L := (boxL g).under (committed F n N fin) (gLeft g g'); let L' := (boxS g).under (tossing F n N fin) (gRight g g')
    val L.host L.fin p ((κ, m, a, v), t) ≤ val L'.host L'.fin p ((κ, m, b, v), s) := by
  intro L L'
  let d (o κ m) := fixed (fun z => g (.top z)) (fin (Steady.setting F n N κ) κ m o)
  have finL (o κ m a v t) : L.fin o ((κ, m, a, v), t) = avg (d o κ m) fun b =>
      PMF.pure ((b && decide (¬ m.bad ∧ ¬ m.book.bad ∧ True)) && !t.1.clash) true := by
    refine (val_map' (Draws.via (fun z => givesL g g' (.top z)) _) _ (boxL g).fin t).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  have finR (o κ m b v s) : L'.fin o ((κ, m, b, v), s) = avg (d o κ m) fun c =>
      PMF.pure ((c && decide (¬ m.bad ∧ ¬ m.book.bad ∧ ¬ b.seals.clash ∧ ¬ b.pads.bad)) && decide (¬ s.bad)) true := by
    refine (val_map' (Draws.via (fun z => givesS g g' (.top z)) _) _ (boxS g).fin s).trans (congrArg (avg _) (funext fun b => ?_))
    show PMF.pure _ true = _; congr!
  refine le_of_eq_of_le (Eq.symm (avg_pure ((), (κ, m, a, v), t) fun y : Unit × L.σ => val L.host L.fin p y.2))
    ((worth_le ⟨L.σ, .pure ((), (κ, m, a, v), t), L.host, L.fin⟩ ⟨L'.σ, .pure ((), (κ, m, b, v), s), L'.host, L'.fin⟩
    (fun u u' => u.1.1 = u'.1.1 ∧ u.1.2.1 = u'.1.2.1 ∧ u.1.2.2.2 = u'.1.2.2.2 ∧
      Tied g (Steady.setting F n N u.1.1) u.1.1 u.1.2.1 u.1.2.2.1 u.2 u'.1.2.2.1 u'.2) (fun u => Dead u.1.2.1 u.2) ?_ ?_
      (.pure (.inr ⟨rfl, rfl, rfl, rfl, k⟩)) ?_ ?_ fun _ => p).trans_eq (avg_pure ..))
  · rintro x ⟨⟨κ, m, a⟩, t⟩ d _ h
    obtain ⟨u, h', rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact Wide.Steady.Claims.dead_stays (g := g) (g' := g') (P := Steady.setting F n N κ) (p := (Wide.Steady.committed F n N true).host x (κ, m, a))
      (mem := (·.2.2.1)) d (leaves_bind (step_leaves (P := Steady.setting F n N κ) (sealing _ κ) extraL x a)
        (f := fun r => pure (r.1, κ, r.2)) fun _ => id) u h'
  · rintro o ⟨⟨κ, m, a, v⟩, t⟩ d
    refine (finL ..).trans (le_antisymm ((avg_le_avg fun b _ => pure_le (b' := false) ?_).trans ((avg_const ..).trans_le (by simp))) zero_le)
    rcases d with d | d | d <;> simp_all
  · rintro x ⟨⟨κ, m, a, v⟩, t⟩ ⟨⟨_, _, b, _⟩, s⟩ ⟨rfl, rfl, rfl, k⟩ d
    refine Sim.congr (q := _) (q' := _) ?_ (congrArg (PMF.map _) (lawWith_map ..)) (congrArg (PMF.map _) (lawWith_map ..))
    exact .map (.map ((step_sim k d x v).mono fun _ _ h => h.imp id fun h => ⟨h.1, rfl, h.2⟩))
  · rintro o ⟨⟨κ, m, a, v⟩, t⟩ ⟨⟨_, _, b, _⟩, s⟩ ⟨rfl, rfl, rfl, k⟩ d
    refine (finL ..).trans_le (le_of_le_of_eq (avg_le_avg fun c _ => pure_le fun h => ?_) (finR ..).symm)
    have := k.fine; have e : b.seals = t.1 := k.rel.seals; have e' : b.pads = m.book := k.rel.pads
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', e, e'] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by simp [h.2], h.1.2.2.1⟩, by simpa using this⟩
theorem worth (hn : 1 ≤ n) (B) : ((boxL g).under (committed F n N fin) (gLeft g g')).worth B ≤
    ((boxS g).under (tossing F n N fin) (gRight g g')).worth B := by
  have first : Sim (fun u u' => ∃ κ m a t b s v, u = (u'.1, (κ, m, a, v), t) ∧ u'.2 = ((κ, m, b, v), s) ∧ Tied g (Steady.setting F n N κ) κ m a t b s)
      ((boxL g).under (committed F n N fin) (gLeft g g')).first ((boxS g).under (tossing F n N fin) (gRight g g')).first := by
    refine Sim.congr (q := _) (q' := _) ?_ ((PMF.pure_bind ..).trans (congrArg _ ((lawWith_map ..).trans
      (congrArg _ ((d_start (givesL g g')).seq _ _))))) ((PMF.pure_bind ..).trans (congrArg _ ((lawWith_map ..).trans
      (congrArg _ ((d_start (givesS g g')).seq _ _)))))
    refine .map (.map (.draw _ fun κ _ => ?_))
    exact Sim.draw _ fun a _ => .pure ⟨_, _, _, _, _, _, _, rfl, rfl, ⟨rfl, rfl, rfl, good_start hn, sealing_start,
      ⟨nofun, nofun, nofun, nofun, zero_le⟩, nofun, fun _ _ => rfl⟩, rfl, by simp, fun _ ⟨_, l, _⟩ => nomatch l⟩
  refine first _ _ ?_
  rintro _ ⟨i, _⟩ ⟨κ, m, a, t, b, s, v, rfl, rfl, k⟩
  exact from_state g g' F n N fin k v (B i)
def leftPart : Up.Part ((committed F n N fin).comp (Commit.last _)) Wait.law :=
  let W := Wait.leftPart F n N true; { e := W.e, m := W.m, inj := W.inj, law := W.law }
def rightPart : Up.Part ((tossing F n N fin).comp (Toss.Steady.real Wide.coins)) Wait.law :=
  let W := Wait.rightPart F n N true; { e := W.e, m := W.m, inj := W.inj, law := W.law }
end WaitHop
theorem waits : Waits := fun E F n N α fin B hn _ _ _ => by
  have : ∀ z : Table' ⊕ Table', Countable (Two Table'.Ans Table'.Ans z) := fun | .inl z | .inr z => table_countable z
  beta_reduce
  rw [← chance_comp, ← chance_comp]
  refine Up.compare' (WaitHop.leftPart F n N fin) (WaitHop.rightPart F n N fin) B B fun G => ?_
  convert WaitHop.worth (fun z => G (.inl z)) (fun z => G (.inr z)) F n N fin hn B using 2
  · refine (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) ((Up.fix_on ..).trans ?_) (funext fun z => by cases z <;> rfl))
    exact congrArg (Up.Fix.on · _ _ _) (funext fun z => by cases z <;> rfl)
  · exact (Up.fix_comp ..).trans (congrArg₂ (Up.Fix.under · _ ·) (Up.fix_on ..) (funext fun z => by cases z <;> rfl))
end Graupel.Adaptive.Strong
