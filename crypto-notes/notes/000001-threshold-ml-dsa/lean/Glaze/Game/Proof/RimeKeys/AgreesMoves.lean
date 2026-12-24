import Glaze.Game.Proof.RimeKeys.AgreesSteps
/-! # Calls in order: each move keeps the invariant -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant.Order (upd_some)
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ} {X : Fin R → Made Γ.ρ}
  {m : Mach Γ R} {w : Logs Γ test} {st : Views Γ} {i : Party Γ.ρ} {run : ℕ} {r : Run Γ.ρ}
attribute [local irreducible] Does

theorem starts {c a} (h : (model₇ Γ (fun _ => test) True runs n.Qa n.Qs Qr).allows w i run (.inl (.keygen c a))) :
    w.events.countP (isStart i) < runs i := by
  refine lt_of_eq_of_lt (congrArg (List.countP · _) (funext fun e => ?_)) h
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
theorem spares_session (m : Mach Γ R) (x y o l run' v) : Spares (j := j) m (m.after (.act i run (.session x y)) o) l run' v := by
  cases o <;> exact ⟨fun _ => id, fun _ => id, fun _ => id, id, rfl, fun _ _ => rfl⟩
section
variable (eff : Effects test C j n Qr runs X) (hR : runs j ≤ R) (hj : j ∉ C) (ok : Ok j m) (h : Good C j runs w st m) (hi : i ∉ C)
include eff hR ok h hi
theorem advancing (hr : st i run = some r) (es) :
    Does test C j n Qr runs X i run (advance True i r es) m (Done C j runs w st i run (.inr (.next es))) := by
  have hx : Apart w i run (.inr (.next es)) := fun _ _ _ => rfl
  have stop : Does test C j n Qr runs X i run (pure (.quiet, none)) m (Done C j runs w st i run (.inr (.next es))) := Does.pure (ends ok h hx)
  unfold advance
  refine Does.ite (fun _ => stop) fun pass => ?_
  have own := not_not.1 pass
  by_cases ne : r.trail = []
  · rw [ne]; exact opening eff hR ok h hi hx hr ne own
  have a : At C j runs m w st i run (.inr (.next es)) r (r.trail ++ [es]) := ⟨ok, h, hi, hx, hr, ne, es, rfl, own⟩
  have last := step_last r.trail es
  have pos := List.length_pos_iff.2 ne
  have len : (r.trail ++ [es]).length = r.trail.length + 1 := by simp
  generalize r.trail ++ [es] = t at a last len ⊢
  rw [← len] at last
  split
  · omega
  · obtain rfl : t.step 2 = es := by rwa [show t.length = 2 by omega] at last
    exact a.second eff (by omega)
  · exact a.third eff (by omega)
  · obtain rfl : t.step 4 = es := by rwa [show t.length = 4 by omega] at last
    exact a.fourth eff trivial (by omega)
  · exact stop
include hj
theorem controlling (x) (allows : (model₇ Γ (fun _ => test) True runs n.Qa n.Qs Qr).allows w i run x) (fresh : x.isLeft → ∀ t, ¬ w.Started i run t) :
    Does test C j n Qr runs X i run (control₇ True i x (st i run)) m (Done C j runs w st i run x) := by
  have keep : update st i (update (st i) run (st i run)) = st := by simp
  have quiet (x) (hx : Apart w i run x) : Does test C j n Qr runs X i run (pure (.quiet, st i run)) m (Done C j runs w st i run x) :=
    Does.pure fun ns => ⟨ok, keep.symm ▸ h.of_base (h.toBase.note i run x _ ns (hx _ _)) (Spares.refl m)⟩
  rcases x with (⟨c, a⟩ | _ | q | _ | x) | (es | ⟨x, y⟩)
  · have free : m.sent (i, run) = none := by_contra fun c => let ⟨t, s⟩ := h.started i run c; fresh rfl t s
    have cap := (h.tosses i).trans_lt (starts allows)
    have no (v) (o : m.owner (v, i) = some run) : False := absurd (h.owner _ _ _ o).1 (by simp [free])
    refine Does.bind (Does.op eff ok ⟨⟨hi, cap, free⟩, fun _ _ _ _ _ e => by cases e⟩) ?_
    rintro d _ ⟨ok₁, m₁, f, rfl⟩
    refine Does.pure fun ns => ⟨ok₁, ?_⟩
    have g₀ := h.toBase.reset (fun v _ _ _ => no v) (m.piece (i, run)) 0
    rw [update_eq_self] at g₀
    have g := (g₀.frame f).note i run (.inl (.keygen c a)) (.entry { digest := d }) ns fun _ => rfl
    obtain ⟨-, _, _, _, _, -, rfl⟩ := f
    have g₁ := g.toss free (by simpa [Log.add, isStart] using Nat.lt_succ_of_le (h.tosses i)) cap ⟨_, _, _, List.mem_cons_self⟩ d
    refine h.next (g₁.move _ fun v o => (no v o).elim)
      (fun _ _ ne _ _ => ⟨fun _ => upd_some free, fun _ => id, fun _ => id, id, update_of_ne ne .., fun _ _ => rfl⟩) ?_
    rintro _ ⟨⟩; exact ⟨fun _ => update_self .., nofun, nofun, nofun⟩
  · exact quiet _ fun _ _ _ => rfl
  · refine Does.map (Does.mono (Does.op eff ok ?_) ?_)
    · refine ⟨⟨hi, fun _ => ⟨trivial, fun _ => ⟨fun t s => ?_, rfl⟩⟩⟩, fun _ _ _ _ _ e => by cases e⟩
      obtain ⟨_, -, -, s⟩ := h.approved _ _ _ _ s; exact fresh rfl _ s
    rintro o _ ⟨ok', m₁, f, rfl⟩ ns
    exact ⟨ok', keep.symm ▸ (h.frame f.1).of_base ((h.toBase.frame f.1).approve q o ns) (spares_session _ _ _ _)⟩
  · exact quiet _ fun _ _ _ => rfl
  · have hx : Apart w i run (.inl (.other x)) := fun _ _ _ => rfl
    refine (Does.checks eff hi ok _root_.id _).bind ?_
    rintro c _ ⟨rfl, hc⟩
    refine Does.ite (fun all => ?_) fun _ => quiet _ hx
    replace all (l) := (hc l).1 (all l)
    refine Does.bind (Does.op eff ok ⟨⟨hi, all, h.ids i hi x (all i), h.ids j hj x (all j)⟩, fun _ _ _ _ _ e => by cases e⟩) ?_
    rintro a _ ⟨ok', m₁, f, rfl⟩
    have g := h.frame f.1
    exact Does.pure fun ns => ⟨ok', keep.symm ▸ g.of_base (g.toBase.logged i run _ _ ns m₁.logs m₁.holder _ (fun x' => (hx _ _ x').trans (g.logs x'))
      fun _ _ _ _ _ _ => .inl) fun _ _ _ => ⟨fun _ => id, fun _ => id, fun _ => id, id, rfl, fun _ _ => rfl⟩⟩
  · rcases hr : st i run with _ | r
    exacts [Does.pure (ends ok h fun _ _ _ => rfl), advancing eff hR ok h hi hr es]
  · refine Does.map (Does.mono (Does.op eff ok ?_) ?_)
    · exact ⟨⟨hi, fun _ => ⟨h.allows allows, nofun⟩⟩, fun _ _ _ _ _ e => by cases e⟩
    rintro o _ ⟨ok', m₁, f, rfl⟩ ns
    exact ⟨ok', keep.symm ▸ (h.frame f.1).of_base ((h.toBase.frame f.1).message x y o ns) (spares_session _ _ _ _)⟩
end

theorem keeps (eff : Effects test C j n Qr runs X) (hR : runs j ≤ R) (hj : j ∉ C) : Keeps test C j n Qr runs X := by
  rintro x ⟨w, st⟩ m ⟨ok, h⟩
  rcases x with (z | z) | ⟨l, run, x⟩ | l | ⟨c, x⟩
  · exact Runs.map ((Runs.call eff (y := .hash z) ok ⟨trivial, nofun⟩).mono fun _ _ e => ⟨e.1, h.frame e.2.1⟩)
  · exact Runs.map ((Runs.call eff (y := .ora z) ok ⟨trivial, nofun⟩).mono fun _ _ e => ⟨e.1, h.frame e.2.1⟩)
  · simp only [ruling]; split
    · next a =>
      have := controlling eff hR hj ok h a.1 x a.2.1 a.2.2
      unfold Does at this
      exact this.bind fun _ _ d => Runs.pure (d _)
    · exact Runs.pure ⟨ok, h⟩
  · exact Runs.pure ⟨ok, h⟩
  · simp only [ruling]; split
    · next a =>
      refine Runs.map ((Runs.call eff (y := .ask c x) ok ⟨⟨a, ?_⟩, nofun⟩).mono fun _ _ e => ⟨e.1, ?_⟩)
      · cases x <;> first | trivial | exact fun c => h.ids j hj _ (c j)
      · rcases c with _ | l
        · exact h.frame e.2.1
        · cases x <;> first
            | exact h.frame e.2.1
            | exact e.2 ▸ h.of_base (h.toBase.sign _ (fun c => (hj (c ▸ a l rfl)).elim) fun c => (c (a l rfl)).elim)
                fun _ _ _ => ⟨fun _ => id, fun _ => id, fun _ => id, id, rfl, fun _ _ => rfl⟩
    · exact Runs.pure ⟨ok, h⟩

end Glaze.Game.RimeKeys.Plant.Order
