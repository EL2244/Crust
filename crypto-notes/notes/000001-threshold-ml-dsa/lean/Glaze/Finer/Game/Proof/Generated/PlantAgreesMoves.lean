import Glaze.Finer.Game.Proof.Generated.PlantAgreesSteps
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesMoves` for cells of 11 bits and more signers.
/-! # Calls in order: each move keeps the invariant -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ} {m : Mach Γ R}
  {w : Log (scheme₅ Γ test)} {st : Party Γ.ρ → ℕ → Option (Run Γ.ρ)} {i : Party Γ.ρ} {run : ℕ} {r : Run Γ.ρ}
attribute [local irreducible] Does

theorem starts {c a} (h : (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows w i run (.inl (.keygen c a))) : w.events.countP (isStart i) < R₀ := by
  refine lt_of_eq_of_lt (congrArg (List.countP · _) (funext fun e => ?_)) h
  rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;> rfl
section
variable (eff : Effects test C n Qr R₀ X) (ok : Ok C m) (h : Good C w st m) (hi : i ∉ C)
include eff ok h hi
theorem advancing (hr : st i run = some r) (es) : Does test C n Qr R₀ X i run (advance True i r es) m (Done C w st i run (.inr (.next es))) := by
  have hx : Apart w i run (.inr (.next es)) := fun _ _ _ => rfl
  have stop : Does test C n Qr R₀ X i run (pure (.quiet, none)) m (Done C w st i run (.inr (.next es))) := Does.pure (ends ok h hx)
  unfold advance
  refine (Does.checks eff hi ok id _).bind ?_
  rintro c _ ⟨e, hc⟩; rw [e]
  refine Does.ite (fun _ => stop) fun pass => ?_
  obtain ⟨all, own, -⟩ := not_not.1 pass
  replace all (l) := (hc l).1 (all l)
  by_cases ne : r.trail = []
  · rw [ne] at all ⊢
    have sent : m.sent (i, run) = some (es i).digest := own ▸ h.first i run r hr ne
    have no (v) : m.owner (v, i) ≠ some run := fun o => (h.owner _ _ _ o).2 r hr ne
    have free : m.owner (es, i) = none := by
      rcases e : m.owner (es, i) with _ | run'
      exacts [rfl, (no es (e.trans (congrArg _ (ok.2.runs i _ _ _ (h.owner _ _ _ e).1 sent)))).elim]
    show Does test C n Qr R₀ X i run (op₅ (.deal es) >>= fun _ => pure (Said₅.quiet, some { r with trail := [es], dealt := true })) m _
    refine Does.bind (Does.op eff ok ?_) ?_
    · exact ⟨⟨hi, sent, no, free⟩, fun _ _ _ _ _ e => by cases e⟩
    rintro a _ ⟨ok', m₁, f, rfl⟩
    refine Does.pure fun ns => .inr ⟨ok', ((h.frame f.1).note i run _ _ ns (hx _ _)).deal hr ne ?_ ?_ (f.1.signed ▸ all) a⟩ <;>
      obtain ⟨⟨-, _, _, _, _, -, -, rfl⟩, -⟩ := f
    exacts [free, sent]
  have a : At C m w st i run (.inr (.next es)) r (r.trail ++ [es]) := ⟨ok, h, hi, hx, hr, ne, ⟨es, rfl⟩, (h.endorsed i run r hr).append all⟩
  have last := step_last r.trail es
  have pos := List.length_pos_iff.2 ne
  have len : (r.trail ++ [es]).length = r.trail.length + 1 := by simp
  generalize r.trail ++ [es] = t at a last len ⊢
  rw [← len] at last
  split
  · omega
  · exact a.third eff (by omega)
  · obtain rfl : t.step 3 = es := by rwa [show t.length = 3 by omega] at last
    exact Does.ite (fun same => a.fourth eff (by omega) (own ▸ same)) fun _ => stop
  · obtain rfl : t.step 4 = es := by rwa [show t.length = 4 by omega] at last
    exact a.fifth eff (by omega)
  · exact a.sixth eff (by omega)
  · exact a.seventh eff (by omega)
  · obtain rfl : t.step 7 = es := by rwa [show t.length = 7 by omega] at last
    exact a.eighth eff trivial (by omega)
  · exact stop

theorem controlling (x) (allows : (model₅ Γ test True R₀ n.Qa n.Qs Qr).allows w i run x) (fresh : x.isLeft → ∀ t, ¬ w.Started i run t) :
    Does test C n Qr R₀ X i run (control₅ True i x (st i run)) m (Done C w st i run x) := by
  have keep : update st i (update (st i) run (st i run)) = st := by simp
  have quiet (x) (hx : Apart w i run x) : Does test C n Qr R₀ X i run (pure (.quiet, st i run)) m (Done C w st i run x) :=
    Does.pure fun ns => .inr ⟨ok, keep.symm ▸ h.note i run x _ ns (hx _ _)⟩
  rcases x with (⟨c, a⟩ | _ | q | _ | _) | (es | tag | _ | ⟨x, y⟩)
  · have free : m.sent (i, run) = none := by_contra fun c => let ⟨t, s⟩ := h.started i run c; fresh rfl t s
    refine Does.bind (Does.op eff ok ?_) ?_
    · exact ⟨⟨hi, (h.tosses i).trans_lt (starts allows), free⟩, fun _ _ _ _ _ e => by cases e⟩
    rintro d _ ⟨ok₁, m₁, f, rfl⟩
    refine (Does.post eff hi ok₁ [] _).mono ?_
    rintro _ _ ⟨rfl, ok', rfl⟩ ns
    have g := (h.frame f).note i run (.inl (.keygen c a)) (.signed (.inl ([], { digest := d, tag := a.2 }))) ns fun _ => rfl
    obtain ⟨-, _, _, _, _, -, -, rfl⟩ := f
    have g₁ := g.toss free (by simpa [Log.add, isStart] using Nat.lt_succ_of_le (h.tosses i)) ⟨_, _, _, List.mem_cons_self⟩ d
    refine .inr ⟨ok', (g₁.move _ (fun v o => ?_) ?_).sign nofun nofun nofun nofun nofun nofun⟩
    · exact absurd (h.owner _ _ _ o).1 (by simp [free])
    · rintro _ ⟨⟩; exact ⟨fun _ => update_self .., nofun, nofun, nofun, nofun⟩
  · exact quiet _ fun _ _ _ => rfl
  · refine Does.map (Does.mono (Does.op eff ok ?_) ?_)
    · refine ⟨⟨hi, fun _ => ⟨trivial, fun _ => ⟨fun t s => ?_, rfl⟩⟩⟩, fun _ _ _ _ _ e => by cases e⟩
      obtain ⟨_, -, s⟩ := h.approved _ _ _ _ s; exact fresh rfl _ s
    rintro o _ ⟨ok', m₁, f, rfl⟩ ns
    exact .inr ⟨ok', keep.symm ▸ (h.frame f.1).approve q o ns⟩
  · exact quiet _ fun _ _ _ => rfl
  · exact quiet _ fun _ _ _ => rfl
  · rcases hr : st i run with _ | r
    exacts [Does.pure (ends ok h fun _ _ _ => rfl), advancing eff ok h hi hr es]
  · have hx : Apart w i run (.inr (.seal tag)) := fun _ _ _ => rfl
    show Does test C n Qr R₀ X i run (((st i run).filter (·.dealt)).elim _ _) m _
    rcases hf : (st i run).filter (fun r => r.dealt) with _ | r <;> rw [hf]
    · exact Does.pure (ends ok h hx)
    obtain ⟨hr, dealt⟩ := Option.filter_eq_some_iff.1 hf
    have len := h.dealt i run r hr dealt
    have ne : r.trail ≠ [] := by rintro e; simp [e] at len
    refine (Does.post eff hi ok _ _).mono ?_
    rintro _ _ ⟨rfl, ok', rfl⟩ ns
    refine .inr ⟨ok', ((h.note i run _ _ ns (hx _ _)).move _ (fun v o => ?_) ?_).sign (fun _ => ⟨run, h.owned i run r hr ne, fun r₁ e => ?_⟩)
      (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · rintro _ ⟨⟩; exact ⟨ne, r, hr, le_rfl⟩
    · rintro _ ⟨⟩; exact ⟨fun e => (ne e).elim, h.owned i run r hr, h.endorsed i run r hr, nofun, nofun⟩
    · simp only [update_self, Option.mem_def, Option.some.injEq] at e; subst e; rfl
  · have hx : Apart w i run (.inr .last) := fun _ _ _ => rfl
    show Does test C n Qr R₀ X i run (((st i run).bind (·.ident)).elim _ _) m _
    rcases hf : (st i run).bind (·.ident) with _ | x
    · exact Does.pure (ends ok h hx)
    obtain ⟨r, hr, id⟩ := Option.bind_eq_some_iff.1 hf
    obtain ⟨first, len⟩ := h.ident i run r hr x id
    have own : m.owner (x.first, i) = some run := first ▸ h.owned i run r hr (by rintro e; simp [e] at len)
    refine (Does.checks eff hi ok _root_.id _).bind ?_
    rintro c _ ⟨e, hc⟩; rw [e]
    refine Does.ite (fun all => ?_) fun _ => Does.pure (ends ok h hx)
    replace all (l) := (hc l).1 (all l)
    have free : m.keys i x = none := by_contra fun c => by
      obtain ⟨run', o, p⟩ := h.keys i x c
      obtain rfl : run = run' := Option.some.inj (own.symm.trans o)
      have := p r hr; omega
    refine Does.bind (Does.op eff ok ?_) ?_
    · exact ⟨⟨hi, own, (h.ids i hi x (all i)).1, all, free⟩, fun _ _ _ _ _ e => by cases e⟩
    rintro _ _ ⟨ok', z, rfl⟩
    exact Does.pure fun ns => .inr ⟨ok', ((h.note i run _ _ ns (hx _ _)).move none (by simp) (by simp)).load ⟨run, own, by simp⟩ z⟩
  · refine Does.map (Does.mono (Does.op eff ok ?_) ?_)
    · exact ⟨⟨hi, fun _ => ⟨h.allows allows, nofun⟩⟩, fun _ _ _ _ _ e => by cases e⟩
    rintro o _ ⟨ok', m₁, f, rfl⟩ ns
    exact .inr ⟨ok', keep.symm ▸ (h.frame f.1).message x y o ns⟩
end

theorem ruling_grows (x) (g : Top Γ test) : Leaves (fun r => numbered g.1 ⊆ numbered r.2.1) (ruling test C n Qr R₀ x g) := by
  rcases x with (z | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => Subset.rfl
  · exact fun _ => Subset.rfl
  · exact lv_ite (fun _ => lv_seq _ fun _ => numbered_add ..) fun _ => Subset.rfl
  · exact Subset.rfl
  · exact lv_ite (fun _ _ => Subset.rfl) fun _ => Subset.rfl
theorem keeps (eff : Effects test C n Qr R₀ X) (hi : i ∉ C) : Keeps test C n Qr R₀ X := by
  rintro x ⟨w, st⟩ m (void | ⟨ok, h⟩)
  · exact (Runs.leaves (ruling_grows x _) m).mono fun _ _ s => .inl (void.trans_le (card_le_card s))
  rcases x with (z | z) | ⟨l, run, x⟩ | l | ⟨c, x⟩
  · exact Runs.map ((Runs.call eff (y := .hash z) ok ⟨trivial, nofun⟩).mono fun _ _ e => .inr ⟨e.1, h.frame e.2.1⟩)
  · exact Runs.map ((Runs.call eff (y := .ora z) ok ⟨trivial, nofun⟩).mono fun _ _ e => .inr ⟨e.1, h.frame e.2.1⟩)
  · simp only [ruling]; split
    · next a =>
      have := controlling eff ok h a.1 x a.2.1 a.2.2
      unfold Does at this
      exact this.bind fun _ _ d => Runs.pure (d _)
    · exact Runs.pure (.inr ⟨ok, h⟩)
  · exact Runs.pure (.inr ⟨ok, h⟩)
  · simp only [ruling]; split
    · next a =>
      refine Runs.map ((Runs.call eff (y := .ask c x) ok ⟨⟨a, ?_⟩, nofun⟩).mono fun _ _ e => .inr ⟨e.1, ?_⟩)
      · cases x <;> first | trivial | exact fun c => (h.ids i hi _ (c i)).1
      · rcases c with _ | l
        · exact h.frame e.2.1
        · cases x <;> first | exact h.frame e.2.1 | exact e.2 ▸ h.forge (a l rfl) _
    · exact Runs.pure (.inr ⟨ok, h⟩)

end Glaze.Game.Generated.Plant.Order
