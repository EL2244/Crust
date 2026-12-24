import MoulinCores.Witness.Engine.Honest.OnEngine
import MoulinCores.Statement.Engine.First.Translator

/-! # A batch with tags passes on the messages of the engine -/
noncomputable section
namespace MoulinCores.Run.Honest.Tags
open Common Common.KeyOnly Finset Function Classical SeedEngine Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (c : p.Crew) (k : Program) (g : F.Dg)
/-- The plan for one item, which also stores tag keys as the move for the key of the first kind does. -/
def plan (K : p.Party → F.Weights) (d : First.Dealt F) (s₁ : Vec 5 ℤ) (known : (F.setting C C').Table) (w : p.Party → F.Index → Vec 6 Fq) (write : ℕ → (F.setting C C').Msg → F.Str)
    (lead : p.Party) (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V) : (F.setting C C').Plan :=
  { Honest.plan X c k g s₁ known w write lead back with
    lasting := fun
    | .short n, i => if n.val = 16 then
      some (F.short.alg (s₁ i.2), F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (s₁ i.2)) (d.short i)) else none
    | .low, i => some (F.keyLow (K i.1) i.2, F.F.pts.fill (F.F.slot default) C'.1 (F.keyLow (K i.1) i.2) (d.low i))
    | .high, i => some (F.keyTop (K i.2.1) i.2.2, F.K.pts.fill (F.K.slot i.1) C'.1 (F.keyTop (K i.2.1) i.2.2) (d.high i)) }
/-- **A batch passes on messages,** on each frame, with tags too, for all tag keys and named points, but for the chance that a coin meets a node. -/
theorem passes_tagged (good : ProgramsGood) (engine : PassesAlways) (m : ℕ) (K d s₁ known w write lead back) (J : Joined X m) (most : 0 < F.most)
    (lay : ∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) (rd : ∀ P r y, X.read P r (write r y) = some y) :
    let u := plan X c k g K d s₁ known w write lead back
    (∀ x b, u.prog.bundle x = some b → ∀ τ : F.Values, back x b (u.prog.joined b (fun x' => (F.kind _).up (τ x')) (u.prog.maskSlot x)) = τ x) →
    mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ u.prog.nodeChance := by
  intro u bk
  have gd := ((good p F C C' X J.profile J.frame J.rules J.setting.within).1.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1
  have none' (k' x) : u.prog.reads k' x = none := by cases k' <;> first | exact x.elim | exact ite_self _
  have sh {R : Type} [CommRing R] (π : SeedEngine.Points p.Party R) (z) (hz : π.Slot z) (v y) : π.Shares z Set.univ p.f (π.fill z C'.1 v y) v := by
    have := (Proof.fills _ _ π _ hz C'.1 v y).1
    rwa [C'.2] at this
  refine engine _ J.setting X.profile _ u gd ⟨fun ν _ => (if_pos most).trans (by rw [lay]; rfl), none', fun _ _ => trivial, fun k' l h => ?_,
    fun k' l v y h => ?_, fun r y _ _ _ => rd .., bk⟩ fun t a => ?_
  · cases k' with
    | short n => exact (congrArg Option.isSome (if_pos h.2)).trans rfl
    | low | high => rfl
    | _ => exact l.elim
  · cases k' with
    | short n =>
      simp only [u, plan] at h
      split_ifs at h
      cases h
      exact ⟨⟨_, rfl⟩, sh _ _ (F.short.isSlot _) _ _⟩
    | low => cases h; exact ⟨trivial, sh _ _ (F.F.isSlot _) _ _⟩
    | high => cases h; exact ⟨trivial, sh _ _ (F.K.isSlot _) _ _⟩
    | _ => exact l.elim
  have hV : u.prog.Values (u.hand t) := ⟨fun k' x => ⟨zero_mem _, by rw [none']; rfl⟩, fun k' l => by
    cases k' with
    | short n =>
      simp only [Plan.hand, Store.at, u, plan]
      split_ifs
      exacts [⟨_, rfl⟩, zero_mem _]
    | low | high => trivial
    | _ => exact l.elim⟩
  have facts {r} (h : u.Follows t a r) (x) (hx : u.prog.round x ≤ r) :
      (u.prog.Checked x ∨ (∃ j v, u.prog.role x = .input j v) → u.prog.inView a x = u.prog.truth (u.hand t) w (u.prog.inView a) x) ∧
      (u.prog.IsSum (.prog x) → ∃ m, u.prog.inView a x = rule F C' x m) := by
    obtain ⟨d, -, h⟩ := h
    replace h := h x hx
    refine ⟨?_, fun ⟨_, _, _, _, _, _, e₁, e₂⟩ => ?_⟩
    · rintro ((⟨_, _, e⟩ | ⟨_, _, _, e⟩) | ⟨_, _, e⟩) <;> rw [e] at h <;>
        exact (if_pos (by unfold Program.target; rw [e])).trans h
    · cases e₁; rw [e₂] at h; exact ⟨_, (if_pos (by unfold Program.target; rw [e₂])).trans h.2⟩
  have pubs (r) : u.prog.pub (u.prog.before r a) = u.prog.pub (u.prog.before r (u.prog.inView a)) := funext fun x => by
    unfold Program.pub Program.before Program.inView Program.target
    split <;> simp_all
  rintro (⟨r, -, -, h, bad⟩ | ⟨h, -, bad⟩)
  · rw [pubs] at bad
    exact bad (tests_hold J.frame hV r (fun x hx z => (facts h x hx).1 (.inl z)) fun x hx => (facts h x hx).2)
  · exact bad (gap_zero (w := w) J.frame fun j _ x v e => (facts h x (Depth.unloose gd.shape fun ⟨_, _, _, l⟩ => by cases e.symm.trans l)).1 (.inr ⟨j, v, e⟩))

end MoulinCores.Run.Honest.Tags
