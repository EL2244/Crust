import MoulinCores.Witness.Engine.Honest.Passes
import MoulinCores.Witness.Engine.Layouts
import SeedEngine.Statement.Honest

/-! # Each of the three programs passes on the real engine

The batch is the first one of the engine's game, with the honest environment of `SeedEngine/Statement/Honest`. Corrupt parties run honest code
on any known streams. -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine Wired
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (c : p.Crew) (k : Program) (g : F.Dg)

/-- The plan for one item of a program: the key modulo `2^17` is stored, and the coordinator replies to the terms by `rule`. -/
def plan (s₁ : Vec 5 ℤ) (known : (F.setting C C').Table) (w : p.Party → F.Index → Vec 6 Fq) (write : ℕ → (F.setting C C').Msg → F.Str)
    (lead : p.Party) (back : (x : F.Spot) → (b : F.Bundle) → (F.carrier b).T → (F.kind x.sort).V) : (F.setting C C').Plan where
  prog := (order c k g fun _ => g).program' (X.layout (order c k g fun _ => g))
  known := known
  lasting
    | .short n, i => if n.val = 16 then
      some (F.short.alg (s₁ i.2), F.short.pts.fill (F.short.slot i.1) C'.1 (F.short.alg (s₁ i.2)) 0) else none
    | .low, _ | .high, _ => none
  priv := w
  salt _ := g
  name ν := .inl (order c k g ν)
  source := ((order c k g fun _ => g).request (X.layout (order c k g fun _ => g))).source
  first _ _ := ()
  entry _ _ _ := ()
  rule x _ m := rule F C' x m
  write := write
  lead := lead
  back := back

/-- **A pool, a batch of nonces and a batch of attempts on new blocks pass on messages,** but for the chance that the coin of a level meets a node. The
frame has no tags, the layouts do not read the salts, each program reads back each message in full, and packed values read back. -/
def PassesOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (c : p.Crew)
  (k : Program) (g : F.Dg) (m : ℕ) s₁ known w write lead back, Joined X m → F.tagged = false → 0 < F.most →
  (∀ ν, X.layout (order c k g ν) = X.layout (order c k g fun _ => g)) → (∀ P r y, X.read P r (write r y) = some y) →
  let u := plan X c k g s₁ known w write lead back
  (∀ x b, u.prog.bundle x = some b → ∀ τ : F.Values, back x b (u.prog.joined b (fun x' => (F.kind _).up (τ x')) (u.prog.maskSlot x)) = τ x) →
  mean ((real X.profile).law (u.run X.profile)) (fun r => ind (¬ ∀ j, u.Honest j → (r.2.2 j).isSome)) ≤ u.prog.nodeChance

theorem passesOnEngine (good : ProgramsGood) (engine : PassesAlways) : PassesOnEngine := by
  intro p F C C' X c k g m s₁ known w write lead back J bare most lay rd u bk
  have gd := ((good p F C C' X J.profile J.frame J.rules J.setting.within).1.good (.inl (order c k g fun _ => g)) _ (if_pos most)).1
  have none' (k' x) : u.prog.reads k' x = none := by cases k' <;> first | exact x.elim | exact ite_self _
  have sh (z v) : F.short.pts.Shares (F.short.slot z) Set.univ p.f (F.short.pts.fill (F.short.slot z) C'.1 v 0) v := by
    have := (Proof.fills _ _ F.short.pts _ (F.short.isSlot z) C'.1 v 0).1
    rwa [C'.2] at this
  refine engine _ J.setting X.profile _ u gd ⟨fun ν _ => (if_pos most).trans (by rw [lay]; rfl), none', fun _ _ => trivial, fun k' l h => ?_,
    fun k' l v y h => ?_, fun r y _ _ _ => rd .., bk⟩ fun t a => ?_
  · cases k' with
    | short n => exact (congrArg Option.isSome (if_pos h.2)).trans rfl
    | low | high => exact absurd h.1 (by simp [bare])
    | _ => exact l.elim
  · cases k' with
    | short n =>
      simp only [u, plan] at h
      split_ifs at h
      cases h
      exact ⟨⟨_, rfl⟩, sh _ _⟩
    | low | high => cases h
    | _ => exact l.elim
  have hV : u.prog.Values (u.hand t) := ⟨fun k' x => ⟨zero_mem _, by rw [none']; rfl⟩, fun k' l => by
    cases k' with
    | short n =>
      simp only [Plan.hand, Store.at, u, plan]
      split_ifs
      exacts [⟨_, rfl⟩, zero_mem _]
    | low | high => trivial
    | _ => exact l.elim⟩
  have view : u.prog.inView a = a := funext fun x => if_pos (by
    by_contra z
    unfold Program.target at z
    split at z
    · next e => exact not_loose bare x ⟨_, _, _, e⟩
    · exact z rfl)
  have facts {r} (h : u.Follows t a r) (x) (hx : u.prog.round x ≤ r) :
      (u.prog.Checked x ∨ (∃ j v, u.prog.role x = .input j v) → a x = u.prog.truth (u.hand t) w a x) ∧
      (u.prog.IsSum (.prog x) → ∃ m, a x = rule F C' x m) := by
    obtain ⟨d, -, h⟩ := h
    replace h := h x hx
    rw [view] at h
    refine ⟨?_, fun ⟨_, _, _, _, _, _, e₁, e₂⟩ => ?_⟩
    · rintro ((⟨_, _, e⟩ | ⟨_, _, _, e⟩) | ⟨_, _, e⟩) <;> rw [e] at h <;> exact h
    · cases e₁; rw [e₂] at h; exact ⟨_, h.2⟩
  rintro (⟨r, -, -, h, bad⟩ | ⟨h, -, bad⟩)
  · exact bad (tests_hold J.frame hV r (fun x hx z => (facts h x hx).1 (.inl z)) fun x hx => (facts h x hx).2)
  · rw [view] at bad
    exact bad (gap_zero (w := w) J.frame fun j _ x v e => (facts h x (Depth.unloose gd.shape (not_loose bare x))).1 (.inr ⟨j, v, e⟩))

/-- The layouts of `Layouts` do not read the salts. -/
theorem layout_salt (e : (F.setting C C').Line ↪ F.A × F.B) (ν ν') : Witness.layout e (order c k g ν) = Witness.layout e (order c k g ν') := rfl
/-- They pack nothing, so the premise on packed values holds for them. -/
theorem layout_plain (e : (F.setting C C').Line ↪ F.A × F.B) (o : F.Order) (x) : (o.program' (Witness.layout e o)).bundle x = none := rfl

end MoulinCores.Run.Honest
