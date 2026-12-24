import Flurry.Witness.SetupClaims
import Flurry.Witness.Live
import Common.Tools.Calls
/-! # The witnesses for the full game -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function Setup Strong

theorem stringsExist : StringsExist := by
  intro G K _
  have : Countable (Vouch G) := (show Injective fun r : Vouch G => (r.D, r.kid, r.pk, r.terms) from
    fun a b h => by cases a; cases b; simp_all).countable
  obtain ⟨f, hf⟩ := exists_injective_nat (Vouch G ⊕ Party G × Party G × K.CT)
  have inj {a b} (h : List.replicate (f a) (0 : Fin 256) = .replicate (f b) 0) : a = b :=
    hf (by simpa using congrArg List.length h)
  exact ⟨⟨fun _ r => .replicate (f (.inl r)) 0, fun _ x => .replicate (f (.inr x)) 0⟩, fun _ =>
    ⟨fun _ _ _ _ h => Sum.inl.inj (inj h), fun _ _ h => Sum.inr.inj (inj h), fun _ _ h => nomatch inj h⟩⟩
theorem stockBounded : StockBounded := by
  intro full L
  have one (y : Bytes) : (call y : P Out).Calls (fun _ => true) 1 := .call_one y
  exact ⟨fun _ _ => trivial, fun k m => (Prog.Calls.sign one 55 L k.1 k.2 m).mono (by omega),
    fun k m s => ⟨(Prog.Calls.accepts one 55 _ m s).mono (by omega), fun _ _ _ _ => trivial⟩, trivial, fun _ _ => trivial,
    fun _ _ => ⟨trivial, trivial⟩⟩

/-! ## The layer's acts, served by the game below -/
variable {G : Setting}
abbrev St (G : Setting) := Mem G × Secrets G
abbrev Up (G : Setting) (α : Type) := Act (Desk G echo openKem) (Below G echo openKem) α
/-- The game below the layer, with the two schemes' own steps. -/
def lowHost (a : Rho × Mat) : (x : Call G ⊕ Ext G openKem) → St G → Prog (Bytes ⊕ GIn G) (Low G) (Below G echo openKem x × St G)
  | .inl x, s => (step (real a.2) a.1 a.2 x).run s
  | .inr x, s => (·, s) <$> (((keyed (I := echo) (fun _ => ()) (fun _ => ()) x).via fun z => call (Sum.inl z)) >>=
      x.hashed fun s h i j => call (Sum.inr (keyAt s h i j)))
variable {g : (z : Bytes ⊕ GIn G) → Low G z} {a : Rho × Mat} {α β : Type} {d : Desk G echo openKem} {s : St G}
variable (g a) in
/-- The act gives a value on each path, and Post holds of it, the desk and the state below. -/
def Under (p : Up G α) (d : Desk G echo openKem) (s : St G) (Post : α → Desk G echo openKem → St G → Prop) : Prop :=
  On g (fun r => ∃ x, r.1.1 = some x ∧ Post x r.1.2 r.2) ((p.run d).serve (lowHost a) s)
theorem under_bind {P} (p : Up G α) (f : α → Up G β) : Under g a (p >>= f) d s P ↔ Under g a p d s fun x e t => Under g a (f x) e t P := by
  rw [Under, act_run_bind, serve_bind', on_bind]
  refine ⟨fun h => h.mono ?_, fun h => On.mono h ?_⟩
  · rintro ⟨⟨_ | x, e⟩, t⟩ h
    · obtain ⟨_, e, -⟩ := h; cases e
    · exact ⟨x, rfl, h⟩
  · rintro ⟨⟨_, e⟩, t⟩ ⟨x, rfl, h⟩; exact h
theorem under_pure {P} (x : α) : Under g a (pure x) d s P ↔ P x d s :=
  ⟨fun ⟨_, e, h⟩ => Option.some.inj e ▸ h, fun h => ⟨x, rfl, h⟩⟩
theorem under_get {P} : Under g a get d s P ↔ P d d s := ⟨fun ⟨_, e, h⟩ => Option.some.inj e ▸ h, fun h => ⟨d, rfl, h⟩⟩
theorem under_modify {P} (f) : Under g a (modify f) d s P ↔ P ⟨⟩ (f d) s := ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨_, rfl, h⟩⟩
theorem under_need {P} (o : Option α) : Under g a (need o) d s P ↔ ∃ x, o = some x ∧ P x d s := Iff.rfl
theorem under_test {P} (p : Prop) : Under g a (test p) d s P ↔ p ∧ P () d s := by
  by_cases h : p <;> simp [test, under_need, h]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩
theorem under_below {x P} (h : Did g (step (real a.2) a.1 a.2 x) s fun v t => P v d t) : Under g a (below x) d s P := by
  refine (on_bind' _ _).2 (On.mono h ?_)
  rintro ⟨_, t⟩ ⟨v, rfl, h⟩; exact ⟨v, rfl, h⟩
theorem under_signs {i m P} (h : P (some m) { d with signed := (i, m) :: d.signed } s) : Under g a (signs i m) d s P := ⟨_, rfl, h⟩
theorem under_passes {i m P} (h : P () { d with passed := (i, m, m) :: d.passed } s) : Under g a (passes i m m) d s P := by
  rw [passes, under_bind, under_get, under_bind]
  exact ⟨_, rfl, (under_bind ..).2 ((under_test _).2 ⟨rfl, (under_modify _).2 h⟩)⟩
theorem under_encaps {n i j k P} (h : ∀ c, P (c, g (.inr (keyAt c n i j))) d s) : Under g a (ext (.encaps n i j k)) d s P :=
  fun c _ => ⟨_, rfl, h c⟩
theorem under_decaps {n i j c P} (h : P (g (.inr (keyAt c n i j))) d s) : Under g a (ext (.decaps n i j c)) d s P := ⟨_, rfl, h⟩
theorem under_three {f : Fin 3 → Up G α} {P} : Under g a (each 3 f) d s P ↔ Under g a (f 0) d s fun x e t =>
    Under g a (f 1) e t fun y e t => Under g a (f 2) e t fun z e t => P ![x, y, z] e t := by
  simp only [each_succ_run, each_zero, under_bind, under_pure]; rfl
end Flurry.Wit
