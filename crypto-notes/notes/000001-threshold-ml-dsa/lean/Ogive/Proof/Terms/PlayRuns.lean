import Ogive.Proof.Terms.Stored
/-! # Terms: runs of a caller's code at fixed tables -/
noncomputable section
namespace Ogive.Terms
open Classical Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {𝒯 : Terms} {late : Bool} {I Q α β σ : Type} {R : Q → Type} (G : 𝒯.Table)

theorem fixed_serve_steps (p : Prog 𝒯.Call Call.Reply α) (s : 𝒯.State) : fixed G (p.serve (host late) s) = lawWith (steps late G) p s :=
  Terms.fixed_serve G p s
/-- A game on the public oracles, as a game on all cells. -/
theorem on_pub (f : Prog 𝒯.Z 𝒯.W (I × σ)) (h : (x : Q) → σ → Prog 𝒯.Z 𝒯.W (R x × σ)) (l : α → σ → Prog 𝒯.Z 𝒯.W Bool) (A : I → Prog Q R α) :
    (Game.on (laws 𝒯.ν 𝒯.μ) (f.via pub) (fun x s => (h x s).via pub) fun a s => (l a s).via pub).chance A = (Game.on 𝒯.ν f h l).chance A :=
  on_via pub lazy_pub f h l A

/-! ## Code that may refuse -/
variable (s : 𝒯.State)
@[simp] theorem runs_optionPure (b : α) : runs late G (pure b : OptionT (Prog 𝒯.Call Call.Reply) α).run s = (some b, s) := rfl
@[simp] theorem runs_optionFail : runs late G (failure : OptionT (Prog 𝒯.Call Call.Reply) α).run s = (none, s) := rfl
@[simp] theorem runs_optionLift (p : Prog 𝒯.Call Call.Reply α) :
    runs late G (OptionT.lift p).run s = (some (runs late G p s).1, (runs late G p s).2) := runs_bind G p _
theorem runs_optionBind (p : OptionT (Prog 𝒯.Call Call.Reply) α) (f : α → OptionT (Prog 𝒯.Call Call.Reply) β) :
    runs late G (p >>= f).run s = (runs late G p.run s).1.elim (none, (runs late G p.run s).2) fun b => runs late G (f b).run (runs late G p.run s).2 := by
  refine (runs_bind G p.run _).trans ?_
  cases (runs late G p.run s).1 <;> rfl
theorem runs_ite (c : Prop) [Decidable c] (p p' : Prog 𝒯.Call Call.Reply α) :
    runs late G (if c then p else p') s = if c then runs late G p s else runs late G p' s := by split <;> rfl
theorem runs_each_succ {n : ℕ} (f : Fin (n + 1) → Prog 𝒯.Call Call.Reply α) : runs late G (each (n + 1) f) s =
    (Fin.cons (runs late G (f 0) s).1 (runs late G (each n fun i => f i.succ) (runs late G (f 0) s).2).1,
      (runs late G (each n fun i => f i.succ) (runs late G (f 0) s).2).2) := by simp only [each, runs_bind, runs_pure]
/-- A loop whose passes keep Inv and give the values v. -/
theorem runs_each {Inv : 𝒯.State → Prop} {n : ℕ} {f : Fin n → Prog 𝒯.Call Call.Reply α} {v : Fin n → α}
    (h : ∀ i s, Inv s → (runs late G (f i) s).1 = v i ∧ Inv (runs late G (f i) s).2) {s : 𝒯.State} (hs : Inv s) :
    (runs late G (each n f) s).1 = v ∧ Inv (runs late G (each n f) s).2 := by
  induction n generalizing s with
  | zero => exact ⟨funext fun i => i.elim0, hs⟩
  | succ n ih =>
    obtain ⟨e, k⟩ := ih (fun i => h i.succ) (h 0 s hs).2
    rw [runs_each_succ]
    exact ⟨by rw [e, (h 0 s hs).1]; exact Fin.cons_self_tail v, k⟩

/-! ## What each run keeps -/
variable {s}
theorem steps_inv {Inv : 𝒯.State → Prop} (h : ∀ x s, Inv s → Inv (step late G x s).2) (p : Prog 𝒯.Call Call.Reply α) (hs : Inv s) :
    ∀ r ∈ (lawWith (steps late G) p s).support, Inv r.2 :=
  lawWith_inv (fun x s k r m => by rw [steps, PMF.mem_support_pure_iff] at m; exact m ▸ h x s k) p hs
theorem runs_inv {Inv : 𝒯.State → Prop} (h : ∀ x s, Inv s → Inv (step late G x s).2) (p : Prog 𝒯.Call Call.Reply α) (hs : Inv s) :
    Inv (runs late G p s).2 := by
  induction p generalizing s with
  | ret b => exact hs
  | draw q k ih => exact ih _ hs
  | ask x k ih =>
    have e : runs late G (.ask x k) s = runs late G (k (step late G x s).1) (step late G x s).2 := by
      refine (runs_bind G (call x) k).trans ?_
      rw [runs_call]
    rw [e]; exact ih _ (h x s hs)
/-- The later state extends the earlier one. -/
structure State.Later (s s' : 𝒯.State) : Prop where
  made : ∀ h ∈ s.made, h ∈ s'.made
  asked : ∀ z ∈ s.asked, z ∈ s'.asked
  heard : ∀ d ∈ s.heard, d ∈ s'.heard
  noted : ∀ d ∈ s.noted, d ∈ s'.noted
  facts : ∀ φ ∈ s.facts, φ ∈ s'.facts
  charge : s.charge ≤ s'.charge
  hit : s.hit → s'.hit
theorem State.Later.refl (s : 𝒯.State) : s.Later s := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id, le_rfl, id⟩
theorem State.Later.trans {s s' s'' : 𝒯.State} (h : s.Later s') (h' : s'.Later s'') : s.Later s'' :=
  ⟨fun _ m => h'.made _ (h.made _ m), fun _ m => h'.asked _ (h.asked _ m), fun _ m => h'.heard _ (h.heard _ m), fun _ m => h'.noted _ (h.noted _ m),
    fun _ m => h'.facts _ (h.facts _ m), h.charge.trans h'.charge, fun m => h'.hit (h.hit m)⟩
theorem State.later_next (s : 𝒯.State) (a : 𝒯.Vals) (x : 𝒯.Call) (y : x.Reply) : s.Later (s.next a x y) :=
  ⟨s.made_subset a x y, s.asked_subset a x y, s.heard_subset a x y, s.noted_subset a x y, s.facts_subset a x y, s.charge_le_next a x y,
    State.hit_next a x y⟩
theorem later_runs (p : Prog 𝒯.Call Call.Reply α) (s : 𝒯.State) : s.Later (runs late G p s).2 :=
  runs_inv G (Inv := s.Later) (fun _ t k => k.trans (t.later_next ..)) p (.refl s)
theorem later_steps (p : Prog 𝒯.Call Call.Reply α) (s : 𝒯.State) : ∀ r ∈ (lawWith (steps late G) p s).support, s.Later r.2 :=
  steps_inv G (Inv := s.Later) (fun _ t k => k.trans (t.later_next ..)) p (.refl s)
theorem facts_runs (p : Prog 𝒯.Call Call.Reply α) (hs : ∀ φ ∈ s.facts, φ.Holds (val late G)) : ∀ φ ∈ (runs late G p s).2.facts, φ.Holds (val late G) :=
  runs_inv G (Inv := fun s => ∀ φ ∈ s.facts, φ.Holds (val late G)) (fun _ _ k => State.facts_hold _ _ _ k) p hs
end Ogive.Terms
