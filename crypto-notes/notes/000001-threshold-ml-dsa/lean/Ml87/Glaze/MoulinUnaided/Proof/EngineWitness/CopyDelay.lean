import Ml87.Glaze.Moulin.Proof.Engine.BaseFlow
-- A copy of `MoulinUnaided.Proof.EngineWitness.CopyDelay`, cut to what is used here, with no constant changed.
open Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β γ A C : Type} {exact : Bool} {μ : PMF A} {ν : PMF C}

def beside (μ : PMF A) (ν : PMF C) : PMF (A × C) := μ.bind fun a => ν.map (a, ·)
def Delay (exact : Bool) (μ : PMF A) (ν : PMF C) (F : A → C → Steps G α) (P : Steps G α) : Prop :=
  ∀ (σ : Type) (h : Network G σ) (s : σ), (μ.bind fun a => ν.bind fun c => flows exact h (F a c).run s) = flows exact h P.run s
namespace Delay
theorem done {F : A → C → Steps G α} {P : Steps G α} (hF : ∀ a c, F a c = P) : Delay exact μ ν F P := fun σ h s => by
  simp only [hF, PMF.bind_const]
theorem bind {p' : A → C → Steps G β} {p : Steps G β} {K : A → C → β → Steps G α} {k : β → Steps G α}
    (hp : ∀ a c, p' a c = p) (hk : ∀ y, Delay exact μ ν (fun a c => K a c y) (k y)) :
    Delay exact μ ν (fun a c => p' a c >>= K a c) (p >>= k) := fun σ h s => by
  simp only [hp, flows_run_bind]
  simp_rw [PMF.bind_comm ν (flows exact h p.run s)]
  rw [PMF.bind_comm μ]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | y, s'⟩ := r
  · simp only [Option.elim_none, PMF.bind_const]
  · exact hk y σ h s'
theorem left {q : PartyProg G β} (hq : Quiet q) {F : β × A → C → Steps G α} {k : β → Steps G α}
    (hk : ∀ x, Delay exact μ ν (fun a c => F (x, a) c) (k x)) :
    Delay exact (beside (lawD exact q) μ) ν F (OptionT.lift q >>= k) := fun σ h s => by
  rw [run_lift_bind, flows_quiet_bind h hq, beside, PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_map]; exact hk x σ h s
theorem right {q : PartyProg G β} (hq : Quiet q) {F : A → β × C → Steps G α} {k : β → Steps G α}
    (hk : ∀ x, Delay exact μ ν (fun a c => F a (x, c)) (k x)) :
    Delay exact μ (beside (lawD exact q) ν) F (OptionT.lift q >>= k) := fun σ h s => by
  rw [run_lift_bind, flows_quiet_bind h hq, beside]
  simp only [PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm μ]
  exact congrArg _ (funext fun x => hk x σ h s)
theorem assoc {F : A → C → Steps G α} {p : Steps G β} {f : β → Steps G γ} {g : γ → Steps G α}
    (h : Delay exact μ ν F (p >>= fun y => f y >>= g)) : Delay exact μ ν F (p >>= f >>= g) := by
  rw [bind_assoc]; exact h
theorem pure {F : A → C → Steps G α} {y : β} {g : β → Steps G α} (h : Delay exact μ ν F (g y)) :
    Delay exact μ ν F (Pure.pure y >>= g) := by
  rw [pure_bind]; exact h
theorem fly {D : Scene G} {j : Party G} {n : ℕ} {m' : A → C → Sent G} {m : Sent G}
    {K : A → C → Got G × Scene G → Steps G α} {k : Got G × Scene G → Steps G α} (hm : ∀ a c, m' a c = m)
    (hk : ∀ r V, Delay exact μ ν (fun a c => K a c (r, { D with V := V })) (k (r, { D with V := V }))) :
    Delay exact μ ν (fun a c => D.exchange j n (m' a c) >>= K a c) (D.exchange j n m >>= k) := by
  obtain rfl : m' = fun _ _ => m := funext₂ hm
  simp only [Scene.exchange, bind_assoc, pure_bind]
  exact bind (fun _ _ => rfl) fun r => bind (fun _ _ => rfl) fun _ => hk r _
theorem test {b' : A → C → Prop} {b : Prop} {i' : ∀ a c, Decidable (b' a c)} {i : Decidable b}
    {K : A → C → Unit → Steps G α} {k : Unit → Steps G α} (hb : ∀ a c, b' a c ↔ b)
    (hk : Delay exact μ ν (fun a c => K a c ()) (k ())) :
    Delay exact μ ν (fun a c => @guard _ _ (b' a c) (i' a c) >>= K a c) (@guard _ _ b i >>= k) :=
  bind (fun a c => by
    have e := propext (hb a c)
    have : ∀ (x y : Prop) (ix : Decidable x) (iy : Decidable y), x = y →
        (@guard _ _ x ix : Steps G Unit) = @guard _ _ y iy := by
      rintro x y ix iy rfl; rw [Subsingleton.elim ix iy]
    exact this _ _ _ _ e) fun _ => hk
end Delay
theorem uniform_three [Fintype β] [Nonempty β] : PMF.uniformOfFintype (Fin 3 → β) =
    (beside (PMF.uniformOfFintype β) (beside (PMF.uniformOfFintype β) (beside (PMF.uniformOfFintype β) (.pure ())))).map
      fun x => ![x.1, x.2.1, x.2.2.1] := by
  let e : β × β × β ≃ (Fin 3 → β) := ⟨fun x => ![x.1, x.2.1, x.2.2], fun v => (v 0, v 1, v 2), fun _ => rfl,
    fun v => by funext i; fin_cases i <;> rfl⟩
  refine ext_mean fun g => ?_
  have h := mean_flat_equiv e g
  rw [mean_flat_prod] at h
  simp only [mean_flat_prod] at h
  simp only [beside, mean_map, mean_bind, mean_pure]
  exact h.symm
end MoulinUnaided.Engine.Witness
