import Block.Engine.Proof.BaseLaw
open Common Common.Coin Shared.Circuit Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β γ σ υ : Type} {exact : Bool}

section
variable (h : Network G σ) (s : σ)
theorem flows_coin (n : ℕ) (k : Fin (n + 1) → PartyProg G α) :
    flows exact h (.coin n k) s = (PMF.uniformOfFintype _).bind fun i => flows exact h (k i) s := rfl
theorem flows_fly_bind (m : Sent G) (k : Got G → PartyProg G α) :
    flows exact h (Coin.call (Port.send m) >>= k) s = (h m s).bind fun r => flows exact h (k r.1) r.2 :=
  rfl
theorem flows_fly (m : Sent G) : flows exact h (Coin.call (Port.send m)) s = h m s :=
  PMF.bind_pure _
theorem flows_bind (p : PartyProg G α) (f : α → PartyProg G β) :
    flows exact h (p >>= f) s = (flows exact h p s).bind fun r => flows exact h (f r.1) r.2 := by
  induction p generalizing s with
  | ret v => exact (PMF.pure_bind (v, s) fun r => flows exact h (f r.1) r.2).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i s)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext fun i => ih i s)).trans (PMF.bind_bind _ _ _).symm
    | send m => exact (congrArg (PMF.bind _) (funext fun r : Got G × σ => ih r.1 r.2)).trans (PMF.bind_bind _ _ _).symm
theorem flows_map (f : α → β) (p : PartyProg G α) : flows exact h (f <$> p) s = (flows exact h p s).map fun r => (f r.1, r.2) :=
  flows_bind h s p _
theorem leaf_of_flows {p : PartyProg G α} {r : α × σ} (hr : r ∈ (flows exact h p s).support) : Leaf p r.1 := by
  induction p generalizing s with
  | ret b => exact (PMF.mem_support_pure_iff _ _).1 hr ▸ Leaf.ret _
  | coin n k ih => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact .coin i (ih i s hi)
  | ask x k ih =>
    cases x with
    | draw l => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact .ask i (ih i s hi)
    | send m => obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact .ask i.1 (ih i.1 i.2 hi)
end

def Quiet (p : PartyProg G α) : Prop := p.Calls (fun x => x matches .send _) 0
theorem flows_quiet (h : Network G σ) {p : PartyProg G α} (hp : Quiet p) (s : σ) : flows exact h p s = (lawD exact p).map (·, s) := by
  rw [lawD_eq]
  induction p with
  | ret b => exact (PMF.pure_map (·, s) b).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i (hp i))).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    cases x with
    | draw l => exact (congrArg (PMF.bind _) (funext fun i => ih i (hp.2 i))).trans (PMF.map_bind _ _ _).symm
    | send m => exact absurd hp.1 (by simp)
theorem flows_quiet_bind (h : Network G σ) {q : PartyProg G α} (hq : Quiet q) (f : α → PartyProg G β) (s : σ) :
    flows exact h (q >>= f) s = (lawD exact q).bind fun a => flows exact h (f a) s := by
  rw [flows_bind, flows_quiet h hq, PMF.bind_map]; rfl
theorem Quiet.pure (a : α) : Quiet (Pure.pure a : PartyProg G α) := trivial
theorem Quiet.bind {p : PartyProg G α} {f : α → PartyProg G β} (hp : Quiet p) (hf : ∀ a, Quiet (f a)) : Quiet (p >>= f) :=
  Calls.bind (m := 0) (m' := 0) hp fun a _ => hf a
theorem Quiet.map {p : PartyProg G α} (f : α → β) (hp : Quiet p) : Quiet (f <$> p) :=
  hp.bind fun _ => .pure _
theorem Quiet.draw (l : Dist) : Quiet (Engine.draw (G := G) l) :=
  ⟨le_rfl, fun _ => trivial⟩
theorem Quiet.each {n : ℕ} {f : Fin n → PartyProg G β} (hf : ∀ i, Quiet (f i)) : Quiet (Common.each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => .pure _
theorem Quiet.family {ι : Type} [Fintype ι] {p : ι → PartyProg G β} (hp : ∀ i, Quiet (p i)) : Quiet (Engine.family p) :=
  (Quiet.each fun _ => hp _).map _
theorem Quiet.elt (d : ℕ) {p : PartyProg G ℤ} (hp : Quiet p) : Quiet (Engine.elt d p) :=
  (Quiet.each fun _ => hp).map _
theorem Quiet.below (N : ℕ) : Quiet (Engine.below N : PartyProg G ℤ) :=
  fun _ => trivial
theorem Quiet.unif (β : Type) [Fintype β] [Nonempty β] : Quiet (Coin.unif β : PartyProg G β) :=
  fun _ => trivial
theorem Quiet.cube (Λ : ℕ) : Quiet (interval Λ : PartyProg G ℤ) :=
  (Quiet.below _).map _
attribute [local irreducible] Quiet Engine.family Engine.elt in
theorem Quiet.flat : Quiet (Engine.flat : PartyProg G (Field G → O)) := by
  unfold Engine.flat
  exact (Quiet.family fun _ => .elt _ (.below _)).map _
theorem Quiet.secrets (j : Party G) (l : Dist) : Quiet (Engine.secrets j l) := by
  have one (d : ℕ) (p : Prop) : Quiet (if p then Engine.elt d (Engine.draw l) else Pure.pure 0 : PartyProg G O) := by
    split
    · exact .elt _ (.draw _)
    · exact .pure _
  exact (Quiet.family fun _ => one _ _).bind fun _ => (Quiet.family fun _ => one _ _).bind fun _ => .pure _
attribute [local irreducible] Quiet Engine.family Engine.elt in
theorem Quiet.drawn (j : Party G) {b : Bool} : Quiet (Engine.drawn j b) := by
  unfold Engine.drawn
  refine (Quiet.secrets j _).bind fun ⟨w, e⟩ => ?_
  iterate 3 refine Quiet.bind (.family fun _ => .elt _ (.draw _)) fun _ => ?_
  refine Quiet.bind (.family fun _ => .family fun _ => .draw _) fun _ => ?_
  refine Quiet.bind (.family fun _ => .family fun _ => .cube _) fun _ => ?_
  refine Quiet.bind (.family fun _ => .family fun _ => .draw _) fun _ => ?_
  refine Quiet.bind (.family fun _ => .elt _ (.below _)) fun _ => ?_
  exact Quiet.bind (Quiet.bind (.unif _) fun _ => Quiet.bind (.family fun _ => .draw _) fun _ => .pure _) fun _ => .pure _

theorem liftM_eq (p : PartyProg G α) : (liftM p : Steps G α) = OptionT.lift p := rfl
theorem run_lift_bind (q : PartyProg G α) (f : α → Steps G β) : (OptionT.lift q >>= f).run = q >>= fun x => (f x).run :=
  bind_assoc q _ _
section
variable (h : Network G σ) (s : σ)
theorem flows_run_pure (a : α) : flows exact h (pure a : Steps G α).run s = .pure (some a, s) := rfl
theorem flows_run_bind (p : Steps G α) (f : α → Steps G β) : flows exact h (p >>= f).run s =
    (flows exact h p.run s).bind fun r => r.1.elim (.pure (none, r.2)) fun a => flows exact h (f a).run r.2 := by
  refine (flows_bind h s p.run _).trans (congrArg _ (funext fun r => ?_))
  obtain ⟨_ | a, s'⟩ := r <;> rfl
theorem flows_run_lift (p : PartyProg G α) :
    flows exact h (OptionT.lift p : Steps G α).run s = (flows exact h p s).map fun r => (some r.1, r.2) :=
  flows_bind h s p _
theorem flows_run_guard (c : Prop) [Decidable c] :
    flows exact h (guard c : Steps G Unit).run s = .pure (if c then some () else none, s) := by
  unfold guard; split <;> rfl
variable (g : α → σ → ℝ≥0∞)
theorem worth_pure (a : α) : worth exact h (pure a) s g = g a s :=
  mean_pure _ _
theorem worth_failure : worth exact h failure s g = 0 :=
  mean_pure _ _
theorem worth_bind (p : Steps G β) (f : β → Steps G α) :
    worth exact h (p >>= f) s g = worth exact h p s fun b s' => worth exact h (f b) s' g := by
  unfold worth
  rw [flows_run_bind, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | a, s'⟩ := r
  · exact mean_pure _ _
  · rfl
theorem worth_lift (p : PartyProg G α) : worth exact h (OptionT.lift p) s g = mean (flows exact h p s) fun r => g r.1 r.2 := by
  unfold worth; rw [flows_run_lift, mean_map]; rfl
theorem worth_lift_bind (p : PartyProg G β) (f : β → Steps G α) :
    worth exact h (OptionT.lift p >>= f) s g = mean (flows exact h p s) fun r => worth exact h (f r.1) r.2 g := by
  rw [worth_bind, worth_lift]
theorem worth_quiet_bind {q : PartyProg G β} (hq : Quiet q) (f : β → Steps G α) :
    worth exact h (OptionT.lift q >>= f) s g = mean (lawD exact q) fun x => worth exact h (f x) s g := by
  rw [worth_lift_bind, flows_quiet h hq, mean_map]
theorem worth_guard_bind (c : Prop) [Decidable c] (f : Unit → Steps G α) :
    worth exact h (guard c >>= f) s g = if c then worth exact h (f ()) s g else 0 := by
  rw [worth_bind, worth, flows_run_guard, mean_pure]; split <;> rfl
theorem worth_le_one (p : Steps G α) (hg : ∀ a s, g a s ≤ 1) : worth exact h p s g ≤ 1 :=
  mean_le_one _ fun r => by
    obtain ⟨_ | a, s'⟩ := r
    · exact zero_le
    · exact hg a s'
theorem worth_mono (p : Steps G α) {g' : α → σ → ℝ≥0∞} (hg : ∀ a s, g a s ≤ g' a s) :
    worth exact h p s g ≤ worth exact h p s g' :=
  mean_mono _ fun r _ => by
    obtain ⟨_ | a, s'⟩ := r
    · exact le_rfl
    · exact hg a s'
end
end MoulinBlock.Engine
