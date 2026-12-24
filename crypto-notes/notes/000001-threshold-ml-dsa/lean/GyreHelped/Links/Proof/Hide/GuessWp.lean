import GyreHelped.Links.Proof.Hide.Defs
/-! # What a program of reads does to the hidden keys of ends and to the log, on every path -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Function Common Common.Channels Net
variable [Slots] {N : Net} {κ : Capsule Key} {α β ι : Type}

abbrev Marks (N : Net) (κ : Capsule Key) := Hd N × Log₃ N κ
/-- The keys and the log after a call. -/
def note (u : Marks N κ) : SCall N κ → Marks N κ
  | .inl a@(.gk e _ _ h) => (update u.1 e (some h), (a, u.1) :: u.2)
  | .inl a => (u.1, (a, u.1) :: u.2)
  | .inr a => (u.1, (a, u.1) :: u.2)
/-- On every path, the result and the notes at the end meet `Q`. -/
def Wp (Q : α → Marks N κ → Prop) : SCode N κ α → Marks N κ → Prop
  | .ret a, u => Q a u
  | .draw _ k, u => ∀ b, Wp Q (k b) u
  | .ask x k, u => ∀ r, Wp Q (k r) (note u x)
theorem host₃_note (x : SCall N κ) (u : Marks N κ × Tab₃ N κ) : ∀ r ∈ (host₃ x u).support, r.2.1 = note u.1 x := by
  intro r hr
  rcases x with a | a
  · cases a <;> simp only [host₃, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr <;>
      first | (obtain ⟨_, -, rfl⟩ := hr; rfl) | (subst hr; rfl)
  · simp only [host₃, PMF.mem_support_pure_iff] at hr; subst hr; rfl
namespace Wp
variable {Q Q' : α → Marks N κ → Prop} {c : SCode N κ α} {u : Marks N κ}
theorem holds (h : Wp Q c u) (T : Tab₃ N κ) : ∀ r ∈ (lawWith host₃ c (u, T)).support, Q r.1 r.2.1 := by
  induction c generalizing u T with
  | ret a => intro r hr; rw [show Prog.ret a = pure a from rfl, mem_lawWith_pure] at hr; subst hr; exact h
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hb
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have e := host₃_note x (u, T) y hy
    obtain ⟨y₁, y₂, y₃⟩ := y
    dsimp only at e hb; subst e
    exact ih y₁ (h y₁) y₃ r hb
theorem mono (h : Wp Q c u) (i : ∀ a u, Q a u → Q' a u) : Wp Q' c u := by
  induction c generalizing u with
  | ret a => exact i _ _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem pure_iff {a : α} : Wp Q (pure a) u ↔ Q a u := Iff.rfl
theorem bind_iff {c : SCode N κ β} {f : β → SCode N κ α} : Wp Q (c >>= f) u ↔ Wp (fun b u' => Wp Q (f b) u') c u := by
  induction c generalizing u with
  | ret a => exact Iff.rfl
  | draw l k ih => exact forall_congr' fun b => ih b
  | ask x k ih => exact forall_congr' fun r => ih r
theorem map_iff {c : SCode N κ β} {f : β → α} : Wp Q (f <$> c) u ↔ Wp (fun b u' => Q (f b) u') c u := bind_iff
theorem bind {c : SCode N κ β} {f : β → SCode N κ α} {P : β → Marks N κ → Prop} (h : Wp P c u)
    (hf : ∀ b u', P b u' → Wp Q (f b) u') : Wp Q (c >>= f) u := bind_iff.2 (h.mono hf)
theorem rd_iff {a : Read N κ} {Q : a.Ans → Marks N κ → Prop} : Wp Q (rd a) u ↔ ∀ r, Q r (note u (.inl a)) := Iff.rfl
theorem skip_iff {a : Read N κ} {Q : Unit → Marks N κ → Prop} : Wp Q (skip a) u ↔ ∀ r, Q r (note u (.inr a)) := Iff.rfl
theorem sample_iff {l : PMF α} : Wp Q (sample l) u ↔ ∀ r, Q r u := Iff.rfl
/-- A loop with an invariant, where what each part gives is kept by the other parts. -/
theorem each {I : Marks N κ → Prop} {P : ι → β → Marks N κ → Prop} {f : ι → SCode N κ β}
    (step : ∀ i u, I u → Wp (fun b u' => I u' ∧ P i b u' ∧ ∀ j ≠ i, ∀ b', P j b' u → P j b' u') (f i) u)
    {n : ℕ} (g : Fin n → ι) (hg : Injective g) (hu : I u) :
    Wp (fun v u' => I u' ∧ (∀ k, P (g k) (v k) u') ∧ ∀ j, (∀ k, g k ≠ j) → ∀ b', P j b' u → P j b' u')
      (Common.each n fun k => f (g k)) u := by
  induction n generalizing u with
  | zero => exact ⟨hu, fun k => k.elim0, fun _ _ _ h => h⟩
  | succ n ih =>
    rw [each_succ]
    refine (step (g 0) u hu).bind fun b u₁ ⟨h1, h2, h3⟩ => ?_
    refine (ih (fun k => g k.succ) (fun a b e => Fin.succ_injective _ (hg e)) h1).bind fun v u₂ ⟨e1, e2, e3⟩ => ?_
    refine ⟨e1, fun k => k.cases (e3 _ (fun k e => Fin.succ_ne_zero k (hg e)) _ h2) e2, fun j hj b' h => ?_⟩
    exact e3 j (fun k => hj _) b' (h3 j (hj 0).symm b' h)
theorem eachOf [Fintype ι] {I : Marks N κ → Prop} {P : ι → β → Marks N κ → Prop} {f : ι → SCode N κ β}
    (step : ∀ i u, I u → Wp (fun b u' => I u' ∧ P i b u' ∧ ∀ j ≠ i, ∀ b', P j b' u → P j b' u') (f i) u) (hu : I u) :
    Wp (fun v u' => I u' ∧ ∀ i, P i (v i) u') (Links.eachOf f) u := by
  unfold Links.eachOf
  refine map_iff.2 ((each step _ (Fintype.equivFin ι).symm.injective hu).mono fun v u' h => ⟨h.1, fun i => ?_⟩)
  simpa using h.2.1 (Fintype.equivFin ι i)
theorem peers {I : Marks N κ → Prop} {P : N.P → β → Marks N κ → Prop} {a : N.P} {f : N.P → SCode N κ β}
    (step : ∀ i ∈ N.members.erase a, ∀ u, I u →
      Wp (fun b u' => I u' ∧ P i b u' ∧ ∀ j ≠ i, ∀ b', P j b' u → P j b' u') (f i) u) (hu : I u) :
    Wp (fun v u' => I u' ∧ ∀ i, (i ∈ N.members.erase a → ∃ b, v i = some b ∧ P i b u') ∧ (i ∉ N.members.erase a → v i = none))
      (Net.peers a f) u := by
  unfold Net.peers
  refine eachOf (P := fun i o u' => (i ∈ N.members.erase a → ∃ b, o = some b ∧ P i b u') ∧ (i ∉ N.members.erase a → o = none))
    (fun i u hu => ?_) hu
  split
  · next h =>
    refine map_iff.2 ((step i h u hu).mono fun b u' ⟨h1, h2, h3⟩ => ⟨h1, ⟨fun _ => ⟨b, rfl, h2⟩, fun e => (e h).elim⟩, ?_⟩)
    exact fun j hj o ⟨e1, e2⟩ => ⟨fun m => (e1 m).imp fun b e => ⟨e.1, h3 j hj b e.2⟩, e2⟩
  · next h => exact ⟨hu, ⟨fun e => (h e).elim, fun _ => rfl⟩, fun _ _ _ h => h⟩
end Wp
end GyreHelped.Links.Hide
