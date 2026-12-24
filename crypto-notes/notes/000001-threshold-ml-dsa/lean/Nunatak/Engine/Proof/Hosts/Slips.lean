import Nunatak.Engine.Proof.Hosts.Tools
/-! # Slips only grow

Each step of the engine over operations that only add slips only adds slips: the list of slips of a result has the list of
the state before it as a prefix. So a dead state stays dead. The engine's own operations over any hook only add slips. -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

section Slips
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type}

/-- Each operation that gives back the engine's state only adds slips. -/
structure Ops.AddsSlips (o : Ops F M W Q R σ) : Prop where
  ora : ∀ y z s, Leaves (fun r => z.slips <+: r.2.1.slips) (o.ora y (z, s))
  seeds : ∀ rq sd z s, Leaves (fun r => z.slips <+: r.2.1.slips) (o.seeds rq sd (z, s))
  deal : ∀ rq t₁ t₂ z s, Leaves (fun r => z.slips <+: r.2.1.slips) (o.deal rq t₁ t₂ (z, s))
  part : ∀ i r rq sd x mac z s, Leaves (fun r => z.slips <+: r.2.1.slips) (o.part i r rq sd x mac (z, s))
  take : ∀ i r b z s, Leaves (fun r => z.slips <+: r.2.1.slips) (o.take i r b (z, s))

theorem RState.slips_slip (z : RState F M) (k : SlipKind) (b : Prop) : z.slips <+: (z.slip k b).slips := by
  unfold RState.slip; split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _
theorem RState.slips_failRun (z : RState F M) (i : ℕ) (r : Run F M) : (z.failRun i r).slips = z.slips := by
  unfold RState.failRun; split_ifs <;> rfl
theorem RState.slips_named (z : RState F M) (rq : Request) (sd : Sid) : z.slips <+: (z.named rq sd).slips := by
  unfold RState.named; split_ifs
  · exact RState.slips_slip (z.reads rq.plan) _ _
  · exact RState.slips_slip z _ _

/-- **Slips only grow** along each step of the engine over operations that only add slips. -/
theorem engineWith_slips (c : Corruption) (o : Ops F M W Q R σ) (ho : o.AddsSlips) (x : (W.Q ⊕ Call F M) ⊕ RAsk F M)
    (z : RState F M) (s : σ) : Leaves (fun r => z.slips <+: r.2.1.slips) (engineWith c o x (z, s)) := by
  rcases x with y | x
  · exact ho.ora y z s
  cases x with
  | start plan =>
    show Leaves _ (if _ then _ else _)
    split_ifs
    · exact leaves_bind_all _ fun n => leaves_pure (RState.slips_slip _ _ _)
    · exact leaves_pure (List.prefix_refl _)
  | join plan n₁ =>
    show Leaves _ (if _ then _ else _)
    split_ifs
    · refine leaves_bind_all _ fun n => leaves_bind_all _ fun p => ?_
      obtain ⟨sd, s'⟩ := p
      refine leaves_bind_of (ho.seeds _ _ _ s') fun q hq => ?_
      obtain ⟨seed, z', s''⟩ := q
      exact leaves_pure (((RState.slips_slip _ _ _).trans (RState.slips_named _ _ _)).trans hq)
    · exact leaves_pure (List.prefix_refl _)
  | adopt i n₂ =>
    simp only [engineWith]
    split
    · split_ifs
      · refine leaves_bind_all _ fun p => ?_
        obtain ⟨sd, s'⟩ := p
        refine leaves_bind_of (ho.seeds _ _ _ s') fun q hq => ?_
        obtain ⟨seed, z', s''⟩ := q
        exact leaves_pure ((RState.slips_named _ _ _).trans hq)
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
  | deal rq t₁ t₂ =>
    simp only [engineWith]
    split_ifs
    · exact ho.deal _ _ _ _ _
    · exact leaves_pure (List.prefix_refl _)
  | part i x mac =>
    simp only [engineWith]
    split
    · split
      · split_ifs
        · exact ho.part _ _ _ _ _ _ _ _
        · exact leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
  | body i b =>
    simp only [engineWith]
    split
    · split
      · split_ifs
        · exact ho.take _ _ _ _ _
        · exact leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
  | relay i =>
    simp only [engineWith]
    split
    · split
      · split_ifs
        · exact leaves_pure (List.prefix_refl _)
        · split
          · split
            · split_ifs
              · exact ho.take _ _ _ _ _
              · exact leaves_pure (by rw [RState.slips_failRun])
            · exact leaves_pure (List.prefix_refl _)
          · exact leaves_pure (List.prefix_refl _)
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
  | sign x =>
    cases x
    all_goals first
      | exact leaves_pure (List.prefix_refl _)
      | exact leaves_map _ (leaves_true (fun _ => List.prefix_refl _) _)
  | spoil i =>
    simp only [engineWith]
    split
    · split_ifs
      · exact leaves_pure (by rw [RState.slips_failRun])
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
  | view i => exact leaves_pure (List.prefix_refl _)
  | onlineKey i =>
    simp only [engineWith]
    split
    · split
      · refine leaves_bind_of (ho.seeds _ _ _ s) fun q hq => ?_
        obtain ⟨seed, z', s'⟩ := q
        exact leaves_pure hq
      · exact leaves_pure (List.prefix_refl _)
    · exact leaves_pure (List.prefix_refl _)
end Slips
end Nunatak.Engine
