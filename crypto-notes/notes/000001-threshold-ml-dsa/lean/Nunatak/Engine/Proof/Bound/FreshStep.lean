import Nunatak.Engine.Proof.Bound.Shape
/-! # One step of the engine and the slips of kind fresh

On every path, an ask other than a start or a join adds no slip of kind fresh and no run. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine

section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ)
  (A : Mat) (c : Corruption) (piece : Party → ModPair)

theorem takeBody_freshKeeps (z : RState F M) (i : ℕ) (r : Run F M) (b : Body F) (s : σ) :
    Leaves (fun x => FreshKeeps z x.2.1) (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  split
  · split
    · refine leaves_bind_with (seedsZ_freshKeeps h c _ _ z s) fun a ha => ?_
      rcases a with ⟨seed, z₁, s₁⟩
      dsimp only
      refine leaves_bind_of fun y => ?_
      rcases y with ⟨⟨out, st⟩, s₂⟩
      dsimp only
      have k : ∀ b₁ b₂ b₃ : Prop, FreshKeeps z (((z₁.slip .coin b₁).slip .dealerRel b₂).slip .signerRel b₃) :=
        fun b₁ b₂ b₃ => ha.trans (((freshKeeps_slip _ (by decide) b₁).trans (freshKeeps_slip _ (by decide) b₂)).trans
          (freshKeeps_slip _ (by decide) b₃))
      split
      · exact leaves_pure_of (by
          split_ifs
          · exact (k _ _ _).trans (freshKeeps_setRun _ _ _)
          · exact ((k _ _ _).trans (freshKeeps_setRun _ _ _)).trans (freshKeeps_drop _ _ _))
      · split_ifs
        · refine leaves_bind_of fun y => ?_
          exact leaves_pure_of (((((k _ _ _).trans (freshKeeps_setRun _ _ _)).trans (freshKeeps_keep _ _ _))).trans
            (freshKeeps_join _ _ _ _))
        · exact leaves_pure_of (((k _ _ _).trans (freshKeeps_setRun _ _ _)).trans (freshKeeps_keep _ _ _))
        · exact leaves_pure_of ((k _ _ _).trans (freshKeeps_setRun _ _ _))
    · exact leaves_pure_of (FreshKeeps.refl z)
  · exact leaves_pure_of (FreshKeeps.refl z)

theorem engine_freshKeeps (x : FAsk F M W) (hx : FAsk.isRun x = false) (z : RState F M) (s : σ) :
    Leaves (fun r => FreshKeeps z r.2.1) (engine h A c piece x (z, s)) := by
  rcases x with y | x
  · show Leaves _ (h.ora y s >>= _)
    refine leaves_bind_of fun a => ?_
    rcases a with ⟨r, s'⟩
    dsimp only
    refine leaves_pure_of (FreshKeeps.trans ?_ (freshKeeps_keyCheck _ _))
    split
    · exact freshKeeps_named _ _ _
    · exact ⟨id, le_rfl⟩
    · exact ⟨id, le_rfl⟩
    · exact FreshKeeps.refl z
  · cases x with
    | start plan => simp [FAsk.isRun] at hx
    | join plan n₁ => simp [FAsk.isRun] at hx
    | adopt i n₂ =>
      simp only [engine]
      split
      · split
        · refine leaves_bind_of fun a => ?_
          rcases a with ⟨sd, s₁⟩
          dsimp only
          refine leaves_bind_with (seedsZ_freshKeeps h c _ _ _ s₁) fun b hb => ?_
          rcases b with ⟨seed, z₁, s₂⟩
          exact leaves_pure_of (((freshKeeps_named _ _ _).trans hb).trans (freshKeeps_setRun _ _ _))
        · exact leaves_pure_of (FreshKeeps.refl z)
      · exact leaves_pure_of (FreshKeeps.refl z)
    | deal rq t₁ t₂ =>
      simp only [engine]
      split_ifs
      · refine leaves_bind_of fun a => ?_
        rcases a with ⟨sd, s₁⟩
        dsimp only
        refine leaves_bind_with (seedsZ_freshKeeps h c _ _ _ s₁) fun b hb => ?_
        rcases b with ⟨seed, z₁, s₂⟩
        dsimp only
        split_ifs
        · refine leaves_bind_of fun d => ?_
          rcases d with ⟨out, s₃⟩
          exact leaves_pure_of (((freshKeeps_named _ _ _).trans hb).trans ⟨id, le_rfl⟩)
        · exact leaves_pure_of ((freshKeeps_named _ _ _).trans hb)
      · exact leaves_pure_of (FreshKeeps.refl z)
    | part i x mac =>
      rcases x with p | p <;> simp only [engine] <;> split
      all_goals first
        | exact leaves_pure_of (FreshKeeps.refl z)
        | skip
      all_goals split
      all_goals first
        | exact leaves_pure_of (FreshKeeps.refl z)
        | skip
      all_goals split
      all_goals first
        | exact leaves_pure_of (FreshKeeps.refl z)
        | skip
      all_goals
        refine leaves_bind_with (seedsZ_freshKeeps h c _ _ _ s) fun b hb => ?_
        rcases b with ⟨seed, z₁, s₂⟩
        dsimp only
        refine leaves_bind_of fun d => ?_
        rcases d with ⟨mac', s₃⟩
        dsimp only
        have k : ∀ b : Prop, FreshKeeps z (z₁.slip .part b) := fun b => hb.trans (freshKeeps_slip _ (by decide) b)
        split
        · refine leaves_bind_of fun e => ?_
          rcases e with ⟨gs, s₄⟩
          dsimp only
          split
          · refine leaves_bind_of fun f => ?_
            rcases f with ⟨⟨out, st⟩, s₅⟩
            exact leaves_pure_of ((k _).trans (freshKeeps_setRun _ _ _))
          · exact leaves_pure_of ((k _).trans (freshKeeps_setRun _ _ _))
        · exact leaves_pure_of ((k _).trans (freshKeeps_setRun _ _ _))
    | body i b =>
      simp only [engine]
      split
      · split
        · split_ifs
          · exact takeBody_freshKeeps h A c piece z _ _ b s
          · exact leaves_pure_of (FreshKeeps.refl z)
        · exact leaves_pure_of (FreshKeeps.refl z)
      · exact leaves_pure_of (FreshKeeps.refl z)
    | relay i =>
      simp only [engine]
      split
      · split
        · split_ifs
          · exact leaves_pure_of (FreshKeeps.refl z)
          · split
            · split
              · split_ifs
                · exact takeBody_freshKeeps h A c piece z _ _ _ s
                · exact leaves_pure_of (freshKeeps_failRun _ _ _)
              · exact leaves_pure_of (FreshKeeps.refl z)
            · exact leaves_pure_of (FreshKeeps.refl z)
        · exact leaves_pure_of (FreshKeeps.refl z)
      · exact leaves_pure_of (FreshKeeps.refl z)
    | sign y =>
      cases y <;> simp only [engine] <;>
        first
        | exact leaves_pure_of (FreshKeeps.refl z)
        | exact leaves_map_of fun _ => FreshKeeps.refl z
    | spoil i =>
      simp only [engine]
      split
      · split_ifs
        · exact leaves_pure_of (freshKeeps_failRun _ _ _)
        · exact leaves_pure_of (FreshKeeps.refl z)
      · exact leaves_pure_of (FreshKeeps.refl z)
    | view i =>
      simp only [engine]
      repeat' (first | exact leaves_pure_of (FreshKeeps.refl z) | split)
    | onlineKey i =>
      simp only [engine]
      split
      · split
        · refine leaves_bind_with (seedsZ_freshKeeps h c _ _ _ s) fun b hb => ?_
          rcases b with ⟨seed, z₁, s₂⟩
          exact leaves_pure_of hb
        · exact leaves_pure_of (FreshKeeps.refl z)
      · exact leaves_pure_of (FreshKeeps.refl z)
/-- What a start or a join does on the path of its fresh bytes `nb`: a slip of kind fresh only if `nb` is the own bytes
of a run, and at most one run more. -/
def FreshDraw (z : RState F M) (nb : B32) (z' : RState F M) : Prop :=
  (SlipKind.fresh ∈ z'.slips → SlipKind.fresh ∈ z.slips ∨ ∃ r ∈ z.runs, r.own = nb) ∧
    z'.runs.length ≤ z.runs.length + 1

theorem engine_run (x : FAsk F M W) (hx : FAsk.isRun x = true) (z : RState F M) (s : σ) :
    ∃ (g : Prop) (_ : Decidable g) (d : Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M) x)
      (K : B32 → Prog Q R (Two (Two W.R (Call.Reply F M)) (RAsk.Reply F M) x × (RState F M × σ))),
      engine h A c piece x (z, s) = (if g then sample (unif B32) >>= K else pure (d, (z, s))) ∧
      ∀ nb, Leaves (fun r => FreshDraw z nb r.2.1) (K nb) := by
  rcases x with y | x
  · simp [FAsk.isRun] at hx
  · cases x with
    | start plan =>
      refine ⟨_, inferInstance, none, _, rfl, fun nb => leaves_pure_of ⟨fun e => ?_, ?_⟩⟩
      · simp only [RState.reads] at e
        rcases (mem_slip_slips z _ _).1 e with e | e
        · exact Or.inl e
        · exact Or.inr e.1
      · simp [RState.reads]
    | join plan n₁ =>
      refine ⟨_, inferInstance, none, _, rfl, fun nb => ?_⟩
      refine leaves_bind_of fun a => ?_
      rcases a with ⟨sd, s₁⟩
      dsimp only
      refine leaves_bind_with (seedsZ_freshKeeps h c _ _ _ s₁) fun b hb => ?_
      rcases b with ⟨seed, z₃, s₂⟩
      have hn := (freshKeeps_named (z.slip .fresh (∃ r ∈ z.runs, r.own = nb)) ⟨plan, n₁, nb⟩ sd).trans hb
      refine leaves_pure_of ⟨fun e => ?_, ?_⟩
      · rcases (mem_slip_slips z _ _).1 (hn.1 e) with e | e
        · exact Or.inl e
        · exact Or.inr e.1
      · have := hn.2
        simp only [slip_runs] at this
        simp only [List.length_append, List.length_singleton]
        omega
    | _ => simp [FAsk.isRun] at hx
end
end Nunatak.Engine.Bound
