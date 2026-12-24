import Nunatak.Engine.Proof.Bound.Shape
/-! # A relation of states that every step but a few keeps

Let a relation of the engine's states be kept by each operation that an ask applies other than the naming of a request, a
slip of a kind that it tracks and the adding of a run. Then every ask other than a start, a join, an adoption, the dealer's
answer and a call of the name oracle keeps it on every path; and if naming keeps it too, so do the adoption, the dealer's
answer and the call of the name oracle. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine

variable {F : Field₂} {M : EtaMac}
/-- The operations that keep a relation of states, with its reflexivity and transitivity. -/
structure KeepOps (Rel : RState F M → RState F M → Prop) : Prop where
  refl : ∀ z, Rel z z
  trans : ∀ {z z' z''}, Rel z z' → Rel z' z'' → Rel z z''
  keyCheck : ∀ z hid, Rel z (z.keyCheck hid)
  known : ∀ z c rq sd seed, Rel z (z.known c rq sd seed)
  coin : ∀ z b, Rel z (z.slip .coin b)
  dealerRel : ∀ z b, Rel z (z.slip .dealerRel b)
  signerRel : ∀ z b, Rel z (z.slip .signerRel b)
  setRun : ∀ z i r, Rel z (z.setRun i r)
  drop : ∀ z p plan, Rel z (z.drop p plan)
  keep : ∀ z r I, Rel z (z.keep r I)
  join : ∀ z rq sd idx, Rel z (z.join rq sd idx)
  forgerKeys : ∀ z k, Rel z { z with forgerKeys := z.forgerKeys ++ [k] }

/-- The relation is kept by a slip of kind part. -/
def PartOps (Rel : RState F M → RState F M → Prop) : Prop := ∀ z b, Rel z (z.slip .part b)
/-- An ask that neither names a request nor adds a run. -/
def FAsk.plainAsk {W : World} : FAsk F M W → Bool
  | .inl (.inr (.sid _)) | .inr (.start _) | .inr (.join ..) | .inr (.adopt ..) | .inr (.deal ..) => false
  | _ => true

section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {Rel : RState F M → RState F M → Prop} (ops : KeepOps Rel)
  {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
  (piece : Party → ModPair)
include ops

theorem KeepOps.failRun (z : RState F M) (i : ℕ) (r : Run F M) : Rel z (z.failRun i r) := by
  unfold RState.failRun; split_ifs
  · exact ops.setRun _ _ _
  · exact ops.trans (ops.setRun _ _ _) (ops.drop _ _ _)

theorem seedsZ_keeps (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    Leaves (fun r => Rel z r.2.1) (h.seedsZ c rq sd z s) := by
  unfold Hook.seedsZ
  exact leaves_bind_of fun a => leaves_pure_of (ops.trans (ops.known _ _ _ _ _) (ops.keyCheck _ _))

theorem takeBody_keeps (z : RState F M) (i : ℕ) (r : Run F M) (b : Body F) (s : σ) :
    Leaves (fun x => Rel z x.2.1) (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  split
  · split
    · refine leaves_bind_with (seedsZ_keeps ops h c _ _ z s) fun a ha => ?_
      rcases a with ⟨seed, z₁, s₁⟩
      dsimp only
      refine leaves_bind_of fun y => ?_
      rcases y with ⟨⟨out, st⟩, s₂⟩
      dsimp only
      have k : ∀ b₁ b₂ b₃ : Prop, Rel z (((z₁.slip .coin b₁).slip .dealerRel b₂).slip .signerRel b₃) :=
        fun b₁ b₂ b₃ => ops.trans ha (ops.trans (ops.trans (ops.coin _ b₁) (ops.dealerRel _ b₂)) (ops.signerRel _ b₃))
      split
      · exact leaves_pure_of (by
          split_ifs
          · exact ops.trans (k _ _ _) (ops.setRun _ _ _)
          · exact ops.trans (ops.trans (k _ _ _) (ops.setRun _ _ _)) (ops.drop _ _ _))
      · split_ifs
        · refine leaves_bind_of fun y => ?_
          exact leaves_pure_of (ops.trans (ops.trans (ops.trans (k _ _ _) (ops.setRun _ _ _)) (ops.keep _ _ _))
            (ops.join _ _ _ _))
        · exact leaves_pure_of (ops.trans (ops.trans (k _ _ _) (ops.setRun _ _ _)) (ops.keep _ _ _))
        · exact leaves_pure_of (ops.trans (k _ _ _) (ops.setRun _ _ _))
    · exact leaves_pure_of (ops.refl z)
  · exact leaves_pure_of (ops.refl z)

theorem engine_keeps (x : FAsk F M W) (hx : FAsk.plainAsk x = true)
    (hp : ∀ i y mac, x = Sum.inr (RAsk.part i y mac) → PartOps Rel) (z : RState F M) (s : σ) :
    Leaves (fun r => Rel z r.2.1) (engine h A c piece x (z, s)) := by
  rcases x with y | x
  · show Leaves _ (h.ora y s >>= _)
    refine leaves_bind_of fun a => ?_
    rcases a with ⟨r, s'⟩
    dsimp only
    refine leaves_pure_of (ops.trans ?_ (ops.keyCheck _ _))
    rcases y with q | y
    · exact ops.refl z
    · cases y with
      | sid rq => simp [FAsk.plainAsk] at hx
      | digest salt sd x => exact ops.forgerKeys _ _
      | mac k x => exact ops.forgerKeys _ _
      | coin s₀ gs cs => exact ops.refl z
      | weights w => exact ops.refl z
  · cases x with
    | start plan => simp [FAsk.plainAsk] at hx
    | join plan n₁ => simp [FAsk.plainAsk] at hx
    | adopt i n₂ => simp [FAsk.plainAsk] at hx
    | deal rq t₁ t₂ => simp [FAsk.plainAsk] at hx
    | part i x mac =>
      have hpo := hp i x mac rfl
      rcases x with p | p <;> simp only [engine] <;> split
      all_goals first
        | exact leaves_pure_of (ops.refl z)
        | skip
      all_goals split
      all_goals first
        | exact leaves_pure_of (ops.refl z)
        | skip
      all_goals split
      all_goals first
        | exact leaves_pure_of (ops.refl z)
        | skip
      all_goals
        refine leaves_bind_with (seedsZ_keeps ops h c _ _ _ s) fun b hb => ?_
        rcases b with ⟨seed, z₁, s₂⟩
        dsimp only
        refine leaves_bind_of fun d => ?_
        rcases d with ⟨mac', s₃⟩
        dsimp only
        have k : ∀ b : Prop, Rel z (z₁.slip .part b) := fun b => ops.trans hb (hpo _ b)
        split
        · refine leaves_bind_of fun e => ?_
          rcases e with ⟨gs, s₄⟩
          dsimp only
          split
          · refine leaves_bind_of fun f => ?_
            rcases f with ⟨⟨out, st⟩, s₅⟩
            exact leaves_pure_of (ops.trans (k _) (ops.setRun _ _ _))
          · exact leaves_pure_of (ops.trans (k _) (ops.setRun _ _ _))
        · exact leaves_pure_of (ops.trans (k _) (ops.setRun _ _ _))
    | body i b =>
      simp only [engine]
      repeat' (first
        | exact leaves_pure_of (ops.refl z)
        | exact takeBody_keeps ops h A c piece z _ _ _ s
        | split)
    | relay i =>
      simp only [engine]
      repeat' (first
        | exact leaves_pure_of (ops.refl z)
        | exact leaves_pure_of (ops.failRun _ _ _)
        | exact takeBody_keeps ops h A c piece z _ _ _ s
        | split)
    | sign y =>
      cases y <;> simp only [engine] <;>
        first
        | exact leaves_pure_of (ops.refl z)
        | exact leaves_map_of fun _ => ops.refl z
    | spoil i =>
      simp only [engine]
      repeat' (first
        | exact leaves_pure_of (ops.refl z)
        | exact leaves_pure_of (ops.failRun _ _ _)
        | split)
    | view i =>
      simp only [engine]
      repeat' (first | exact leaves_pure_of (ops.refl z) | split)
    | onlineKey i =>
      simp only [engine]
      repeat' (first
        | exact leaves_pure_of (ops.refl z)
        | exact leaves_bind_with (seedsZ_keeps ops h c _ _ _ s) fun b hb => leaves_pure_of hb
        | split)
end

/-- The operations of the asks that name a request or add a run, beside those of `KeepOps`. -/
structure KeepAllOps (Rel : RState F M → RState F M → Prop) extends KeepOps Rel : Prop where
  named : ∀ z rq sd, Rel z (z.named rq sd)
  fresh : ∀ z b, Rel z (z.slip .fresh b)
  reads : ∀ z p, Rel z (z.reads p)
  addRun : ∀ z r, Rel z { z with runs := z.runs ++ [r] }

/-- The relation is kept by a new entry of the dealer's answers. -/
def DealtOps (Rel : RState F M → RState F M → Prop) : Prop := ∀ z d, Rel z { z with dealt := z.dealt ++ [d] }

section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {Rel : RState F M → RState F M → Prop} (ops : KeepAllOps Rel)
  {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
  (piece : Party → ModPair)
include ops

/-- **Every ask keeps the relation**, if naming and adding runs keep it too, and a part ask keeps it if a part slip does. -/
theorem engine_keeps_all (x : FAsk F M W) (hp : ∀ i y mac, x = Sum.inr (RAsk.part i y mac) → PartOps Rel)
    (hd : ∀ rq t₁ t₂, x = Sum.inr (RAsk.deal rq t₁ t₂) → DealtOps Rel)
    (z : RState F M) (s : σ) : Leaves (fun r => Rel z r.2.1) (engine h A c piece x (z, s)) := by
  by_cases hx : FAsk.plainAsk x = true
  · exact engine_keeps ops.toKeepOps h A c piece x hx hp z s
  rcases x with y | x
  · rcases y with q | y
    · simp [FAsk.plainAsk] at hx
    · cases y
      case sid rq =>
        show Leaves _ (h.ora _ s >>= _)
        refine leaves_bind_of fun a => ?_
        rcases a with ⟨r, s'⟩
        exact leaves_pure_of (ops.trans (ops.named _ _ _) (ops.keyCheck _ _))
      all_goals simp [FAsk.plainAsk] at hx
  · cases x
    case start plan =>
      simp only [engine]
      split_ifs
      · exact leaves_bind_of fun n => leaves_pure_of
          (ops.trans (ops.trans (ops.fresh _ _) (ops.reads _ _)) (ops.addRun _ _))
      · exact leaves_pure_of (ops.refl z)
    case join plan n₁ =>
      simp only [engine]
      split_ifs
      · refine leaves_bind_of fun n => leaves_bind_of fun a => ?_
        rcases a with ⟨sd, s₁⟩
        dsimp only
        refine leaves_bind_with (seedsZ_keeps ops.toKeepOps h c _ _ _ s₁) fun b hb => ?_
        rcases b with ⟨seed, z₁, s₂⟩
        exact leaves_pure_of (ops.trans (ops.trans (ops.trans (ops.fresh _ _) (ops.named _ _ _)) hb) (ops.addRun _ _))
      · exact leaves_pure_of (ops.refl z)
    case adopt i n₂ =>
      simp only [engine]
      split
      · split_ifs
        · refine leaves_bind_of fun a => ?_
          rcases a with ⟨sd, s₁⟩
          dsimp only
          refine leaves_bind_with (seedsZ_keeps ops.toKeepOps h c _ _ _ s₁) fun b hb => ?_
          rcases b with ⟨seed, z₁, s₂⟩
          exact leaves_pure_of (ops.trans (ops.trans (ops.named _ _ _) hb) (ops.setRun _ _ _))
        · exact leaves_pure_of (ops.refl z)
      · exact leaves_pure_of (ops.refl z)
    case deal rq t₁ t₂ =>
      have hdo := hd rq t₁ t₂ rfl
      simp only [engine]
      split_ifs
      · refine leaves_bind_of fun a => ?_
        rcases a with ⟨sd, s₁⟩
        dsimp only
        refine leaves_bind_with (seedsZ_keeps ops.toKeepOps h c _ _ _ s₁) fun b hb => ?_
        rcases b with ⟨seed, z₁, s₂⟩
        dsimp only
        split_ifs
        · refine leaves_bind_of fun d => ?_
          rcases d with ⟨out, s₃⟩
          exact leaves_pure_of (ops.trans (ops.trans (ops.named _ _ _) hb) (hdo _ _))
        · exact leaves_pure_of (ops.trans (ops.named _ _ _) hb)
      · exact leaves_pure_of (ops.refl z)
    all_goals simp [FAsk.plainAsk] at hx
end
end Nunatak.Engine.Bound
