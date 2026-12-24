import Nunatak.Engine.Proof.Slips.SignerTools
import Nunatak.Engine.Statement.Real
/-! # Slips only grow

Over any hook, a step of the engine only adds slips at the end of the list, and with no corrupt party it adds none for a false
relation of a signer. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

theorem slips_slip (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).slips = if b then z.slips ++ [k] else z.slips := by
  unfold RState.slip; split_ifs <;> rfl
/-- The slips `l'` extend `l`, and if `q` holds they hold no new slip for a false relation of a signer. -/
def Grows (q : Prop) (l l' : List SlipKind) : Prop := l <+: l' ∧ (q → SlipKind.signerRel ∈ l' → SlipKind.signerRel ∈ l)
theorem Grows.refl (q : Prop) (l : List SlipKind) : Grows q l l := ⟨List.prefix_refl _, fun _ => id⟩
theorem Grows.trans {q : Prop} {l l' l'' : List SlipKind} (h : Grows q l l') (h' : Grows q l' l'') : Grows q l l'' :=
  ⟨h.1.trans h'.1, fun k e => h.2 k (h'.2 k e)⟩
theorem grows_slip {q : Prop} (z : RState F M) {k : SlipKind} {b : Prop} (h : q → b → k ≠ .signerRel) :
    Grows q z.slips (z.slip k b).slips := by
  rw [slips_slip]
  split_ifs with hb
  · refine ⟨List.prefix_append _ _, fun hq e => ?_⟩
    rcases List.mem_append.1 e with e | e
    · exact e
    · exact absurd (List.mem_singleton.1 e).symm (h hq hb)
  · exact Grows.refl ..
theorem grows_named (q : Prop) (z : RState F M) (rq : Request) (sd : Sid) : Grows q z.slips (z.named rq sd).slips := by
  unfold RState.named
  split_ifs
  · exact grows_slip (z.reads rq.plan) fun _ _ => by decide
  · exact grows_slip z fun _ _ => by decide
theorem grows_keyCheck (q : Prop) (z : RState F M) (l : List B32) : Grows q z.slips (z.keyCheck l).slips :=
  grows_slip z fun _ _ => by decide
theorem slips_failRun (z : RState F M) (i : ℕ) (r : Run F M) : (z.failRun i r).slips = z.slips := by
  unfold RState.failRun; split_ifs <;> rfl

variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ) (A : Mat) (c : Corruption) (piece : Party → ModPair)
theorem seedsZ_grows (q : Prop) (rq : Request) (sd : Sid) (z : RState F M) (s : σ) :
    Leaves (fun r => Grows q z.slips r.2.1.slips) (h.seedsZ c rq sd z s) :=
  lv_seq _ fun _ => lv_pure (grows_keyCheck q (z.known c rq sd _) _)
theorem takeBody_grows (z : RState F M) (i : ℕ) (r : Run F M) (b : Body F) (s : σ) :
    Leaves (fun y => Grows (¬ c.active = true) z.slips y.2.1.slips) (z.takeBody h A c piece i r b s) := by
  unfold RState.takeBody
  split
  · refine lv_ite (fun _ => ?_) fun _ => lv_pure (Grows.refl ..)
    refine lv_bind (seedsZ_grows h c (¬ c.active = true) _ _ z s) fun ⟨seed, z', s'⟩ hz => lv_seq _ fun ⟨⟨out, st⟩, s''⟩ => ?_
    have k := fun b₁ b₂ b₃ (hb : ¬ c.active = true → ¬ b₃) => hz.trans (((grows_slip z' (k := .coin) (b := b₁) fun _ _ => by decide).trans
      (grows_slip _ (k := .dealerRel) (b := b₂) fun _ _ => by decide)).trans
      (grows_slip _ (k := .signerRel) (b := b₃) fun q e => absurd e (hb q)))
    rcases out with _ | o
    · refine lv_pure ?_
      dsimp only
      split_ifs <;> exact k _ _ _ fun q e => q e.2.1.1
    · exact lv_ite (fun _ => lv_ite (fun _ => lv_seq _ fun _ => lv_pure (k _ _ _ fun q e => q e.2.1.1))
        fun _ => lv_pure (k _ _ _ fun q e => q e.2.1.1)) fun _ => lv_pure (k _ _ _ fun q e => q e.2.1.1)
  · exact lv_pure (Grows.refl ..)
/-- **Slips only grow**, and with no corrupt party none comes for a false relation of a signer. -/
theorem engine_grows (x : (W.Q ⊕ Call F M) ⊕ RAsk F M) (z : RState F M) (s : σ) :
    Leaves (fun y => Grows (¬ c.active = true) z.slips y.2.1.slips) (engine h A c piece x (z, s)) := by
  have same := Grows.refl (¬ c.active = true) z.slips
  rcases x with y | x
  · refine lv_seq _ fun ⟨r, s'⟩ => lv_pure (Grows.trans ?_ (grows_keyCheck ..))
    rcases y with y | y
    · exact same
    · cases y <;> first | exact same | exact grows_named ..
  cases x with
  | start plan => exact lv_ite (fun _ => lv_seq _ fun _ => lv_pure (grows_slip z fun _ _ => by decide)) fun _ => lv_pure same
  | join plan n₁ =>
    exact lv_ite (fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_bind (seedsZ_grows h c _ _ _ _ _) fun _ k =>
      lv_pure (((grows_slip z fun _ _ => by decide).trans (grows_named ..)).trans k)) fun _ => lv_pure same
  | adopt i n₂ =>
    simp only [engine]; split
    · exact lv_ite (fun _ => lv_seq _ fun _ => lv_bind (seedsZ_grows h c _ _ _ _ _) fun _ k =>
        lv_pure ((grows_named ..).trans k)) fun _ => lv_pure same
    · exact lv_pure same
  | deal rq t₁ t₂ =>
    exact lv_ite (fun _ => lv_seq _ fun _ => lv_bind (seedsZ_grows h c _ _ _ _ _) fun _ k =>
      lv_ite (fun _ => lv_seq _ fun _ => lv_pure ((grows_named ..).trans k)) fun _ => lv_pure ((grows_named ..).trans k))
      fun _ => lv_pure same
  | part i x mac =>
    simp only [engine]; split
    · split
      · refine lv_ite (fun _ => lv_bind (seedsZ_grows h c (¬ c.active = true) _ _ _ _) fun _ k => lv_seq _ fun _ => ?_)
          fun _ => lv_pure same
        have k' := fun b => k.trans (grows_slip _ (k := .part) (b := b) fun _ _ => by decide)
        exact lv_ite (fun _ => lv_seq _ fun _ => lv_ite (fun _ => lv_seq _ fun _ => lv_pure (k' _)) fun _ => lv_pure (k' _))
          fun _ => lv_pure (k' _)
      · exact lv_pure same
    · exact lv_pure same
  | body i b =>
    simp only [engine]; split
    · split
      · exact lv_ite (fun _ => takeBody_grows h A c piece ..) fun _ => lv_pure same
      · exact lv_pure same
    · exact lv_pure same
  | relay i =>
    simp only [engine]; split
    · split
      · refine lv_ite (fun _ => lv_pure same) fun _ => ?_
        split
        · split
          · exact lv_ite (fun _ => takeBody_grows h A c piece ..) fun _ => lv_pure (by rw [slips_failRun]; exact same)
          · exact lv_pure same
        · exact lv_pure same
      · exact lv_pure same
    · exact lv_pure same
  | sign x =>
    cases x
    all_goals first
      | exact lv_pure same
      | exact lv_seq _ fun _ => lv_pure same
  | spoil i =>
    simp only [engine]; split
    · exact lv_ite (fun _ => lv_pure (by rw [slips_failRun]; exact same)) fun _ => lv_pure same
    · exact lv_pure same
  | view i => exact lv_pure same
  | onlineKey i =>
    simp only [engine]; split
    · split
      · exact lv_bind (seedsZ_grows h c _ _ _ _ _) fun _ k => lv_pure k
      · exact lv_pure same
    · exact lv_pure same
end Nunatak.Engine.Slips.Signer
