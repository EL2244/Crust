import Refine.NilasRoot.Statement.Rime
import Refine.NilasRoot.Proof.Game.Tables
import NilasRoot.Proof.RimeWorks
import Shared.Games.Signatures.Format
import Shared.Games.Signatures.BytesOneRime
import Common.Hops.Proof.Eval
/-! # The face of Rime -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Common.Hop Refine.Nilas.Code Classical
open Shared.Games (Strong.sigDecode Strong.format_holds)
open _root_.NilasRoot (Root rimeHash)
variable {Y : Setting} {ρ : Rime.Row} {W : Rime.World ρ.n} (t : Tables Y (rimeHash (ρ := ρ) (W := W)).rest)

theorem fixed_rime {α : Type} (p : Rime.X (Rime.Model.signer ρ W) α) :
    Common.fixed t (ofRoot (p.via rimeHash.place)) = Common.fixed (rimeTable t) p := by
  refine (fixed_ofRoot t _).trans (fixed_via _ _ (fun x => ?_) p)
  unfold _root_.NilasRoot.Oracles.Among.place
  split
  · next h =>
    obtain ⟨y, rfl⟩ := id h
    have e : h.choose = y := rimeHash.inj h.choose_spec
    refine congrArg PMF.pure (eq_of_heq ((cast_heq ..).trans ?_))
    show HEq (t (.inl (.h h.choose))) (t (.inl (.h y)))
    rw [e]
  · next h => cases x <;> first | rfl | exact absurd ⟨_, rfl⟩ h
theorem eval_some {Q α : Type} {R : Q → Type} (f : (x : Q) → R x) {p : Prog Q R α} (h : NoDraw p) :
    Refine.Nilas.eval f p = some (Hop.eval f p) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem still_check (p r) : NoDraw (Rime.check (T := Rime.Model.signer ρ W) p r).run := by
  have test (c : Prop) : NoDraw (Rime.test (T := Rime.Model.signer ρ W) c).run := by unfold Rime.test; split <;> trivial
  have hash (x) : NoDraw (Rime.H (T := Rime.Model.signer ρ W) x).run := fun _ => trivial
  exact noDraw_optionBind (test _) fun _ => noDraw_optionBind (hash _) fun _ => noDraw_optionBind (hash _) fun _ =>
    noDraw_optionBind (hash _) fun _ => noDraw_optionBind (noDraw_optionForM fun _ => noDraw_optionBind (hash _) fun _ => test _)
      fun _ => noDraw_optionBind (fun _ => trivial) fun _ => trivial

/-- The games' test of a signature, on the table `h` of `H`. -/
def Passes (h : Bytes → Out) (k : PK) (m : Bytes) (σ : Sig) : Prop := Hop.eval h (verify call k m σ)
theorem law_accepts (g : Y.Table) (k m σ) : Common.fixed g (accepts Nilas.hashH 55 k m σ) =
    PMF.pure (Passes (fun y => g (.h y)) k m σ ∧ weight σ.h ≤ 55) := rfl
theorem law_point (k m y) : ∃ a, Common.fixed (rimeTable t) (Rime.pointOf (fun y => call (Rime.Ora.f y)) k m y) = PMF.pure a ∧
    (a.isSome ↔ ∃ σ ∈ Strong.sigDecode y, Passes (fun y => t.nilas (.h y)) k m σ) := by
  unfold Rime.pointOf
  cases Strong.sigDecode y with
  | none => exact ⟨none, rfl, by simp⟩
  | some σ =>
    refine ⟨_, rfl, ?_⟩
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    split
    · next c => exact iff_of_true rfl c
    · next c => exact iff_of_false nofun c
theorem passes_format {h k m σ} (p : Passes h k m σ) (w : weight σ.h ≤ 55) : ∃ y, Strong.sigDecode y = some σ := by
  obtain ⟨z, c⟩ := p
  refine (Strong.format_holds σ).2 ⟨by rw [c, take, List.length_take, List.length_ofFn]; rfl, fun i => ?_, w⟩
  have := (Finset.le_sup (f := fun i => (centred σ.z i).natAbs) (Finset.mem_univ i)).trans_lt z
  omega

/-! ## Messages and signatures on bytes -/
def ctxOf (m : Bytes) : Bytes := (m.drop 2).take (m.getD 1 0).val
def msgOf (m : Bytes) : Bytes := m.drop (2 + (m.getD 1 0).val)
theorem of_format {ctx msg : Bytes} (h : ctx.length < 256) : ctxOf (Rime.format ctx msg) = ctx ∧ msgOf (Rime.format ctx msg) = msg := by
  have e : ((Rime.format ctx msg).getD 1 0).val = ctx.length := Nat.mod_eq_of_lt h
  rw [ctxOf, msgOf, e, Nat.add_comm]
  exact ⟨List.take_left' rfl, List.drop_left' rfl⟩
def bytesOf (σ : Sig) : Bytes := if h : ∃ y, Strong.sigDecode y = some σ then h.choose else []

variable (x k least)
theorem law_valid (m) (f : Rime.Model.Output ρ W × Rime.Dig) (s) : ∃ P : Prop,
    Common.fixed t (ofRoot (((Root.rime (W := W) x k least).over rimeHash).valid () m f s)) = PMF.pure P ∧
    (P ↔ ∃ g ∈ groupOf t s f.1.recoveryData, g.gid = f.2 ∧ m = Rime.format f.1.ctx f.1.msg ∧ f.1.ctx.length < 256 ∧
      (∃ σ ∈ Strong.sigDecode f.1.sig, Passes (fun y => t.nilas (.h y)) g.pk m σ) ∧ Rime.Model.Within k least s) := by
  rw [show Common.fixed t (ofRoot (((Root.rime (W := W) x k least).over rimeHash).valid () m f s)) = _ from fixed_rime t _]
  unfold groupOf
  dsimp only [Root.rime]
  cases s.description with
  | none => exact ⟨False, rfl, by simp⟩
  | some p =>
    rw [Option.bind_some, eval_some _ (still_check p _), Option.join_some]
    dsimp only [Option.elim]
    rw [Hop.fixed_bind, fixed_eval _ (still_check p _), PMF.pure_bind]
    cases Hop.eval (rimeTable t) (Rime.check p f.1.recoveryData).run with
    | none => exact ⟨False, rfl, by simp⟩
    | some g =>
      obtain ⟨a, ea, ha⟩ := law_point t g.pk (Rime.format f.1.ctx f.1.msg) f.1.sig
      refine ⟨_, (Hop.fixed_bind ..).trans (by rw [ea, PMF.pure_bind]; rfl), ?_⟩
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', ha]
      exact and_congr_right fun _ => and_congr_right fun e => by rw [e]

theorem rimeFace : RimeFace := fun Y ρ W x k least holds both anchors => by
  refine ⟨fun z => ?_, _root_.NilasRoot.rimeWorks ρ W x k least, ⟨Rime.RecoveryData (Rime.Model.setting ρ W) × Rime.Dig,
    fun _ => (), fun u m σ => (⟨u.1, ctxOf m, msgOf m, bytesOf σ⟩, u.2),
    fun t u s => (groupOf t s u.1).elim ⟨0, 0, 0⟩ (·.pk), fun t u m s => (∃ g ∈ groupOf t s u.1, g.gid = u.2) ∧
      (∃ ctx msg, ctx.length < 256 ∧ m = Rime.format ctx msg) ∧ Rime.Model.Within k least s, holds, both, anchors,
    fun t u m σ s => ?_, fun t _ m w s hw => ?_⟩, rfl, rfl, rfl, .refl _, fun u t s => ⟨fun _ _ => ⟨rfl, rfl⟩,
      fun g hg => by simp only [Equiv.refl_apply, Option.mem_def.1 hg, Option.elim_some], fun _ => Iff.rfl⟩⟩
  · show Countable (Rime.Ora.Ans z.1)
    rcases z.1 with x | _ | x | _
    · cases x
      case draw x => cases x <;> infer_instance
      case dealDraw x => cases x <;> infer_instance
      all_goals infer_instance
    · infer_instance
    · show Countable (Rime.Masked.Point.Ans x)
      cases x <;> infer_instance
    · infer_instance
  · obtain ⟨P, e, hP⟩ := law_valid t x k least m (⟨u.1, ctxOf m, msgOf m, bytesOf σ⟩, u.2) s
    rw [e, law_accepts, PMF.pure_map]
    refine congrArg PMF.pure (propext (hP.trans ⟨?_, ?_⟩))
    · rintro ⟨g, hg, h1, h2, h3, ⟨σ', h4, h5⟩, h6⟩
      have d : ∃ y, Strong.sigDecode y = some σ := by
        by_contra c
        rw [bytesOf, dif_neg c, Shared.Games.Strong.sigDecode_form] at h4; cases h4
      rw [bytesOf, dif_pos d, Option.mem_def, d.choose_spec] at h4
      cases h4
      rw [Option.mem_def.1 hg]
      exact ⟨⟨h5, ((Strong.format_holds σ).1 d).2.2⟩, ⟨g, rfl, h1⟩, ⟨_, _, h3, h2⟩, h6⟩
    · rintro ⟨⟨h1, h2⟩, ⟨g, hg, h3⟩, ⟨ctx, msg, h4, rfl⟩, h5⟩
      rw [Option.mem_def.1 hg] at h1
      have d := passes_format h1 h2
      obtain ⟨e1, e2⟩ := of_format (msg := msg) h4
      exact ⟨g, hg, h3, by rw [e1, e2], by rwa [e1], ⟨σ, by rw [bytesOf, dif_pos d]; exact d.choose_spec, h1⟩, h5⟩
  · obtain ⟨P, e, hP⟩ := law_valid t x k least m w s
    rw [e, PMF.support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨g, -, -, rfl, h3, ⟨σ, h4, -⟩, -⟩ := hP.1 (hw ▸ trivial)
    obtain ⟨e1, e2⟩ := of_format (msg := w.1.msg) h3
    have d : ∃ y, Strong.sigDecode y = some σ := ⟨_, h4⟩
    refine ⟨(w.1.recoveryData, w.2), σ, rfl, ?_⟩
    rw [e1, e2, bytesOf, dif_pos d, Shared.GamesRime.Strong.oneString _ _ _ d.choose_spec h4]
end Refine.NilasRoot.Code
