import Refine.GlazeLevers.Proof.Session.Rank
import Refine.GlazeLevers.Proof.Session.Pads
import Refine.GlazeLevers.Proof.Session.Read
import Refine.GlazeSamples.Proof.Session
/-! # What the text of a session gives -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false
open GlazeSamples.Session (go_inv)
theorem blank_zero (v : List ZQ) {n k} (hk : k < n) : (GlazeSamples.blank 0 n v)[k]! = 0 := by
  rw [List.getElem!_eq_getElem?_getD, GlazeSamples.blank, List.getElem?_mapIdx]; cases v[k]? <;> simp [hk]; rfl
theorem meaning : Meaning := by
  intro X
  refine ⟨fun σ l dg y i w σ' h => ?_, fun σ l y h => ?_, fun a b c lt lc hc => ?_, fun σ v c pl k o => ?_⟩
  · unfold testEarly at h
    obtain ⟨_, -, h⟩ := go_inv h; obtain ⟨_, -, h⟩ := go_inv h; obtain ⟨m, hm, h⟩ := go_inv h; obtain ⟨_, -, h⟩ := go_inv h; obtain ⟨_, -, h⟩ := go_inv h
    have lm := (read_shape hm).1
    rw [go_pure] at h
    generalize hF : List.map _ (List.range m.length) = F at h
    have lF : F.length = σ.partners.length := by simp [← hF, lm, Sess.partners]
    cases h
    refine ⟨rfl, fun q => ?_, ?_, ?_⟩
    · obtain ⟨k, hk, e⟩ := List.getElem_of_mem (of_decide_eq_true q)
      refine ⟨σ.partners[k], List.getElem_mem _, ((GlazeSamples.Load.meaning.2 l).1 _ _ _).2 (.inr ?_)⟩
      rw [← e]; exact List.mem_iff_getElem.2 ⟨k, by simp; omega, List.getElem_zip⟩
    · exact List.forall_mem_map.2 fun v _ k hk => blank_zero v hk
    · simp only [Sess.erase, List.map_map, List.forall_mem_append, List.forall_mem_map]
      exact ⟨fun v _ k hk => blank_zero _ hk, fun v _ k hk => blank_zero _ hk⟩
  · unfold multiply at h
    obtain ⟨_, -, h⟩ := go_inv h; obtain ⟨_, p, h⟩ := go_inv h; obtain ⟨_, q, -⟩ := go_inv h
    unfold Sess.passed at p
    split at p; · cases p
    next c => exact ⟨p, by simpa [p] using c, Session.need_ok q⟩
  · have lb : (GlazeSamples.Packed.samples 148 b).length = (148 * b.length + 7) / 8 := by simp [GlazeSamples.Packed.samples]
    have e1 := GlazeSamples.Packed.Own.read_packed 148 a fun y m => lt y (List.mem_append_left _ m)
    have e2 := GlazeSamples.Packed.Own.read_packed 148 b fun y m => lt y (List.mem_append_right _ m)
    have e3 := GlazeSamples.Packed.Unary.read_write c hc
    rw [lc] at e3
    simp [opened, List.take_left' lb, List.drop_left' lb, e1, e2, e3]
  · refine (Nat.lt_or_ge _ _).symm.imp_left fun long => ?_
    have inside := rank_in pl o.1 o.2
    have e : σ.pairs.place + σ.size * (k / 256 / σ.size) = k / 256 := by rw [← o.2]; exact Nat.mod_add_div ..
    rw [ranked_eq pl, List.flatMap_map, flat_get (m := 256) _ (fun j hj => ?_) (by rw [mul_comm]; exact inside), Sess.within,
      show (256 * (k / 256 / σ.size) + k % 256) / 256 = k / 256 / σ.size by omega, show (256 * (k / 256 / σ.size) + k % 256) % 256 = k % 256 by omega, e]
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.mod_lt k (by norm_num : 0 < 256)), List.getElem?_drop, Nat.div_add_mod]
    · have m : σ.pairs.place + σ.size * j ∈ ranked c σ.size σ.pairs.place := by rw [ranked_eq pl]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
      have := (ranked_mem.1 m).1
      simp; omega

end Refine.GlazeLevers.Session
