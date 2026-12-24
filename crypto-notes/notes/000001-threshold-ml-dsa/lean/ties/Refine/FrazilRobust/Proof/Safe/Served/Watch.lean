import Refine.FrazilRobust.Proof.Safe.Served.Audit
import Refine.FrazilRobust.Proof.Items.Order
/-! # A batch at the coordinator -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
open Watching
variable [X : Ext] {aes : Cipher} {g : Group} (O : Outside aes) (hg : FirmGroup g)
include O hg
theorem requests_ends {t} (ht : Valid t) (hs : Frazil.Serves t g.profile) (U) (salts : Slice Digest) (hl : salts.val.length ≤ 32)
    (o : items.Order) (ho : o.attempts.val ≤ 128) (size k) : Ends (requests g t U salts o size k) fun y => LiveWatch g y.1 := by
  have W := O.1.words
  refine (Ends.test _ _).bind fun _ c => (Ends.ask ((SeedEngineFirm.Proof.births_holds W).1 _ _ ((vec_le _).trans_lt (by omega)))).bind fun b hb =>
    (Ends.demand (by rw [hb.2.2.2.1]; exact (bytesOf_le _).trans_lt (by simp [bodyOf_length]))).bind fun _ _ =>
    (Ends.plainly (Q := fun s => IsSource g s ∧ s.birth = b) fun _ => sourceOf_ok).bind fun s ⟨hu, eb⟩ => ?_
  obtain ⟨L, G, e, B⟩ := laid W hg ht hs hu
  refine Ends.bind (P := (· = (L, G))) (.call (by rw [e]; simp)) ?_
  rintro _ rfl
  exact (Ends.ask ((SeedEngineFirm.Proof.desksStart_holds W G B.ok.1).1 _).1).bind fun r k =>
    .pure ⟨_, k.engine.plan ▸ B, k.engine.plan ▸ k, k.engine.plan ▸ filled_new _ (by simp [B.ok.2.1]), nofun⟩
theorem watch_goes {R B} (hR : IsRoster R B) {w} (fit : FitWatch g w) (live : LiveWatch g w) {active : U32} (ha : active.val < 2 ^ g.profile.n.val)
    {got : Got} (len : got.length = g.profile.n.val) (small : ∀ a, some a ∈ got → a.length < 2 ^ 40) :
    Passes (watches g R active (got.map (·.map bytesOf))) w (Followed g w) := by
  have zero := Nat.two_pow_pos g.profile.n.val
  refine .get (.becomes ?_)
  have late := those_lt (all_lt fit.source.1) fun j => (got.map (·.map bytesOf))[j]?.join = none
  generalize those .. = U at late ⊢
  have beside {x : Acts Watch Next} {v} (h : Passes x v (Followed g w)) : Passes (besideLate U <$> x) v (Followed g w) := .map (h.mono fun a y k => by
    have fin := ends_followed (g := g) ⟨k.1, k.2.1⟩ zero late
    cases a with
    | End a b => exact ends_followed ⟨k.1, k.2.1⟩ (ldiff_lt (Nat.left_le_or.trans_lt k.2.2) _) (Nat.or_lt_two_pow (Nat.right_le_or.trans_lt k.2.2) late)
    | _ => simp only [besideLate]; split; exacts [fin, k])
  have st := fit.stage
  unfold LiveWatch at live
  cases e : w.stage <;> simp only [e] at st live ⊢
  · exact beside (batch_passes O hg (w₀ := w) (v := { w with stage := .Over }) fit.source ⟨rfl, rfl⟩ st.1 live _)
  · obtain ⟨hU, L, b, seek⟩ := live
    refine .inside (.demand fun j m => by simpa [len] using rising_lt hU m) fun _ _ => .inside (.ask (take_spec b seek hR _ _ fun a m => ?_)) fun x k =>
      searching_passes O ⟨fit.source.1, fit.source.2.2⟩ ⟨rfl, rfl⟩ b k.1 k.2 (by rw [toVec_val (l := []) (by simp)]; exact ⟨by simp, nofun⟩) ha
    obtain ⟨j, mj, q⟩ := List.mem_map.1 (vec_mem (sliceOf_val _ ▸ m))
    rw [getElem!_pos _ j (by simpa [len] using rising_lt hU mj), List.getElem_map] at q
    obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 q
    exact (bytesOf_le y).trans_lt ((small y (ey ▸ List.getElem_mem _)).trans (by norm_num))
  · refine beside (run_passes O hg (w₀ := w) (v := { w with stage := .Over }) fit.source ⟨rfl, rfl⟩ fit.audited.2.1 ?_ live _)
    have := st.1.2.1.trans_le fit.source.1.body.1.1
    rw [← List.flatMap_id]
    refine (flat_le (k := 30752) fun b m => ?_).trans_lt (by simp [Rust.owned]; omega)
    obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
    simp [st.1.2.2.1 d md]
  · exact beside (committed_passes O hg (w₀ := w) (v := { w with stage := .Over }) fit.source ⟨rfl, rfl⟩ rfl e)
  · exact beside (summed_passes O hg (w₀ := w) (v := { w with stage := .Over }) fit.source ⟨rfl, rfl⟩ (List.length_map _).ge (fit.audited.2.1.trans (min_le_left ..)) st.1.2.2.1 rfl e st.2 _)
  · exact single_passes O hg (w₀ := w) (v := { w with stage := .Over }) fit.source ⟨rfl, rfl⟩ (List.length_map _).ge (fit.audited.2.1.trans (min_le_left ..)) st.1.2.2.1 late
  · exact .pure (ends_followed ⟨rfl, rfl⟩ zero late)

end Refine.FrazilRobust.Proof.Served
