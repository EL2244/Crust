import Refine.Serac.Proof.Party.Fly
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.party (Party Approval Running)
open serac.profile (Profile)
open Refine.NunatakCores (block deg keyBytes Ident Stand out dropList need)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.NunatakCores (vec_get vec_get_mut rule_ok)
set_option linter.unusedSectionVars false
variable [X : serac.Ext] [G : Given]
omit X G in
theorem did_ok {P : Party} {pl : pool.Pool} {out : Bytes} {cap len : ℕ} {more out' : Bytes} {σ : Signing.State} (g : FitParty { P with pool := pl })
    (e : σ = ⟨memory flying pl, P.used.2.val, false⟩) (hl : len ≤ cap) (ho : out' = out ++ more) (hm : more.length ≤ 8192) :
    Did P out cap (.ok (len, more), σ) (.ok len) { P with pool := pl } out' := by
  subst e
  exact ⟨⟨rfl, g⟩, rfl, Nat.le_succ _, rfl, hl, ho, hm, rfl⟩

theorem partyStart_spec (W : Words64) {P : Party} (h : FitParty P) (A : Approval) (i : Usize) (out : alloc.vec.Vec U8) {a : pool.Open}
    (ha : P.pool.attempts.val[i.val]? = some a) (ho : out.val.length < 2 ^ 57) (cap : ℕ) :
    Party.start P A i out ⦃ r P' o => Did P (bytes out.val) cap (Signing.start P A (stateOf P false) i.val (openedOf flying a))
      (uncounted r) P' (bytes o.val) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h.opened ha
  unfold Party.start Signing.start
  simp only [vec_get _ _ ha, vec_get_mut _ _ ha, uncurry_apply_pair, bind_tc_ok, core.option.Option.is_some, view.Limits.holds, rule.ONCE, if_true]
  split
  · rename_i c
    refine spec_bind (rule_ok _ (by decide) (by decide)) fun _ _ => ?_
    rw [if_pos (by simpa [openedOf] using c)]
    exact (spec_ok _).2 ⟨⟨rfl, h⟩, rfl, Nat.le_succ _, rfl⟩
  · rename_i c
    rw [if_neg (by simpa [openedOf] using c)]
    refine spec_bind (G.digests.2.1 ..) fun d hd => ?_
    refine spec_bind (newView_spec W _ _ _ h.row h.limits h1.1 (by simpa using h2.difference)) fun v hv => ?_
    simp only [reserve_eq W v.parts.deref 0#usize P.share.me out h.row h.limits (by simpa using hv.1.parts) h.me_lt (by omega), zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (((G.sends W P.share P.layer.val.deref P.limits ⟨a.signers, d⟩ v out (h.signer h1 (by simp)) hv.1 (by omega)).1 a.data h2).1)
      fun o' e' => ?_
    have L := G.lengths P.share (keyBytes P.layer.val.deref.val) a.signers.val (bytes d.val) h.share h1
    have cap := (L.2.1 a.data).trans_le (sentBytes_le h.row _ _)
    refine spec_bind (sealed_spec W (h.signer h1 (by simp)) 0#usize e' (by omega) ((Nat.le_add_left _ _).trans_lt (cap.trans_lt (by norm_num)))) fun o e => ?_
    step as ⟨rest, hr, lr⟩
    have hr' : rest.val = List.replicate 1536 0#u32 := by rw [hr, core_val]
    have st := h.row.stages
    refine did_ok (h.refly ha _ ?_) ?_ (Nat.zero_le _) ?_ ?_
    · rintro _ ⟨⟩
      refine ⟨hv.1, ?_, ⟨by rw [hr', List.length_replicate], fun x hx => ?_⟩, ⟨by simp; omega, by simp⟩, by simp [wideP], isF_zero.1⟩
      · show 0 < lastStep _
        unfold lastStep; omega
      · rw [hr'] at hx
        rw [List.eq_of_mem_replicate hx]; simp
    · rw [memory_refly flying ha]
      have z : resQ rest.val = List.replicate 1536 0 := by rw [hr', resQ, List.map_replicate]; rfl
      simp only [Signing.fly, stateOf, refly, flying, hd, hv.2, openedOf, isF_zero.2, elK_zero, z, Option.map_some, deref_val]
      rfl
    · simpa [Signing.layer, hd, openedOf] using e
    · exact (((G.lengths P.share _ _ _ h.share h1).1 _ _).trans ((G.lengths P.share _ _ _ h.share h1).2.1 _)).trans_le
        ((sentBytes_le h.row _ _).trans (by omega))

end Refine.Serac.Proof
