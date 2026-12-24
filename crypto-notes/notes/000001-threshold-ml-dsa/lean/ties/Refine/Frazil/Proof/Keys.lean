import Refine.Frazil.Proof.Keys.Read
/-! # The claims on groups, stored shares and layer keys -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.key (Group Share)
open frazil.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA power2Round)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Large (P RedP)

variable [X : Ext]
theorem groups_holds : Groups := fun W => ⟨group_new_on, group_encode_on W, fun _ _ => group_inj, fun _ => ⟨rfl, rfl, rfl, rfl⟩, group_decode_spec W⟩
theorem binds (sh sh' : Share) (k k' : seed_engine.keys.Keys) (h : ShareOn Read sh) (h' : ShareOn Read sh') (m : MadeOn sh k) (m' : MadeOn sh' k')
    (e : sh.keys = sh'.keys) : (sh = sh' ∧ keptOf k = keptOf k') ∨
      (keysInput sh k ≠ keysInput sh' k' ∧ keysDigest sh k = keysDigest sh' k') := by
  by_cases i : keysInput sh k = keysInput sh' k'
  · left
    unfold keysInput at i
    simp only [List.append_assoc] at i
    obtain ⟨g, i⟩ := List.append_inj i (by rw [groupBytes_length h.group, groupBytes_length h'.group])
    obtain ⟨n, i⟩ := List.append_inj i (by simp [le])
    obtain ⟨o, i⟩ := List.append_inj i (by simp [bytes])
    have gg := group_inj h.group h'.group g
    obtain ⟨v, i⟩ := List.append_inj i (by rw [Keys.vectorBytes_length h.vectors, Keys.vectorBytes_length h'.vectors, gg])
    refine ⟨share_inj h h' ?_, i⟩
    unfold storedShare
    rw [g, ← m.2.2.2.1, ← m'.2.2.2.1, n, o, e, v]
  · exact .inr ⟨i, by have a := m.2.2.2.2.1; have b := m'.2.2.2.2.1; rw [e] at a; exact a.symm.trans b⟩

theorem shares_holds : Shares := fun W => ⟨share_new_on W,
  fun sh h => ⟨share_encode_spec W sh h, stored_bytes_spec W sh h, fun on k hk => share_fits_on W sh on k h hk,
    share_digest_spec W sh h, own_spec W sh h⟩, onFamily_either,
  fun _ _ => share_inj, fun _ => ⟨rfl, rfl⟩, share_decode_spec W, layer_on, fun sh sh' k k' => binds sh sh' k k'⟩
theorem reports_holds : Reports := by
  intro W sh on k h hk
  unfold Share.report
  step with share_fits_on W sh on k h hk as ⟨b, hb⟩
  split
  · have m := hb.1 ‹_›
    step with encode_spec _ h.group.row as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    step with Store.report_of_spec as ⟨x, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨m.1, m.2, h1, h2, by rw [h3, to_slice_val, ha], h4.trans m.2.2.1, h5.trans m.2.2.2.1, h6, h7⟩
  · exact (spec_ok _).2 fun c => ‹¬ _› (hb.2 c)

end Refine.Frazil.Proof
