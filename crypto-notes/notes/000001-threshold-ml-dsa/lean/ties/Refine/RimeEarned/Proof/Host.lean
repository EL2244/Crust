import Refine.RimeEarned.Proof.All
import Refine.RimeEarned.Proof.Host.Request
/-! # The claims on the calls of the sample host -/
namespace Refine.RimeEarned
open Aeneas Aeneas.Std.WP Hosting
variable [rime_earned.Ext]
theorem host_claims {φ S y h} (T : Tied φ S) (hy : Reads S y h) : HostClaims φ S.proc (Reads S) y h where
  shows := ⟨(spec_ok _).2 hy.1.proc, (spec_ok _).2 hy.1.ended, sessions_spec hy.1⟩
  takeUp _ _ := take_up_spec T hy
  «admit» := admit_spec T hy
  grant := grant_spec T hy
  install := Hosting.install_spec T hy
  approveMessage := approve_message_spec hy
  withdrawMessage := withdraw_message_spec T hy
  approveSet := approve_set_spec hy
  withdrawSet := withdraw_set_spec hy
  expire := expire_spec hy
  sweep := sweep_spec hy
  request := Hosting.request_spec T hy
open Rust RimeCapped in
/-- The seat of a held key shows its date. -/
theorem seat_date {y p} (gid) {k} (h : IsProcess y p) (hk : p.key (bytes gid.val) = some k) :
    ∃ s, y.seat gid = .ok (.Ok s) ∧ num (bytes s.val) 64 8 = k.date := by
  obtain ⟨r, er, hr⟩ := spec_imp_exists (seat_spec h gid)
  obtain ⟨j, -, hj⟩ := spec_imp_exists (Proc.key_spec h gid)
  rw [hk] at hr
  rcases hr.cases with ⟨s, _, rfl, ⟨⟩, es⟩ | ⟨_, _, ⟨⟩⟩
  rcases hj with ⟨k', a⟩ | ⟨-, e⟩; swap
  · cases hk.symm.trans e
  obtain rfl : k' = k := Option.some.inj (a.key.symm.trans hk)
  have l : p.names.length = 64 := by simp [← h.names]
  refine ⟨s, er, ?_⟩
  rw [es, Process.seat, num, Fips204.part, List.append_assoc, List.drop_left' l, List.take_left' (by simp), number_le, ← a.held.date]
  exact Nat.mod_eq_of_lt (by scalar_tac)
theorem hosts_all : Hosts := fun φ C =>
  have ⟨a, b, c, d⟩ := session_claims C
  have T : Tied φ states := ⟨C, a, b, c, d, fun _ _ gid _ => seat_date gid⟩
  ⟨_, _, ⟨a, b, c, d⟩, fun _ _ => host_claims T, Hosting.new_spec T⟩
end Refine.RimeEarned
