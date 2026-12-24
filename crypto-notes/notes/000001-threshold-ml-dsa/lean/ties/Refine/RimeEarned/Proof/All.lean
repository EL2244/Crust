import Refine.RimeEarned.Statement
import Refine.RimeEarned.Proof.Rows
import Refine.RimeEarned.Proof.Wire
import Refine.RimeEarned.Proof.File
import Refine.RimeEarned.Proof.Process
import Refine.RimeEarned.Proof.Session.Early
import Refine.RimeEarned.Proof.Session.Middle
import Refine.RimeEarned.Proof.Session.Late
import Refine.RimeEarned.Proof.Coordinator.Early
import Refine.RimeEarned.Proof.Coordinator.Late
import Refine.RimeEarned.Proof.Credit
/-! # The claims on the calls of a session -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped
variable [rime_earned.Ext]
section
variable {φ : Fns}
theorem rows_all (C : Laws φ) : RowClaims φ where
  find := find_spec
  row _ _ h := ⟨(spec_ok _).2 h.number, (spec_ok _).2 h.kind, (spec_ok _).2 h.set, (spec_ok _).2 h.n, (spec_ok _).2 h.t,
    (spec_ok _).2 h.k, (spec_ok _).2 h.price, (spec_ok _).2 h.ceiling, (spec_ok _).2 h.nc, first_party_spec h, everyone_spec h,
    digest_spec C h⟩
  clone := row_clone_spec
  group _ _ h := ⟨(spec_ok _).2 (by simpa [alloc.vec.Vec.deref, Same] using h.names.2.2.1), (spec_ok _).2 h.names.2.1,
    (spec_ok _).2 h.names.1, (spec_ok _).2 h.row⟩
  signer _ _ h := ⟨(spec_ok _).2 h.group, (spec_ok _).2 h.party.1⟩
theorem file_claims (C : Laws φ) : FileClaims φ IsFile where
  head := wire_head_spec
  handle := handle_named_spec
  named := file_named_spec
  set _ _ b h := set_named_spec h b
  message _ _ b h := message_named_spec h b
  install _ _ b h := install_spec C h b
  names _ _ h := ⟨(spec_ok _).2 h.names.2, (spec_ok _).2 h.names.1⟩
  rate _ _ _ _ seed h hf hk := rate_spec C h hf hk seed
  passes := rate_passes_spec
theorem party_claims (C : Laws φ) {y p} (hy : IsProcess y p) (account) : PartyClaims φ states y p account where
  commit := commit_spec C hy account
  «open» _ _ _ _ set b hu hF hf := open_spec C hy account set b hu hF hf
  refine _ _ _ _ b hu hF hf hk := refine_spec C hy account b hu hF hf hk
  reveal _ _ gid ctx msg b hu hf hb := reveal_spec C hy account gid ctx msg b hu hf hb
  sign _ _ b hu hf := sign_spec C hy account b hu hf
  respond _ _ b hu hf hb := respond_spec C hy account b hu hf hb
theorem session_claims (C : Laws φ) : SessionClaims φ states :=
  ⟨file_claims C, process_claims, end_claims, fun _ _ hy => party_claims C hy⟩
theorem desk_claims (C : Laws φ) {y g F} (h : IsCoordinator y g F) : DeskClaims φ y g F (IsDesk φ g F) where
  refill := refill_spec h
  begin := begin_spec C h
  shows _ _ hu := shows_spec hu
  committed _ _ v hu := committed_spec C h hu v
  opened _ _ v hu := opened_spec C h hu v
  refined _ _ v hu := refined_spec h hu v
  reveal _ _ ctx msg hu hm := desk_reveal_spec C h hu ctx msg hm
  revealed _ _ v hu := revealed_spec C h hu v
  flagged _ _ v hu := flagged_spec h hu v
  ask _ _ hu := ask_spec C h hu
  responded _ _ v hu := responded_spec C h hu v
  again _ _ hu := again_spec h hu
  named _ _ hu := hu.fd.1.trans hu.fd.2
  foreign := foreign_spec h
theorem new_claims (C : Laws φ) : NewClaims φ IsFile (IsDesk φ) := fun x g f F h hf hk => by
  refine spec_mono (new_spec h hf hk) fun r hr => ?_
  generalize need (F.gid = g.gid) .refused = z at hr ⊢
  cases r <;> cases z <;> first | exact hr | skip
  obtain ⟨a, rfl, rfl⟩ := hr
  exact ⟨(spec_ok _).2 h, (spec_ok _).2 hf, desk_claims C a⟩
end
theorem signs_all : Signs := fun _ C => ⟨rows_all C, _, session_claims C⟩
theorem coordinates_all : Coordinates := fun _ C => ⟨_, _, file_claims C, new_claims C⟩
theorem earns_all : Earns := fun _ C => ⟨_, session_claims C, credit_claim C⟩
end Refine.RimeEarned
