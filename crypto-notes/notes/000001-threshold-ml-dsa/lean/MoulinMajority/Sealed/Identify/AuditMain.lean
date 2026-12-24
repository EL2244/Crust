import MoulinMajority.Sealed.Identify.Proof.AuditFalse
/-! # The theorems on the audit -/
namespace MoulinMajority.Sealed.Identify
theorem audit_binds : AuditBinds := Sure.Audit.auditBinds_of Sure.Audit.loose_le
theorem audit_binds_alone : AuditBindsAlone := Sure.Audit.alone audit_binds
theorem audit_log_changes_nothing : SameAudited := Sure.Audit.sameAudited
theorem audit_share : Share := Sure.Audit.share
theorem near_if_not_far : NearIfNotFar := Sure.Audit.close
theorem far_either_way : EitherWay := Sure.Audit.eitherWay
theorem false_value_makes_far : OneFalseValue := Sure.Audit.oneFalseValue
theorem audit_code_changes_nothing : SameCode := Sure.Audit.sameCode
end MoulinMajority.Sealed.Identify
