import Sylvanite.Spec.Tokens.Claims
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Math.Tokens.SuiteLaws
import Sylvanite.Proof.Math.Numbers.SizeWire
/-! The token types fit the suites. -/
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Final.Scheme Final.Strings Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {k : Kind}

theorem kind_self : ∀ k ∈ kinds, kind k.value = some k := by decide

theorem Matches.mapLeak {Q R Leak Leak'} {S : Scheme Q R Leak} (h : Matches k S) (f : Leak → Leak') :
    Matches k (S.mapLeak f) :=
  ⟨h.kind, h.outputs, h.entry, fun H sk t r l y m => by
    obtain ⟨⟨a, b⟩, u, e⟩ := may_map (H := H) m
    cases e; exact h.response H _ _ _ _ _ u⟩

theorem response_length (hc : P.nChk ≠ 0) {O sk t r l y} (h : May O (T.S₁.blindEval sk t r) (l, some y)) :
    y.length = num(fpBytes) * P.nMain + num(digestBytes) := by
  obtain ⟨o, h₁, e⟩ := may_map (may_liftR (T.may_lower O (c := T.sch.blindEval sk t r) h))
  cases e
  unfold Seeding.wEvaluate at h₁
  split at h₁
  swap; · cases may_pure h₁
  obtain ⟨o, h₂, e⟩ := may_map h₁
  obtain ⟨rs, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  erw [May, Seeding.eval_lift] at h₂
  obtain ⟨_, -, h₃⟩ := may_bind h₂
  split at h₃
  swap; · cases may_pure h₃
  obtain ⟨b, -, h₄⟩ := may_bind h₃
  split at h₄
  swap; · cases may_pure h₄
  obtain ⟨_, h₅, e'⟩ := may_map h₄
  cases e'
  exact (Consts.length_response N rs).trans (by rw [if_pos ((Suite.respond_hc _ _ _ _ _ _ _ h₅).2 hc)])

theorem plain_matches (hc : P.nChk ≠ 0) (hk : k ∈ kinds) (ho : k.outputs = P.nMain) (hv : k.value % 16 = C.id)
    (hl : k.keyLen = num(digestBytes + 1)) (hr : k.response = num(fpBytes) * P.nMain + num(digestBytes)) : Matches k T.S₁ :=
  ⟨hk, ho, fun _ _ _ a b => ⟨⟨k, kind_self k hk, (Setting.len_kref _).trans hl.symm⟩, hv ▸ rfl, a, b⟩,
    fun _ _ _ _ _ _ h => (response_length T hc h).trans hr.symm⟩

end Sylvanite.Impl.Tok
