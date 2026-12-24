import Refine.RangeKeys.Statement.Root
import Refine.RangeKeys.Proof.Card
import Refine.RangeKeys.Proof.SignerBase
import Refine.NilasRoot.Proof.Approver
import Refine.NilasRoot.Proof.X509
/-! # The approver under a root -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open Refine.Nilas (label terms)
variable {O : Oracles} {g : Group}

theorem card_facts {x pk : Bytes} {τ : Terms} (e : checkCard O g x = .ok (pk, τ)) : pk.length ≤ 1952 ∧ τ.free.length ≤ 255 := by
  unfold checkCard at e
  split at e
  · cases e
  rcases h : readTerms x 1952 with _ | ⟨τ', a⟩ <;> rw [h] at e
  · cases e
  have eb {α β : Type} (a : α) (f : α → Except Spec.Abort β) : (Except.ok a >>= f) = f a := rfl
  simp only [eb] at e
  split_ifs at e with c₁ c₂ c₃ c₄
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
  exact ⟨List.length_take_le .., c₂.2.2⟩

theorem approver_passed_spec [X : Ext] (a : root.Approver) (U : Under X O a.group g) (c : Slice U8) (now : U64)
    (hc : c.val.length < 2 ^ 61) : root.Approver.passed a c now ⦃ r => Gives id (fun k => (bytes k.pk.val, terms k.terms))
      (fun k => bytes k.list.val = g.h ∧ k.pk.val.length ≤ 1952 ∧ k.terms.note.val.length ≤ 255) r
      (approved O g a.policy (bytes c.val) now.val) ⦄ := by
  unfold root.Approver.passed approved
  apply spec_bind (card_check_spec U c hc)
  rintro (k | e) hk
  swap
  · simp only [branch_err, residual_err, bind_tc_ok]
    exact (spec_ok _).2 (by rw [show checkCard O g _ = _ from hk]; rfl)
  obtain ⟨e, good⟩ := hk
  have facts : k.pk.val.length ≤ 1952 ∧ k.terms.note.val.length ≤ 255 := by simpa [terms] using card_facts e
  simp only [branch_ok, bind_tc_ok]
  apply spec_bind (Refine.NilasRoot.allows_spec a.policy k.terms now)
  intro b hb
  rw [e]
  split
  · exact (spec_ok _).2 ⟨if_pos (hb.1 ‹_›), U.group.h, facts⟩
  · exact (spec_ok _).2 (if_neg fun y => ‹¬ _› (hb.2 y))

theorem approves : Approves := fun O X => by
  refine ⟨fun domain list p hw hX => ?_, fun g a U c now hc => ⟨?_, fun anchor m hm => ?_⟩⟩
  · obtain ⟨y, e, -⟩ := spec_imp_exists ((groups O).1 domain list hw hX)
    unfold root.Approver.new
    rw [e]
    rcases y with grp | k <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok] <;> exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  all_goals have big := usize_big
  · unfold root.Approver.plain
    apply spec_bind (approver_passed_spec a U c now hc)
    rintro (k | e) hk
    swap
    · simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 (by rw [show approved O g _ _ _ = _ from hk]; rfl)
    obtain ⟨e, h1, h2, h3⟩ := hk
    simp only [branch_ok, bind_tc_ok]
    apply spec_bind (Refine.NilasRoot.string_spec k (by omega))
    intro s hs
    exact (spec_ok _).2 ⟨by rw [e]; exact congrArg Except.ok (h1 ▸ hs).symm, trivial⟩
  · unfold root.Approver.x509
    apply spec_bind (approver_passed_spec a U c now hc)
    rintro (k | e) hk
    swap
    · simp only [branch_err, residual_err, bind_tc_ok]
      exact (spec_ok _).2 (by rw [show approved O g _ _ _ = _ from hk]; rfl)
    obtain ⟨e, h1, -⟩ := hk
    simp only [branch_ok, bind_tc_ok]
    apply spec_bind (((Refine.NilasRoot.kinds O.toOracles _ U.runs.nilas).2 anchor m k hm).2)
    intro r hr
    rw [e]
    simp only [Except.bind, statement, ← h1]
    by_cases own : bytes k.pk.val = bytes anchor.key.val
    · simp only [if_pos own] at hr ⊢
      obtain rfl : r = _ := hr
      exact (spec_ok _).2 rfl
    simp only [if_neg own] at hr ⊢
    generalize _root_.NilasRoot.X509.stringIn _ _ _ _ _ _ = o at hr ⊢
    rcases o with _ | M
    · obtain rfl : r = _ := hr
      exact (spec_ok _).2 rfl
    · obtain ⟨s, rfl, hs⟩ := hr
      exact (spec_ok _).2 ⟨congrArg _ hs.symm, trivial⟩

end Refine.RangeKeys
