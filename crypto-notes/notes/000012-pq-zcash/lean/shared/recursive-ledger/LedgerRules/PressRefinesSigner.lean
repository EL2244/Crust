import LedgerRules.DeviceSigner
import LedgerRules.DevicePress
import LedgerRules.BranchRecord
/-! One way, and not composed with the games (these are for signD): the press refines signD: on a whole request it shows signD's display and signs signD's message,
    as functions of the account's word: H_0(sk) in the games (one key, the box), the card's avk on the device (the signature is under the member's key); on such requests signD is signF. -/
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W}
def signU (o : Ops W) (P : Par) (au : W) (q : SReq W) := (sign o P byWord (fun _ => SReq.plain) au q).filter fun _ => q.one o P
theorem signD_eq (P sd q) : signD o P sd q = signU o P (box.au o sd) q := rfl
theorem plain_of {P : Par} {au q y} (on : ∀ k, P.off k = false) (nv : P.vt.on = false)
    (h : sign o P byWord (fun _ _ => true) au q = some y) : sign o P byWord (fun _ => SReq.plain) au q = some y := by
  obtain ⟨k, h⟩ := Option.ite_none_right_eq_some.1 h
  refine Option.ite_none_right_eq_some.2 ⟨?_, h⟩
  simp only [SReq.cks, on, nv, all_cons, Bool.false_or, Bool.or_false, Bool.and_true, Bool.and_self] at k ⊢
  exact k
theorem pressK_signU {A d sd R one sole tab ys gs c en ln own F x r} (on : ∀ B ∈ tab, (∀ k, B.par.off k = false) ∧ B.par.vt.on = false)
    (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some r) (w : F.whole = true) : ∃ B ∈ tab, B.par.branch = F.q.hd.branch ∧ F.q.ends = true ∧
      ∃ ss, signU o B.par (c.avk o d sd) F.q = some (r.1.1.1, ss) ∧ r.1.2.1 = ss.map fun y => (c.key, y.2) := by
  obtain ⟨r, ps⟩ := r
  obtain ⟨B, a, b, u, _⟩ := DevicePress.pressK_iff.1 h
  have m := mem_of_find?_eq_some a; have ⟨on, nv⟩ := on B m
  obtain ⟨f, e, g⟩ := DevicePress.whole_shape on u w
  obtain ⟨q, _, _, l⟩ := F; cases g
  obtain ⟨_, _, ss, _, _, _, _, p5, p6, z⟩ := (DevicePress.pressF_iff on f e).1 u
  rw [DevicePress.sign_solo on f e] at p5; cases z
  simp only [on, Bool.false_or, Bool.and_eq_true] at b
  exact ⟨B, m, by simpa using find?_some a, by tauto, ss, Option.filter_eq_some_iff.2 ⟨plain_of on nv p5.1, by
    simp only [SReq.one, Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨p5.2.1, p5.2.2⟩, p6⟩⟩, rfl⟩
/-- pressK always asks, signD only where a window is set -/
theorem signD_ends {P : Par} {sd y} {q : SReq W} (on : ∀ k, P.off k = false) (w : P.win ≠ 0) (h : signD o P sd q = some y) : q.ends = true := by
  simpa [on, w] using all_eq_true.1 (Option.ite_none_right_eq_some.1 (Option.filter_eq_some_iff.1 h).1).1 (.slot 77, P.win == 0 || q.ends) (by simp [SReq.cks])
theorem signD_signF {P : Par} {sd l y} {q : SReq W} (on : ∀ k, P.off k = false) (h : signD o P sd q = some y) :
    signF o P box (fun _ => SReq.plain) sd ⟨q, [], none, l⟩ = some y := by
  obtain ⟨h, k⟩ := Option.filter_eq_some_iff.1 h
  simp only [SReq.one, Bool.and_eq_true, beq_iff_eq] at k
  exact Safe.signF_whole on h k.1.1 (by cases g : q.fee; simp [SReq.display, SReq.chg, g] at k; rfl) k.1.2
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.pressK_signU
#print axioms LedgerRules.ChainCircuits.signD_signF
