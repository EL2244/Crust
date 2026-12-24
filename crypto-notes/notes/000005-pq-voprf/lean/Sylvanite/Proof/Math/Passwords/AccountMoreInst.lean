import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.AccountMore
import Sylvanite.Proof.Math.Passwords.InstFree
import Sylvanite.Proof.HeadlinePasswordsRogueQ
/-! `Crowded` for the tagged suites, without hardness assumptions. -/
open ENNReal
namespace Sylvanite.Pw.Account
open Final Final.Model Final.Uc Nizk Quantum Classical Harden
section
variable {Leak : Type} {M : Model Bytes H} {shape} {Γ : Played M Leak} {S : Scheme Bytes H Leak}
  {hard : Stretch → Bytes → Bytes → Bytes} {a c : ℕ} {ver off : Bool} {o : Oprf M Leak} {L lossP lossR A B I}

theorem crowded_of (u : Terms L lossP A B) (h : Worlds hard Γ S a c ver o Class.all off L lossP lossR I) :
    Crowded shape Γ o (rogueWork a c) fun q T => 8 * A T + 8 * B q T := fun Z b T ⟨hA, f⟩ => by
  obtain ⟨l, -, cp, s, -, N⟩ := h _ _ _ f hA.pos
  refine (two_le (a := 0) (N rfl rfl (more_linear _ _) trivial (more_covered ..) hA)
    (N rfl rfl (more_linear _ _) trivial (more_covered ..) hA)
    ((more_hybrid hard S ver shape Z s.flat hA.hash hA.calls l cp).trans ?_)).trans_eq (by rw [zero_add]; rfl)
  have w : a * b.hash + (2 * c + 6) * b.calls + 2 ≤ rogueWork a c b := by unfold rogueWork; nlinarith
  have w' : b.calls + 1 ≤ rogueWork a c b := by unfold rogueWork; nlinarith
  rw [zero_add, Obl.loss]
  refine le_eight 6 2 ((mul_le_mul_right (add_le_add (add_le_add (add_le_add (u.coll w) (u.collP w)) (u.search w))
    (u.keys256 (by omega) w' le_rfl)) _).trans_eq (by push_cast; ring))

theorem more_keyless (hard shape b) (Z : Adv M Leak _ _ Bool) : Calls (env hard (more shape b) Z) Uc.Call.keyed 0 :=
  env_keyless hard (more_costed shape b _ 0) (by rintro (_ | (_ | _ | _ | _ | _) | _ | _ | _) <;> rfl) Z
end

variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (f : ℕ → Leak)
  (hard : Stretch → Bytes → Bytes → Bytes) {κ : Numbers} (shape : Bytes → Option Pw.Shape)

theorem crowded_plain [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {setup} (s : Supplies T setup κ) (h₁ : P.nMain = 1) : Crowded shape (fun g => g.play (specOf T f) hard)
    (plainly (fun n g t => ucWork n g.1 n.finish ≤ t) (ucStat κ)) (rogueWork (2 ^ 31) (2 ^ 42)) romErr := fun A b t c => by
  have e : ∀ x l q m, forged s f l q m (env hard (more shape x) A) = 0 := fun x _ _ _ =>
    forger_keyless _ _ _ _ _ _ (seen_keyless _ _ (more_keyless hard shape x A))
  simpa only [Oprf.at', oprfOf, Pw.plainly, e, zero_add, romErr_eq] using
    crowded_of (shape := shape) terms_rom (omuSim_plain s f hard h₁).worlds A b t c

section
variable {M : Reg Bytes} {v : Bool} {a b : ℕ}

variable (κ v) in
private noncomputable def cut (n : Count) (g : ℕ × ℕ) (t : ℕ) (E : Env (Qrom M) (outside C) ℕ Bool) : ℝ≥0∞ :=
  if Final.Within E Uc.Call.srvCalls Uc.Call.cliCalls { n with key := 0 } then
    let h := qlight n g; let n := { n with key := 0 }
    spread (κ.qinnerLite n.start (withKeys n h) t + if v then κ.qtries n.finish else 0) (qextract (withKeys n h)) +
      κ.qouterLite n h t else ⊤

private theorem cut_le {S X} (h : QForeignLit (free := outside C) (α := Bool) S κ (fun _ => X) v) {n : Count} {g : ℕ × ℕ} {t}
    (ok : qfits n g t) {E : Env (Qrom M) (outside C) ℕ Bool} (c : Calls E Uc.Call.wHash g.1)
    (m : Calls E Uc.Call.wCorrupt g.2) :
    ucAdv S (X.simulator encD (Classical.arbitrary _)) v n.finish E ≤ cut κ v n g t E := by
  unfold cut
  by_cases w : Final.Within E Uc.Call.srvCalls Uc.Call.cliCalls { n with key := 0 }
  · rw [if_pos w]
    have := ok.1
    have := ok.2
    exact adv_of_amp (h n.finish n.finish E { n with key := 0 } (qlight n g) t ⟨w, _, _, c, m,
      by simp only [qlight, qmixLight]; omega, by simp only [qmixWork, qucWork] at this ⊢; omega⟩ rfl fun _ => rfl)
  · rw [if_neg w]; exact le_top

theorem crowded_q (s : Std T) {X : Uc.QSim H Digest M ℕ} {c' : Uc.SimQ → ℕ} (hX : X.Costs a c')
    (hc : ∀ q, c' q ≤ callPrice b q)
    (h : QForeignLit (free := outside C) (α := Bool) (T.sch.lower T.β.lower) κ (fun _ => X) v) :
    Crowded shape (fun g => g.play (M := Qrom M) (specOf T f) hard) (qfreeOprf M κ v) (rogueWork a b) qromErr :=
  fun A n t o => by
  have y := qromSim_of s f hard (S₀ := T.sch.lower T.β.lower) (cls := Class.all) (good := fun _ => True) (X := fun _ => X)
    (ε := cut κ v) (fun _ _ => rfl) rfl rfl (fun _ _ => trivial) (fun _ => hX) hc
    fun _ _ _ ok _ _ _ c m _ => cut_le h ok c m
  have z := crowded_of (shape := shape) terms_qrom y.worlds A n t o
  rw [qromErr_eq]
  refine z.trans_eq (congrArg (· + _) (congrArg₂ (· + ·) ?_ ?_)) <;>
    exact if_pos (seen_within f _ ((more_covered shape _ _).keyless hard (fun _ => rfl) o.1)
      ((more_covered shape _ _).within o.1).2).1
end

end Sylvanite.Pw.Account

namespace Sylvanite.Pw.Account
open Final Final.Uc Suites Harden Quantum Nizk
set_option maxRecDepth 8000
variable {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Bytes → Bytes → Bytes) (shape : Bytes → Option Pw.Shape)

theorem crowded_rom (s : SuiteId) (ht : s.tagged) : Crowded shape (s.D.played f hard)
    (plainly (fun n g t => ucWork n g.1 n.finish ≤ t) (ucStat s.plain)) (rogueWork (2 ^ 31) (2 ^ 42)) romErr := by
  have a := crowded_plain f hard shape s.supplies (s.oneInput ht)
  exact a

theorem crowded_qrom (M : Reg Bytes) (s : SuiteId) (ht : s.tagged) :
    Crowded shape (s.D.played f hard) (qfreeOprf M s.plain false) (rogueWork 57 (2 ^ 47)) qromErr := by
  have p (q) : mixedCost q ≤ callPrice (2 ^ 47) q := by cases q <;> simp only [mixedCost, callPrice] <;> norm_num
  have a := crowded_q f hard shape s.std (s.uc_lite_foreign_costs M) p (s.foreignLite ht M (v := false) nofun)
  exact a

end Sylvanite.Pw.Account
