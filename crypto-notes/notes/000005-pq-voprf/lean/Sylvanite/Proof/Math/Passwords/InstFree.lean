import Sylvanite.Spec.Passwords.OprfTermsFree
import Sylvanite.Proof.Math.Uc.MeaningBase
import Sylvanite.Spec.Leak.Data
import Sylvanite.Spec.Leak.Extra
import Sylvanite.Proof.Math.Passwords.InstAll
/-! The claims about a malicious hardening service in the quantum model, without hardness assumptions. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk Quantum Classical
variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) (f : ℕ → Leak)
  {M : Reg Bytes} (hard : Stretch → Bytes → Bytes → Bytes) {κ : Numbers} {v : Bool} {a b : ℕ}

variable (κ v) in
private noncomputable def stat (n : Count) (g : ℕ × ℕ) (t : ℕ) : ℝ≥0∞ := let h := qlight n g; let n := { n with key := 0 }
  spread (κ.qinnerLite n.start (withKeys n h) t + if v then κ.qtries n.finish else 0) (qextract (withKeys n h)) +
    κ.qouterLite n h t

variable (κ v) in
/-- The term is infinite for environments that make a key or exceed the counts `n`. -/
private noncomputable def cut (n : Count) (g : ℕ × ℕ) (t : ℕ) (E : Env (Qrom M) (outside C) ℕ Bool) : ℝ≥0∞ :=
  if Within E Uc.Call.srvCalls Uc.Call.cliCalls { n with key := 0 } then
    stat κ v n g t else ⊤

private theorem cut_le {S X} (h : QForeignLit (free := outside C) (α := Bool) S κ (fun _ => X) v) {n : Count} {g : ℕ × ℕ} {t}
    (ok : qfits n g t) {E : Env (Qrom M) (outside C) ℕ Bool} (c : Calls E Uc.Call.wHash g.1)
    (m : Calls E Uc.Call.wCorrupt g.2) :
    ucAdv S (X.simulator encD (Classical.arbitrary _)) v n.finish E ≤ cut κ v n g t E := by
  unfold cut
  by_cases w : Within E Uc.Call.srvCalls Uc.Call.cliCalls { n with key := 0 }
  · rw [if_pos w]
    have := ok.1
    have := ok.2
    exact adv_of_amp (h n.finish n.finish E { n with key := 0 } (qlight n g) t ⟨w, _, _, c, m,
      by simp only [qlight, qmixLight]; omega, by simp only [qmixWork, qucWork] at this ⊢; omega⟩ rfl fun _ => rfl)
  · rw [if_neg w]; exact le_top

theorem Covered.keyless {G RG α} {g : Game G RG α} {w : Weights G} {A : Adv (Qrom M) Leak G RG α} {b}
    (C : Covered g w b.keys) (h0 : ∀ q, w.key q = 0) (hA : w.Bounds A b) :
    Within (env hard g A) Uc.Call.srvCalls Uc.Call.cliCalls { w.count b with key := 0 } := by
  refine { (C.within (hard := hard) hA).1 with key := ?_ }
  simpa using C.calls (hard := hard) hA { gen := 1 } rfl (k := 0) (fun q => by simpa [h0] using C.gen q) hA.keys
    (y := fun q => ((Uc.Call.srvCalls q).map Srv.wKey).sum) (by
      rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Uc.Call.srvCalls, Srv.wKey, Price.uc])

namespace Harden
variable (shape : Bytes → Option Shape)

/-- What the service cannot learn, and with verifiability what it cannot deny. -/
def Free (Γ : Played (Qrom M) Leak) (κ : Numbers) (v : Bool) (a b : ℕ) : Prop :=
  Oblivious Γ shape (qfreeOprf M κ v) (rogueWork a b) (fun _ => qromErr 0) ∧
    Unveiled Γ shape (qfreeOprf M κ v) (rogueWork a b) (qromErr 0) ∧ (v = true → Undeniable Γ shape (qfreeOprf M κ v))

private theorem free_of {Γ S R blank X} {ε : Count → ℕ × ℕ → ℕ → Env (Qrom M) free Leak Bool → ℝ≥0∞}
    (h : QromSim hard Γ S a b v (oprfOf hard qfits ε) Class.all (R := R) (blank := blank) X)
    (e : ∀ n g t Z, Within Z Uc.Call.srvCalls Uc.Call.cliCalls { n with key := 0 } → Calls Z Uc.Call.wHash g.1 → ε n g t Z =
      stat κ v n g t) :
    Free shape Γ κ v a b := by
  have at' {G RG α} {g : Game G RG α} {w : Weights G} {A : Adv (Qrom M) Leak G RG α} {n t} (C : Covered g w n.keys)
      (h0 : ∀ q, w.key q = 0) (hA : w.Bounds A n) : (qfreeOprf M κ v).at' w n t g A =
        (oprfOf hard qfits ε).at' w n t g A :=
    (e _ _ _ _ (C.keyless hard h0 hA) (C.within hA).2).symm
  refine ⟨fun A n t o => ?_, fun d A n t x o y => ?_, fun hv A n t o => ?_⟩
  · rw [at' (blind_covered ..) (fun _ => rfl) o.1, at' (blind_covered ..) (fun _ => rfl) o.1, qromErr_eq]
    exact (oblivious_lone terms_qrom h.lone A n t o).trans (add_le_add le_rfl (by beta_reduce; gcongr <;> norm_num))
  · rw [at' (unveiled_covered ..) (fun _ => rfl) o.1, at' (unveiled_covered ..) (fun _ => rfl) o.1, qromErr_eq]
    exact (unveiled_of terms_qrom h.worlds d A n t x o y).trans
      (add_le_add le_rfl (le_add_right (by beta_reduce; gcongr; norm_num)))
  · subst hv
    rw [at' (g := denying shape) (rogue_covered ..) (fun _ => rfl) o.1]
    exact undeniable_of h.worlds A n t o

section
variable {X : Uc.QSim H Digest M ℕ} {c' : Uc.SimQ → ℕ} (hX : X.Costs a c') (hc : ∀ q, c' q ≤ callPrice b q)
  (h : QForeignLit (free := outside C) (α := Bool) (T.sch.lower T.β.lower) κ (fun _ => X) v)
include s hX hc h

theorem rogue_free : Free (M := M) shape (fun g => g.play (specOf T f) hard) κ v a b :=
  free_of hard shape (qromSim_of s f hard (S₀ := T.sch.lower T.β.lower) (good := fun _ => True) (X := fun _ => X)
    (ε := cut κ v) (fun _ _ => rfl) rfl rfl (fun _ _ => trivial) (fun _ => hX) hc
    fun _ _ _ ok _ _ _ c m _ => cut_le h ok c m) fun _ _ _ _ w c => if_pos (seen_within f _ w c).1

end

variable (ha : 1 ≤ a) (hb : 2 ^ 39 ≤ b)
include s ha hb

theorem binding_free : Binding (M := Qrom M) (fun g => g.play (specOf T f) hard) shape (rogueWork a b)
    fun _ => qromErr 0 := fun A n o => by
  rw [qromErr_eq]
  exact (binding_spec f hard s ha hb (Pointwise.extend _ _ _ Pointwise.rom) terms_qrom (collB_qrom M) (searchB_qrom M)
    A n o).trans (le_add_right (by beta_reduce; gcongr; norm_num))

end Harden

end Sylvanite.Pw
