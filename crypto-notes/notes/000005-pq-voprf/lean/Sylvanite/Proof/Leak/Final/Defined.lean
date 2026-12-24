import Sylvanite.Proof.Math.Quantum.AimCount
import Sylvanite.Spec.Traced.Final.DefinedDefs
import Sylvanite.Proof.Leak.Final.Perm
import Sylvanite.Proof.Leak.Final.QClaims
import Sylvanite.Proof.Math.Leak.QDefined
import Sylvanite.Proof.Math.Quantum.KdfSuites
import Sylvanite.Proof.Math.Sponge.Extra
import Sylvanite.Spec.Leak.QExtraRed
import Sylvanite.Proof.Math.Quantum.ListShort
import Sylvanite.Proof.Math.Sponge.QSecure
/-! The claims of Spec/Traced/Final/DefinedDefs.lean from liveness of the parties of Spec/Leak. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge
open Sylvanite.Comp hiding pure

/-- Liveness moves to a model whose adversaries `X` emulates. -/
theorem DefinedIn.carry {Leak : Type} {M M' : Model Bytes (RB Bytes Block)} {Γ : Play M Leak}
    {Γ' : Play M' Leak} {X : Emul M M'} {w ps pw c δ l} {S ok seen g} {F P : Count → ℕ → ℝ≥0∞}
    (h : Carries Γ Γ' X w ps pw c δ) (hp : ∀ q, ps q ≤ q.limited l)
    (H : DefinedIn Γ' S ok (fun A s a _ => Within A s (fun _ => []) a) seen g (fun a _ T => F a T)
      fun a _ T => P a T)
    {within : ∀ {G RG α}, M.Adv G RG α → (G → List Srv) → Count → ℕ → Prop} {more : Count → Count}
    {blocks : ℕ → ℕ} (same : ∀ n, (more n).session = n.session)
    (hw : ∀ {G RG α} {A : M.Adv G RG α} {s n N}, within A s n N →
      Within (X.adv A) s (fun _ => []) (more n) ∧ A.Cost (Sum.elim w fun q =>
        ((s q).map (Srv.limited l)).sum + 2 ^ 57 * ([] : List (Cli Unit)).length) (blocks N))
    (hf : ∀ {A : M.Adv Srv (Srv.Ans Leak) Unit} {n N}, within A ([·]) n N → within (S.failing ok A) ([·]) n N) :
    DefinedIn Γ S ok @within (fun n => seen (more n)) g (fun a N T => F (more a) T + δ (blocks N))
      fun a _ T => P a T := by
  have real : ∀ (A : M.Adv Srv _ Unit) n N T, within A ([·]) n N → (seen (more n)).work ≤ T →
      Γ.servers (S.failing ok A) ≤ F (more n) T + δ (blocks N) := fun A n N T a b => by
    have near := h.servers _ _ ((cost_wrap (M := M) (k := S.watch ok) (p' := ps)
      (fun q u => (cost_call _ (by simpa using hp q)).map _) (hw a).2 {}).map (·.2.failed))
    refine near.1.trans (add_le_add (le_of_eq_of_le (congrArg _ ?_) (H.real _ _ 0 T (hw a).1 b)) le_rfl)
    exact Emul.adv_wrap (fun q _ => (Emul.Pass.call q).map _) (fun _ => .pure _) A ({} : Alive)
  refine ⟨real, fun _ _ _ => hf, fun A n N T I ε a b x => (tsub_le_iff_left.1 (le_sup_right.trans (x _ (hf a)))).trans
    (add_le_add (real A n N T a b) le_rfl), fun A n N T a b => ?_⟩
  have near := fun b => h.servers _ _ ((cost_wrap (M := M) (k := transEach b) (p' := ps)
    (fun q u => by
      rcases q with q | ⟨i, t, x₀, x₁⟩ <;> simp only [transEach]
      · exact (cost_call _ (by simpa [Pop1.calls] using hp q)).map _
      · split
        · exact .pure ..
        · exact ((cost_call _ (hp _)).bind fun _ => (cost_call _ (hp _)).bind (m := 0)
            fun _ => .pure ..).mono (by simp [Pop1.calls, Srv.limited, Srv.keccaks, Srv.long]))
    (hw a).2 ()).map Prod.fst)
  have p : ∀ b q u, X.Pass (transEach (Leak := Leak) b q u) (transEach b q u) := by
    intro b q u
    cases q
    exacts [(Emul.Pass.call _).map _,
      .ite (.pure _) ((Emul.Pass.call _).bind fun _ => (Emul.Pass.call _).bind fun _ => .pure _)]
  simp only [Emul.adv_wrap_fst (p _)] at near
  refine ((near false).gap_both (near true)).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (H.popriv1 _ _ 0 T (hw a).1 (same n ▸ b)) le_rfl

theorem cost_failing {Leak α : Type} {M : Model Bytes (RB Bytes Block)} {S : Scheme Bytes (RB Bytes Block) Leak}
    {ok} {A : M.Adv Srv (Srv.Ans Leak) α} {w p N} (h : A.Cost (Sum.elim w p) N) :
    (S.failing ok A).Cost (Sum.elim w p) N :=
  (cost_wrap (M := M) (k := S.watch ok) (fun q _ => (cost_call _ le_rfl).map _) h {}).map _

end Sylvanite.Final

namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme Aeneas.Std sylvanite_core
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} {D : Data C (proofs C.hashes cl k)} {f t w c : ℕ} {n : Numbers}
  {L : Type} {E : View → Comp Final.Bytes (RB Final.Bytes Block) (Shown → L)}

/-- What the proofs need of the parties of Spec/Leak. -/
structure Lively (D : Data C (proofs C.hashes cl k)) (f t : ℕ) : Prop where
  refusing : ∀ H, D.specL.Refusing (Allowed P.nMain (P.e != 0)) H
  rom : ∀ (A : Rom.Adv Srv _ Unit) n T, AtServers A n → n.work ≤ T →
    D.specL.real (D.specL.failing (Allowed P.nMain (P.e != 0)) A) true ≤ failBound f t n T
  qrom : ∀ M (A : (Qrom M).Adv Srv _ Unit) n T z, AtServers A n → n.work ≤ T → Model.Lite tagKind A z →
    D.specL.real (D.specL.failing (Allowed P.nMain (P.e != 0)) A) true ≤
      qfailBound f t n (Count.tags { n with hash := z } P.nMain + n.check) T

theorem Lively.of {T : Setting C (proofs C.hashes cl k)} {setup} (e : T.data setup = D) {b b' x}
    (c : T.LeakCores (shows _ cl k) b) (c₀ : T.ClientCores b') (r : T.Rates f t) (l : T.QLive x f t)
    (hK : T.KdfApart) (a : T.Apart) : Lively D f t := by
  subst e
  exact ⟨T.refusingL c.ok, Setting.failing_closedL c c₀ r hK l.num.2.2.2.2.2.2.2.2,
    fun M => Setting.q_failingL c c₀ r l (Setting.q_kdfCore_closed a _ M)⟩

variable (h : Lively D f t) (hE : Completes E c)
include h hE

theorem Lively.romE [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)]
    (s : D.SecureL (D.specL.play D.good Rom) n) :
    DefinedIn ((D.specL.addLeak E).play D.good Rom) (D.specL.addLeak E) (Allowed P.nMain (P.e != 0))
      (fun A s a _ => Within A s (fun _ => []) a) (·.told c) 0
      (fun a _ T => failBound f t a T) fun a _ T => n.client a.session T :=
  .of (P := fun a T => n.client a.session T) Model.Pointwise.rom (fun H => (h.refusing H).addLeak)
    (fun A n T a w => failing_addLeak Model.Pointwise.rom hE A a fun a => h.rom _ (n.told c) T a w)
    fun A a T x y => (Secure.addLeak hE s).popriv1 A a T x (by omega)

theorem Lively.qromE {M} (hT : ∀ v, (E v).Cost tagKind (65 * v.asks)) (s : D.QPrivateL (D.specL.play D.good (Qrom M)) n w) :
    DefinedIn ((D.specL.addLeak E).play D.good (Qrom M)) (D.specL.addLeak E)
      (Allowed P.nMain (P.e != 0)) (fun A s a _ => Within A s (fun _ => []) a) (·.told c) (2 ^ 11)
      (fun a _ T => qfailShown f t P.nMain a T) fun a _ T => n.qmade a.session (a.light w) T :=
  .of (P := fun a T => n.qmade a.session (a.light w) T) (qpointwise M)
    (fun H => (h.refusing H).addLeak) (fun A n T a w => failing_addLeak (qpointwise M) hE A a fun a' =>
      (h.qrom M _ (n.told c) T _ a' w (lite_told hT (a.hash.lite tagKind_le) (a.eval.mono_weight (by simp)) (a.session.mono_weight (by simp)))).trans_eq
        (congrArg (qfailBound f t n · T) (by simp only [Count.tags, Count.told]; omega)))
    (QPrivate.addLeak hE s).popriv1

omit hE
variable {cx : params_ctx.Ctx} {lo hi : ℕ}

theorem Lively.definedT [Dict] [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)]
    (r : TracedRefines D cx lo hi c) (s : D.SecureL (D.specL.play D.good Rom) n) :
    DefinedT D cx lo hi c n f t := fun m => by
  rw [tracedPlay, playMean_eq (r m)]; exact h.romE (completesIn ..) s

theorem Lively.qdefinedT [Dict] {M} (r : TracedRefines D cx lo hi c)
    (hT : ∀ m v, (completeIn cx P lo hi c m v).Cost tagKind (65 * v.asks))
    (s : D.QPrivateL (D.specL.play D.good (Qrom M)) n w) : QDefinedT D cx lo hi c n f t w M := fun m => by
  rw [qtracedPlay, qplayMean_eq (r m)]; exact h.qromE (completesIn ..) (hT m) s

theorem Lively.definedPT [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)] {l}
    (y : ∀ m, Carries (tracedPermPlay D cx.s.id m)
      ((D.specL.addLeak (completeP cx P lo hi c m)).play D.good Rom) (Shake.sponge.emul l)
      (Shake.sponge.limited l) (extraPrice l) (Pw.price (extraPrice l) (2 ^ 57)) (2 ^ 57) slack)
    (s : D.SecureL (D.specL.play D.good Rom) n) : DefinedPT D cx lo hi c n f t l := fun m =>
  DefinedIn.carry (more := id) (blocks := id) (y m)
    (fun q => (Nat.le_add_right ..).trans (extraPrice_le (n := 0) (Nat.zero_le _) q))
    (h.romE (@completesIn .sponge ..) s) (fun _ => rfl) (fun a => ⟨a.viaSim, a.weight⟩)
    fun a => ⟨within_failing a.toWithin, cost_failing (M := Rpm) a.keccaks,
      cost_failing (M := Rpm) a.short⟩

end Sylvanite.Impl.Code
