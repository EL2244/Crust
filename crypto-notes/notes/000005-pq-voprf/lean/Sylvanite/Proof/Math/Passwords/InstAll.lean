import Sylvanite.Spec.Passwords.Hardening
import Sylvanite.Proof.Math.Passwords.Login.Script
import Sylvanite.Proof.Math.Passwords.RaidMeter
import Sylvanite.Proof.Math.Passwords.InstQrom
import Sylvanite.Proof.Math.Passwords.InstRaid
import Sylvanite.Proof.Math.Passwords.InstNames
import Sylvanite.Proof.Math.Passwords.Tape
import Sylvanite.Proof.Math.Passwords.TwinNum
import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Uc.Data
import Sylvanite.Proof.Math.Final.Secure
import Sylvanite.Spec.Lemmas.Eqns.Spec.Fips202.Lanes
/-! The claims about hardening, bundled with their numbers, and the OPRF's terms for a suite. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Nizk Quantum

variable {Leak : Type} {M : Model Bytes H}

section
variable [Raid.Channel]
theorem hardening_of {Γ : Played M Leak} {S hard shape o o' a c μ ver ver' off off' L lossP lossR I I' A B}
    [Raid.Ver shape ver] (u : Terms L lossP A B) (hμ : ∀ {g t T}, t + 2 ≤ T → twinErr L g t ≤ μ g T) (h1 : S.nOut = 1)
    (h : Worlds hard Γ S a c ver o Class.all off L lossP lossR I)
    (h' : Worlds hard Γ S a c ver' o' Class.all off' L lossP lossR I') (l : Harden.Lone Γ S hard a c ver' o' L lossP)
    (hb : Harden.Binding Γ shape (Harden.rogueWork a c) fun _ T => 2 * A T) :
    Hardening Γ shape o o' a c μ (fun q T => 8 * A T + 8 * B q T) off :=
  ⟨Raid.secure_of u hμ h1 h,
    fun Z b T c => (Harden.oblivious_lone u l Z b T c).trans (add_le_add le_rfl (by beta_reduce; gcongr <;> norm_num)),
    fun d Z b T x c y => (Harden.unveiled_of u h' d Z b T x c y).trans
      (add_le_add le_rfl (le_add_right (by beta_reduce; gcongr; norm_num))),
    fun Z b c => (hb Z b c).trans (le_add_right (by beta_reduce; gcongr; norm_num))⟩
end

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (f : ℕ → Leak) (hard : Stretch → Bytes → Bytes → Bytes)

section
variable {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) {setup} {κ : Numbers}
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)]
include s
theorem data_plain (h : (T.data setup).Simulates f (fun lim E => real ((T.data setup).spec.mapLeak f) lim E true) κ) :
    RomSimBy hard ((T.data setup).played f hard) ((T.data setup).spec.mapLeak f) (2 ^ 31) (2 ^ 42) false
      ((T.data setup).plainOprf f hard κ) ((T.data setup).ucSim.mapLeak f) :=
  romSim_plain s f hard (h _ fun b e => .inl (wider s b e).1)
theorem data_verifiable
    (h : (T.data setup).SimulatesVerifiable f (fun lim E => real ((T.data setup).spec.mapLeak f) lim E true) κ) :
    RomSimBy hard ((T.data setup).played f hard) ((T.data setup).spec.mapLeak f) (2 ^ 31) (2 ^ 42) true
      ((T.data setup).verOprf f hard κ) ((T.data setup).ucSim.mapLeak f) :=
  romSim_verifiable s f hard (h _ fun b e => .inl (wider s b e).1)
end

variable {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) {shape : Bytes → Option Shape} {a b : ℕ} {ver : Bool}
  (h1 : (specOf T f).nOut = 1) (ha : 1 ≤ a) (hb : 2 ^ 39 ≤ b)
include s ha hb

theorem binding_spec {ok L lossP A B} (hM : M.Pointwise ok) (u : Terms L lossP A B) (hc : CollB M L.coll)
    (hs : SearchB M L.search) : Harden.Binding (fun g => g.play (M := M) (specOf T f) hard) shape
      (Harden.rogueWork a b) fun _ T => 2 * A T := fun Z x hZ =>
  (congrArg (· true) (play_lazy s f hM hard (Harden.binding_linear _) Z)).trans_le
    (Harden.binding_of hM u hc hs (lazy_costs s f) ha (by omega) Z x hZ)

include h1
theorem hardening_rom [Raid.Channel] [Raid.Ver shape ver] {o o' X X' ver'}
    (h : RomSimBy hard (fun g => g.play (specOf T f) hard) (specOf T f) a b ver o X)
    (h' : RomSimBy hard (fun g => g.play (specOf T f) hard) (specOf T f) a b ver' o' X') :
    Hardening (M := Rom) (fun g => g.play (specOf T f) hard) shape o o' a b romTwin romErr true :=
  romErr_eq ▸ hardening_of terms_rom twin_rom h1 h.worlds h'.worlds (RomSim.lone ⟨_, h'⟩)
    (binding_spec f hard s ha hb Pointwise.rom terms_rom collB_rom searchB_rom)

end Sylvanite.Pw
