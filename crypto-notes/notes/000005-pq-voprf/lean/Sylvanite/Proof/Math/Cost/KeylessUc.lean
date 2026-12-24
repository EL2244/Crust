import Sylvanite.Proof.Math.Cost.Keyless
import Sylvanite.Spec.Passwords.Keyless
import Sylvanite.Proof.Math.Passwords.InstNames
import Sylvanite.Proof.Math.Uc.SecureSuites
import Meta.Num
/-!
The simulation bound with the forger's advantage as a term, for the plain and the verifiable cores and for the
password scheme through `forged`.
-/
open ENNReal
namespace Sylvanite
open Final Final.Model Final.Uc Bridge Nizk

namespace Final.Uc.Cores
variable {F Leak : Type} [Field F] [DecidableEq F] {S : Scheme Bytes (RB Bytes Block) Leak}
  {C : S.ClientSim} {P : Shape S C Digest F} {U : Aux P} {free : Bytes → Prop}
  {Z : Suite} [Nonempty (Fin Z.P.m)] {D : Z.Setup} {k : Numbers}
  {red : ℕ → Final.Rom.Adv Srv (Srv.Ans Leak) Scheme.Forgery → Z.OmuAdv} (h : Cores U free D k red)
  {E : Env Final.Rom free Leak Bool} {n : Count} {g T : ℕ} (w : Within E Call.srvCalls Call.cliCalls n)
  (hg : Calls E Call.wHash g)
include h w hg

theorem close_omu {v : Bool} {lim : ℕ∞} {εD} (hd : v = true → DevFull S C lim εD) (hv : v = true ∨ S.nOut = 1)
    {m} (hm : m = if v then 0 else n.finish) (hT : ucWork n g m ≤ T) {d : ℝ≥0∞}
    (dv : (if v then εD (tSrv (2 ^ 41) (2 ^ 23) 132 (n.hash + g) n.key n.upkeep n.eval (n.value + n.check))
      n.load n.start n.finish else 0) ≤ d + 2 * tau T) :
    gap (real S lim E true) (ideal S (P.simulator encD) v lim E true) ≤
      S.omuAdv (forger P encD U.tools lim (n.hash + g) m E) + ucStat k n T + d := by
  have c := real_close_ideal h.setting h.sim h.bind h.zero h.entropy hd hv (bound_of w hg) hm
  obtain ⟨-, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉⟩ := counts h.nOut hT
  refine (adv_le_of_close c).trans ?_
  have card : (Fintype.card Digest : ℝ≥0∞) = 2 ^ num(digestBits) := Nizk.KeyCfg.card_digest
  have s₆ : ((n.start * S.nOut * (n.start * S.nOut + (n.hash + g)) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits) ≤ tau T :=
    le_tau' (by rw [sq]; exact Nat.mul_le_mul (by omega) c₆)
  have s₇ : (tLast S.nOut (n.hash + g) (n.value + n.check) n.finish m : ℝ≥0∞) ^ 2 / (2 * 2 ^ num(digestBits)) ≤
      tau T := by
    unfold tau; gcongr; exact le_mul_of_one_le_left' one_le_two
  rw [card, ucStat, client_tau]
  refine (add_le_add (sim_tau c₁ le_rfl) (add_le_add (add_le_add (add_le_add (add_le_add (bind_tau c₃)
    (prefix_tau c₈ c₉)) (zero_tau c₄)) dv) (add_le_add (add_le_add (add_le_add (add_le_add le_rfl
      (sim_tau c₂ le_rfl)) (zero_tau c₅)) s₆) s₇))).trans ?_
  generalize S.omuAdv _ = x, (n.start : ℝ≥0∞) / 2 ^ k.b = y, (T : ℝ≥0∞) / 2 ^ num(level) = z,
    (n.start : ℝ≥0∞) / 2 ^ 126 = w
  calc _ = x + 2 * y + 8 * z + w + d + 345 * tau T := by ring
    _ ≤ x + 2 * y + 8 * z + w + d + 512 * tau T := by gcongr; norm_num
    _ = _ := by ring

theorem plain_omu (h₁ : S.nOut = 1) (lim) (hT : ucWork n g n.finish ≤ T) :
    gap (real S lim E true) (ideal S (P.simulator encD) false lim E true) ≤
      S.omuAdv (forger P encD U.tools lim (n.hash + g) n.finish E) + ucStat k n T := by
  simpa using h.close_omu w hg (v := false) (lim := lim) (εD := 0) nofun (.inr h₁) rfl hT (d := 0) zero_le

theorem verifiable_omu (R : ℕ) (hd : DevFull S C R (devFullErr k.e R)) (hT : ucWork n g 0 + R ≤ T) :
    gap (real S R E true) (ideal S (P.simulator encD) true R E true) ≤
      S.omuAdv (forger P encD U.tools R (n.hash + g) 0 E) + ucStat k n T + R / 2 ^ k.e :=
  h.close_omu w hg (v := true) (fun _ => hd) (.inl rfl) (m := 0) rfl (by omega) (by
    have a : (min (R : ℕ∞) n.finish).toNat ≤ R := ENat.toNat_le_of_le_natCast (min_le_left ..)
    rw [if_pos rfl, devFullErr, div_eq_mul_inv (R : ℝ≥0∞), tau, mul_div_assoc]
    have : tClient (tSrv (2 ^ 41) (2 ^ 23) 132 (n.hash + g) n.key n.upkeep n.eval (n.value + n.check))
        n.load n.start n.finish + (min (R : ℕ∞) n.finish).toNat ≤ T := by
      simp only [tClient, tCli, tSrv, ucWork] at *; omega
    gcongr)
end Final.Uc.Cores

namespace Pw
variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}
  [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {setup} {κ : Numbers} (s : Supplies T setup κ) (f : ℕ → Leak)
  (hard : Stretch → Bytes → Bytes → Bytes)

/-- The advantage of the forger that is built from `Z`. -/
noncomputable def forged (lim : ℕ∞) (q m : ℕ) (Z : Env Rom free Leak Bool) : ℝ≥0∞ :=
  (lazyScheme T).omuAdv (forger (Uc.shape (X := T.X₀) T.W id T.L₀ (finder T.W T.β) (lazyRead T.β)) encD
    (lazyAux T).tools lim q m (seen f (fun b e => (wider s.std b e).1) Z))

include s in
theorem real_seen' {fr : Bytes → Prop} {α} (h : ∀ b, free b → fr b) (lim) (Z : Env Rom free Leak α) :
    real (specOf T f) lim Z = real (lazyScheme T) lim (seen f h Z) := by
  rw [seen, real_widen, real_mapLeak, real_lowering T s.std.agrees Model.Pointwise.rom]; rfl

theorem ideal_seen' {fr : Bytes → Prop} {α} (h : ∀ b, free b → fr b) {W : World Bytes H Digest} (X : Simulator Rom W ℕ)
    (v lim) (Z : Env Rom free Leak α) :
    ideal (specOf T f) (X.mapLeak f) v lim Z = ideal (lazyScheme T) X v lim (seen f h Z) := by
  rw [seen, ideal_widen, ← ideal_mapLeak]
  exact ideal_congr rfl rfl ..

theorem omuSim_plain (h₁ : P.nMain = 1) :
    RomSimBy hard (fun g => g.play (specOf T f) hard) (specOf T f) (2 ^ 31) (2 ^ 42) false
      (oprfOf hard (fun n g t => ucWork n g.1 n.finish ≤ t) fun n g t Z =>
        forged s f ⊤ (n.hash + g.1) n.finish Z + ucStat κ n t) ((lazySim T).mapLeak f) := by
  refine ⟨steps_rom s.std f, values_rom s.std f, fun n g t ok _ => Near.close fun Z w c => ?_⟩
  obtain ⟨w, c⟩ := seen_within f (fun b e => (wider s.std b e).1) w c
  rw [ucAdv, ideal_upRom, real_seen' s f fun b e => (wider s.std b e).1,
    ideal_seen' f fun b e => (wider s.std b e).1]
  exact (s.cores fun _ e => e).plain_omu w c h₁ ⊤ ok

end Pw

end Sylvanite
