import Sylvanite.Spec.Traced.Final.IndDefs
import Sylvanite.Proof.Leak.Final.Perm
import Sylvanite.Proof.Leak.Final.QClaims
import Sylvanite.Proof.Math.Ind.Compose
import Sylvanite.Proof.Math.Final.Strings.Laws
import Sylvanite.Proof.Math.Leak.Clients
import Sylvanite.Proof.Math.Leak.QExtraMain
import Sylvanite.Proof.Math.Sponge.Extra
import Sylvanite.Proof.Math.Sponge.Secure
/-! Proofs of the claims of IndDefs.lean. -/
open ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Quantum Scheme Ind
variable {Leak : Type} {S : Scheme Final.Bytes (RB Final.Bytes Block) Leak} {X : S.ClientSim} {n : Numbers}
  {v : Prop} {c w : ℕ} {good : Final.Bytes → Final.Bytes → Comp Final.Bytes (RB Final.Bytes Block) Bool}

theorem _root_.Sylvanite.Ind.IndLaws.addLeak {Leak'} (h : IndLaws X) {E : View → Comp _ _ (Leak → Leak')} (hE : Completes E c) :
    IndLaws (X.addLeak E) := fun H => ⟨loadLaws_addLeak (hE.det H) (h H).1, simLaws_addLeak E (h H).2⟩

section
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

theorem indLaws_leak {L : N.Shows} {b} (h : T.LeakCores L b) : IndLaws ((T.XL L).lower T.β.lower) := fun O =>
  have t := Tracks.exact (T := T.SL L) (X := T.XL L) (good := fun _ _ => pure true) (T.eval_lower O)
  ⟨(t.keyLaws (Setting.keyLaws_leak h.ok (T.ok_ext O))).load,
    t.simLaws (Setting.honestLaws_leak h.ok h.tries h.lens).sim⟩

theorem indLaws_of {ι'} (g : Strings.ClientLaws T.sch T.sim (goodKey T.W T.Good) T.β.lower ι' T.ext) :
    IndLaws (T.sim.lower T.β.lower) := fun O =>
  ⟨((g.reads O).keyLaws (g.keys O)).load, (g.reads O).simLaws (g.sim O)⟩

theorem indLaws_data {ι' setup} {D : Data C N} (e : T.data setup = D)
    (g : Strings.ClientLaws T.sch T.sim (goodKey T.W T.Good) T.β.lower ι' T.ext) : IndLaws D.sim := by
  subst e; exact indLaws_of g
end

theorem indLaws_dataL {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {cl : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P} {T : Setting C (proofs C.hashes cl k)} {setup b}
    {D : Data C (proofs C.hashes cl k)} (e : T.data setup = D) (h : T.LeakCores (shows _ cl k) b) :
    IndLaws D.simL := by
  subst e; exact indLaws_leak h

theorem told_zero (a : Count) : a.told 0 = a := by simp [Count.told]

section
variable {a b : Form Final.Bytes (RB Final.Bytes Block)} (i : Form.Imp a b) {P : Params} {C : Consts P} {K : Type}
  [Field K] [Fintype K] [Algebra (ZMod P.q) K] {cl : Nizk.ClientCfg P K} {k : Nizk.KeyCfg P}
  {D : Data C (proofs C.hashes cl k)} {cx lo hi}
include i
theorem IndT.imp [Sylvanite.Leak.Dict] (h : IndT a n v D cx lo hi c) : IndT b n v D cx lo hi c :=
  fun m => i _ _ _ _ _ _ _ _ _ (h m)
theorem QIndT.imp [Sylvanite.Leak.Dict] {M} (h : QIndT a n v D cx lo hi c w M) : QIndT b n v D cx lo hi c w M :=
  fun m => i _ _ _ _ _ _ _ _ _ (h m)
theorem IndP.imp {l} (h : IndP a n v D cx lo hi c l) : IndP b n v D cx lo hi c l :=
  fun m => i _ _ _ _ _ _ _ _ _ (h m)
end

variable (l : IndLaws X)
include l

theorem romBlinds {Z : Suite} [Nonempty (Fin Z.P.m)] {L Y C red}
    (s : SecureAt (Z := Z) c (S.play good Rom) S X L Y C n red) (h : v → VerifiableAt c (S.play good Rom) S X n) :
    IndRom Blinds n v X c (S.play good Rom) :=
  blinds (ok := fun A n => AtClients A n) counts_within Model.Pointwise.rom l s.sim s.key fun x => (h x).exact

theorem qromBlinds {M} (s : QPrivateAt c (S.play good (Qrom M)) S X n w)
    (h : v → QVerifiableAt c (S.play good (Qrom M)) S X n w) : IndQrom Blinds n v X c w (S.play good (Qrom M)) :=
  blinds (ok := fun A n => AtClients A n) counts_within (qpointwise M) l s.sim s.key fun x => (h x).exact

theorem romBlinds₀ {Z : Suite} [Nonempty (Fin Z.P.m)] {L Y C red}
    (s : Final.Secure (Z := Z) (S.play good Rom) S X L Y C red n) (h : v → Final.Verifiable (S.play good Rom) S X n) :
    IndRom Blinds n v X 0 (S.play good Rom) :=
  blinds (ok := fun A n => AtClients A n) counts_within Model.Pointwise.rom l
    (by simpa only [told_zero] using s.sim) (by simpa only [told_zero] using s.key)
    fun x => by simpa only [told_zero] using (h x).exact

theorem qromBlinds₀ {M} (s : Final.QPrivate (S.play good (Qrom M)) S X n w)
    (h : v → Final.QVerifiable (S.play good (Qrom M)) S X n w) : IndQrom Blinds n v X 0 w (S.play good (Qrom M)) :=
  blinds (ok := fun A n => AtClients A n) counts_within (qpointwise M) l
    (by simpa only [told_zero] using s.sim) (by simpa only [told_zero] using s.key)
    fun x => by simpa only [told_zero] using (h x).exact

theorem indPerm {Z : Suite} [Nonempty (Fin Z.P.m)] {L Y C red Γ d ps pw}
    (k : Carries Γ (S.play good Rom) (Shake.sponge.emul d) (Shake.sponge.limited d) ps pw (2 ^ 57) slack)
    (s : SecureAt (Z := Z) c (S.play good Rom) S X L Y C n red) (h : v → VerifiableAt c (S.play good Rom) S X n) :
    IndPerm Blinds n v X c d Γ :=
  (romBlinds l s h).carry k id (fun _ => rfl) fun _ _ _ a => ⟨a.clients, a.viaSim⟩

end Sylvanite.Impl.Code
