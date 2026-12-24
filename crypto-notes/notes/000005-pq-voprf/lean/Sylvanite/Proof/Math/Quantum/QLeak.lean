import Sylvanite.Proof.Math.Final.SecureLeak
import Sylvanite.Proof.Math.Final.TransferFamily
import Sylvanite.Spec.Final.QClaims
import Sylvanite.Proof.Math.Quantum.Defs
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
/-! The quantum claims carry over to a function of the leakage and to code that refines. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Bridge Quantum
variable {Z : Suite} [Nonempty (Fin Z.P.m)] {Leak Leak' : Type} (f : Leak → Leak')
  {S : Scheme Bytes (RB Bytes Block) Leak} {X : S.ClientSim} {k : Numbers} {w : ℕ} {good} {M : Reg Bytes}

theorem QPrivate.mapLeak (h : QPrivate (S.play good (Qrom M)) S X k w) :
    QPrivate ((S.mapLeak f).play good (Qrom M)) (S.mapLeak f) (X.mapLeak f) k w where
  laws H := have ⟨a, b, c, d⟩ := h.laws H; ⟨a.mapLeak f, b.mapLeak f, c.mapLeak f, d.mapLeak f⟩
  popriv1 A n T a w :=
    (S.popriv1Adv_mapLeak f A).trans_le (h.popriv1 _ n T (a.seeing (Pop1.relabel f)) w)
  priv A n T a w := (S.privAdv_mapLeak f A).trans_le (h.priv _ n T (a.seeing (Cli.relabel f)) w)
  sim lim A n T a w :=
    (S.simAdv_mapLeak f X false lim A).trans_le (h.sim lim _ n T (a.seeing (Cli.relabel f)) w)
  key A n T a w := (S.keyAdv_mapLeak f good A).trans_le (h.key _ n T (a.seeing (Cli.relabel f)) w)

theorem QVerifiable.mapLeak (h : QVerifiable (S.play good (Qrom M)) S X k w) :
    QVerifiable ((S.mapLeak f).play good (Qrom M)) (S.mapLeak f) (X.mapLeak f) k w where
  verif R A n T a w :=
    (S.verifAdv_mapLeak f R A).trans_le (h.verif R _ n T (a.seeing (Cli.relabel f)) w)
  uniq R A n T a w :=
    (S.uniqAdv_mapLeak f R A).trans_le (h.uniq R _ n T (a.seeing (Cli.relabel f)) w)
  exact R A n T a w :=
    (S.simAdv_mapLeak f X true R A).trans_le (h.exact R _ n T (a.seeing (Cli.relabel f)) w)
  popriv2 R A n T a w :=
    (S.popriv2Adv_mapLeak f R A).trans_le (h.popriv2 R _ n T (a.seeing (Pop2.relabel f)) w)
  batch R m b b' A n T x y a w := by
    have := h.batch R m b b' _ n T x y (a.seeing (Batch.relabel f)) w
    simpa only [play, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_batch f _ _)]
      using this
  unlink R m D len A n T x a w := by
    have := h.unlink R m D len _ n T x (a.seeing (Unlink.relabel f)) w
    simpa only [play, withClients_mapLeak, seeing_map, seeing_wrap_of _ _ (seeing_unlink f _ _ _)]
      using this

theorem qplayMean_eq {S : (∀ q, RB Bytes Block q) → Scheme Bytes (RB Bytes Block) Leak}
    {S' : Scheme Bytes (RB Bytes Block) Leak}
    (h : ∀ H, Nonempty ((S H).Refines S' H)) (good) (M : Reg Bytes) :
    qplayMean S good M = S'.play good (Qrom M) := by
  have ρ := fun H => (h H).some
  let N : (Qrom M).Slices := Slices.rom.extend _ _ _
  simp only [qplayMean, Scheme.play, Play.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext A; exact N.real ρ A true
  · funext lim A; exact N.withClients ρ lim A true
  · funext g p A; exact N.pwAdv ρ g p A
  · funext lim A; exact N.verifAdv ρ lim A
  · funext lim A; exact N.uniqAdv ρ lim A
  · funext A; exact N.keyAdv ρ good A

end Sylvanite.Final
