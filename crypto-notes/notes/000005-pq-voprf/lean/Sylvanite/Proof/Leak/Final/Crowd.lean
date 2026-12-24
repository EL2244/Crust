import Sylvanite.Spec.Traced.Final.CrowdDefs
import Sylvanite.Proof.Leak.Final.Perm
import Sylvanite.Proof.Leak.Final.QClaims
import Sylvanite.Proof.Math.Final.Crowd
import Sylvanite.Proof.Math.Sponge.ExtraSuites
/-! Proofs of the claims of CrowdDefs.lean from those without other clients. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme Model
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} {D : Data C (proofs C.hashes cl k)} {cx : params_ctx.Ctx}
  {lo hi : ℕ} {n : Numbers} {verifiable : Prop}

theorem _root_.Sylvanite.Final.UnlinkTight.on {Leak} {M M' : Model Final.Bytes (RB Final.Bytes Block)}
    {Γ : Play M' Leak} (X : Emul M M') {ok ok' o c k x} (hok : ∀ A n N, ok' A n N → ok (X.adv A) n N)
    (h : UnlinkTight Γ ok o c k x) : UnlinkTight (Γ.on X.adv) ok' o c k x :=
  fun r m D len A n N T d a b => by
    refine le_of_eq_of_le (congrArg (Γ.clients r) ?_) (h r m D len _ n N T d (hok _ _ _ a) b)
    exact Emul.adv_wrap (Emul.unlink _ _ _ _) (fun _ => .pure _) A {}

theorem _root_.Sylvanite.Final.QUnlinkTight.on {Leak} {M M' : Model Final.Bytes (RB Final.Bytes Block)}
    {Γ : Play M' Leak} (X : Emul M M') {ok ok' f o w k x} (hok : ∀ A n, ok' A n → ok (X.adv A) n)
    (h : QUnlinkTight Γ ok f o w k x) : QUnlinkTight (Γ.on X.adv) ok' f o w k x :=
  fun r m D len A n T d a b => by
    refine le_of_eq_of_le (congrArg (Γ.clients r) ?_) (h r m D len _ n T d (hok _ _ a) b)
    exact Emul.adv_wrap (Emul.unlink _ _ _ _) (fun _ => .pure _) A {}

/-- What the lazy parties give. -/
structure Others (D : Data C (proofs C.hashes cl k)) : Prop where
  refines : ∀ O, Nonempty (D.lazySpecL.Refines D.specL O)
  costs : ∃ X, D.lazySpecL.Costs X (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132

open Consts in
theorem others_of (h : C.Fits) (f : ProofFits cl k) (s : C.Small cl k) (z : LazyFits cl k) (Good setup) {X}
    (hY : (lazy (bridge h (proofBytes h f)) (C.wire cl k) (Leak.parties (shows _ cl k) (C.wire cl k))
      Good).Costs X (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132) :
    Others ⟨C.wire cl k, Good, bridge h (proofBytes h f), setup⟩ :=
  ⟨fun O => ⟨lazy_refinesL h f s z Good O⟩, X, hY⟩

variable (o : Others D) {E : View → Comp Final.Bytes (RB Final.Bytes Block) (Shown → Seen)}
  (hE : Completes E (2 ^ 20))

theorem cost_filled {Q R L L' α} {E : View → Comp Q R (L → L')} {v : Q → ℕ} {x}
    {c : Comp Q R (L × α)} {a b} (h : c.Cost v a) (e : (E x).Cost v b) :
    (completed E x c).Cost v (a + b) := h.bind fun _ => e.map _

theorem filled_count {Q R L L'} {S : Scheme Q R L} {X} {E : View → Comp Q R (L → L')} {a b d e f g c}
    (h : S.Costs X a b d e f g) (hE : ∀ v, (E v).QBound (c * v.weight))
    (hb : b + c * 8 ≤ 2 ^ 31) (hd : d ≤ 2 ^ 38) (hf : f ≤ 2 ^ 5) (q s) :
    ((S.addLeak E).clients ⊤ q s).QBound q.strings :=
  (crowd_cost (T := S.addLeak E) (a := b + c * 8) (b := d + c * 0) (f := f + c * 0)
    (fun _ _ => cost_filled (h.validate ..) (hE _))
    (fun _ _ => cost_filled (h.stored ..) (hE _))
    (fun _ _ _ => (cost_filled (h.blind ..) (hE _)).map _)
    (fun _ _ => (cost_filled ((h.finalize ..).map _) (hE _)).map _) ⊤ q s).mono (by
      cases q
      exacts [hb, hd, hf])

include o hE

theorem Others.ref (O) : Nonempty ((D.lazySpecL.addLeak E).Refines (D.specL.addLeak E) O) :=
  (hE.det O).elim fun _ e => ⟨(o.refines O).some.addLeak e e⟩

theorem Others.count (q s) : ((D.lazySpecL.addLeak E).clients ⊤ q s).QBound q.strings :=
  filled_count o.costs.choose_spec hE.cost (by norm_num) le_rfl (by norm_num) q s

theorem Others.ideal {M : Model Final.Bytes (RB Final.Bytes Block)} {ok} (hM : M.Pointwise ok)
    (T : Scheme Final.Bytes (RB Final.Bytes Block) Seen) (lim) (A : Scheme.Env (M.among (D.specL.addLeak E)) Seen Bool) :
    T.withClients lim A true =
      T.withClients lim ((M.runs (D.specL.addLeak E) (D.lazySpecL.addLeak E)).adv A) true :=
  congrFun (congrFun (congrArg Play.clients
    (play_of_exact (fun _ => among_avg hM (o.ref hE)) T D.good)) lim) A

omit hE
variable [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)]

theorem crowdT [Dict] (r : TracedRefines D cx lo hi (2 ^ 20)) (s : SecureT D cx lo hi (2 ^ 20) n)
    (v : verifiable → VerifiableT D cx lo hi (2 ^ 20) n) : CrowdT D cx lo hi (2 ^ 20) n verifiable := by
  intro m E S F
  have hE := completesIn cx P lo hi (2 ^ 20) m
  have e := among_family (M := Rom) mean (PMF.pure ()) (fun O => (fixed O).step)
    (fun _ => Fixed.fixed) (r m) (o.ref hE) D.good
  have w := fun {G RG α} (A : (Rom.among S).Adv G RG α) cs n (_ : ℕ) (h : Within A (fun _ => []) cs n) =>
    h.adv (runs_cheap (o.count hE))
  have i := fun e => o.ideal hE Pointwise.rom (S.simulated (D.simL.addLeak E) e)
  refine e ▸ ⟨PrivateFor.on (ok := fun A cs n _ => Within A (fun _ => []) cs n)
      (I := fun e l A => (S.simulated (D.simL.addLeak E) e).withClients l A true) i w
      ⟨fun A n _ => (s m).priv A n, fun l A n _ => (s m).sim l A n, fun A n _ => (s m).key A n⟩,
    fun h => VerifiableFor.on (ok := fun A cs n _ => Within A (fun _ => []) cs n)
      (I := fun e l A => (S.simulated (D.simL.addLeak E) e).withClients l A true) i w ?_⟩
  have v := v h m
  exact ⟨fun r A n _ => v.verif r A n, fun r A n _ => v.uniq r A n, fun r A n _ => v.exact r A n,
    fun r A n _ => v.popriv2 r A n, fun r m b b' A n _ => v.batch r m b b' A n,
    fun r m D l A n _ => v.unlink r m D l A n⟩

omit [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)] in
theorem qcrowdT [Dict] {w M} (r : TracedRefines D cx lo hi (2 ^ 20))
    (p : D.QPrivateL (D.specL.play D.good (Qrom M)) n w)
    (v : verifiable → QVerifiableT D cx lo hi (2 ^ 20) n w M) :
    QCrowdT D cx lo hi (2 ^ 20) n verifiable w M := by
  have s : ∀ m, QPrivateAt (2 ^ 20) (qtracedPlay D cx M m)
      (D.specL.addLeak (completeIn cx P lo hi (2 ^ 20) m)) (D.simL.addLeak _) n w := fun m => by
    rw [qtracedPlay, qplayMean_eq (r m)]; exact QPrivate.addLeak (completesIn ..) p
  intro m E S F
  have hE := completesIn cx P lo hi (2 ^ 20) m
  have e := among_family (M := Qrom M) mean (qfixed default M).init (fun O => (qfixed O M).step)
    (fun O => (Fixed.fixed (H := O)).extend _ _ _) (r m) (o.ref hE) D.good
  have w := fun {G RG α} (A : ((Qrom M).among S).Adv G RG α) cs n (_ : ℕ)
    (h : Within A (fun _ => []) cs n) => h.adv (runs_cheap (o.count hE))
  have i := fun e => o.ideal hE (qpointwise M) (S.simulated (D.simL.addLeak E) e)
  refine e ▸ ⟨PrivateFor.on (ok := fun A cs n _ => Within A (fun _ => []) cs n)
      (I := fun e l A => (S.simulated (D.simL.addLeak E) e).withClients l A true) i w
      ⟨fun A n _ => (s m).priv A n, fun l A n _ => (s m).sim l A n, fun A n _ => (s m).key A n⟩,
    fun h => VerifiableFor.on (ok := fun A cs n _ => Within A (fun _ => []) cs n)
      (I := fun e l A => (S.simulated (D.simL.addLeak E) e).withClients l A true) i w ?_⟩
  have v := v h m
  exact ⟨fun r A n _ => v.verif r A n, fun r A n _ => v.uniq r A n, fun r A n _ => v.exact r A n,
    fun r A n _ => v.popriv2 r A n, fun r m b b' A n _ => v.batch r m b b' A n,
    fun r m D l A n _ => v.unlink r m D l A n⟩

omit [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)]

theorem crowdUnlinkT [Dict] (r : TracedRefines D cx lo hi (2 ^ 20))
    (h : ∀ m, UnlinkRom (tracedPlay D cx m) P.nMain (2 ^ 20) n) : CrowdUnlinkT D cx lo hi (2 ^ 20) n := by
  intro m E S F
  have hE := completesIn cx P lo hi (2 ^ 20) m
  have e := among_family (M := Rom) mean (PMF.pure ()) (fun O => (fixed O).step)
    (fun _ => Fixed.fixed) (r m) (o.ref hE) D.good
  exact e ▸ UnlinkTight.on _ (fun A n _ h => h.adv (runs_cheap (o.count hE))) (h m)

theorem crowdUnlinkQ [Dict] {w M} (r : TracedRefines D cx lo hi (2 ^ 20))
    (h : ∀ m, UnlinkQrom (qtracedPlay D cx M m) P.nMain (2 ^ 20) w n) :
    CrowdUnlinkQ D cx lo hi (2 ^ 20) n w M := by
  intro m E S F
  have hE := completesIn cx P lo hi (2 ^ 20) m
  have e := among_family (M := Qrom M) mean (qfixed default M).init (fun O => (qfixed O M).step)
    (fun O => (Fixed.fixed (H := O)).extend _ _ _) (r m) (o.ref hE) D.good
  exact e ▸ QUnlinkTight.on _ (fun A n h => h.adv (runs_cheap (o.count hE))) (h m)

end Sylvanite.Impl.Code
