import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Spec.Math.Uc.InstSuites
import Sylvanite.Proof.Math.Uc.InstLaws
import Sylvanite.Proof.Math.Uc.InstLazy
import Sylvanite.Proof.Math.Final.LazySame
import Sylvanite.Proof.Math.Uc.CtEntropySuites
/-! The setting of the simulation theorem, for the suites on the lazy scheme. -/
namespace Sylvanite.Final.Uc
open Bridge Consts Nizk Seeding
variable {P : Params} {C : Consts P}

section
variable {N : Proofs P C.hashes} {W : (C.suite N).Codec} {Leak : Type} {Y : Parties C N Leak}
  {Good : P.PkWit → Prop} {X : (typed W Y Good).ClientSim} {L : (typed W Y Good).Last}
  {Ec : (typed W Y Good).Echo X} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)} {O H H' okCl okPk}

theorem same_symbol (h : Alike W okCl okPk H H') (k r t x) :
    SameLaw H H' (liftR (symbol W k r t x) : Comp (TQ C N) (TR C N) _) := by
  refine .liftR ?_
  unfold symbol; split
  swap; · exact .pure _
  refine Near.lift ((h.near.hsh _).bind fun r => ?_)
  split
  exacts [(h.near.hsh _).bind fun _ => .pure _, .pure _]

theorem agrees_of_stable (hι : ∀ q, (ι q).eval O = PMF.pure (H q)) (e : ∀ b, H' (.inl b) = O b)
    (h : Alike W okCl okPk H H') (s : (typed W Y Good).Stable H H') (x : X.Stable H H')
    (l : L.Stable H H') (c : Ec.Stable H H') : Agrees L Ec ι O H' := by
  have u : ∀ {α} {c : Comp (TQ C N) (TR C N) α}, SameLaw H H' c → Lowers ι O H' c := fun g =>
    (Comp.eval_subst_of _ _ _ hι _).trans g
  exact ⟨e, fun _ _ => u (s.derive ..), fun _ => u (s.keyGen _), fun _ _ _ => u (s.blindEval ..),
    fun _ _ _ => u (s.evaluate ..), fun _ _ _ _ => u (s.verify ..), fun _ => u (s.upkeep _),
    fun _ _ => u (s.validate ..), fun _ => u (s.shorten _), fun _ _ => u (s.stored ..),
    fun _ _ _ => u (s.blind ..), fun _ _ => u (s.finalize ..), fun _ _ _ _ => u (s.fn ..),
    fun _ _ _ => u (x.start ..), fun _ _ => u (x.finish ..), fun _ _ _ _ => u (x.fn ..),
    fun _ => u (l.name _), fun _ _ _ => u (l.point ..), fun _ _ _ => u (l.permit ..),
    fun _ _ _ _ _ => u (l.verdict ..), fun _ => u (c.reply _), fun _ _ _ _ => u (c.again ..),
    fun _ _ _ _ => u (same_symbol h ..)⟩
end

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}

variable {T : Final.Setting C (proofs C.hashes c k)}

theorem Std.W (s : Std T) : T.W = C.wire c k := by
  rw [Final.Setting.W, s.E, s.wcl]; rfl
theorem Std.β (s : Std T) : T.β = bridge T.fits (proofBytes T.fits s.fits) := by
  rw [Final.Setting.β, s.E]

theorem Std.reqFits (s : Std T) : ReqFits T := fun _ _ _ _ _ _ _ _ e => by
  rw [s.W]; exact cut_of_lt (cut_req T.fits s.fits s.small e).1

theorem Std.alike (s : Std T) (O) :
    Alike T.W ((C.clCodec c).Wf c.l) (ShortPk C k) (lazyFn O T.β) (T.ext O) := by
  have : T.ext O = fullFn T.β O := by funext q; cases q <;> rfl
  rw [this, s.W, s.β]; exact lazy_agree _ s.fits s.small s.lazyFits O

theorem Std.agrees (s : Std T) (O) :
    Agrees T.L₀ (echo T.W T.Good) (lazyRead T.β) O (T.ext O) :=
  agrees_of_stable (eval_lazyRead O _) (fun _ => rfl) (s.alike O)
    ((s.alike O).typed _ (s.alike O).attempts) ((s.alike O).clientSim _) ((s.alike O).lastT _)
    ((s.alike O).echo _)

theorem Std.setting (s : Std T) :
    Setting (lazyAux T) encD (free C) (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67 (2 ^ 29) := by
  have hE : (finder T.W T.β).Ok T.β := by rw [s.β]; exact finder_ok _ s.fits _
  refine ⟨static T.fits hE (fun _ => Iff.rfl) fun _ _ => rfl,
    apart T.fits (follows_lazy T.fits _) hE (partsApart T),
    fun O => laws s.lens s.reqFits _ (s.agrees O), ?_, ?_⟩
  · rw [s.β]; exact lazy_costs_le s.sizes _ _
  · unfold lazyAux; rw [s.β]; exact moreCosts_lazy _ s.fits s.sizes _ _

end Sylvanite.Final.Uc

namespace Sylvanite.Suites
open Final Uc

protected theorem _root_.Sylvanite.SuiteId.entropy (s : SuiteId) (ι) :
    EntropyCore (Q := Bytes) (A := Block) (s.setting.S₀.lower ι) (s.setting.X₀.lower ι)
    (2 ^ num(digestBits - 5))⁻¹ (2 ^ 126)⁻¹ := entropy_closed _ s.spreads (by cases s <;> decide) ι

end Sylvanite.Suites
