import Sylvanite.Proof.Math.Leak.QRedLazyPub
import Sylvanite.Spec.Leak.QRed
/-! The adversaries of the reductions with leakage are tame for lazy and full reading. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum Suite Seeding Bridge Model Scheme Leak QPrfL
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {Y : Type} {RY : Y → Type}
  {shut : N.cl.Q → Prop} {H H' : ∀ q, TR C N q} {G : Type} {RG : G → Type} {α Λ : Type}
  {M : Model (TQ C N) (TR C N)}

namespace Tame
theorem srvL (q : Srv) : TameA shut H H' (Scheme.srv q : M.Adv Srv (Srv.Ans Λ) _) := .call _

theorem valuesL (i t xs) : TameA shut H H' (Scheme.values i t xs : M.Adv Srv (Srv.Ans Λ) _) := by
  induction xs with
  | nil => exact .pure _
  | cons x xs ih => exact (srvL _).bind fun _ => ih.map _

theorem omuL {S : Scheme (TQ C N) (TR C N) Λ} {A : M.Adv Srv (Srv.Ans Λ) Forgery}
    (h : TameA shut H H' A) : TameA shut H H' (S.omu A) := by
  refine (h.wrap (fun _ _ => (Tame.call _).map _) _).bind fun o => ?_
  dsimp only
  split
  · refine Tame.every fun c e => ?_
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 e
    exact (Tame.call _).map _
  · exact .pure _

section
variable {c : ∀ q : Srv, M.Adv G RG (q.Ans Λ)} (hc : ∀ q, TameA shut H H' (c q))
include hc
theorem focusSrvL (u made secs q s) : TameA shut H H' (Scheme.focusSrv c u made secs q s) := by
  cases q <;> first | exact .pure _ | exact (hc _).on .. | exact (hc _).map _

theorem openingL (u n) {k : _ → _ → M.Adv G RG α} (hk : ∀ a b, TameA shut H H' (k a b)) :
    TameA shut H H' (Scheme.opening c u n k) := by
  refine Tame.bind ?_ fun _ => (Tame.mapM (fun j => hc (.corrupt j)) _).bind fun _ => hk _ _
  induction u with
  | zero => exact .pure _
  | succ u ih => exact ih.bind fun _ => (hc _).map _
end

theorem focusSL {A : M.Adv Srv (Srv.Ans Λ) α} (h : TameA shut H H' A) (u n) :
    TameA shut H H' (Scheme.focusS u n A) :=
  .openingL srvL u n fun _ _ => (h.wrap (focusSrvL srvL _ _ _) _).map _

theorem focusL {A : M.Adv Pw (Pw.Ans Λ) Bytes} (h : TameA shut H H' A) (u n) :
    TameA shut H H' (Scheme.focus u n A) := by
  refine .openingL (c := fun q => pwCall (.srv q)) (fun q => .call (Pw.srv q)) u n fun _ _ =>
    (h.wrap (fun q s => ?_) _).map _
  cases q <;> first
    | exact .focusSrvL (c := fun q => pwCall (.srv q)) (fun q => .call (Pw.srv q)) ..
    | exact (Tame.call _).on .. | exact (Tame.call _).map _
end Tame

section
variable {L : N.Shows} {kept : Kept C N} {W : (C.suite N).Codec} {okCl okPk}
  (z : ProgAlikeL L kept W okCl okPk shut H H') (Good : P.PkWit → Prop)
include z

namespace ProgAlikeL
variable {ι ι' : ∀ q, Comp Y RY (TR C N q)} (h : Hand shut H H' ι ι')
include h

theorem slimRequest (i t l k s) : SameP ι ι' ((typed W (parties L W) Good).slimRequest
    (Leak.clientSim L W Good) (Leak.echo L W Good) i t l k s) := by
  refine (z.validate h.toHandK Good ..).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ck
  · exact .pure _
  refine (z.start h Good ..).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | ⟨_, _⟩
  · exact .pure _
  · exact (z.reply h.toHandK Good _).bind fun _ => .pure _

theorem slimSession (i t l k s) : SameP ι ι' ((typed W (parties L W) Good).slimSession
    (Leak.clientSim L W Good) (Leak.echo L W Good) i t l k s) := by
  refine (z.slimRequest Good h ..).bind fun ⟨⟨_, o⟩, _⟩ => ?_
  rcases o with _ | ⟨_, _, _⟩
  · exact .pure _
  refine (z.again h Good ..).bind fun ⟨_, o⟩ => ?_
  rcases o with _ | _
  · exact .pure _
  · exact (z.finish h.toHandK Good ..).bind fun _ => .pure _

theorem slimStart (i t l s) : SameP ι ι' ((typed W (parties L W) Good).slimStart
    (Leak.clientSim L W Good) (Leak.echo L W Good) i t l s) := by
  refine SameP.map ?_ _
  cases s.key i
  exacts [.pure _, z.slimRequest Good h ..]

theorem slimFinish (j r s) :
    SameP ι ι' ((typed W (parties L W) Good).slimFinish (Leak.clientSim L W Good) j r s) := by
  unfold Scheme.slimFinish; split
  exacts [(z.finish h.toHandK Good ..).map _, .pure _]

theorem pwClient (x q s) : SameP ι ι' ((Leak.clientSim L W Good).mute.pwClient x q s) := by
  rcases q with (_ | _) | _ | _
  · exact (z.validate h.toHandK Good ..).bind fun _ => .pure _
  · simp only [Scheme.pwClient, Scheme.clients]; split
    exacts [.pure _, (z.stored h.toHandK Good ..).bind fun _ => .pure _]
  · simp only [Scheme.pwClient, Scheme.clients]; split
    exacts [(z.start h Good ..).bind fun _ => .pure _, .pure _]
  · refine SameP.map ?_ _
    simp only [Scheme.clients]; split
    · split
      exacts [.pure _, ((z.finish h.toHandK Good ..).map _).bind fun _ => .pure _]
    · exact .pure _
end ProgAlikeL

namespace Tame
theorem slimRestL {A : M.Adv Srv (Srv.Ans Shown) α} (h : TameA shut H H' A) (made) :
    TameA shut H H' ((typed W (parties L W) Good).slimRest (Leak.lastT L W Good)
      (Leak.clientSim L W Good) (Leak.echo L W Good) A made) := by
  refine (h.wrap (fun q s => ?_) _).map _
  cases q with
  | key => exact .pure _
  | corrupt => simp only [slimCall]; split; exacts [(srvL _).map _, .pure _]
  | upkeep => exact .elim _ (.pure _) fun _ => (srvL _).map _
  | eval =>
    exact .elim _ (.pure _) fun _ => .elim _ ((srvL _).map _) fun _ =>
      (Tame.hon fun h => z.again h Good ..).map _
  | value => exact .elim _ (.pure _) fun _ => (srvL _).map _
  | check =>
    exact .elim _ (.pure _) fun _ => (srvL _).bind fun _ =>
      (Tame.hon fun h => z.verdict h.toHandK Good ..).map _
  | session =>
    refine .elim _ (.pure _) fun _ => (Tame.hon fun h => z.slimSession Good h ..).bind fun _ => ?_
    dsimp only
    split
    exacts [.pure _, (valuesL ..).map _]
  | start => exact .hon fun h => z.slimStart Good h ..
  | finish => exact .hon fun h => z.slimFinish Good h ..

theorem tell {A : M.Adv Srv (Srv.Ans Shown) α} (h : TameA shut H H' A) (s) :
    TameA shut H H' ((retell W).tell s A) := by
  have l : ∀ s i t n, TameA shut H H'
      (alone (Model.hon ((retell W).looked s i t n)) : M.Adv Srv (Srv.Ans ℕ) _) := fun s i t n =>
    .hon fun h => by
      unfold Retell.looked
      cases (s.getD i ([], none)).2
      exacts [.pure _, (z.afterTag h.toHandK ..).map _]
  refine (h.wrap (fun q s => ?_) _).map _
  cases q <;> first | exact (srvL _).map _ | exact (l ..).bind fun _ => (srvL _).map _

theorem victimL {A : M.Adv Pw (Pw.Ans Shown) Bytes} (h : TameA shut H H' A) (s) :
    TameA shut H H' (Model.wrap (blankVictim (Leak.clientSim L W Good)) A s) := by
  refine h.wrap (fun q s => ?_) _
  cases q with
  | cli => exact (Tame.hon fun h => z.pwClient Good h ..).map _
  | srv => exact ((Tame.call _).map _).map _
  | enrol => simp only [blankVictim, Scheme.victim]; split; exacts [.pure _, (Tame.coin _).map _]
  | steal => exact .elim _ (.pure _) fun _ => (Tame.call _).map _
  | _ => exact .elim _ (.pure _) fun _ => ((Tame.call _).map _).map _

theorem pwPlainL {A : M.Adv Pw (Pw.Ans Shown) Bytes} (h : TameA shut H H' A) (g) :
    TameA shut H H' (Scheme.pwPlain (Leak.clientSim L W Good) g A) := (h.victimL z Good _).map _

theorem pwPrfL {A : M.Adv Pw (Pw.Ans Shown) Bytes} (h : TameA shut H H' A) (g p) :
    TameA shut H H' (Scheme.pwPrf (Leak.clientSim L W Good) g p A) := (h.victimL z Good _).map _
end Tame

end

namespace QPrfL
open QPrf
variable {L : N.Shows} {kept : Kept C N} {okCl okPk} (T : Setting C N) (z : ProgAlikeL L kept T.W okCl okPk shut H H')
  {rd rd' : ∀ q : (C.seeding N).Q, Comp Y RY ((C.seeding N).R q)}
  (e : ∀ q, QPrf.wCl q = 0 → rd q = .pure (H (.inr q)))
  (e' : ∀ q, QPrf.wCl q = 0 → rd' q = .pure (H' (.inr q)))
include e e'

/-- The handlers of the keys phase, when all its hashes are answered from the functions. -/
theorem handK_via₂ : HandK H H' (fun q => (ask₂ C N q).subst (via₂ rd))
    fun q => (ask₂ C N q).subst (via₂ rd') := by
  refine ⟨?_, fun q => (subst_ask ..).trans (e _ rfl), fun q => (subst_ask ..).trans (e' _ rfl)⟩
  rintro (b | (q | q | q) | q) a <;> try rfl
  all_goals
    refine (subst_ask ..).trans ((e _ rfl).trans (Eq.trans ?_ ((subst_ask ..).trans (e' _ rfl)).symm))
    exact congrArg _ a

include z
theorem same_mkK : SameP (via₂ rd) (via₂ rd') (mkK L T) := .subst (z.makeK (handK_via₂ e e') _)

theorem same_ownK (k : (C.suite N).Pub) (hk : okPk k.π) : SameP (via₂ rd) (via₂ rd') (ownK L kept k) :=
  .subst (ProgAlike.typ (ProgAlike.lift (z.own (handK_via₂ e e') k.pk hk)))
end QPrfL

open Nizk Consts
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k)
  (T : Setting C (proofs C.hashes c k)) (eβ : T.β = bridge h (proofBytes h f)) (eW : T.W = C.wire c k)
  {M : Reg Bytes}
include s z eβ eW

theorem Setting.progAlikeL (O) : ProgAlikeL (shows C.hashes c k) (keptLazy C c k) T.W
    ((C.clCodec c).Wf c.l) (ShortPk C k) (fun q => Sum.isRight q) (lazyFn O T.β) (fullFn T.β O) := by
  rw [eβ, eW]; exact Final.progAlikeL h f s z O

theorem Setting.Lazy.restSL {D : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} (a : T.Lazy D) (m) :
    T.Lazy (restSL (shows C.hashes c k) T D m) := fun O =>
  have y := T.progAlikeL h f s z eβ eW O
  ((a O).slimRestL y _ _).tell y _

theorem Setting.lazy_omuL (A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery) (u n) :
    T.Lazy ((T.SL (shows C.hashes c k)).omu (focusS u n (upA T.β.lower askStr A))) :=
  fun O => ((T.lazy_up h f s z eβ eW A O).focusSL u n).omuL

variable (B : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes)

theorem Setting.lazy_pwFocusL (g u n) :
    T.Lazy (pwPlain (T.XL (shows C.hashes c k)) g (focus u n (upA T.β.lower askStr B))) :=
  fun O => ((T.lazy_up h f s z eβ eW B O).focusL u n).pwPlainL (T.progAlikeL h f s z eβ eW O) _ g

theorem Setting.lazy_pwPrfL (g p) :
    T.Lazy (pwPrf (T.XL (shows C.hashes c k)) g p (upA T.β.lower askStr B)) :=
  fun O => (T.lazy_up h f s z eβ eW B O).pwPrfL (T.progAlikeL h f s z eβ eW O) _ g p

end Sylvanite.Final
