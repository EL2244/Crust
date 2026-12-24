import Sylvanite.Proof.Math.Quantum.AimDefs
import Sylvanite.Proof.Math.Quantum.PrfAtSearch
import Sylvanite.Proof.Math.Quantum.SharpVictim
/-! How many calls to H2 and CHECK the wrappers around the adversary make. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final
open Quantum hiding hon
open Model Scheme Bridge Seeding Suite
open Sylvanite.Comp hiding pure

section
variable {Q Leak α : Type} {R : Q → Type} {M : Model Q R} {ν : Q → ℕ} {S : Scheme Q R Leak}
  {L : S.Last} {X : S.ClientSim} {E : S.Echo X}

variable (L E ν) in
/-- At the weight `ν`, the simulated client's finish and the echo's reply cost at most one each, and the other
public programs cost nothing. -/
structure Scheme.Sparing : Prop where
  validate : ∀ pk r, (S.validate pk r).Cost ν 0
  stored : ∀ pk r, (S.stored pk r).Cost ν 0
  start : ∀ k t l, (X.start k t l).Cost ν 0
  finish : ∀ st r, (X.finish st r).Cost ν 1
  reply : ∀ st, (E.reply st).Cost ν 1
  again : ∀ pk t r r', (E.again pk t r r').Cost ν 0
  verdict : ∀ r t n m b, (L.verdict r t n m b).Cost ν 0

variable (h : Sparing ν L E)
include h

theorem Scheme.Sparing.request (i t lens k s) : (S.slimRequest X E i t lens k s).Cost ν 1 := by
  refine (h.validate ..).bind (m := 1) ?_
  rintro ⟨_, _ | ck⟩
  · exact .pure ..
  refine (h.start ..).bind (m := 1) ?_
  rintro ⟨_, _ | ⟨req, st⟩⟩
  exacts [.pure .., (h.reply _).bind (m := 0) fun _ => .pure ..]

theorem Scheme.Sparing.slimRest {A : M.Adv Srv (Srv.Ans Leak) α} {q qS qN} (l : Lite ν A q)
    (hS : Calls A Srv.wSession qS) (hN : Calls A Srv.wFinish qN) (made) :
    Lite ν (S.slimRest L X E A made) (q + (2 * qS + qN)) := by
  have c : ∀ g, Lite ν (srv g : M.Adv Srv (Srv.Ans Leak) _) 0 := fun _ => Lite.call _
  have vs : ∀ i t xs, Lite ν (values i t xs : M.Adv Srv (Srv.Ans Leak) _) 0 := fun i t xs => by
    induction xs with
    | nil => exact .pure ..
    | cons x xs ih => exact (c _).bind (m := 0) fun _ => ih.map _
  refine (Lite.wrap (w := fun g => 2 * g.wSession + g.wFinish) (fun g s => ?_) l ((hS.smul 2).add hN) _).map _
  cases g <;> simp only [slimCall, Srv.wSession, Srv.wFinish, mul_zero, mul_one, add_zero, zero_add]
  case key => exact .pure ..
  case corrupt => split; exacts [(c _).map _, .pure ..]
  case start =>
    refine .hon (Cost.map ?_ _)
    rcases s.key _ with _ | k
    exacts [.pure .., (h.request ..).mono (by omega)]
  case finish =>
    refine .hon ?_
    unfold slimFinish; split
    exacts [(h.finish ..).map _, .pure ..]
  all_goals rcases s.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (c _).map _
  case value.some => exact (c _).map _
  case eval.some i t req =>
    dsimp only [Option.elim]
    rcases s.replies.lookup _ with _ | r
    exacts [(c _).map _, (Lite.hon (h.again ..)).map _]
  case check.some => exact (c _).bind (m := 0) fun _ => (Lite.hon (h.verdict ..)).map _
  refine (Lite.hon ?_).bind (m := 0) ?_
  · refine (h.request ..).bind (m := 1) ?_
    rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s⟩
    · exact .pure ..
    refine (h.again ..).bind (m := 1) ?_
    rintro ⟨l, _ | resp⟩
    exacts [.pure .., (h.finish ..).bind (m := 0) fun _ => .pure ..]
  rintro ⟨⟨l, req, resp, ok⟩, s⟩
  dsimp only; split
  exacts [.pure .., (vs ..).map _]

theorem Scheme.Sparing.blank {A : M.Adv Pw (Pw.Ans Leak) Bytes} {q mF} (l : Lite ν A q)
    (hF : Calls A (Pw.cliW Cli.wFinish) mF) (v) : Lite ν (wrap (blankVictim X) A v) (q + mF) := by
  refine Lite.wrap (fun g v => ?_) l hF _
  cases hq : g.isCli with
  | false =>
    rw [show blankVictim X g v = X.mute.victim g v by cases g <;> first | rfl | cases hq]
    exact Cost.mono (cost_victim (w := fun _ => 0) _ ⟨by simp, by simp, by simp⟩ (fun _ => rfl) g hq v)
      (by cases g <;> simp [Pw.srvW])
  | true =>
    obtain ⟨g, rfl⟩ : ∃ q', g = .cli q' := by cases g <;> first | exact ⟨_, rfl⟩ | cases hq
    refine (Lite.hon ?_).map _
    rcases g with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;> simp only [pwClient, clients]
    · exact (h.validate ..).bind (m := 0) fun _ => .pure ..
    · split
      exacts [.pure .., (h.stored ..).bind (m := 0) fun _ => .pure ..]
    · split
      exacts [(h.start ..).bind (m := 0) fun _ => .pure .., .pure ..]
    · refine Cost.map ?_ _
      split
      · split
        exacts [.pure .., ((h.finish ..).map _).bind (m := 0) fun _ => .pure ..]
      · exact .pure ..
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes} {G α : Type} {RG : G → Type}

theorem Aims.mono {A : (Qrom M).Adv G RG α} {q q'} (h : Aims A q) (e : q ≤ q') : Aims A q' := Cost.mono h e

theorem Aims.seeing {RG₁ : G → Type} {φ : ∀ g, RG g → RG₁ g} {A : (Qrom M).Adv G RG₁ α} {q} (h : Aims A q) :
    Aims (seeing φ A) q := by
  refine Cost.subst ?_ h
  rintro (((_ | _) | _) | g)
  iterate 3 exact Cost.ask _
  exact (Cost.ask _).map _

theorem Aims.upA {A : (Qrom M).Adv G RG α} {q} (h : Aims A q) (ι) :
    Lite (M := (Qrom M).via (Q' := TQ C N) (R' := TR C N) ι) wAim (upA ι askStr A) q := by
  refine Cost.subst ?_ h
  rintro (((_ | _) | b) | g)
  iterate 2 exact Cost.ask _
  exacts [Lite.hon (Cost.ask _), Lite.call _]

/-- One on H2 and CHECK. -/
def wsAim : (C.suite N).Q → ℕ | .inl (.h2 ..) | .inl (.hc ..) => 1 | _ => 0

theorem aim_lift {α n} {c : (C.suite N).M α} (h : c.Cost wsAim n) :
    ((C.seeding N).lift c).Cost (fun q => wAim (.inr q : TQ C N)) n := by
  refine Cost.subst ?_ h
  rintro ((_ | _ | _ | _ | _ | _) | _ | _) <;> first
    | exact Cost.ask _
    | exact .query' (n := 0) (fun _ => .query' (n := 0) (fun _ => Cost.ask _) le_rfl) le_rfl

theorem aim_cl {α} (c : Comp (C.suite N).cl.Q (C.suite N).cl.R α) : (liftCl c).Cost wsAim 0 :=
  Cost.subst (fun q => Cost.ask (w := wsAim) (R := (C.suite N).R) (.inr (.inl q))) (Cost.zero c)
theorem aim_pk {α} (c : Comp (C.suite N).pk.Q (C.suite N).pk.R α) : (liftPk c).Cost wsAim 0 :=
  Cost.subst (fun q => Cost.ask (w := wsAim) (R := (C.suite N).R) (.inr (.inr q))) (Cost.zero c)

variable (W : (C.suite N).Codec)

theorem aim_wValidate (b) : ((C.seeding N).wValidate W b).Cost (fun q => wAim (.inr q : TQ C N)) 0 := by
  unfold wValidate; split
  swap; · exact .pure ..
  refine aim_lift (Cost.bind (n := 0) (m := 0) (Cost.ask _) fun r => ?_)
  split
  swap; · exact .pure ..
  refine (aim_pk _).bind (m := 0) fun b => ?_
  split
  exacts [Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => .pure .., .pure ..]

theorem aim_loadShort (b) : (loadShort C N b).Cost (fun q => wAim (.inr q : TQ C N)) 0 := by
  unfold loadShort; split
  · exact .pure ..
  refine Cost.bind (n := 0) (m := 0) (aim_lift (Cost.ask _)) fun r => ?_
  split
  swap; · exact .pure ..
  exact Cost.bind (n := 0) (m := 0) (Cost.bind (n := 0) (m := 0) (Cost.ask _) fun _ => Cost.ask _)
    fun _ => .pure ..

theorem aim_reply (st) : (reply W st).Cost (fun q => wAim (.inr q : TQ C N)) 1 := by
  rcases st with _ | ⟨kid, t, ct, z⟩
  · exact .pure ..
  refine (aim_lift ?_).map _
  unfold respond; dsimp only; split_ifs
  exacts [.pure .., Cost.bind (n := 1) (m := 0) (Cost.ask _) fun _ => .pure ..]

theorem aim_again (pk t r r') : (again W pk t r r').Cost (fun q => wAim (.inr q : TQ C N)) 0 := by
  unfold again; split
  swap; · exact .pure ..
  refine (aim_wValidate W _).bind (m := 0) fun o => ?_
  split
  swap; · exact .pure ..
  refine aim_lift (Cost.bind (n := 0) (m := 0) (Cost.ask _) fun r => ?_)
  split
  exacts [(aim_cl _).map _, .pure ..]

theorem aim_finish (Good st r) : ((clientSim W Good).finish st r).Cost wAim 1 := by
  rcases st with _ | ⟨kid, t, ct, z⟩
  · exact .pure ..
  dsimp only [clientSim]; split
  · exact .pure ..
  refine (Cost.liftR (aim_lift ?_)).map _
  unfold simAccept; split_ifs
  exacts [.pure .., .pure .., .bind' (.coin _ 0) (fun _ =>
    Cost.bind (n := 1) (m := 0) (Cost.ask _) fun _ => .pure ..) le_rfl]

namespace Setting
variable (T : Setting C N)

theorem sparing : Sparing wAim T.lst (echo T.W T.Good) where
  validate _ _ := (Cost.liftR ((aim_wValidate ..).map _)).map _
  stored _ _ := (Cost.liftR ((aim_loadShort _).map _)).map _
  start k t l := by
    dsimp only [clientSim]; split
    swap; · exact .pure ..
    split_ifs
    · exact .pure ..
    refine Cost.map (Cost.liftR (aim_lift (Cost.bind (n := 0) (m := 0) (Cost.ask _) fun r => ?_))) _
    split
    exacts [aim_cl _, .pure ..]
  finish := aim_finish _ _
  reply _ := Cost.liftR (aim_reply ..)
  again _ _ _ _ := (Cost.liftR (aim_again ..)).map _
  verdict _ _ _ _ _ := .pure ..

/-- A string that stands for H2 or CHECK has that kind. -/
theorem aim_enc (x) : wAim (.inr x.1 : TQ C N) ≤ wAim (.inl (T.β.enc x) : TQ C N) := by
  rcases x with ⟨(q | q | q) | q, i⟩
  rotate_left
  iterate 3 exact Nat.zero_le _
  have hx := C.hTag_mem N ⟨q, i⟩
  have k : kindOf (T.β.enc ⟨.inl (.inl q), i⟩) = (C.hTag N ⟨q, i⟩).1 :=
    kindOf_eq T.fits.id (by have := hx.1; simp at this; omega) hx.2 (C.wordAt_hEnc N T.E.w ⟨q, i⟩)
  rcases q with _ | _ | _ | _ | _ | _
  iterate 4 exact Nat.zero_le _
  exacts [(if_pos (.inr k)).ge, (if_pos (.inl k)).ge]

variable {T}

theorem aim_hatFrom {B : (T.qmodel M).Adv G RG α} {n} (h : Lite wAim B n) (L) :
    Lite wAim (T.hatFrom L B) n := by
  refine (Cost.sim ?_ h _).map _
  rintro (((I | q) | b | q) | g) L
  · exact Cost.liftL ((Cost.ask _).map _)
  · exact Cost.liftL (.sample _ _ _ fun _ => (Cost.ask _).map _)
  · refine Cost.liftL (Cost.liftR (cost_keepL (w := Sum.elim wAim fun _ => 0) _ ?_ L))
    refine Cost.subst (w := Sum.elim (fun q => wAim (.inr q : TQ C N)) fun _ => 0)
      (by rintro (x | y) <;> exact Cost.ask _) ?_
    dsimp only [Bridge.toLocal]
    cases e : T.β.dec b with
    | none => exact (Cost.ask _).mono (Nat.zero_le _)
    | some x =>
      obtain rfl := (Function.partialInv_of_injective T.β.enc_inj x b).1 e
      exact Cost.bind' (m := 0) (Cost.ask _) (fun _ => (Cost.ask _).map _) (T.aim_enc x)
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

theorem restFrom_aim {B : (T.qmodel M).Adv Srv (Srv.Ans ℕ) α} {q qS qN} (l : Lite wAim B q)
    (hS : Calls B Srv.wSession qS) (hN : Calls B Srv.wFinish qN) (L m) :
    Lite wAim (T.restFrom L B m) (q + (2 * qS + qN)) :=
  T.sparing.slimRest (aim_hatFrom l L) (hatFrom_calls hS) (hatFrom_calls hN) m

theorem pwPrf_aim {B : (T.qmodel M).Adv Pw (Pw.Ans ℕ) Bytes} {q mF} (l : Lite wAim B q)
    (hF : Calls B (Pw.cliW Cli.wFinish) mF) (g p) : Lite wAim (pwPrf T.sim g p B) (q + mF) :=
  (T.sparing.blank l hF _).map _

variable {n : Count} {q : ℕ}

/-- The count that `Ready.pseudorandom` needs: the slim form of `A` weighs at most `n.aim q - n.eval` under `wAim`.
Here `A` is the adversary with its leakage relabelled by `seeing`. -/
theorem aim_prf {A : (Qrom M).Adv Srv (Srv.Ans ℕ) α} (a : AtServers A n) (h : Aims A q) :
    ∃ qa, qa + n.eval ≤ n.aim q ∧ ∀ L m, Lite wAim (T.restFrom L (upA T.β.lower askStr A) m) qa :=
  have b := AtServers.qbound (C := C) (N := N) a T.β.lower
  ⟨_, by simp only [Count.aim]; omega, restFrom_aim (h.upA _) b.session b.finish⟩

/-- The same count for `Ready.guessing`, where `pwPrf` turns `A` into an adversary against the servers. -/
theorem aim_pw {b} (ho : T.Outer b) {A : (Qrom M).Adv Pw (Pw.Ans ℕ) Bytes}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (h : Aims A q) (g p) : ∃ qa, qa + n.eval ≤ n.aim q ∧
      ∀ L m, Lite wAim (T.restFrom L (pwPrf T.sim g p (upA T.β.lower askStr A)) m) qa :=
  have ⟨_, _, hC⟩ := ho.cores.costs
  have a' := Outer.pwBound (T := T) a
  have c := pwPrf_bound hC a' g p
  ⟨_, by simp only [Count.aim]; omega, restFrom_aim (pwPrf_aim (h.upA _) a'.close g p) c.session c.finish⟩

end Setting
end Sylvanite.Final
