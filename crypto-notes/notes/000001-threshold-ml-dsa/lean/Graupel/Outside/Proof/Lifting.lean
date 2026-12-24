import Graupel.Outside.Proof.Along
import Graupel.Outside.Proof.TrueTop
import Graupel.Outside.Proof.CountLift
import Graupel.Outside.Proof.CountTests
import Common.OracleGames.Proof.Move
/-! The lifted adversary wins unless untrue bytes pass -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Common.Hop (eval fixed_eval)
open scoped ENNReal

section General
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
theorem lazy_first (q : Prog Z' V' α) (K : α × Tab V' → Prog Z V β) (T : Tab V) (T' : Tab V') :
    lazy ν ((q.via fun z => call (R := Two V V') (.inr z)).serve (keeps ν') T' >>= K) T =
      (lawWith (ro ν') q T').bind fun ω => lazy ν (K ω) T := by
  induction q generalizing T' with
  | ret a => exact (PMF.pure_bind (a, T') fun ω => lazy ν (K ω) T).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b T')).trans (PMF.bind_bind ..).symm
  | ask z k ih =>
    show lazy ν (((keeps ν' (.inr z) T').bind _).bind _) T = ((ro ν' z T').bind _).bind _
    rcases e : T' z with _ | v
    · rw [ro_none _ e, PMF.bind_bind, PMF.bind_map]
      simp only [keeps, e]
      exact congrArg (ν' z).bind (funext fun v => ih v _)
    · rw [ro_some _ e, PMF.pure_bind]
      simp only [keeps, e]
      exact ih v _
theorem serve_three {Q Q' Q'' σ τ υ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (f : (x : Q) → σ → Prog Q' R' (R x × σ)) (k : (x : Q') → τ → Prog Q'' R'' (R' x × τ)) (h : (x : Q'') → υ → Prog Z V (R'' x × υ))
    (p : Prog Q R α) (s t u) : (Prod.fst <$> (Prod.fst <$> p.serve f s).serve k t).serve h u = (fun r => (r.1, r.2.2)) <$>
      p.serve (fun x (w : (σ × τ) × υ) => (fun r => (r.1.1, r.1.2, r.2)) <$>
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (f x w.1.1).serve k w.1.2).serve h w.2) ((s, t), u) := by
  rw [serve_map k, serve_serve_pair f k p, Functor.map_map, Functor.map_map, serve_map, serve_serve_pair, Functor.map_map]
theorem average_add {p : PMF α} {f f' f'' : α → ℝ} (h : ∀ a, f a ≤ f' a + f'' a) (h' : ∀ a, 0 ≤ f' a ∧ f' a ≤ 1)
    (h'' : ∀ a, 0 ≤ f'' a ∧ f'' a ≤ 1) : average p f ≤ average p f' + average p f'' :=
  toReal_le_add (mean_ne_top _ fun a => ENNReal.ofReal_le_one.2 (h' a).2) (mean_ne_top _ fun a => ENNReal.ofReal_le_one.2 (h'' a).2)
    ((mean_mono _ fun a _ => (ENNReal.ofReal_le_ofReal (h a)).trans (ENNReal.ofReal_add (h' a).1 (h'' a).1).le).trans (mean_add ..).le)
end General

variable {Λ : Form} {D : Finset Member} (C : Finset Party)
instance : (z : Oracle) → Countable z.Ans := fun z => by cases z <;> infer_instance
def startL (D : Finset Member) (k : Λ.W.Dealt) (d : Table × (Party → Graupel.State Λ.E)) : Config (Λ.scheme D) × List Release.Entry :=
  (⟨⟨d.1, C.toList.map .corrupt⟩, fun i => State.first Λ k.1 (d.2 i), k, []⟩, [])
def shownL (k : Λ.W.Dealt) (d : Table × (Party → Graupel.State Λ.E)) : Table × (Party → Option Λ.State) :=
  (d.1, fun i => if i ∈ C then some (State.first Λ k.1 (d.2 i)) else none)
/-- The game after the first stage, with the table of G kept by the host. -/
def runL (ω : Λ.Stage) (A : Λ.Adversary D) :
    Prog Oracle Oracle.Ans ((Forgery types × Config (Λ.scheme D) × List Release.Entry) × TabG) :=
  deal (Λ.named ω.1.1) Λ.T Λ.N >>= fun d => ((A (shownL C ω.1 d)).serve answerL (startL C D ω.1 d)).serve (keeps G.dist) ω.2
theorem staged_eq (A : Λ.Adversary D) (K : Forgery types × Config (Λ.scheme D) × List Release.Entry → Prog Oracle Oracle.Ans Prop) :
    (Env.random dist).Pr (Λ.play D C A >>= fun r => (K r).via fun z => call (R := Form.Ans) (.inl z)) =
      average Λ.stage fun ω => (Env.random Oracle.dist).Pr (runL C ω A >>= fun r => K r.1) := by
  have e (p : Prog (Oracle ⊕ G) Form.Ans Prop) : lazy dist p (fun _ => none) =
      lazy Oracle.dist (Prod.fst <$> p.serve (keeps G.dist) fun _ => none) fun _ => none := by
    refine Eq.trans ?_ (moved _ _ _ _ _ Oracle.dist G.dist p _ _).symm
    congr 1 <;> funext c <;> cases c <;> rfl
  have e' : Λ.play D C A = (Λ.W.deal.via fun z => call (R := Form.Ans) (.inr z)) >>= fun k =>
      ((deal (Λ.named k.1) Λ.T Λ.N).via fun z => call (R := Form.Ans) (.inl z)) >>= fun d =>
        (A (shownL C k d)).serve answerL (startL C D k d) := by
    unfold Form.play
    simp only [Form.scheme, LawfulMonad.bind_assoc, pure_bind]
    rfl
  unfold Env.Pr average
  simp only [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), Env.law_random]
  rw [e, e']
  simp only [LawfulMonad.bind_assoc, serve_seq, keeps_inl, _root_.map_bind, bind_map_left, Functor.map_map, id_map']
  rw [lazy_first, PMF.bind_apply]
  simp only [runL, LawfulMonad.bind_assoc]
  rfl
/-- The verdicts of both games, on Graupel's oracles. -/
def winL (count : Count) (r : Forgery types × Config (Λ.scheme D) × List Release.Entry) : Prog Oracle Oracle.Ans Prop :=
  (fun ok => (ok ∧ (Λ.model D).Protects r.2.1.log (strictAt 4) r.1.origin) ∧ Λ.Unsigned D count r.2.2 r.2.1.log r.1) <$>
    accepts (fun x => call (Oracle.H x)) 55 r.1.origin.key r.1.msg r.1.sig
def winR {x : Λ.W.Entries} (count : Count) (r : Forgery types × Base x) : Prog Oracle Oracle.Ans Prop :=
  (fun ok => (ok ∧ (Graupel.model (Λ.named x) Λ.T Λ.N).Protects r.2.1.log (strictAt 4) r.1.origin) ∧
    BaseUnsigned count r.2.2 r.2.1.log r.1) <$> accepts (fun x => call (Oracle.H x)) 55 r.1.origin.key r.1.msg r.1.sig
theorem forge_eq (A : Λ.Adversary D) (count) : Λ.forge D C count A =
    (Env.random dist).Pr (Λ.play D C A >>= fun r => (winL count r).via fun z => call (R := Form.Ans) (.inl z)) := by
  unfold Form.forge winL Model.forged Model.valid
  simp only [Common.via_map, via_accepts', via_call, LawfulMonad.bind_assoc, pure_bind, bind_pure_comp]
  rfl
theorem base_eq {x : Λ.W.Entries} (B : Graupel.Adversary (Λ.named x) Λ.T Λ.N) (count) : forgeAt (Λ.named x) Λ.T Λ.N C B count =
    (Env.random Oracle.dist).Pr (Release.play (Λ.named x) Λ.T Λ.N C B >>= winR count) := by
  have play : (Graupel.model (Λ.named x) Λ.T Λ.N).play C B = (fun r => (r.1, r.2.1)) <$> Release.play (Λ.named x) Λ.T Λ.N C B := by
    unfold Model.play Release.play
    rw [_root_.map_bind]
    refine congrArg _ (funext fun ⟨pub, state, shared⟩ => ?_)
    dsimp only
    have e (p : Prog (Move (Graupel.scheme (Λ.named x) Λ.T Λ.N)) Move.Reply (Forgery types)) (s : Base x) :=
      serve_abs (h := Release.answer (Λ.named x) Λ.T Λ.N) (h' := (Graupel.model (Λ.named x) Λ.T Λ.N).answer) Prod.fst
        (fun x s => by simp only [Release.answer, Functor.map_map, id_map']) p s
    refine Eq.trans ?_ (e _ (_, [])).symm
    exact congrArg (fun f => (B (pub, f)).serve _ _) (funext fun i => by congr)
  have win (P : List Release.Entry → Log (Graupel.scheme (Λ.named x) Λ.T Λ.N) → Forgery types → Prop) (r : Forgery types × Base x) :
      (Graupel.model (Λ.named x) Λ.T Λ.N).forged 4 (P r.2.2) r.1 r.2.1 =
        (fun ok => (ok ∧ (Graupel.model (Λ.named x) Λ.T Λ.N).Protects r.2.1.log (strictAt 4) r.1.origin) ∧ P r.2.2 r.2.1.log r.1) <$>
          accepts (fun x => call (Oracle.H x)) 55 r.1.origin.key r.1.msg r.1.sig := by
    unfold Model.forged Model.valid
    simp only [LawfulMonad.bind_assoc, pure_bind, bind_pure_comp]
    rfl
  cases count
  · refine congrArg (Env.random Oracle.dist).Pr ?_
    unfold Model.game
    rw [play, bind_map_left]
    exact congrArg (_ >>= ·) (funext (win (BaseUnsigned .opened)))
  · refine congrArg (Env.random Oracle.dist).Pr ?_
    unfold Model.game
    rw [play, bind_map_left]
    exact congrArg (_ >>= ·) (funext (win (BaseUnsigned .answered)))
  exact congrArg (fun k => (Env.random Oracle.dist).Pr (_ >>= k)) (funext (win (BaseUnsigned .released)))
theorem inv_start (g : (z : Oracle) → z.Ans) (ω : Λ.Stage) {d} (hd : d ∈ (fixed g (deal (Λ.named ω.1.1) Λ.T Λ.N)).support) :
    Inv C g ω.1 (fun i => (d.2 i).secrets) (startL C D ω.1 d, ω.2)
      (((fun _ => .empty, []), ω.2), ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, []) := by
  have facts := (Truth.deal_facts _ _ _ g d hd).2
  refine ⟨rfl, rfl, rfl, ⟨rfl, ?_⟩, funext fun i => by simp [startL, Log.Corrupt], fun i => ?_⟩
  · exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl))
  obtain ⟨-, -, -, e1, e2⟩ := facts i
  unfold Near
  split_ifs
  · refine ⟨?_, rfl, rfl, fun _ => ⟨_, _, _, rfl⟩, fun r => ?_, fun rid b hb => ?_⟩
    · show d.2 i = mend _ (d.2 i)
      unfold mend; rw [e1, e2]; simp only [mendRun, Option.map_none]; rw [← e1, ← e2]
    · show RunGood _ _ _ _ _ _ ((d.2 i).run r); rw [e1]; trivial
    · have : b ∈ (d.2 i).batch rid := hb
      rw [e2] at this; cases this
  · exact ⟨rfl, rfl, rfl⟩
theorem mean_untrue (g : (z : Oracle) → z.Ans) (state : Party → Λ.State) : mean (fixed g (Λ.Untrue state)) ind = ind (Wrong g state) := by
  rw [fixed_eval _ (quiet_untrue _), mean_pure, eval_untrue]
theorem at_stage (A : Λ.Adversary D) (count) (ω : Λ.Stage) (g : (z : Oracle) → z.Ans) :
    mean (fixed g (runL C ω A >>= fun r => winL count r.1)) ind ≤
      mean (fixed g (Release.play (Λ.named ω.1.1) Λ.T Λ.N C (Λ.lift D C ω A) >>= winR count)) ind +
        mean (fixed g (runL C ω A >>= fun r => Λ.Untrue r.1.2.1.state)) ind := by
  have right : Release.play (Λ.named ω.1.1) Λ.T Λ.N C (Λ.lift D C ω A) = deal (Λ.named ω.1.1) Λ.T Λ.N >>= fun d =>
      (fun r => (r.1, r.2.2)) <$> (A (shownL C ω.1 d)).serve (fun x (w : Right ω.1.1) => (fun r => (r.1.1, r.1.2, r.2)) <$>
        (inner D C ω.1 d.1 x w.1).serve (Release.answer (Λ.named ω.1.1) Λ.T Λ.N) w.2)
        (((fun _ => .empty, []), ω.2), ⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, []) := by
    unfold Release.play
    refine (bind_map_left ..).trans (congrArg _ (funext fun d => ?_))
    have e : (d.1, fun i => (if i ∈ C then some (d.2 i) else none).map (State.first Λ ω.1.1)) = shownL C ω.1 d :=
      Prod.ext rfl (funext fun i => by unfold shownL; dsimp only; split_ifs <;> rfl)
    simp only [Form.lift]
    erw [e]
    exact serve_three ..
  rw [right]
  simp only [runL, LawfulMonad.bind_assoc, bind_map_left, fixed_seq, mean_bind, serve_serve_pair, fixed_serve, ← mean_add]
  refine mean_mono _ fun d hd => ?_
  have facts := (Truth.deal_facts _ _ _ g d hd).2
  have c := until_first wrong_stays (along (D := D) (C := C) (g := g) (k := ω.1) (table := d.1) (P := fun i => (d.2 i).secrets)
    fun i => ⟨(facts i).1, (facts i).2.1, by rw [(facts i).2.1]; exact (facts i).2.2.1⟩) (A (shownL C ω.1 d)) (inv_start C g ω hd)
  refine le_trans (mean_le_add_bad _ (B := fun r => Wrong g r.2.1.1.state) (g' := fun r => if Wrong g r.2.1.1.state then 0 else
    mean (fixed g (winL count (r.1, r.2.1))) ind) (fun _ => mean_le_one _ ind_le_one) fun r _ n => by rw [if_neg n]) ?_
  refine add_le_add (couple_le c (fun r => ?_) fun r r' e => ?_) (mean_mono _ fun r _ => (mean_untrue g _).ge)
  · split_ifs; exacts [zero_le_one, mean_le_one _ ind_le_one]
  split_ifs with b
  · exact zero_le
  obtain ⟨same, h⟩ := e.resolve_left b
  unfold winL winR
  rw [fixed_image, fixed_image, mean_map, mean_map, ← same]
  exact mean_mono _ fun ok _ => ind_mono fun ⟨⟨a, p⟩, u⟩ => ⟨⟨a, h.log.alike.protects p⟩, h.record ▸ h.log.unsigned count u⟩
theorem lifting : Lifting := fun Λ D C A => ⟨fun count => by
  rw [forge_eq, staged_eq, Form.untrue, staged_eq C A fun r => Λ.Untrue r.2.1.state]
  simp only [base_eq]
  exact average_add (fun ω => Truth.lazy_le_add _ _ _ _ (at_stage C A count ω))
    (fun _ => ⟨Env.pr_nonneg .., Env.pr_le_one ..⟩) fun _ => ⟨Env.pr_nonneg .., Env.pr_le_one ..⟩,
  lifting_counts Λ D C A⟩
theorem trueBytes : TrueBytes := fun Λ D C A => ⟨trueBytes_bound Λ D C A, trueBytes_counts Λ D C A⟩
end Graupel.Outside
