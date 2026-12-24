import MoulinCores.Proof.Engine.Early.ToRuns
import MoulinCores.Proof.Engine.Early.Across
import MoulinCores.Proof.Engine.Early.Counts
import MoulinCores.Proof.Engine.Early.Guesses
import MoulinCores.Proof.Engine.Early.InStep
import MoulinCores.Proof.Engine.Early.Keeps
import MoulinCores.Proof.Engine.Early.Pins
import MoulinCores.Proof.Wire.Pledged

/-! # Early calls for weights: the steps joined -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Common.Prog Swap
open scoped ENNReal
namespace Soon
open Over Core Normal
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {Y α : Type} {μ : PMF (Key × Y)} [D : Draws]
/-- The code of the left side. -/
def leftCode (key : Key) : (x : Q F C C') → Left F C C' → O F C C' (QV F C C' x × Left F C C')
  | .inl (.inl x), u => hostCode (left N X key) (·.1.desk.book) x u
  | .inl (.inr x), u => extraL N key x u
  | .inr x, u => moreL x u
theorem soonL_eq (key : Key) : soonL N X key = under (ro Over.ν) (leftCode N X key) :=
  funext₂ fun x u => by rcases x with (((z | x) | x) | x) | x <;> rfl
theorem step_left (key : Key) (c : F.RunCall C C') (s : F.Home C C') (k f) : (step False c (k, False)).serve (leftCode N X key) (s, f) =
    (fun r => ((r.1.1, r.1.2.2, False), r.1.2.1, r.2)) <$> (running N (Draws.law p) (F.runPorts C C') key c (s, k)).serve (runsCode X) f := by
  have no : (False ∨ ¬ True) = False := by simp
  simp only [step, more, serve_seq, serve_call, leftCode, moreL, pure_bind, serve_map, no]
  rcases c with (((z | x) | y) | a | ⟨a, v⟩) | y
  · simp only [act, core, Heard.lower, via_call, running, early, serve_map, Frame.hashed, serve_call, runsCode, Functor.map_map, leftCode, hostCode]
  · simp only [act, core, Heard.lower, via_call, running, early_old, serve_map, serve_call, Functor.map_map, leftCode, hostCode, Over.left, hosting, serveRuns_eq]
  · simp only [act, core, Heard.lower, via_map, via_call, running, early, serve_map, serve_call, port, runPorts, runsCode, user, leftCode, extraL, Functor.map_map]
    cases f.stand y.1 y.2 <;> simp
  · rfl
  · simp only [act, front, more, running, early, serve_seq, serve_call, leftCode, extraL, moreL, pure_bind, false_imp_iff, and_true, false_or]
    split_ifs
    · simp only [serve_map, serve_call, leftCode, moreL, Wire.look, runsCode, Functor.map_map]
    · rfl
  · rfl
theorem left_star (P : Y → F.RunEager C C' (Bytes × Sig)) (t) :
    (mean (lawWith (under (ro (Setting.Hash.law _)) (starCode X)) (plays μ (running N (Draws.law p) (F.runPorts C C')) P) (first t, fun _ => none))
      fun r => ind r.1) = mean μ fun kw => Soon.odds (client False (P kw.2) kw.1.pub.pk) (soonL N X kw.1) (({}, first t), fun _ => none) := by
  rw [plays, mean_aside, mean_aside]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (runs_abs X _ _ _ _ _))).trans ?_
  rw [J_none]
  refine (mean_lawWith_serve (ro Over.ν) (runsCode X) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun key => ?_)
  rw [soonL_eq, Soon.odds, ← mean_lawWith_serve (ro Over.ν) (leftCode N X key.1) _ _ _ fun r => ind r.1.1, client, serve_seq, serve_seq, serve_serve_pair,
    serve_serve_pair, bind_map_left, bind_map_left]
  have e := serve_abs (fun u : (F.Home C C' × Steps p) × (F.setting C C').Func => ((u.1.2, False), u.1.1, u.2))
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (running N (Draws.law p) (F.runPorts C C') key.1 x u.1).serve (runsCode X) u.2)
    (h' := fun x (u : (Steps p × Prop) × Left F C C') => (fun r => (r.1.1, r.1.2, r.2)) <$> (step False x u.1).serve (leftCode N X key.1) u.2)
    (fun x u => by simp only [step_left, Functor.map_map]) (P key.2) (({}, 0), first t)
  rw [← e, bind_map_left, mean_lawWith_seq, mean_lawWith_seq]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨⟨msg, σ'⟩, ⟨s', k⟩, f⟩, T'⟩ := r
  simp only [serve_seq, more, serve_call, leftCode, moreL, hostCode, pure_bind]
  rw [accepts_via, serve_hashes _ hashed _ fun z s => by rw [Frame.hashed, serve_call]; rfl,
    accepts_via (fun z => call (R := QV F C C') (.inl (.inl (.inl (.inl z))))), serve_hashes _ hashed _ fun z s => by rw [serve_call]; rfl]
  simp only [serve_pure, bind_map_left, mean_lawWith_seq, mean_lawWith_pure, not_false_eq_true, and_true]
omit D in
theorem odds_le {σ : Type} (A : Prog (Q F C C') (QV F C C') Prop) (h : (x : Q F C C') → σ → PMF (QV F C C' x × σ)) (s : σ) : Soon.odds A h s ≤ 1 :=
  (mean_mono _ fun _ _ => ind_le_one _).trans (mean_const _ _).le
omit D in
theorem toWire (a : InStep) (b : Across) (c : Keeps) (r : Redeems) (g : Given X) (ν) (P : Opened → F.MailEager C C' (Bytes × Sig)) :
    (func X.profile X.matching).Pr (plays ((ideal Stock.key).bind fun key => (opened key.2.1).map (key, ·)) (running N ν (F.runPorts C C'))
      fun w => throughEarly X (P w)) ≤ Pr (Wire.gameShown ν C C'.1 N fun w => redeeming (translateEarly N X (throughEarly X (P w)))) := by
  obtain ⟨Φ, facts, keep⟩ := c ν p F C C' X N g
  refine le_trans ?_ ((keep fun w => throughEarly X (P w)).trans (r p F.rings ν C C'.1 N _))
  rw [Env.Pr, ← mean_ind_true, starLeft (drawsBy ν) p F C C' X g]
  refine ENNReal.toReal_mono (mean_ne_top _ fun kw => odds_le ..) ?_
  refine le_trans (le_of_eq (congrArg _ (funext fun τ => congrArg _ (funext fun t => @left_star p F C C' N X _ _ ((drawsBy ν).withTau F τ) _ t)))) ?_
  refine le_trans (le_of_eq (congrArg _ (funext fun τ => mean_comm ..))) ?_
  rw [mean_comm]
  refine mean_mono _ fun kw _ => le_trans (mean_mono _ fun τ _ => mean_mono _ fun t _ => a _ p F C C' X N kw.1 _ _ t g) ?_
  exact b (drawsBy ν) p F C C' X N kw.1 Φ _ g (facts _)
end Soon
open Soon

theorem earlyOnEngine_of (good : ProgramsGood) (engine : SeedEngine.Realizes) (wire : Wire.Joined) (counts : JoinedCounts) : EarlyOnEngine :=
  fun p F C C' X N d => by
  refine ⟨pin_early _ N X, fun P k h h' h'' m b e ε a s J ok hP => ?_⟩
  intro m'
  have c (w) := Soon.calls N X (hP w)
  have g := good p F C C' X J.profile J.frame J.rules J.setting.within
  refine ⟨?_, fun key => ((counts p C C'.1 N _ (h' + e) m' key).2 F.rings).1 _ c⟩
  rw [onMessagesEarly, pr_same _ (early_same N _ _ _ _), add_comm, ← Deploy.bound_eq X, ← Nat.cast_add]
  exact (Soon.toRuns N X good engine J hP).trans (add_le_add ((toWire N X inStep across keeps_pledges redeems
    ⟨J.profile, J.frame, J.setting, J.rules, g.1, g.2⟩ _ P).trans ((wire p F.rings C C'.1 N).2 d _ _ _ _ ε a s ok J.setting.within C'.2 c)) le_rfl)
theorem anytimeOnEngine_of (early : EarlyOnEngine) : AnytimeOnEngine := fun p F C C' X N d => by
  refine ⟨pin_anytime _ N X, fun P k h h' h'' m b e ε a s J ok hP => ?_⟩
  have c (w) := calls_labelled (hP w)
  have z := (early p F C C' X N d).2 (fun w => labelled (P w)) k h h' h'' m b e ε a s J ok c
  have g := guesses d.draw p F C C' X N P e fun w => cast (congrArg (Calls · (P w) e) (funext fun x => by rcases x with x | x | x <;> rfl)) (hP w).early
  dsimp only at z ⊢
  generalize earlyAdversary N X _ = A at z ⊢
  exact ⟨by linarith [z.1], z.2⟩

end MoulinCores.Run
