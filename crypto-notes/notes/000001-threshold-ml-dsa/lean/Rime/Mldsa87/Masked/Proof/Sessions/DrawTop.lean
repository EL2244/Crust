import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.WholeTop
import Rime.Mldsa87.Masked.Proof.Sessions.DrawHost
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime
namespace Mldsa87
namespace MaskedForm
namespace Share
namespace Draw
open Classical Finset Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α : Type} {g : Fix ρ W} {g' : Table ρ W} {C' : PieceSet (Gs ρ W)}

theorem verdict_via {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (c k l ctx M a b) :
    verdict (Sg ρ W) c hash k l ctx M a b = (verdict (Sg ρ W) c call k l ctx M a b : P Bool).via hash := by
  have point (msg y) : pointOf hash k msg y = (pointOf call k msg y : P _).via hash := by
    unfold pointOf
    cases Strong.sigDecode y <;> simp [verify, recompute, digest]
  simp only [verdict, point, Hop.via_bind, Hop.via_pure]
theorem law_fips {p : P α} (h : NoDraw p) (T : Own ρ) :
    lawWith (hostO g) (p.via fun y => call (Dealt.Ora.f y)) T = .pure (eval (mix g g').f p, T) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask y k ih => exact (PMF.pure_bind ..).trans (ih _ (h _))
def lastL (C' : PieceSet (Gs ρ W)) (weak : Bool) (o : Dealt.Output) (s : Dealt.State (Sg ρ W) × Calls ρ W) :
    Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans Bool :=
  (· && decide (Calls.Apart s.2)) <$> raise ((dealtGame (Sg ρ W) (claim weak) C').last o s.1)
def finL (g : Fix ρ W) (C' : PieceSet (Gs ρ W)) (weak : Bool) (o : Dealt.Output) (u : Left ρ W) : ℝ≥0∞ :=
  avg (lawWith (hostO g) (lastL C' weak o u.1) u.2) fun r => indB r.1
def finR (g : Fix ρ W) (g' : Table ρ W) (weak : Bool) (o : Dealt.Output) (t : State ρ W) : ℝ≥0∞ :=
  avg (fixed (mix g g') (final early weak false o t)) indB
theorem finL_dead (weak o) (u : Left ρ W) (d : Dead u) : finL g C' weak o u = 0 := by
  rw [finL, lastL, lawWith_map, avg_map]
  exact avg_zero _ fun r _ => by simp [indB, show ¬ Calls.Apart u.1.2 from d]
theorem fin_le (weak o) (u : Left ρ W) (t : State ρ W) (h : Rel g u t) : finL g C' weak o u ≤ finR g g' weak o t := by
  have el : t.base.lost = u.1.1.lost := by rw [h.1]
  have eg : t.base.group = u.1.1.group := by rw [h.1]
  have en : t.base.log = u.1.1.log := by rw [h.1]
  rw [finL, lastL, lawWith_map, avg_map, finR, final, el, eg, en]
  simp only [dealtGame, raise_lower]
  split_ifs
  · exact (avg_pure ..).trans_le (by simp [indB])
  cases u.1.1.group with
  | none => exact (avg_pure ..).trans_le (by simp [indB])
  | some G =>
    simp only [Option.elim_some]
    rw [verdict_via, law_fips (g' := g') (noDraw_verdict noDraw_call ..), fixed_map,
      fixed_onF _ (fun _ => rfl) (noDraw_verdict noDraw_call ..), PMF.pure_map, avg_pure, avg_pure]
    simp only [indB, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true]
    split_ifs with a b <;> first | rfl | exact bot_le | exact (b a.1).elim

theorem run_le (weak : Bool) (B : Player ρ W) :
    avg (lawWith (hostO g) (play ((fun r => (r.1, r.2, [])) <$> start) (noted C') (lastL C' weak) B) fun _ => none) (fun r => indB r.1) ≤
    avg (fixed (mix g g') (play begin (answer C' early) (final early weak false) B)) indB := by
  have one (i) (s : Dealt.State (Sg ρ W)) (n : s.group = none) (l : s.links = fun _ => ⟨none, none⟩) :
      avg (lawWith (hostO g) ((B i).serve (noted C') (s, []) >>= fun r => lastL C' weak r.1 r.2) fun _ => none) (fun r => indB r.1) ≤
      avg (fixed (mix g g') ((B i).serve (answer C' early) ⟨s, fun _ => ⟨none, none⟩, .empty⟩ >>= fun r =>
        final early weak false r.1 r.2)) indB := by
    rw [fixed_bind, avg_bind', fixed_serve]
    refine ((congrArg (avg · _) (lawWith_bind ..)).trans (avg_bind' ..)).trans_le ?_
    rw [lawWith_serve, avg_map]
    refine val_le_dead (h := hostL g C') (h' := hostR g g' C') (fin := finL g C' weak) (fin' := finR g g' weak) (Rel g) Dead
      (finL_dead weak) keep (fin_le weak) host_le (B i) ((s, []), fun _ => none) _ ⟨rfl, fun G _ => ⟨fun _ _ _ => False, fun _ => False, ?_⟩⟩
    rw [l]
    constructor <;> simp
  simp only [play, begin, start, LawfulMonad.bind_assoc, _root_.map_bind, map_pure, pure_bind]
  refine (avg_bind' ..).trans_le (le_of_le_of_eq (avg_le_avg _ fun rho _ => ?_) (avg_bind' ..).symm)
  refine (avg_bind' ..).trans_le (le_of_le_of_eq (avg_le_avg _ fun A _ => ?_) (avg_bind' ..).symm)
  refine (avg_bind' ..).trans_le (le_of_le_of_eq (avg_le_avg _ fun ks _ => ?_) (avg_bind' ..).symm)
  exact one _ _ rfl rfl

abbrev Pub (ρ : Row) (W : World ρ.n) : Dealt.Ora (Sg ρ W) ⊕ Low ρ W → Type := Two Dealt.Ora.Ans Low.Ans
abbrev Cell (ρ : Row) : Fin ρ.n × Use → Type := fun c => c.2.Ans
def toLeft : Dealt.Ora (Sg ρ W) → (Dealt.Ora (Sg ρ W) ⊕ Low ρ W) ⊕ Fin ρ.n × Use
  | .own i u => .inr (i, u) | .s x => .inl (.inl (.s x)) | .f y => .inl (.inl (.f y)) | .pair i j u => .inl (.inl (.pair i j u))
def ofLeft : (z : Dealt.Ora (Sg ρ W)) → Two (Pub ρ W) (Cell ρ) (toLeft z) → z.Ans
  | .own .., v | .s _, v | .f _, v | .pair .., v => v
def toRight : Low ρ W → Dealt.Ora (Sg ρ W) ⊕ Low ρ W
  | .s x => .inl (.s x) | .f y => .inl (.f y) | .mk i j lab => .inl (.pair i j (.mask (pairNumber (G := Gs ρ W) i j) lab))
  | .tok n => .inr (.tok n) | .pad gid i d => .inr (.pad gid i d)
def ofRight : (z : Low ρ W) → Pub ρ W (toRight z) → z.Ans
  | .mk .., v => maskOf v | .s _, v | .f _, v | .tok _, v | .pad .., v => v
variable (t : (z : Dealt.Ora (Sg ρ W) ⊕ Low ρ W) → Pub ρ W z)
theorem fixed_left (p : Prog (Dealt.Ora (Sg ρ W)) Dealt.Ora.Ans α) : ∀ T : Own ρ,
    fixed t ((p.via fun z => ofLeft z <$> call (toLeft z)).serve (keeps fun c : Fin ρ.n × Use => c.2.law) T) =
      lawWith (hostO fun z => t (.inl z)) p T := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun T => congrArg p.bind (funext fun b => ih b T)
  | ask z k ih =>
    intro T
    cases z with
    | s x => exact (ih _ T).trans (PMF.pure_bind (_, T) fun r => lawWith _ (k r.1) r.2).symm
    | f y => exact (ih _ T).trans (PMF.pure_bind (_, T) fun r => lawWith _ (k r.1) r.2).symm
    | pair i j u => exact (ih _ T).trans (PMF.pure_bind (_, T) fun r => lawWith _ (k r.1) r.2).symm
    | own i u =>
      show fixed t ((keeps _ (.inr (i, u)) T).bind fun r => ((k r.1).via _).serve _ r.2) = (hostO _ (.own i u) T).bind _
      simp only [keeps, hostO]
      cases T (i, u) with
      | some v => exact (ih v T).trans (PMF.pure_bind (v, T) fun r => lawWith _ (k r.1) r.2).symm
      | none => rw [PMF.bind_map]; exact congrArg u.law.bind (funext fun v =>
        (ih v (@Function.update _ _ (fun _ _ => propDecidable _) T (i, u) (some v))).trans (by rw [Function.comp_apply]; congr; exact Subsingleton.elim _ _))
theorem fixed_right (p : L ρ W α) :
    fixed t (p.via fun z => ofRight z <$> call (toRight z)) = fixed (mix (fun z => t (.inl z)) fun z => t (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
instance (x : Pt ρ W) : Countable x.Ans := by cases x <;> infer_instance
instance (u : Use) : Countable u.Ans := by cases u <;> infer_instance
instance (z : Dealt.Ora (Sg ρ W) ⊕ Low ρ W) : Countable (Pub ρ W z) := by
  rcases z with z | z <;> cases z <;> infer_instance
theorem avg_ind (p : PMF Bool) : ∑' b, p b * indB b = p true := by simp [indB, tsum_fintype]
end Draw
open Rime.Mldsa87.MaskedForm.Share.Draw Shared.Games Shared.GamesRime Common in
theorem draws (T : Tools) : Draws := by
  intro ρ W C' weak B _ _
  let ν := laws (Dealt.Ora.law (T := Sg ρ W)) (Low.law (ρ := ρ) (W := W) false)
  rw [logged, stored, (T.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1, (T.fixes _ _ _ _ _ _ _ _ _ _ _ B).2.1]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← T.tables.1 _ _ _ _ _ _ (laws ν fun c : Fin ρ.n × Use => c.2.law) toLeft ofLeft _
      (fun a b h => by cases a <;> cases b <;> simp_all [toLeft]) (fun z => by cases z <;> exact PMF.map_id _),
    ← T.tables.1 _ _ _ _ _ _ ν toRight ofRight _ (fun a b h => by cases a <;> cases b <;> simp_all [toRight])
      (fun z => by cases z; exacts [PMF.map_id _, PMF.map_id _, PMF.map_id _, PMF.map_id _, rfl]), ← avg_ind, ← avg_ind]
  refine le_of_eq_of_le (congrArg (fun p : PMF Bool => ∑' b, p b * indB b) ?_)
    (averaged _ _ _ _ ν (aside (fun c : Fin ρ.n × Use => c.2.law) ((play ((fun r => (r.1, r.2, [])) <$> start) (noted C')
      (lastL C' weak) B).via fun z => ofLeft z <$> call (toLeft z))) _ indB indB fun t => ?_)
  · refine Eq.trans ?_ (moved _ _ _ _ _ ν _ _ _ _).symm
    congr 1
    · funext z; cases z <;> rfl
    · funext z; cases z <;> rfl
  · rw [aside, fixed_map, fixed_left, fixed_right]
    exact (Draw.avg_map ..).trans_le (run_le weak B)
end Share
end MaskedForm
end Mldsa87
end Rime
