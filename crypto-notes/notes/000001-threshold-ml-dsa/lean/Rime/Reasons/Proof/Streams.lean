import Rime.Reasons.Statement.Streams
import Rime.Reasons.Proof.Shake.All
import Rime.Reasons.Proof.Adaptive.All
import Rime.Reasons.Proof.All
import Rime.Reasons.Proof.Trims
import Rime.Reasons.Proof.Complete
import Rime.Proof.End.Faces.Top
import Rime.Proof.Identity.Game.Row
/-! # Rime with reasons: the rows on whole streams, and the lift to the party with the fewest runs -/
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Tool Rime.Keygen
open Rime.Shake.Rows (leads_bytes leads_whole)
open Rime.Shake.Rows.Shown (leads_down leads_mat leads_spots)
variable {ρ : Row} {W : World ρ.n}

theorem named_of (hρ : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {dl} (f : Bound.Fit U dl) (y : Choice) (weak : Bool) {P : OnSolver ρ W}
    (hP : FromPlain Call.isOra P) : Named U dl y weak P := by
  have h := fitMasked hρ f
  have kem := kemShape tools
  have prf := prfShape tools
  have k := two_le_width (setting ρ W); have k' : 1 ≤ width (setting ρ W) := by omega
  have e : max 1 ρ.K = ρ.K := max_eq_right (row_sizes ρ hρ).2.2
  refine ⟨fun i => ?_, fun r => ⟨fun m i => ?_, fun i => ?_, ?_, ?_, fourMasked_of hρ f y r hP⟩⟩
  · obtain ⟨a, b, c⟩ := Shell.eufShape _ _ U dl _ h
    have s := (Shaped.comp' tools lasts le_rfl (fits := fun _ => True) ⟨_, _, a, b, c, fun _ _ => trivial, False.elim⟩
      (made_signer W.identity i 1)).mono (w' := work (setting ρ W) (Share.work ρ)) (fits' := fun _ => True) (by simp) fun _ _ => trivial
    refine ⟨hP _ _ _ _ _ _ _ _ le_rfl s rfl fun A => ?_, hP _ _ _ _ _ _ _ _ le_rfl ((Shaped.comp' tools lasts le_rfl
      (Identity.leads_rec _ 1) s).mono (by simp) fun _ _ => trivial) rfl fun A => ?_, fun d => ⟨hP _ _ _ _ _ _ _ _ le_rfl
        (Identity.made_forger h i d le_rfl) rfl fun A => ?_, hP _ _ _ _ _ _ _ _ le_rfl ((Shaped.comp' tools lasts le_rfl
      (Identity.leads_rec _ 1) (Identity.made_forger h i d le_rfl)).mono (by simp) fun _ _ => trivial) rfl fun A => ?_⟩⟩
    all_goals simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _]
    all_goals rfl
  · have b := (kem _ _ (claim weak) U dl _ r (fun _ => true) h).2
    refine hP _ _ _ _ _ _ _ _ le_rfl ((Shaped.comp' tools lasts le_rfl (fits := fun _ => True) ⟨_, _, (kem _ _ (claim weak) U dl _ r _ h).1,
      steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩ (made_pair W.kem _ m i 1)).mono (by simp)
      fun _ _ => trivial) rfl fun A => ?_
    rw [tools.composes, tools.composes]
  · obtain ⟨Inv, g, b⟩ := (prf _ _ (claim weak) U dl _ r (fun _ => true) h).2
    refine hP _ _ _ _ _ _ _ _ le_rfl ((Shaped.comp' tools lasts le_rfl (fits := (·.Fits dl)) ⟨_, _, (prf _ _ (claim weak) U dl _ r _ h).1,
      steps_mark _ b, steps_mark _ b, g, False.elim⟩ (made_prf W.prf i 1)).mono
      (by simp only [max_self]; omega) fun _ d => d.1) rfl fun A => ?_
    rw [tools.composes, tools.composes]
  · refine hP _ _ _ _ _ _ _ _ k' ((Shaped.comp' tools lasts k' (leads_dealt tools h r False)
      (.comp' tools lasts k' (leads_sums U k False) (.comp' tools lasts k' (leads_many U k False)
        (made_key lasts (Core.Many.frame ρ W y.tries) (.claim weak) k False)))).mono (le_of_eq ?_)
          fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩) ?_ fun A => ?_
    · simp [Bound.atop, e, Core.Many.frame]
    · simp only [id]; dsimp only [setting] at *; omega
    · symm
      iterate 3 refine (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
      rfl
  · refine hP _ _ _ _ _ _ _ _ k' ((Shaped.comp' tools lasts k' (leads_dealt tools h r False)
      (.comp' tools lasts k' (leads_sums U k False) (.comp' tools lasts k' (leads_many U k False)
        (made_sis lasts (Core.Many.frame ρ W y.tries) k False)))).mono (le_of_eq ?_)
          fun _ d => ⟨d.1, d.2.1, d.2.2.2⟩) ?_ fun A => ?_
    · simp [Bound.atop, e, Core.Many.frame]
    · simp only [id]; dsimp only [setting] at *; omega
    · symm
      iterate 3 refine (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
      rfl
theorem late_of (hρ : ρ ∈ allowed) {U : PieceSet (setting ρ W)} {dl} (f : Bound.Fit U dl) (weak : Bool) {P : OnSolver ρ W}
    (hP : FromPlain Call.isOra P) : NamedLate U dl weak P := fun r m i => by
  have h := fitMasked hρ f
  have b := (kemShape tools _ _ (claim weak) U dl _ r (fun _ => true) h).2
  refine hP _ _ _ _ _ _ _ _ le_rfl ((Shaped.comp' tools lasts le_rfl (fits := fun _ => True)
    ⟨_, _, (kemShape tools _ _ (claim weak) U dl _ r _ h).1, steps_mark _ b, steps_mark _ b, fun _ _ => trivial, False.elim⟩
    (made_pairLate W.kem _ m i 1)).mono (by simp only [max_self]; omega) fun _ _ => trivial) rfl fun A => ?_
  rw [tools.composes, tools.composes]
variable (C : Whole.Coding (signer ρ W))
theorem plain_bytes : FromPlain Call.isOra (belowBytes C) := fun j n _ _ _ _ _ X o G d f c _ ⟨ans, Inv, a, b, u, _⟩ hc hG => by
  obtain ⟨ans', Inv', a', b', d', -⟩ := (Shaped.comp' tools lasts le_rfl (leads_down _ 1) (.comp' tools lasts le_rfl
    (leads_bytes C 1) (.comp' tools lasts le_rfl (leads_whole C 1) ⟨ans, Inv, a, b, u, False.elim⟩))).mono
    (w' := 12 * n) (fits' := fun d => f d.2.2.2) (le_of_eq (by ring)) fun _ d => d.2.2.2
  refine Shaped.solver' (k := j + 1) tools lasts ⟨ans', Inv', a', b', d', False.elim⟩ (fun A => ?_) ?_ False.elim False.elim False.elim
  · rw [hG]
    symm
    iterate 3 refine (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rfl
  · simp only [id, hc, Whole.weight, if_true]
theorem plain_full : FromPlain Call.isOra (belowFull C) := fun j n _ _ _ _ _ X o G d f c _ ⟨ans, Inv, a, b, u, _⟩ hc hG => by
  obtain ⟨ans', Inv', a', b', d', -⟩ := (Shaped.comp' tools lasts le_rfl (leads_spots C 1) (.comp' tools lasts le_rfl (leads_mat C 1)
    (.comp' tools lasts le_rfl (leads_down _ 1) (.comp' tools lasts le_rfl
    (leads_bytes C 1) (.comp' tools lasts le_rfl (leads_whole C 1) ⟨ans, Inv, a, b, u, False.elim⟩))))).mono
    (w' := 48 * n) (fits' := fun d => f d.2.2.2.2.2) (le_of_eq (by ring)) fun _ d => d.2.2.2.2.2
  refine Shaped.solver' (k := j + 2) tools lasts ⟨ans', Inv', a', b', d', False.elim⟩ (fun A => ?_) ?_ False.elim False.elim False.elim
  · rw [hG]
    symm
    iterate 5 refine (tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rfl
  · simp only [id, hc, Whole.weight, if_true]; omega
theorem streams : Streams := fun _ hρ _ _ _ y f _ _ weak =>
  ⟨named_of hρ f y weak (plain_bytes _), named_of hρ f y weak (plain_full _)⟩
theorem Adaptive.joined : Adaptive.Joined := fun ρ W w hw x cs => by
  obtain ⟨σ, pre, host, fin, run, pw, l⟩ := ((Adaptive.lifts ρ W).2 w).2.2.2 x cs
  refine ⟨σ, pre, host, fin, run, pw, fun F out q d h N caps n => ?_⟩
  obtain ⟨c, -, s, n', -⟩ := trims _ _ _ _ F Sum.isLeft out q d h N caps n
  obtain ⟨e, -, -, u⟩ := l _ q d h c
  obtain ⟨s', c', -⟩ := u N s
  have hw' := Model.Adaptive.Moves.wired_mv cs w hw
  obtain ⟨e', -, -, u'⟩ := ((Reasons.lifts ρ _).2 _ hw').2.2.2 _ q d _ c'
  have e₂ := e'.trans (congrArg _ e)
  exact ⟨e₂, e₂ ▸ (((Reasons.costs ρ _).2 _ hw').2.2 _ N (((Adaptive.costs ρ W).2 w hw).2.2.2 x cs _ N n').1).1, (u' N s').2.1⟩
end Rime.Reasons

namespace Rime.Shake.Reasons
open Classical Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen Rime.Model.Hosted
open Rime.Reasons (ShownValues)
theorem run_moved {ρ : Row} {W : World ρ.n} {σ : Type} (w : Encoding.Wire (setting ρ W)) (h : Fin ρ.n)
    (A : Shown.Player ρ W σ (code w).L) (i) : (A i).serve (carries (code w).L h) () >>=
      (fun r => .ret ⟨Least.moveRec h r.1.record, r.1.ctx, r.1.msg, r.1.sig⟩) = Least.Shown.moved h A i := by
  let g : (y : Hash ⊕ Move ρ W σ) → Prog _ (Shown.Replies ρ (Model.counting W h) σ (code w).L) (Shown.Replies ρ W σ (code w).L y) := fun
    | .inl z => call (Sum.inl z)
    | .inr y => (fun r => (Least.backReply h y r.1, r.2)) <$> call (Sum.inr (Least.moveMove h y))
  rw [show carries (code w).L h = fun y (s : Unit) => (·, s) <$> g y from funext fun | .inl _ => rfl | .inr _ => rfl, serve_unit,
    map_eq_pure_bind, LawfulMonad.bind_assoc]
  unfold Least.Shown.moved
  exact congrArg (fun g => (fun f => (⟨Least.moveRec h f.record, f.ctx, f.msg, f.sig⟩ : Output ρ (Model.counting W h) σ)) <$> (A i).via g)
    (funext fun x => by cases x <;> rfl)
theorem moved : Moved := fun ρ W σ w h => by
  have one : ∀ y s, Sum.isLeft y → ∃ z, ∃ m : Shown.Replies ρ (Model.counting W h) σ (code w).L z → Shown.Replies ρ W σ (code w).L y,
      Sum.isLeft z ∧ carries (code w).L h y s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s u
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases u]
  refine ⟨pointwise_one _ one, fun F q d c u => ⟨funext fun i => (tree_shadow ..).trans (run_moved w h F.shadow i), u.1, fun i =>
    tree_caps _ _ one ?_ (fun _ _ => by trivial) (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (u.2 _)⟩⟩
  rintro (z | y) s u
  exacts [(u rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
theorem joined : Joined := fun ρ W σ w S c ok F out q d n N h caps m => by
  obtain ⟨u, -, s, m', -⟩ := Rime.Reasons.trims _ _ _ _ F Sum.isLeft out q d n N caps m
  obtain ⟨e, -, -, l⟩ := (claims.2.2.2.2.1 ρ W σ _ S c ok).2 _ q d n u
  obtain ⟨e', u'⟩ := (moved ρ W σ w h).2 _ q d _ (l N s).2.1
  have e₂ := e'.trans (congrArg _ e)
  exact ⟨e₂, e₂ ▸ ((Least.Shown.union ρ W σ w S _).2 h).2.2.2 N (claims.2.2.2.1 ρ W σ _ S c ok _ N m').1, u'⟩
theorem ends : Ends := fun _ hρ _ _ _ _ _ _ _ _ ok _ _ y r f =>
  fourMasked_of hρ f y r fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ m e g => Rows.Shown.over_of ok.toOk m e g
end Rime.Shake.Reasons
theorem Rime.Reasons.late : Rime.Reasons.Late :=
  ⟨fun K _ c j i B => Tool.Hyb.cca_late K c j i B,
    fun _ hρ _ _ _ _ f _ _ weak => ⟨late_of hρ f weak (plain_bytes _), late_of hρ f weak (plain_full _)⟩,
    fun _ hρ _ _ _ _ _ _ _ _ ok _ _ weak f =>
      late_of hρ f weak fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ m e g => Shake.Rows.Shown.over_of ok.toOk m e g⟩
theorem Rime.Reasons.furtherSolvers : Rime.Reasons.FurtherSolvers :=
  ⟨streams, complete, Adaptive.joined, Shake.Reasons.moved, Shake.Reasons.joined, Shake.Reasons.ends, late⟩
