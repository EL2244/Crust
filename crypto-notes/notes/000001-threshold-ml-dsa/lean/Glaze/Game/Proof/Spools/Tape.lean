import Glaze.Game.Proof.Spools.Direct
import Glaze.Game.Proof.Spools.Logs
/-! # From tapes to the hybrid -/
noncomputable section
namespace Glaze.Game.Spools
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Streams
open Finset hiding image
open Fixed.Factor (Took Grows ideal_grows)
open Prog (Same)
open scoped ENNReal
/-! ## Calls that a table of the reduction answers -/
section
variable {Q Q' O Z σ α : Type} {R : Q → Type} {R' : Q' → Type} {RO : O → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (y : O) → RO y)
theorem fixed_private {H : (x : Q') → σ → Prog O RO (R' x × σ)} {an : (x : Q) → Tab V → Prog Q' R' (R x × Tab V)} {H' : (x : Q) → σ → Prog Z V (R x × σ)}
    (h : ∀ x, (∃ (z : Z) (f : V z → R x), (∀ T, an x T = (T z).elim ((fun v => (f v, update T z (some v))) <$> sample (ν z)) fun v => pure (f v, T)) ∧
      ∀ s, H' x s = (fun v => (f v, s)) <$> call z) ∨
      ∃ p : Prog Q' R' (R x), (∀ T, an x T = (·, T) <$> p) ∧ ∀ s, H' x s = (p.serve H s).via fun y => pure (g y))
    (win : α → σ → Prog O RO Prop) (p : Prog Q R α) (T s) : fixed g ((Prod.fst <$> p.serve an T).serve H s >>= fun r => win r.1 r.2) True =
      val ν (p.serve H' s >>= fun r => (win r.1 r.2).via fun y => pure (g y)) T := by
  have one {β : Type} (q : Prog _ RO β) (f) : fixed g (q >>= f) True = mean (fixed g q) fun b => fixed g (f b) True := by
    rw [KeyOnly.fixed_bind, PMF.bind_apply, mean]
  induction p using Prog.induction_do generalizing T s with
  | hp a =>
    have := val_fixed ν g (win a s) pure T
    simp only [bind_pure, Streams.val, mean_lawWith_pure] at this
    exact (mean_ind_true _).symm.trans this.symm
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, _root_.map_bind, bind_map_left, LawfulMonad.bind_assoc, val_sample, ← ih]
    rw [one, fixed_sample]
  | hc x k ih =>
    simp only [serve_seq, serve_call, _root_.map_bind, LawfulMonad.bind_assoc]
    rcases h x with ⟨z, f, a, b⟩ | ⟨p, a, b⟩ <;> rw [a, b]
    · simp only [bind_map_left, val_call]
      rcases e : T z with _ | v
      · simp only [ro_none _ e, mean_map, Option.elim_none, serve_map, serve_sample, bind_map_left, ← ih]
        rw [one, fixed_sample]
      · simp only [ro_some _ e, mean_pure, Option.elim_some, serve_pure, pure_bind, ih]
    · simp only [serve_map, bind_map_left]
      rw [one]
      refine .trans ?_ (val_fixed ..).symm
      exact congrArg _ (funext fun r => by rw [← ih, serve_map, bind_map_left])
theorem ends_via {P : α → Prop} {p : Prog Q R α} (h : Ends P p) (H : (x : Q) → Prog Q' R' (R x)) : Ends P (p.via H) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact .step _ fun r => ih r (h r)
end

variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {W : Spool Γ} {α : Type}
  (g : (y : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) → Hashes₅ N y) (n : Numbers) (Qr : ℕ)
abbrev Taped (W : Spool Γ) := Prog (B32 × B32 × Party Γ.ρ) fun _ => W.Tape
def reading₆ : (y : Point Γ) → Taped W (Hashes₆ N W y) | .inl y => pure (g y) | .inr z => call z
def still (W : Spool Γ) (y) : Taped W (Hashes₅ N y) := pure (g y)
def shut (W : Spool Γ) (z : Ora₅ Γ) : Taped W (Ans N z) := pure (g (.inr z))
def lowered (c : Config (scheme N W)) : Config (Streams.scheme N) := ⟨onStreams c.log, c.state, c.shared⟩
/-- The host of the hybrid, where the tapes are open. -/
def hostAfter : (x : Move (scheme N W)) → Config (Streams.scheme N) → Taped W (x.Reply × Config (Streams.scheme N))
  | .oracle y, c => (·, c) <$> reading₆ g y
  | .step i run x, c => (drawing n Qr (.step i run x) c).via (still g W)
  | .ideal i x, c => (drawing n Qr (.ideal i x) c).via (still g W)
  | .corrupt _, c => pure (none, c)
/-- The host on tapes. -/
def hostBefore : (x : Move (scheme N W)) → Config (Streams.scheme N) → Taped W (x.Reply × Config (Streams.scheme N))
  | .step i run (.inr (.pool1 id S (B + 1), os)), c => if Allowed n Qr c i run (.inr (.pool1 id S (B + 1), os)) then
      (sample (Common.unif B32) >>= fun seed => call (seed, id, i)) >>= fun t => sample (W.read (B + 1) t) >>= fun v =>
        (stepped c i run (.inr (.pool1 id S (B + 1), os)) <$> (rest (values _ v) i run (.inr (.pool1 id S (B + 1), os)) (c.state i)).serve
          ((Streams.scheme N).link c.log.Corrupt i) c.shared).via (still g W)
    else pure (none, c)
  | x, c => hostAfter g n Qr x c
theorem raised_link (bad i) {β : Type} (p : Calls₅ N β) (z) : ((raised₆ N W p).serve ((scheme N W).link bad i) z).via (reading₆ g) =
    (p.serve ((Streams.scheme N).link bad i) z).via (still g W) := by
  rw [raised₆, serve_via, via_serve, via_serve]
  refine congrArg (p.serve · z) (funext fun y => funext fun z => ?_)
  rcases y with y | y <;> rfl
theorem before_abs (x : Move (scheme N W)) (c) :
    (fun r => (r.1, lowered r.2)) <$> ((model N W n Qr).answer x c).via (reading₆ g) = hostBefore g n Qr x (lowered c) := by
  rcases x with y | ⟨i, run, x⟩ | i | ⟨i, x⟩
  · simp only [hostBefore, hostAfter, Model.answer, Common.via_map, Common.via_call, Functor.map_map]
  · have plain (st : ¬ Starts (.step i run x : Move (Streams.scheme N)))
        (e : ¬ Empty₃ x → ∀ seed, supply N W i seed (x.map id (·.1)) = raised₆ N W (Streams.supply N i seed (x.map id (·.1)))) :
        (fun r => (r.1, lowered r.2)) <$> ((model N W n Qr).answer (.step i run x) c).via (reading₆ g) =
          (drawing n Qr (.step i run x) (lowered c)).via (still g W) := by
      rw [drawing_other n Qr st]
      simp only [Model.answer, via_ite, corrupt_eq, started_eq, allows_eq]
      split
      · next h =>
        refine .trans ?_ (if_pos h).symm
        simp only [Common.via_bind, via_sample, _root_.map_bind]
        refine bind_congr fun seed => ?_
        by_cases k : Empty₃ x
        · simp only [if_pos k]; rfl
        · simp only [if_neg k, e k, serve_seq, LawfulMonad.bind_assoc, Common.via_bind]
          erw [raised_link]
          refine bind_congr fun u => ?_
          erw [raised_link]
          rfl
      · next h => exact .trans rfl (if_neg h).symm
    rcases x with x | ⟨x, os⟩
    · exact plain nofun fun _ _ => rfl
    cases x
    case pool1 id S B =>
      cases B with
      | zero => exact plain nofun fun h => (h (by rfl)).elim
      | succ B =>
        simp only [hostBefore, Model.answer, via_ite, corrupt_eq, started_eq, allows_eq]
        split
        · next h =>
          refine .trans ?_ (if_pos h).symm
          simp only [Common.via_bind, via_sample, _root_.map_bind, LawfulMonad.bind_assoc]
          refine bind_congr fun seed => ?_
          rw [if_neg (by exact fun e => nomatch e)]
          refine bind_congr (m := Taped W) (x := call (seed, id, i)) fun t => bind_congr (x := sample (W.read (B + 1) t)) fun v => ?_
          refine Eq.trans ?_ ((congrArg (stepped (lowered c) i run (.inr (.pool1 id S (B + 1), os)) <$> ·) (raised_link (W := W) g (lowered c).log.Corrupt i
            (rest (values _ v) i run (.inr (.pool1 id S (B + 1), os)) (c.state i)) c.shared)).trans (Common.via_map ..).symm)
          rfl
        · next h => exact .trans rfl (if_neg h).symm
    all_goals exact plain nofun fun _ _ => rfl
  · simp only [hostBefore, hostAfter, Model.answer, model, Model.static, false_and, if_false]; rfl
  · simp only [hostBefore, hostAfter, drawing, Model.answer, via_ite, corrupt_eq]
    split
    · next h => refine .trans ?_ (if_pos h).symm; rfl
    · next h => exact .trans rfl (if_neg h).symm

end Glaze.Game.Spools
