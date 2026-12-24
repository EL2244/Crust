import MoulinUnaided.Proof.Whole.Channels.KeyTop
import MoulinUnaided.Proof.Whole.Kem.MeanUpon
open _root_.Common Common.Hop Shared.Gauss Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Finset
open scoped ENNReal
open _root_.Common (NoDraw avg laws)
open _root_.Common (Layer Game odds)
open Common.Hop (val)
open Common.Hop (eval via_bind via_map)
variable {I Q₀ α Z Y D γ ω : Type} {V : Z → Type} {W : Y → Type} {U : D → Type}

def outward : (y : (D ⊕ Hash) ⊕ (Hash ⊕ Z) ⊕ Y) →
    Mid (Two U Ans) V W (Two (Two U Ans) (Two (Two Ans V) W) y)
  | .inr (.inl (.inl z)) => call (Sum.inl (Sum.inr z)) | y => call y
def onward (t : Table) : (y : (D ⊕ Hash) ⊕ (Hash ⊕ Z) ⊕ Y) → Mid U V W (Two (Two U Ans) (Two (Two Ans V) W) y)
  | .inl (.inl x) => call (Sum.inl x) | .inl (.inr z) => fixMid t.part (.inr (.inl (.inl z)))
  | .inr y => fixMid t.part (.inr y)
def answered (d : (x : D) → Prog Hash Ans (U x)) : (y : D ⊕ Hash) → Prog Hash Ans (Two U Ans y)
  | .inl x => d x | .inr z => call z
theorem moved_across (mv : Moved) (fr : Frozen) (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (W y)) (π : PMF ω) {c : ω → Code γ}
    (hc : ∀ w, NoDraw (c w)) (d : γ → (x : D) → Prog Hash Ans (U x)) (d' : Table → γ → (x : D) → U x)
    (hd : ∀ t c x (h : (z : Hash) → Mid Nothing V W (Ans z)), Pins t h → (d c x).via h = pure (d' t c x))
    (p : γ → Mid (Two U Ans) V W Bool) :
    chance ((sample π >>= fun w => run call (c w)) >>= fun c =>
      (aside (laws (laws law ν) μ) ((p c).via outward)).via (answered (d c))) =
    across fun t => odds (sample π >>= fun w => let c := eval t.at (c w)
      (aside (laws (laws law ν) μ) ((p c).via (onward t))).via fun x => pure (d' t c x)) := by
  have m := mv _ _ _ _ _ V W U ν μ (sample π >>= fun w => run call (c w)) d p
  refine Eq.trans (congrArg chance (congrArg _ (funext fun c => congrArg₂ (fun o r => (aside _ ((p c).via o)).via r)
    (funext ?_) (funext ?_)))) ((congrArg (fun P : PMF Bool => (P true).toReal) m).trans ((odds_across fr ν μ _).trans
      (congrArg across (funext fun t => congrArg odds ?_))))
  · rintro (_ | (_ | _) | _) <;> rfl
  · rintro (_ | _) <;> rfl
  have pins : Pins t fun z => (call (Sum.inr (Sum.inl (Sum.inl z))) : Mid Nothing V W _).via (fixMid t.part) :=
    fun z v e => (call_via ..).trans (by rw [fixMid, e]; rfl)
  refine Eq.trans (b := aside _ (sample π >>= fun w => let c := eval t.at (c w)
    ((p c).via (onward t)).via (sided fun x => pure (d' t c x)))) (congrArg _ ?_)
    (congrArg (Prog.draw π) (funext fun w => (aside_via ..).symm))
  refine congrArg (Prog.draw π) (funext fun w => (via_then (p := (run call (c w)).via _) ((via_via ..).trans
    (run_at (t := t) (fun z v e => (call_via ..).trans (pins z v e)) (hc w))) _).trans ?_)
  refine (via_via ..).trans (Eq.trans (congrArg (Prog.via · _) (funext ?_)) (via_via ..).symm)
  rintro ((x | z) | (z | z) | y)
  · exact (via_via ..).trans (hd t _ x _ pins)
  · refine (call_via ..).trans ?_
    simp only [onward, fixMid]
    cases t.part z <;> rfl
  · refine (call_via ..).trans ?_
    simp only [onward, fixMid]
    cases t.part z <;> rfl
  all_goals rfl
variable {K : Kem}
section
variable (mv : Moved) (fr : Frozen) (hK : K.Plain)
include mv fr hK
omit hK in
theorem code_across (π : PMF ω) {c : ω → Code Bool} (hc : ∀ w, NoDraw (c w)) :
    chance (sample π >>= fun w => run call (c w)) = across fun t => (avg π fun w => indB (eval t.at (c w))).toReal := by
  refine ((congrArg chance (bind_pure _)).symm.trans (moved_across (Z := Empty) (Y := Empty) (D := Empty) (V := Nothing)
    (W := Nothing) (U := Nothing) mv fr nofun nofun π hc nofun nofun nofun pure)).trans (congrArg across (funext fun t => ?_))
  rw [Tool.Hyb.odds_val, Tool.Hyb.val_bind, Tool.Hyb.val_sample]
  exact congrArg _ (congrArg _ (funext fun w => Tool.Hyb.val_ret ..))
omit mv fr hK in
theorem lawM_true (b : Bool) : distM 0 (pure b : M Bool) true = indB b := by
  rw [lawM_pure]; cases b <;> simp [indB]
theorem fail_across : K.fail = across fun t => (K.at t).fail :=
  (code_across mv fr _ fun _ => by
    exact noDraw_bind (hK.1 _) fun _ => noDraw_bind (hK.2.1 ..) fun _ => noDraw_bind (hK.2.2 ..) fun _ => trivial).trans (congrArg across (funext fun t => by
    simp only [Pairwise.Kem.fail, PrM, lawM_unif_bind, avg_pair, lawM_true, eval_bind, eval_pure]; rfl))
theorem clash_across : K.clash = across fun t => (K.at t).clash :=
  (code_across mv fr _ fun _ => by
    exact noDraw_bind (hK.1 _) fun _ => noDraw_bind (hK.2.1 ..) fun _ => noDraw_bind (hK.2.1 ..) fun _ => trivial).trans (congrArg across (funext fun t => by
    simp only [Pairwise.Kem.clash, PrM, lawM_unif_bind, avg_pair, Moulin.Base.mean_flat_prod, lawM_true, eval_bind, eval_pure]; rfl))
end

end MoulinUnaided.Whole.Pairwise.KemCode
