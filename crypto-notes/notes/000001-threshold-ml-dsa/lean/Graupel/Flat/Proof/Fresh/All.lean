import Graupel.Flat.Proof.Fresh.Count
import Graupel.Flat.Proof.Fresh.Step
import Graupel.Proof.SignSetStop
import Common.Hops.Main
/-! # Flat Graupel: fresh values at the ranked points of the true key -/
noncomputable section
namespace Graupel.Flat.Signer.Anew
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover Yields eSmooth eApart)
open scoped ENNReal
attribute [local irreducible] bestOffset offsetPoint firstGood

section
variable {Q Z β γ ρ δ σ κ α : Type} {R : Q → Type} {V : Z → Type}
theorem serve_hosting (C : Caps) (code : κ → Code R V β γ ρ δ σ) (key : κ → PK) (k : κ)
    (p : Prog (Call Z γ) (Call.Reply V ρ) α) (s : Tries β δ × σ) :
    p.serve (hosting C code key) (k, s) = (fun r => (r.1, k, r.2)) <$> p.serve ((code k).serve C (key k)) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext fun b => ih b s)
  | ask x f ih =>
    refine (bind_map_left (m := Prog Q R) ..).trans (Eq.trans ?_ (_root_.map_bind (m := Prog Q R) ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
end
instance : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance
instance (z : Both) : Countable z.Ans := by cases z <;> infer_instance

variable (C : Caps) (new : Bool) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (k : Holder)
def run : Prog Inner Inner.Ans Bool := (B k.toGiven).serve ((code C k new).serve C k.pk) (.start, fun _ => none, ()) >>= fun r =>
  (code C k new).forges k.pk r.1 r.2
/-- The chance of a forgery against one holder. -/
def worth : ℝ≥0∞ := lazy Inner.dist (run C new B k) (fun _ => none) true
theorem chance_mean : (lateGame C (mode new)).chance B = (mean holders (worth C new B)).toReal := by
  rw [lateGame, tried, chance_on]
  refine congrArg _ ((bind_true ..).trans (congrArg _ (funext fun k => congrArg (lazy Inner.dist · _ true) ?_)))
  exact (congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..)
def hostBox (x : Call Inner (Fin 8)) (s : (Slots × Unit) × ℕ × Cover) : Prog Both Both.Ans (InReply x × (Slots × Unit) × ℕ × Cover) :=
  Law.nest ((boxing C k).serve C k.pk) (under Inner.Ans (box C new)) x s
def lastBox (a : Output) (s : (Slots × Unit) × ℕ × Cover) : Prog Both Both.Ans Bool :=
  ((boxing C k).forges k.pk a s.1).serve (under Inner.Ans (box C new)) s.2 >>= fun r => second (pure r.1)
theorem chance_box : ENNReal.ofReal ((Redraw.game Out new C.tries eKey).chance ((toRedraw C k).run B)) =
    lazy (laws Inner.dist fun _ : Bytes => unif Out) ((B k.toGiven).serve (hostBox C new k) ((.start, ()), 0, fun _ => none) >>=
      fun r => lastBox C new k r.1 r.2) (fun _ => none) true := by
  rw [Proof.Hops.Core.Anew.game_eq, comp_on, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; rfl
theorem fixed_host (g x s) : fixed g (hostBox C new k x s) =
    (down C g new s.2 ((boxing C k).serve C k.pk x s.1)).map fun r => (r.1.1, r.1.2, r.2) :=
  (fixed_map ..).trans (congrArg _ (fixed_under ..))
theorem fixed_last (g a s) : fixed g (lastBox C new k a s) = .pure (forgesOf (seen (merged g) s.2.2) k.pk s.1.1.freed a) := by
  rw [lastBox, fixed_bind, fixed_under, Code.forges,
    show down C g new s.2 (forges k.pk ((boxing C k).hash _) _ _) = _ from down_of C g new (yields_forges (yields_hash C g new _) _ _ _),
    PMF.pure_bind]
  rfl
theorem proj_start : proj new (.start, fun _ => none, ()) = ((.start, ()), 0, fun _ => none) := by
  have : opened .start = 0 := by rw [opened, load_start rfl]; rfl
  cases new <;> simp only [proj, this, boxed]
variable {k} (sp : Spread) (good : Good k)
include sp good
theorem box_eq : ENNReal.ofReal ((Redraw.game Out new C.tries eKey).chance ((toRedraw C k).run B)) = worth C new B k := by
  rw [chance_box, worth,
    ← tables.1 _ _ _ _ Both.Ans _ (laws Inner.dist fun _ : Bytes => unif Out) place back _ place_injective back_law]
  have le (p p' : Prog Both Both.Ans Bool) (e : ∀ g, fixed g p true = fixed g p' true) (ν) :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by rw [e, one_mul, add_zero]; exact le_self_add
  refine (fun e => le_antisymm (le _ _ e _) (le _ _ (fun g => (e g).symm) _)) fun g => ?_
  rw [fixed_route, run, fixed_run, fixed_run, ← proj_start new]
  refine Eq.trans ?_ (val_defer (code C k new) C k.pk (ahead k.toGiven) (merged g)
    (fun x b s => (code_fixes ..).trans (ahead_split ..))
    (fun o s => fixed (merged g) (forges k.pk ((code C k new).hash s.2) s.1 o) true) _ _).symm
  refine val_match (Inv := Inv C k g new) (fun x s i => ?_) (fun o s i => ?_) (B k.toGiven) _ ?_
  · rw [fixed_host]; exact serve_match sp good x s i
  · rw [code_hash, (yields_forges (yields_read _ _) _ _ _).fixed, fixed_last, ← i.same]; rfl
  · exact ⟨⟨(load_start rfl).le, Nat.zero_le _⟩, fun _ _ e => (nomatch e), by cases new <;> rfl⟩
theorem worth_le {n : ℕ} (S : Sized C) (few : Few B n) :
    worth C false B k ≤ worth C true B k + .ofReal ((n + 2 ^ 67) / 2 ^ 325) := by
  have pass := (passes _ _ _ _ _ _ _ _ (toRedraw C k) Call.isOra isAsk _ (profile C k)).1 ⟨(.start, ())⟩ B _ _ (owned C k B)
    ((meets _ _ _ _ _).1 B n few)
  have pos : 0 ≤ eKey := by unfold eKey; positivity
  have near := redraws Bytes Try Out ((toRedraw C k).run B) _ C.tries eKey false pos
    (by convert pass using 2 with x; cases x <;> rfl)
  have le := chains.2.2.2 _ _ _ _ (chance_nonneg ..) near
  simp only [Gains.under, Gains.counted, max_self, one_mul, zero_add, add_zero, Nat.cast_one] at le
  rw [Real.sq_sqrt (add_nonneg (chance_nonneg ..) (by positivity))] at le
  rw [← box_eq C false B sp good, ← box_eq C true B sp good, ← ENNReal.ofReal_add (chance_nonneg ..) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le.trans (add_le_add le_rfl ?_))
  have t : (C.tries : ℝ) ≤ 2 ^ 60 := by exact_mod_cast S.tries
  have o : ((66 * C.tries + 6 : ℕ) : ℝ) ≤ 2 ^ 67 := by push_cast; linarith
  refine le_trans (b := (n + 2 ^ 67) * 2 ^ 60 * eKey) (by gcongr) (le_of_eq ?_)
  rw [eKey, show (2 : ℝ) ^ 385 = 2 ^ 325 * 2 ^ 60 by rw [← pow_add]]
  field_simp
omit sp good
theorem mean_holders (F : Mat → WMatrix → ℝ≥0∞) :
    mean holders (fun k => F k.A k.wMatrix) = mean (unif Mat) fun A => mean (unif WMatrix) (F A) := by
  simp only [holders, holder, mean_bind, mean_map, mean_const, mean_unif_prod]
theorem good_few (P : Parts) : mean holders (fun k => ind (¬ Good k)) ≤ .ofReal (1 / 2 ^ 199) := by
  have a : mean holders (fun k => ind (¬ Proof.Sign.SetAt.Good k.A)) ≤ .ofReal (eSmooth + eApart) := by
    rw [mean_holders fun A _ => ind (¬ Proof.Sign.SetAt.Good A)]
    simp only [mean_const, mean_ind]; exact Proof.Sign.SetAt.good_few
  have b : mean holders (fun k => ind (¬ Parting k.wMatrix)) ≤ .ofReal (1 / 2 ^ 4000) := by
    rw [mean_holders fun _ W => ind (¬ Parting W)]
    simp only [mean_const, mean_ind]; exact P
  refine (mean_ind_mono _ fun k _ h => ?_).trans ((mean_ind_or_le ..).trans ((add_le_add a b).trans ?_))
  · by_contra c
    rw [not_or, not_not, not_not] at c
    exact h ⟨c.1.1, c.1.2, c.2⟩
  have small {n : ℕ} (h : 201 ≤ n) : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ 201 := by gcongr; norm_num
  rw [← ENNReal.ofReal_add (by unfold eSmooth eApart; positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((add_le_add (add_le_add le_rfl (small (by norm_num))) (small (by norm_num))).trans ?_)
  unfold eSmooth; norm_num
end Anew
open Common Anew in
/-- The values of H at the ranked points of the true key may be drawn fresh. -/
theorem freshPoints : Fresh := fun sp P C B n S few => by
  have one (new k) : worth C new B k ≤ 1 := PMF.coe_le_one ..
  refine (chance_mean C false B).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (chance_mean C true B).symm))
  refine toReal_le_add_ofReal (mean_ne_top _ (one true)) (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc, ← mean_add_const]
  exact (mean_le_add_bad _ (one false) fun k _ h => worth_le C B sp (not_not.1 h) S few).trans (add_le_add le_rfl (good_few P))
end Graupel.Flat.Signer
