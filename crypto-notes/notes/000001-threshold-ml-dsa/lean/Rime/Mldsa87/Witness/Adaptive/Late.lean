import Rime.Mldsa87.Witness.Adaptive.Apart
import Rime.Mldsa87.Witness.Adaptive.Walk
import Rime.Mldsa87.Witness.GameControls.SeizeAll
open Common.Hop Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Adaptive Rime.Mldsa87.MaskedForm.Witness.Controls
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

theorem serve_takeSeeds (Φ : Face (signer ρ W)) (x : Tests) (l : List (Fin ρ.n)) (s : Model.State ρ W) (B : Adaptive.Side ρ) :
    (takeSeeds l).serve (Adaptive.host Φ x) (s, B) =
      pure (fun j => if j ∈ l then s.seed j else 0, (s, { B with bad := l.toFinset ∪ B.bad })) := by
  induction l generalizing B with
  | nil => simp only [List.toFinset_nil, empty_union, List.not_mem_nil, if_false]; rfl
  | cons j l ih =>
    refine (Adaptive.serve_map (Adaptive.host Φ x) _ (takeSeeds l) (s, { B with bad := insert j B.bad })).trans ?_
    rw [ih]
    simp only [List.toFinset_cons, union_insert, insert_union]
    refine congrArg (fun f : Fin ρ.n → Key => Prog.ret (f, _)) (funext fun i => ?_)
    by_cases e : i = j <;> simp [e, secret]
theorem fixed_serve_each {Q Z β σ : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (y : Q) → σ → Prog Z V (R y × σ))
    (s : σ) {n : ℕ} (f : Fin n → Prog Q R β) (v : Fin n → β) (e : ∀ i, fixed g ((f i).serve h s) = PMF.pure (v i, s)) :
    fixed g ((each n f).serve h s) = PMF.pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun w => PMF.pure (w, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    show fixed g ((f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → β)).serve h s) = _
    rw [serve_bind, fixed_bind, e 0, PMF.pure_bind, serve_bind, fixed_bind, ih _ _ fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun w => PMF.pure (w, s)) (Fin.cons_self_tail v)
section
variable (g : (z : (typed (signer ρ W)).Z) → (typed (signer ρ W)).V z) (w : Works W) (ps : Controls.Passes W) (t : 2 ≤ ρ.t) (n : ρ.n = ρ.t + 1) (last : ∀ j, j ≤ W.h)
  (hC : W.C = univ.erase W.h) {D : PieceSet (setting ρ W)} (hD : W.h ∈ D.1) (d : Output ρ W) {k : Counts} (least : Prop) (weak e : Bool)
  (hN : 1 ≤ k.qRun) (hR : 1 ≤ k.qG) (seed : Fin ρ.n → Key)
include w ps t n last hC hD hN hR
theorem after_one (vk : Model.Keys ρ W) (p : Description (setting ρ W)) (y : Fin ρ.n → Key)
    (p₁ : p.keys W.h = (W.identity.gen (g (.h (.identity (seed W.h))))).1) (p₂ : ∀ j, j ≠ W.h → p.keys j = (W.identity.gen (y j)).1) :
    fixed g ((after D d p y).serve (Model.host ⟨false, e⟩ (typed (signer ρ W))) (st seed vk (some p) []) >>=
      fun r => (Model.final k least weak (r.1, 0) r.2).via (typed (signer ρ W)).text) true = 1 := by
  refine (PMF.apply_eq_one_iff _ _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun b m => ?_⟩)
  obtain ⟨⟨f, s⟩, c₁, c₂⟩ := path_bind_iff.1 (path_iff.2 m)
  rw [host_plain] at c₁
  unfold after at c₁
  erw [Adaptive.serve_map] at c₁
  obtain ⟨⟨v, u⟩, c₃, h⟩ := path_map_iff.1 c₁
  cases h
  have := walk_rest (w.fits g) t n last D hD hC hN hR least weak e seed vk p y p₁ p₂ v _ c₃
  cases v with
  | ok f => exact this 0 (Nat.zero_le _) b (cast (congrArg (Lifted.OneH.Live.Path (Z := Ora (signer ρ W)) (V := Ora.Ans) g · b) (Controls.via_self _)) c₂)
  | error b => exact (this.2.1 ps).elim
omit w ps t last hD hN hR in
/-- With distinct identity keys, late wins at least as often as its play in the static game. -/
theorem late_le (D : PieceSet (setting ρ W)) (d : Output ρ W) (least : Prop) (weak e : Bool) (seed : Fin ρ.n → Key)
    (inj : Injective fun j => (some (W.identity.gen (g (.h (.identity (seed j))))).1 : Option W.identity.VK)) :
    let vk : Model.Keys ρ W := fun j => some (W.identity.gen (g (.h (.identity (seed j))))).1
    let p : Description (setting ρ W) := ⟨[], fun j => (W.identity.gen (g (.h (.identity (seed j))))).1⟩
    fixed g ((after D d p fun j => g (.h (.identity (if j ∈ W.C.toList then seed j else 0)))).serve
      (Model.host ⟨false, e⟩ (typed (signer ρ W))) (st seed vk (some p) []) >>=
      fun r => (Model.final k least weak (r.1, 0) r.2).via (typed (signer ρ W)).text) true ≤
    fixed g ((late D d vk).serve (Adaptive.host (typed (signer ρ W)) ⟨false, e⟩) (st seed vk none [], ⟨∅, fun _ => []⟩) >>=
      fun r => (Adaptive.final (ρ.t + 1) k least weak r.1 r.2).via (typed (signer ρ W)).text) true := by
  intro vk p
  have all : ∀ j, (vk j).isSome := fun j => rfl
  have named : (none : Option (Description (setting ρ W))) = none ∧ p.name.length < 256 ∧ Injective p.keys ∧
      ∀ j ∉ (∅ : Finset (Fin ρ.n)), vk j = some (p.keys j) := ⟨rfl, Nat.zero_lt_succ _, fun i j h => inj (congrArg some h), fun j _ => rfl⟩
  let y (j : Fin ρ.n) : Key := g (.h (.identity (if j ∈ W.C.toList then seed j else 0)))
  have card : #W.C < ρ.t + 1 := by rw [hC, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  have b := val_le_rel Same (last_le (typed (signer ρ W)) card k least weak g) (step_le (typed (signer ρ W)) ⟨false, e⟩ g) (after D d p y)
    (st seed vk (some p) []) (st seed vk (some p) [], ⟨W.C.toList.toFinset ∪ ∅, fun _ => []⟩)
    ⟨rfl, fun _ _ => rfl, by simp, nofun, nofun, nofun⟩
  rw [← fixed_run, ← fixed_run, ← serve_pass] at b
  refine b.trans (le_of_eq (congrArg (fun q : PMF Bool => q true) ?_))
  have first : Adaptive.host (typed (signer ρ W)) ⟨false, e⟩ (.inr (.move (.name p))) (st seed vk none [], ⟨∅, fun _ => []⟩) =
      pure ((), st seed vk (some p) [], ⟨∅, fun _ => []⟩) := congrArg (fun s => Prog.ret ((), s)) (if_pos named)
  unfold late
  rw [dif_pos all]
  show _ = fixed g ((Adaptive.host (typed (signer ρ W)) ⟨false, e⟩ (.inr (.move (.name p))) _ >>= _) >>= _)
  rw [first, pure_bind, serve_bind, serve_takeSeeds, pure_bind, serve_bind, bind_assoc']
  refine Eq.symm ((fixed_bind g _ _).trans ?_)
  refine (congrArg (PMF.bind · _) (fixed_serve_each g _ _ _ y fun _ => ?_)).trans (PMF.pure_bind _ _)
  rfl
theorem late_one (vk : Model.Keys ρ W) (hv : vk = fun j => some (W.identity.gen (g (.h (.identity (seed j))))).1) (inj : Injective vk) :
    1 ≤ fixed g ((late D d vk).serve (Adaptive.host (typed (signer ρ W)) ⟨false, e⟩) (st seed vk none [], ⟨∅, fun _ => []⟩) >>=
      fun r => (Adaptive.final (ρ.t + 1) k least weak r.1 r.2).via (typed (signer ρ W)).text) true := by
  subst hv
  refine le_of_eq_of_le (after_one g w ps t n last hC hD d least weak e hN hR seed _ _ _ rfl fun j hj => ?_).symm
    (late_le g n hC D d least weak e seed inj)
  have m : j ∈ W.C.toList := mem_toList.2 (hC ▸ mem_erase.2 ⟨hj, mem_univ _⟩)
  exact congrArg (fun s : Key => (W.identity.gen (g (.h (.identity s)))).1) (if_pos m).symm
end
theorem late_holds : Late := by
  intro ρ hρ n W w ps last hC D hD d k least weak e hN hR
  obtain ⟨-, t⟩ := (by decide +kernel : ∀ ρ ∈ allowed, ρ.n ≤ 8 ∧ 2 ≤ ρ.t) ρ hρ
  have := Small.ora_countable (ρ := ρ) (W := W)
  unfold Adaptive.chance Adaptive.game clash
  rw [chance_on, play, show opening.via (typed (signer ρ W)).text = opening from Controls.via_self _]
  have one := lazy_le Ora.law (pure true) (opening (W := W) >>= fun y => (late D d y.1).serve (Adaptive.host (typed (signer ρ W)) ⟨false, e⟩) y.2 >>=
      fun r => (Adaptive.final (ρ.t + 1) k least weak r.1 r.2).via (typed (signer ρ W)).text)
    ((fun y => decide (¬ Injective y.1)) <$> opening (W := W)) 1 0 fun g => by
      rw [one_mul, add_zero, fixed_bind, bind_true, fixed_map, map_true, ← avg_plus, fixed_opening, avg_map]
      refine le_of_eq_of_le ((PMF.pure_apply_self _).trans (avg_const (unif (Fin ρ.n → Key)) 1).symm) (avg_le_avg fun seed _ => ?_)
      by_cases i : Injective fun j => (some (W.identity.gen (g (.h (.identity (seed j))))).1 : Option W.identity.VK)
      · exact (late_one g w ps t n last hC hD d least weak e hN hR seed _ rfl i).trans le_self_add
      · exact le_add_left (le_of_eq (if_pos (decide_eq_true i)).symm)
  rw [one_mul, add_zero, lazy_pure, PMF.pure_apply_self] at one
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) one
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h
  exact sub_le_iff_le_add.2 h
section
open Rime.Mldsa87.Live (scaled_zero)
attribute [local irreducible] keyCheck gaussianSample
theorem late_reached : LateReached := by
  let F := Live.toyF ((rows[1].vp1, 256), rows[1].vp2, 256) (fun _ => ((rows[1].vp1, 256), rows[1].vp2, 256)) fun _ _ => 0
  let h : Fin rows[1].n := ⟨2, by decide⟩
  let C : Finset (Fin rows[1].n) := univ.erase h
  have fit := Live.rowToy_fit rows[1] (by simp [rows]) C h F (fun _ _ => Live.use_piece ..) fun _ _ _ => Live.use_id ..
  let W : World rows[1].n := Live.toyWorld _ C h F
  let d : Output rows[1] W := ⟨Live.rec0 (Live.rowToy rows[1] C h F), [], [], []⟩
  refine ⟨rows[1], List.getElem_mem _, rfl, rfl, W, ⟨0, 1, 1, 0, 0, 0⟩, ⟨{h}, rfl⟩, d, fun least weak e => ?_⟩
  have a := late_holds rows[1] (allowed_of_listed (List.getElem_mem _)) rfl W ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl,
    fun _ => rfl, fun _ _ => rfl, spare_toy (by decide)⟩ ⟨fun _ _ => 0, fit.piece, fun E i S _ z => by
      have : shareOf E i S = 0 := sum_eq_zero fun D _ => by
        by_cases m : i ∈ D.1
        · simp [m]
        · obtain ⟨_, _, e⟩ := z D m; rw [e, scaled_zero, smul_zero]
      rw [this]; exact fit.check i S.1⟩ (fun j => Nat.le_of_lt_succ j.2) rfl ⟨{h}, rfl⟩ (mem_singleton_self _) d ⟨0, 1, 1, 0, 0, 0⟩
    least weak e le_rfl le_rfl
  have b := apart rows[1] W fun _ _ e => e
  rw [show ((rows[1].n : ℕ) : ℝ) = 3 from by rw [show rows[1].n = 3 from rfl]; rfl] at b
  exact le_trans (by linarith) a
end
end Rime.Mldsa87.MaskedForm.Witness.Adaptive
