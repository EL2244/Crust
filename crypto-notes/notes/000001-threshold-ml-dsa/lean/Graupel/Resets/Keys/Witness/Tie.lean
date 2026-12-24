import Common.Tools.Same
import Graupel.Adaptive.Keys.Witness.Claims
import Graupel.Resets.Keys.Witness.Claims
import Graupel.Resets.Proof.Clear
/-! # The tie to the game with a dealt key -/
noncomputable section
namespace Graupel.Resets.After.Control
open Classical Finset Function Common Graupel.Control
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Control (pr_split)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
attribute [local irreducible] Tamper.Short

/-- The test on errors costs at most the chance of long errors of the dealer. -/
theorem short_near (f : Keys → Prog Oracle Oracle.Ans Prop) :
    let new := (Env.random Oracle.dist).Pr (keyGen >>= fun κ => (Short κ ∧ ·) <$> f κ)
    let old := (Env.random Oracle.dist).Pr (keyGen >>= f)
    new ≤ old ∧ old ≤ new + 2 ^ (-993 : ℝ) := by
  constructor
  · let both := keyGen >>= fun κ => (κ, ·) <$> f κ
    rw [show keyGen >>= f = Prod.snd <$> both from ((mb ..).trans (bind_congr fun a => (mm ..).trans (id_map' _))).symm,
      show (keyGen >>= fun κ => (Short κ ∧ ·) <$> f κ) = (fun r => Short r.1 ∧ r.2) <$> both from
        Eq.symm (by exact (mb ..).trans (bind_congr fun a => mm ..))]
    exact Env.pr_mono_map _ _ fun _ _ => And.right
  rw [Env.Pr, Env.Pr, ← ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 2 ^ (-993 : ℝ) by positivity),
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩)
    ((pr_split _ _ f Short).trans (add_le_add_right ?_ _))
  rw [Out.law_random]; exact Tamper.Premise.dealt

/-! ## The dealt states of corrupt parties are not read -/
variable (C) in
/-- The world with the states D for the corrupt parties. -/
def redeal (D : Party → State E) (w : World E) : World E := { w with dealt := fun i => if i ∈ C then D i else w.dealt i }
theorem host_redeal (D : Party → State E) (x : Move) (s : World E × Unit) :
    (fun r => (r.1, redeal C D r.2.1, r.2.2)) <$> Resets.Control.host F C x s = Resets.Control.host F C x (redeal C D s.1, s.2) := by
  obtain ⟨w, u⟩ := s
  rcases x with z | x | p | ⟨p, r, x⟩
  · exact mm ..
  · simp only [hosting]
    split_ifs with c
    · rfl
    rw [show (redeal C D w).dealt x.party = w.dealt x.party from if_neg c]
    refine (mm ..).trans (congrArg (· <$> _) (funext fun y => ?_))
    dsimp only
    split_ifs <;> rfl
  · simp only [hosting, show (redeal C D w).procs = w.procs from rfl]
    cases w.procs[p]? <;> rfl
  · simp only [hosting, show (redeal C D w).procs = w.procs from rfl]
    cases w.procs[p]? with
    | none => rfl
    | some q =>
      dsimp only
      split_ifs
      exacts [mm .., rfl]

/-! ## Picked keys that are uniform -/
variable (C) in
/-- The keys of K' for the pairs that hold a corrupt party, and those of K for all others. -/
def mix (K K' : Party × Party → Key) : Party × Party → Key := fun p => if p.1 ∈ C ∨ p.2 ∈ C then K' p else K p
theorem mix_uniform {β : Type} (f : (Party × Party → Key) → Prog Oracle Oracle.Ans β) :
    (sample (unif _) >>= fun K => sample (unif _) >>= fun K' => f (mix C K K')).Same (sample (unif _) >>= f) := by
  have back : Involutive fun y : (Party × Party → Key) × (Party × Party → Key) => (mix C y.1 y.2, mix C y.2 y.1) := fun y =>
    Prod.ext (funext fun p => by simp only [mix]; split_ifs <;> rfl) (funext fun p => by simp only [mix]; split_ifs <;> rfl)
  refine (Prog.Same.sample_pair _ _ fun K K' => f (mix C K K')).trans ?_
  rw [← unif_prod]
  refine (Prog.Same.sample_unif_equiv back.toPerm fun y => f y.1).trans ?_
  rw [unif_prod]
  exact (Prog.Same.sample_pair _ _ fun K _ => f K).symm.trans (.right _ fun K => .sample_const _ _)
variable (F T N C) in
/-- The run of A on the states that the dealer gives, up to the verdict under the rule r. -/
def run (r : Rule E) (A : Resets.Adversary E) (κ : Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key) : Prog Oracle Oracle.Ans Prop :=
  (A (κ.table, fun i => if i ∈ C then some (dealtFrom F T N κ a K i) else none)).serve (Resets.Control.host F C)
    (⟨κ.table, dealtFrom F T N κ a K, []⟩, ()) >>= fun u => goal C r κ u.1 u.2.1
theorem plain_world (κ a K K') : changed F T N C { nothing with keys := K' } κ (world E T N (Tamper.Control.dealt F T N κ a K)) =
    redeal C (changed F T N C { nothing with keys := K' } κ (world E T N (Tamper.Control.dealt F T N κ a K))).dealt
      ⟨κ.table, dealtFrom F T N κ a (mix C K K'), []⟩ := by
  have t : nothing.table κ.table = κ.table := congrArg (·.table) (Adaptive.After.Control.moved_nothing κ)
  refine congrArg₂ (fun t s => (⟨t, s, []⟩ : World E)) t (funext fun i => ?_)
  split_ifs with c
  · rfl
  erw [t]
  refine congrArg₂ (fun x k => (⟨⟨_, _, _, _, _, x, k⟩, _, _⟩ : State E)) (add_zero _) (funext fun j => ?_)
  by_cases u : j ∈ C <;> rcases le_total i j with h | h <;> simp [mix, Tamper.Control.dealt, Dealt.state, h, c, u]
theorem plain_shown (κ a K K') : (fun i => ((shown E T N C (Tamper.Control.dealt F T N κ a K)).2 i).map fun s =>
      dealt F T N κ.table s.secrets.share (fun j => K' (min i j, max i j)) i) =
    fun i => if i ∈ C then some (dealtFrom F T N κ a (mix C K K') i) else none := funext fun i => by
  by_cases c : i ∈ C
  · refine (congrArg (Option.map _) (if_pos c)).trans (Eq.trans (congrArg (fun k => some (dealt F T N κ.table _ k i)) (funext fun j => ?_))
      (if_pos c).symm)
    rcases le_total i j with h | h <;> simp [mix, h, c]
  · exact (congrArg (Option.map _) (if_neg c)).trans (if_neg c).symm
theorem plain_eq (r : Rule E) (blind : ∀ κ w D, r κ (redeal C D w) = r κ w) (A : Resets.Adversary E) :
    forge dealer F T N C r (plain F T N A) = (Env.random Oracle.dist).Pr (keyGen >>= fun κ => (Short κ ∧ ·) <$>
      (sample (unif _) >>= fun a => sample (unif _) >>= run F T N C r A κ a)) := by
  rw [forge_eq, opening_eq]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind, mb]
  refine Prog.Same.pr (.right _ fun κ => .right _ fun a => .trans (.right _ fun K => ?_)
    (mix_uniform (C := C) fun K => (Short κ ∧ ·) <$> run F T N C r A κ a K)) _
  simp only [plain, serve_seq, serve_sample, serve_around, bm, LawfulMonad.bind_assoc]
  refine .right _ fun K' => Prog.Same.trans (Prog.Same.sample_pure _ _) (Prog.Same.of_eq ?_)
  have step (k : Keys) (e : k = κ) (t : Table) (e' : t = κ.table) (w : World E) (D) (e'' : w = redeal C D ⟨κ.table, dealtFrom F T N κ a (mix C K K'), []⟩) :
      ((A (t, fun i => ((shown E T N C (Tamper.Control.dealt F T N κ a K)).2 i).map fun s =>
        dealt F T N t s.secrets.share (fun j => K' (min i j, max i j)) i)).serve (Resets.Control.host F C) (w, ()) >>= fun u =>
          (True ∧ Short k ∧ ·) <$> goal C r k u.1 u.2.1) = (Short κ ∧ ·) <$> run F T N C r A κ a (mix C K K') := by
    subst e e' e''
    rw [plain_shown, ← serve_abs (fun s : World E × Unit => (redeal C D s.1, s.2)) (host_redeal D) _ (_, ()), bm, run, mb]
    refine bind_congr fun u => ?_
    simp only [goal, blind, true_and]
    rfl
  exact step _ (Adaptive.After.Control.moved_nothing κ) _ (congrArg (·.table) (Adaptive.After.Control.moved_nothing κ)) _ _ (plain_world κ a K K')
theorem old_eq (k : Count) (A : Resets.Adversary E) : Resets.forge F T N C k A = (Env.random Oracle.dist).Pr (keyGen >>= fun κ =>
    sample (unif _) >>= fun a => sample (unif _) >>= run F T N C (fun _ w => w.Signed F C k) A κ a) := by
  rw [← keyed_eq, KeySeed.Keyed.chance]
  refine congrArg _ ((LawfulMonad.bind_assoc ..).trans ((congrArg (· >>= _) (via_self _)).trans (bind_congr fun κ =>
    (keyed_run C F T N A κ k _).trans (bind_congr fun a => bind_congr fun K => bind_congr fun u => (mm ..).trans ?_))))
  exact congrArg (· <$> _) (funext fun _ => propext decide_eq_true_iff)
theorem covers : Covers := fun E F T N C A => by
  intro new Near
  have near (r : Rule E) (blind : ∀ κ w D, r κ (redeal C D w) = r κ w) : Near (new r) ((Env.random Oracle.dist).Pr (keyGen >>= fun κ =>
      sample (unif _) >>= fun a => sample (unif _) >>= run F T N C r A κ a)) := by
    simp only [Near, new, plain_eq r blind]; exact short_near _
  refine ⟨old_eq .opened A ▸ near _ fun _ _ _ => rfl, old_eq .answered A ▸ near _ fun _ _ _ => rfl, ?_, fun one => ?_,
    fun q M b y => ?_⟩
  · refine Eq.mpr (congrArg (Near _) ?_) (near _ fun _ _ _ => rfl)
    rw [KeySeed.Keyed.chance]
    exact congrArg _ ((LawfulMonad.bind_assoc ..).trans ((congrArg (· >>= _) (via_self _)).trans (bind_congr fun κ =>
      (clear_run C F T N A κ _).trans (keyed_run C F T N A κ _ _))))
  · refine Eq.mpr (congrArg (Near _) ?_) (near _ fun _ _ _ => rfl)
    refine (old_eq ..).trans (congrArg _ (bind_congr fun κ => bind_congr fun a => bind_congr fun K =>
      Release.bind_leaves (run_passing C F T N A κ a K .released _) fun u h => congrArg (· <$> _) (funext fun ok => ?_)))
    refine congrArg (ok ∧ ¬ · ∧ _) (propext ?_)
    refine exists₂_congr fun q y => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ =>
      exists_congr fun p => and_congr_right fun mp => and_congr_right fun _ => exists_congr fun r => and_congr_right fun _ =>
      exists_congr fun e => and_congr_right fun me => and_congr_right fun _ => and_congr_right fun _ => ?_
    iterate 7 refine exists_congr fun _ => ?_
    refine and_congr_right fun told => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
    have now := (h.2 p mp).2 e me
    rw [told] at now
    have sum := Release.phase_sum (state := dealtFrom F T N κ a K) (c := a) (ok := κ.ok) one now.1 fun j _ => ⟨rfl, rfl⟩
    unfold Release.Opens Release.plaintext Tamper.Release.Opens
    rw [h.1, sum, sum]
  · have few (K : Party × Party → Key) := few_around (S := dealer) () { nothing with keys := K } (fun t => A (t, fun i => (y.2 i).map
      fun s => dealt F T N t s.secrets.share (fun j => K (min i j, max i j)) i)) (fun t => b _) y.1
    exact ⟨fun K _ => (few K).1, fun K _ => (few K).2⟩
theorem claims : Claims := ⟨covers, served, won, copies, counts⟩
end Graupel.Resets.After.Control
