import Ml87.Glaze.Centred.Game.Proof.Honest.Runs
import Ml87.Glaze.Centred.Game.Statement.Controls
import Common.Threshold.Proof.Serve
-- A copy of `Glaze.Centred.Game.Witness.Forged` at the constants of ML-DSA-87.
/-! # Glaze: the controls that forge -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
variable {Γ : Setting} {α β : Type} {J : Job Γ}

theorem event_ge {Rel : α → β → Prop} {p q} (c : Cpl Rel p q) {E : α → Prop} {E' : β → Prop} (h : ∀ a b, Rel a b → E' b → E a) :
    mean q (fun b => ind (E' b)) ≤ mean p fun a => ind (E a) := by
  have := c (fun a => ind ¬ E a) (fun b => ind ¬ E' b) (fun _ => ind_le_one _) fun a b r => ind_mono (mt (h a b r))
  rw [one_mul, add_zero] at this
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top q fun b => ¬ E' b)).1 ?_
  rw [mean_ind_add_not, ← mean_ind_add_not p E]
  gcongr
/-- The result is a valid signature. -/
def Signed (H : Bytes → Out) (J : Job Γ) (x : Public × Option Sig) : Prop := ∃ s ∈ x.2, accAt H x.1.pk J.M s
section Generic
variable {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} (g : (x : O) → RO x) (H : Bytes → Out) (M : Model 𝒮)
  (verify : ∀ pub key m s, fixed g (𝒮.verify pub key m s) = .pure (accAt H key m s))
include verify
theorem returns_eq (C) (A : Adversary 𝒮 (Option Sig)) : fixed g (M.game C (returns J.M fun ok _ => ok ∧ True) A) True =
    mean (fixed g (M.play C A)) fun r => ind (Signed H J (r.2.log.pub.1, r.1)) := by
  rw [Model.game, fixed_bind, ← mean_ind_true, mean_bind]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | s, c⟩ <;> simp [returns, Signed, fixed_map, verify]
/-- A valid signature with no approval is a forgery. -/
theorem le_forged (C) (A : Adversary 𝒮 (Option Sig)) (card : ∀ pub i, 𝒮.card pub i = i)
    (given : ∀ pub, 𝒮.given pub (holding pub.1)) (static : ¬ M.mobile) (bears : ∀ k, M.tolerates (holding k).com C) {q}
    (c : Cpl (fun r x => x = (r.2.log.pub.1, r.1) ∧ r.2.log.Corrupt = (· ∈ C) ∧ ∀ i run t, ¬ r.2.log.Started i run t)
      (fixed g (M.play C A)) q) :
    mean q (fun x => ind (Signed H J x)) ≤ fixed g (M.game C (M.unapproved 0) (forging J.M A)) True := by
  have play : fixed g (M.play C (forging J.M A)) = (fixed g (M.play C A)).map fun r =>
      (⟨holding r.2.log.pub.1, J.M, r.1.getD ⟨[], 0, fun _ => false⟩⟩, r.2) := by
    simp only [Model.play, fixed_bind, PMF.map_bind]
    refine congrArg _ (funext fun ⟨pub, st, sh⟩ => ?_)
    simp only [forging, serve_map, fixed_map]
    refine Witness.bind_congr_support _ _ _ fun r hr => ?_
    rw [fixed_serve] at hr
    have e : r.2.log.pub = pub := lawWith_inv (h := game g M) (Inv := fun c => c.log.pub = pub)
      (fun x c e r m => (game_pub g M x c r m).trans e) _ rfl _ hr
    simp only [Function.comp, e]
  rw [Model.game, fixed_bind, ← mean_ind_true, mean_bind, play, mean_map]
  have win (f : Forgery (types Γ)) (c : Config 𝒮) : fixed g (M.unapproved 0 f c) = .pure ((accAt H f.origin.key f.msg f.sig ∧
      M.Protects c.log (strictAt 0) f.origin) ∧ M.New c.log c.log.Approved false 0 f) :=
    (reads_fixed g).bind ((reads_fixed g).bind (verify ..) rfl) rfl
  simp only [win, mean_pure]
  refine event_ge c ?_
  rintro ⟨_, w⟩ _ ⟨rfl, bad, quiet⟩ ⟨s, rfl, ok⟩
  refine ⟨⟨ok, .inl (given _), fun h r => ?_⟩, fun h _ ⟨_, _, _, _, _, _, _, st⟩ => quiet _ _ _ st⟩
  cases r with
  | first =>
    unfold Model.Fit
    convert bears w.log.pub.1
    ext i
    simp [Model.Honest, Log.Party, card, static, holding, show w.log.Corrupt = _ from bad]
  | next _ a => obtain ⟨_, _, _, _, _, _, st⟩ := a; exact (quiet _ _ _ st).elim
end Generic
theorem verdict (g : Table Γ) (k m s) : fixed g (accepts (world Γ).hash 75 k m s) = .pure (accAt g.H k m s) :=
  (reads_fixed g).accepts (H := g.H) (hash := (world Γ).hash) (fun _ => rfl) k m s
theorem signs_le (g : Table Γ) (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) {Qa Qs} (fits : J.Fits Qa Qs) (C) :
    fixed g ((model Γ Qa Qs).game C (returns J.M fun ok _ => ok ∧ True) J.network) True ≤ mean (fixed g J.plain) fun x => ind (Signed g.H J x) := by
  rw [returns_eq g g.H _ fun _ => verdict g]
  exact (play_plain g row sized fits _ rfl C _ (fun x => ind (Signed g.H J x)) (fun _ => ind_le_one _) fun _ _ e => by rw [e.1]).trans (by rw [one_mul, add_zero])
theorem adv_le (p q : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) (h : ∀ g, fixed g p True ≤ fixed g q True) :
    (world Γ).env.Pr p ≤ (world Γ).env.Pr q :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((congrArg (fun l : PMF Prop => l True) (Env.law_random _ p)).trans_le
    ((lazy_le_lazy _ p q _ h).trans_eq (congrArg (fun l : PMF Prop => l True) (Env.law_random _ q)).symm))

theorem thresholdForges : ThresholdForges := fun _ _ _ C J row sized fits => adv_le _ _ fun g => (signs_le g row sized fits C).trans <|
  le_forged g (Table.H g) _ (fun _ => verdict g) _ _ (fun _ _ => rfl) (fun _ => rfl) id (fun _ => le_rfl) <|
    (play_plain g row sized fits _ rfl J.S).imp fun _ _ e => ⟨e.1, e.2.1, fun _ _ _ ⟨_, _, m⟩ => let h := e.2.2 _ _ _ _ _ m; h.2.1 h.1⟩

/-- A value that is drawn again within its class has the first distribution. -/
theorem bind_given_class (p : PMF α) {r : α → α → Prop} (e : Equivalence r) : (p.bind fun a => given p (r a)) = p := PMF.ext fun x => by
  by_cases z : p x = 0
  · rw [z, PMF.bind_apply, ENNReal.tsum_eq_zero]
    exact fun a => mul_eq_zero_of_right _ (by_contra fun c => support_given_subset c z)
  have n : p.toOuterMeasure {a | r x a} ≠ 0 := event_ne_zero_iff.2 ⟨x, e.refl x, z⟩
  have one (a) : p a * given p (r a) x = {a | r x a}.indicator p a * (p x * (p.toOuterMeasure {a | r x a})⁻¹) := by
    by_cases c : r x a
    · rw [show r a = r x from funext fun b => propext ⟨e.trans c, e.trans (e.symm c)⟩, given_apply n, if_pos (e.refl x),
        Set.indicator_of_mem (show a ∈ {a | r x a} from c)]
    · rw [Set.indicator_of_notMem (show a ∉ {a | r x a} from c), zero_mul]
      by_cases y : p a = 0
      · rw [y, zero_mul]
      · rw [given_apply (event_ne_zero_iff.2 ⟨a, e.refl a, y⟩), if_neg fun d => c (e.symm d), zero_mul, mul_zero]
  rw [PMF.bind_apply, tsum_congr one, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, mul_left_comm,
    ENNReal.mul_inv_cancel n (event_ne_top _ _), mul_one]
/-- Calls of the oracles leave the game as it is. -/
theorem fixed_oracles (g : Table Γ) (M : Model (scheme Γ)) (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) (c : Config (scheme Γ)) :
    fixed g ((p.via fun y => (call (Q := Move (scheme Γ)) (.oracle y) : Prog _ Move.Reply (Hashes Γ y))).serve M.answer c) = (fixed g p).map (·, c) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, c) a).symm
  | draw l k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih => exact ih _
/-- What `T` parties hold fixes the key. -/
theorem secret_eq (row : Γ.ρ ∈ rows) {S : Finset (Party Γ.ρ)} (hS : #S = Γ.ρ.T) {d d' : Deal Γ.ρ} (h : ∀ i ∈ S, d.heldBy i = d'.heldBy i) :
    d.secret = d'.secret := by
  have t := (rows_share _ row).1.1
  obtain ⟨i, hi⟩ := card_pos.1 (hS ▸ t)
  refine congrArg₂ _ (sum_congr rfl fun U _ => ?_) (by simpa [Deal.heldBy] using congrArg (·.estimate ∅) (h i hi))
  obtain ⟨j, hj, out⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := S) (by rw [U.2]; omega)
  simpa [Deal.heldBy, out] using congrArg (·.piece U) (h j hj)
theorem thresholdAlone : ThresholdAlone := fun Γ _ _ C J S row sized fits hS => adv_le _ _ fun g => (signs_le g row sized fits C).trans <| by
  refine le_forged g (Table.H g) _ (fun _ => verdict g) _ _ (fun _ _ => rfl) (fun _ => rfl) id (fun _ => hS.le) ?_
  let r (d d' : Deal Γ.ρ) : Prop := ∀ i ∈ S, d.heldBy i = d'.heldBy i
  have e : Equivalence r := ⟨fun _ _ _ => rfl, fun a i m => (a i m).symm, fun a b i m => (a i m).trans (b i m)⟩
  have plain : fixed g J.plain = (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d =>
      (fixed g (J.blocks (a, image a.2 d.secret) d)).map ((a, image a.2 d.secret), ·) := by
    refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
    refine .trans (congrArg (fixed g) ?_) (fixed_map g _ _)
    rw [Job.blocks]
    erw [map_bind]
    refine bind_congr fun _ => ?_
    erw [map_bind]
    rfl
  have play (M : Model (scheme Γ)) : fixed g (M.play S (J.alone S)) = (Common.unif (Rho × Mat)).bind fun a =>
      (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (Common.unif _).bind fun K => (given (given (deal Γ.ρ) Γ.Δ.pass) (r d)).bind fun d' =>
        (fixed g (J.blocks (a, image a.2 d.secret) d')).map (·, ⟨⟨((a, image a.2 d.secret), d.estimate ∅), S.toList.map .corrupt⟩,
          dealt (a, image a.2 d.secret) d K, fun _ => none⟩) := by
    refine congrArg _ (funext fun a => congrArg _ (funext fun d => congrArg _ (funext fun K => ?_)))
    exact congrArg₂ PMF.bind (congrArg _ (funext fun d' => propext (forall₂_congr fun i m => by
      simp only [if_pos m]; exact Option.some_inj))) (funext fun _ => fixed_oracles ..)
  rw [plain, play]
  refine Cpl.draw _ fun a _ => ?_
  conv => rhs; rw [← bind_given_class (given (deal Γ.ρ) Γ.Δ.pass) e, PMF.bind_bind]
  refine Cpl.draw _ fun d hd => Cpl.draw_left _ fun K _ => Cpl.draw _ fun d' hd' => ?_
  rw [← secret_eq row hS (given_passes (test := r d) (event_ne_zero_iff.2 ⟨d, e.refl d, hd⟩) hd')]
  refine Coupled.map ((Cpl.self _).imp ?_)
  rintro _ _ ⟨rfl, -⟩
  exact ⟨rfl, funext fun i => by simp [Log.Corrupt], fun _ _ _ ⟨_, _, m⟩ => by simp at m⟩

/-! ## No check of the approval -/
def approve (M : Bytes) (s : State Γ) : State Γ := (s.1, { s.2.1 with approved := fun _ => some M }, s.2.2)
theorem control_approved (k i run) (x : In Γ) (l : Ledger Γ) : Leaves (·.2.approved = l.approved) (control k i run (.inr x) l) := by
  cases x <;> simp only [control] <;>
    repeat' first | exact rfl | split | refine leaves_bind _ _ (leaves_all _ fun _ => ?_)
theorem only_true {Q : Type} {R : Q → Type} (p : Prog Q R α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
/-- How the coordinator's acts reach the changed scheme. -/
def naming (M : Bytes) : (x : Act (scheme Γ)) → Prog (Act (lax Γ)) Act.Ans x.Ans
  | .oracle x => call (Q := Act (lax Γ)) (.oracle x)
  | .net x => call (Q := Act (lax Γ)) (.net x)
  | .round (.inl _) => pure fun _ => some .done
  | .round (.inr x) => call (Q := Act (lax Γ)) (.round (.inr (x, M)))
theorem laxForged : LaxForged := fun Γ _ _ C C' J row sized fits few => adv_le _ _ fun g => (signs_le g row sized fits C).trans <| by
  refine le_forged g (Table.H g) _ (fun _ => verdict g) _ _ (fun _ _ => rfl) (fun _ => rfl) id (fun _ => by exact ⟨few, Nat.le_sub_one_of_lt few⟩) ?_
  let h := direct (𝒮 := lax Γ) g (· ∈ C') ((lax Γ).step · 0) J.S
  have play := play_cpl g (.static fun c => c.T - 1) C' (S := J.S) (fun _ _ => rfl) (ok := fun _ x => x.isRight) (fun _ _ _ _ _ _ => trivial)
    (fun pub => (J.lead pub).run.via (naming J.M)) fun pub => .inl (only_via (only_true _) fun
      | .oracle _, _ | .net _, _ => ⟨trivial, fun _ => trivial⟩
      | .round (.inl _), _ => trivial
      | .round (.inr _), _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩)
  rw [← setup_law g J sized fits.1 (fun x => lawWith h ((J.lead x.1).run.via (naming J.M)) x.2) fun k d K ω₀ => ?_]
  · refine (play.trans (Rel₂ := fun a b => b = (a.1.1, a.2)) (Cpl.draw _ fun x _ => Coupled.map ((Cpl.self _).imp ?_))).imp ?_
    · rintro r _ ⟨rfl, -⟩; rfl
    · rintro r _ ⟨a, ⟨e, e', bad, tr⟩, rfl⟩
      exact ⟨by rw [e, e'], bad, fun _ _ _ ⟨_, _, m⟩ => by cases (tr _ _ _ _ _ m).2.2⟩
  rw [lawWith_via]
  refine round_skip (Rel₁ := fun r _ => r = (fun _ => some Said.done, dealt k d K, fun _ => none)) (Coupled.pure rfl) ?_ ?_
  · rintro _ _ _ ⟨⟩ no; cases no
  rintro _ _ _ ⟨⟩ -
  refine ((cpl_run (Rel := fun w w' : Run.Whole (scheme Γ) => w'.2 = w.2 ∧ ∀ i ∈ J.S, w'.1 i = approve J.M (w.1 i)) ?_ _ (only_later _)
    (s := (dealt k d K, fun _ => none)) (t := (fun i => approve J.M (dealt k d K i), fun _ => none)) ⟨rfl, fun _ _ => rfl⟩).trans
    (later_cpl g (· ∈ C') J k d K row sized fits.1 fits.2.1 fits.2.2.2.2 ω₀ fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩)).imp fun _ _ ⟨_, e, e'⟩ => e.1.trans e'
  rintro (y | y | _ | x) w w' ok e
  · rw [naming, lawWith_call]; exact Coupled.pure ⟨rfl, e⟩
  · rw [naming, lawWith_call]
    simp only [direct, e.1]
    exact Coupled.map ((Cpl.self _).imp fun _ _ r => r.1 ▸ ⟨trivial, rfl, e.2⟩)
  · cases ok.2
  rw [naming, lawWith_call]
  refine cpl_each₂ _ _ (fun _ (w w' : Run.Whole (scheme Γ)) => w'.2 = w.2 ∧ ∀ i ∈ J.S, w'.1 i = approve J.M (w.1 i)) (fun i w w' e => ?_) e
  unfold turnAt Run.turn
  split_ifs with hi
  · rw [e.1, e.2 i hi, show desk (𝒮 := lax Γ) g (· ∈ C') i = desk (𝒮 := scheme Γ) g (· ∈ C') i from funext fun y => by cases y <;> rfl]
    refine Coupled.map ((Cpl.self _).imp ?_)
    rintro r _ ⟨rfl, m⟩
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    by_cases i' : j = i
    · subst i'
      obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      simp only [lawWith_map, lawWith_serve', PMF.map_comp, PMF.mem_support_map_iff] at m
      obtain ⟨y, hy, rfl⟩ := m
      have : y.1.2.approved = fun _ => some J.M := lawWith_leaves (control_approved _ _ _ x _) _ y hy
      simp only [update_self, approve, Function.comp, ← this]
    · simpa only [update_of_ne i'] using e.2 j hj
  · exact Coupled.pure ⟨rfl, e⟩

end Glaze.Game.Witness
