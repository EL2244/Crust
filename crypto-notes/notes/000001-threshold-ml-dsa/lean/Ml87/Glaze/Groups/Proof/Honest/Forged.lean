import Ml87.Glaze.Centred.Game.Witness.Forged
import Ml87.Glaze.Groups.Proof.Honest.Recovers
import Ml87.Glaze.Groups.Proof.Honest.Runs
import Ml87.Glaze.Groups.Statement.Controls
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Forged` for keys on small groups.
/-! # The joined form: the controls that forge -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
open Game.Witness (event_ge bind_given_class only_true)
variable {Γ : Setting} {α β : Type} {J : Job Γ}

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
theorem signs_le (g : Table Γ) (row : Γ.OnLines) {Qa Qs} (fits : J.Fits Qa Qs) (C) :
    fixed g ((model Γ Qa Qs).game C (returns J.M fun ok _ => ok ∧ True) J.network) True ≤ mean (fixed g J.plain) fun x => ind (Signed g.H J x) := by
  rw [returns_eq g g.H _ fun _ => verdict g]
  exact (play_plain g row fits _ rfl C _ (fun x => ind (Signed g.H J x)) (fun _ => ind_le_one _) fun _ _ e => by rw [e.1]).trans (by rw [one_mul, add_zero])
theorem adv_le (p q : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) (h : ∀ g, fixed g p True ≤ fixed g q True) :
    (world Γ).env.Pr p ≤ (world Γ).env.Pr q :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((congrArg (fun l : PMF Prop => l True) (Env.law_random _ p)).trans_le
    ((lazy_le_lazy _ p q _ h).trans_eq (congrArg (fun l : PMF Prop => l True) (Env.law_random _ q)).symm))

/-- Calls of the oracles leave the game as it is. -/
theorem fixed_oracles (g : Table Γ) (M : Model (scheme Γ)) (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) (c : Config (scheme Γ)) :
    fixed g ((p.via fun y => (call (Q := Move (scheme Γ)) (.oracle y) : Prog _ Move.Reply (Hashes Γ y))).serve M.answer c) = (fixed g p).map (·, c) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, c) a).symm
  | draw l k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih => exact ih _
theorem adv_le_add (p q : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) {e : ENNReal} (fin : e ≠ ⊤) (h : ∀ g, fixed g p True ≤ fixed g q True + e) :
    (world Γ).env.Pr p ≤ (world Γ).env.Pr q + e.toReal := by
  refine toReal_le_add (PMF.apply_ne_top _ _) fin ((congrArg (fun l : PMF Prop => l True) (Env.law_random _ p)).trans_le
    (le_of_le_of_eq ?_ (congrArg (fun l : PMF Prop => l True + e) (Env.law_random _ q)).symm))
  simpa using lazy_le_sum _ ({()} : Finset Unit) p (fun _ => q) e _ fun g => by simpa using h g
theorem thresholdAlone : ThresholdAlone := fun Γ _ _ C J S row fits hS => adv_le_add _ _ ((mean_ind ..).symm.trans_ne (mean_ind_ne_top _ fun d => ¬ Deal.Small d)) fun g => (signs_le g row fits C).trans <| by
  let r (d d' : Deal Γ.ρ) : Prop := d'.secret = d.secret ∧ ∀ i ∈ S, d.heldBy i = d'.heldBy i
  let r' (a : Rho × Mat) (d d' : Deal Γ.ρ) : Prop := d'.secret = recovered S d.heldBy (a, image a.2 d.secret) ∧ ∀ i ∈ S, d.heldBy i = d'.heldBy i
  have e : Equivalence r := ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩, fun a => ⟨a.1.symm, fun i m => (a.2 i m).symm⟩, fun a b => ⟨b.1.trans a.1, fun i m => (a.2 i m).trans (b.2 i m)⟩⟩
  have play (M : Model (scheme Γ)) : fixed g (M.play S (J.alone S)) = (Common.unif (Rho × Mat)).bind fun a =>
      (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (Common.unif _).bind fun K => (given (given (deal Γ.ρ) Γ.Δ.pass) (r' a d)).bind fun d' =>
        (fixed g (J.blocks (a, image a.2 d.secret) d' (fun _ => untested) 0)).map (·, ⟨⟨((a, image a.2 d.secret), (0 : Pair)), S.toList.map .corrupt⟩,
          dealt (a, image a.2 d.secret) d K, fun _ => none⟩) := by
    refine congrArg _ (funext fun a => congrArg _ (funext fun d => congrArg _ (funext fun K => ?_)))
    refine congrArg₂ PMF.bind (congrArg _ (funext fun d' => propext (and_congr (Eq.congr_right ?_) (forall₂_congr fun i m => by
      simp only [if_pos m]; exact Option.some_inj)))) (funext fun _ => fixed_oracles ..)
    simp only [recovered]
    rw [sum_congr rfl fun i m => by rw [if_pos m]]; rfl
  refine le_trans ?_ (add_le_add_left (le_forged g (Table.H g) _ (fun _ => verdict g) _ _ (fun _ _ => rfl) (fun _ => rfl) id (fun _ => hS.le)
    (q := (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => (given (given (deal Γ.ρ) Γ.Δ.pass) (r' a d)).bind fun d' =>
      (poolLaw g J (a, image a.2 d.secret) d' (fun _ => untested) 0).map ((a, image a.2 d.secret), ·)) ?_) _)
  · rw [fixed_plain, mean_bind, mean_bind, ← mean_ind, ← mean_add_const]
    refine mean_mono _ fun a _ => ?_
    conv => lhs; rw [← bind_given_class (given (deal Γ.ρ) Γ.Δ.pass) e, PMF.bind_bind]
    rw [mean_bind, mean_bind, ← mean_add]
    refine mean_mono _ fun d hd => ?_
    by_cases small : d.Small
    swap; · rw [ind_pos small]; exact le_add_left (mean_ind_le_one ..)
    rw [show r' a d = r d from funext fun d' => by simp only [r', r, (recovers _ row.1).1 S hS.ge d (support_given_subset hd) small a], mean_bind, mean_bind]
    refine le_add_right (mean_mono _ fun d' hd' => le_of_eq ?_)
    rw [(given_passes (test := r d) (event_ne_zero_iff.2 ⟨d, e.refl d, hd⟩) hd').1]
  rw [play]
  simp only [fixed_blocks]
  refine Cpl.draw _ fun a _ => Cpl.draw _ fun d hd => Cpl.draw_left _ fun K _ => Cpl.draw _ fun d' hd' => Coupled.map ((Cpl.self _).imp ?_)
  rintro _ _ ⟨rfl, -⟩
  exact ⟨rfl, funext fun i => by simp [Log.Corrupt], fun _ _ _ ⟨_, _, m⟩ => by simp at m⟩

/-! ## No check of the approval -/
def approve (M : Bytes) (s : State Γ) : State Γ := (s.1, { s.2.1 with approved := fun _ => some M }, s.2.2)
attribute [local irreducible] each steer rebound forMembers digest op in
theorem control_approved (k i run) (x : In Γ) (l : Ledger Γ) : Leaves (·.2.approved = l.approved) (control k i run (.inr x) l) := by
  cases x <;> simp only [control] <;>
    repeat' first | split | unfold Option.elim | dsimp only | refine leaves_map _ _ (leaves_all _ fun _ => ?_) | refine leaves_bind _ _ (leaves_all _ fun _ => ?_) | exact rfl
/-- How the coordinator's acts reach the changed scheme. -/
def naming (M : Bytes) : (x : Act (scheme Γ)) → Prog (Act (lax Γ)) Act.Ans x.Ans
  | .oracle x => call (Q := Act (lax Γ)) (.oracle x)
  | .net x => call (Q := Act (lax Γ)) (.net x)
  | .round (.inl _) => pure fun _ => some .done
  | .round (.inr x) => call (Q := Act (lax Γ)) (.round (.inr (x, M)))
theorem laxForged : LaxForged := fun Γ _ _ C C' J row fits few => adv_le _ _ fun g => (signs_le g row fits C).trans <| by
  refine le_forged g (Table.H g) _ (fun _ => verdict g) _ _ (fun _ _ => rfl) (fun _ => rfl) id (fun _ => by exact ⟨few, Nat.le_sub_one_of_lt few⟩) ?_
  let h := direct (𝒮 := lax Γ) g (· ∈ C') ((lax Γ).step · 0) J.S
  have play := play_cpl g (.static fun c => c.T - 1) C' (S := J.S) (code := ((lax Γ).step · 0)) (fun _ => (ite_self _).symm) (ok := fun _ x => x.isRight) (fun _ _ _ _ _ _ => trivial)
    (fun pub => (J.lead pub).run.via (naming J.M)) fun pub => .inl (only_via (only_true _) fun
      | .oracle _, _ | .net _, _ => ⟨trivial, fun _ => trivial⟩
      | .round (.inl _), _ => trivial
      | .round (.inr _), _ => ⟨⟨rfl, rfl⟩, fun _ => trivial⟩)
  rw [← setup_law _ _ (fun x => lawWith h ((J.lead x.1).run.via (naming J.M)) x.2) fun k d K hdl => ?_]
  · refine (play.trans (Rel₂ := fun a b => b = (a.1.1, a.2)) (Cpl.draw _ fun x _ => Coupled.map ((Cpl.self _).imp ?_))).imp ?_
    · rintro r _ ⟨rfl, -⟩; rfl
    · rintro r _ ⟨a, ⟨e, e', bad, tr⟩, rfl⟩
      exact ⟨by rw [e, e'], bad, fun _ _ _ ⟨_, _, m⟩ => by cases (tr _ _ _ _ _ m).2.2⟩
  rw [lawWith_via]
  refine round_skip (Rel₁ := fun r _ => r = (fun _ => some Said.done, dealt k d K, fun _ => none)) (Coupled.pure rfl) ?_ ?_
  · rintro _ _ _ ⟨⟩ no; cases no
  rintro _ _ _ ⟨⟩ -
  refine ((cpl_run (Rel := fun w w' : Whole (scheme Γ) => w'.2 = w.2 ∧ ∀ i ∈ J.S, w'.1 i = approve J.M (w.1 i)) ?_ _ (only_later _)
    (s := (dealt k d K, fun _ => none)) (t := (fun i => approve J.M (dealt k d K i), fun _ => none)) ⟨rfl, fun _ _ => rfl⟩).trans
    (afterStart_tail row fits.1 _ 0 ▸ later_cpl (g := g) (bad := (· ∈ C')) (K := K) row fits starts_own (ends_plain row hdl fits.1) fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩)).imp fun _ _ ⟨_, e, e'⟩ => e.1.trans e'
  rintro (y | y | _ | x) w w' ok e
  · rw [naming, lawWith_call]; exact Coupled.pure ⟨rfl, e⟩
  · rw [naming, lawWith_call]
    simp only [direct, e.1]
    exact Coupled.map ((Cpl.self _).imp fun _ _ r => r.1 ▸ ⟨trivial, rfl, e.2⟩)
  · cases ok.2
  rw [naming, lawWith_call]
  refine cpl_each₂ _ _ (fun _ (w w' : Whole (scheme Γ)) => w'.2 = w.2 ∧ ∀ i ∈ J.S, w'.1 i = approve J.M (w.1 i)) (fun i w w' e => ?_) e
  unfold turnAt turn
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

end Glaze.Game.Joined.Run
