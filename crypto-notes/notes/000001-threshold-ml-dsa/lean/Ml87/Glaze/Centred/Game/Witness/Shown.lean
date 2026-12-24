import Ml87.Glaze.Centred.Game.Statement.Controls
import Ml87.Glaze.Common.Threshold.Proof.AverageFrom
import Common.Threshold.Proof.Serve
import Ml87.Glaze.Centred.Game.Proof.Honest.Shares
-- A copy of `Glaze.Centred.Game.Witness.Shown` at the constants of ML-DSA-87.
/-! # Glaze: the controls that show a key or a share -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

instance countableAnswers (z : Bytes ⊕ Ora Γ) : Countable (Hashes Γ z) := by rcases z with _ | z; infer_instance; cases z <;> infer_instance
/-- What is certain at each fixed table is certain under random oracles. -/
theorem certain (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) Prop) (h : ∀ t, ∀ a ∈ (fixed t p).support, a) : (world Γ).env.Pr p = 1 := by
  let : ∀ z, MeasurableSpace (Hashes Γ z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (Hashes Γ z) := fun _ => ⟨fun _ => trivial⟩
  refine (congrArg (fun l : PMF Prop => (l True).toReal) (Env.law_random _ p)).trans ?_
  simp [lazy_eq_lintegral, fun t => fixed_true_of_support t (h t)]
/-- Calls that have fixed answers and keep the state of the host. -/
theorem fixed_serve_each {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} (t : (x : Q') → R' x) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (z : σ) {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α) (e : ∀ l, fixed t ((f l).serve h z) = .pure (v l, z)) :
    fixed t ((each n f).serve h z) = .pure (v, z) := by
  induction n with
  | zero => exact congrArg (fun w => PMF.pure (w, z)) (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each_succ, serve_seq, fixed_bind, e, PMF.pure_bind, ih _ (fun l => v l.succ) fun l => e l.succ]
    exact congrArg (fun w => PMF.pure (w, z)) (Fin.cons_self_tail v)

/-- At a fixed table the masks of a party have one value. -/
theorem masks_fixed (t : (x : Bytes ⊕ Ora Γ) → Hashes Γ x) (key : Party Γ.ρ → B32) (n : ℕ) (S : Finset (Party Γ.ρ)) (i : Party Γ.ρ) :
    ∃ m, ∀ bad z, fixed t ((masks (fun l => ora (.mask (key l) 0 n)) S i).serve ((careless Γ).link bad i) z) = .pure (m, z) := by
  let v (l : Party Γ.ρ) : Response := if l ∈ S.erase i then t (.inr (.mask (key l) 0 n)) else 0
  refine ⟨∑ l ∈ S.erase i, if i < l then v l else -v l, fun bad z => ?_⟩
  rw [masks, serve_seq, fixed_bind, forMembers, fixed_serve_each t _ z _ v fun l => by unfold v; split_ifs <;> rfl, PMF.pure_bind]
  rfl
/-- The model of the control. -/
abbrev static (Γ : Setting) : Model (careless Γ) := .static fun c => c.T - 1
/-- A careless response at a fixed table: nonce and masks do not depend on the challenge, and the state of the party stays. -/
theorem respond_fixed (t : (x : Bytes ⊕ Ora Γ) → Hashes Γ x) (i : Party Γ.ρ) (id S n) (s : (careless Γ).State) :
    ∃ m, ∀ c (g : Config (careless Γ)), ¬ g.log.Corrupt i → g.state i = s →
      ∀ r ∈ (fixed t ((static Γ).answer (.step i 0 (.inr (.inr (id, S, n, c)))) g)).support,
        r.1 = some (.response (m + timesShare (Γ := Γ) c (s.2.2.key.share S i)), []) ∧ r.2.state i = s := by
  obtain ⟨m, hm⟩ := masks_fixed t s.2.2.pair n S i
  refine ⟨modq ((s.2.2.drawn (id, n)).elim 0 (·.2.1)) + m, fun c g hi e r hr => ?_⟩
  rw [Model.answer, if_pos ⟨hi, trivial, by simp⟩, e] at hr
  simp only [operate, fixed_bind, serve_map, serve_seq, fixed_map, hm, PMF.pure_bind, Pg.serve_pure, fixed_ret, PMF.pure_map,
    PMF.bind_const] at hr
  rw [(PMF.mem_support_pure_iff ..).1 hr, add_right_comm]
  exact ⟨rfl, by simp⟩
/-- No move corrupts an honest party. -/
theorem stays_honest (i : Party Γ.ρ) (x : Move (careless Γ)) (g : Config (careless Γ)) (hi : ¬ g.log.Corrupt i) :
    Leaves (fun r => ¬ r.2.log.Corrupt i) ((static Γ).answer x g) := by
  cases x with
  | oracle x => exact fun _ => hi
  | corrupt j => rw [Model.answer, if_neg fun h => h.1]; exact hi
  | ideal j x =>
    rw [Model.answer]; split_ifs
    exacts [leaves_map _ _ (leaves_all _ fun _ => hi), hi]
  | step j run x =>
    rw [Model.answer]; split_ifs
    · exact leaves_bind _ _ (leaves_all _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => by simpa [Leaves, Log.Corrupt, Log.add] using hi))
    · exact hi

/-- Two responses on one nonce show the share. -/
theorem twiceShows : TwiceShows := by
  intro Γ α A C i id S n c hi
  refine certain _ fun t a ha => ?_
  simp only [Model.game, Model.play, twice, serve_seq, serve_call, serve_pure, bind_assoc, pure_bind, bind_map_left,
    mem_support_fixed_bind] at ha
  obtain ⟨_, -, _, -, _, -, r, hr, r₁, hr₁, r₂, hr₂, ha⟩ := ha
  have h0 := leaves_support t _ (leaves_serve _ (fun g : Config (careless Γ) => ¬ g.log.Corrupt i) (stays_honest i) _ _
    (by exact fun h => hi (by simpa [Log.Corrupt] using h))) r hr
  obtain ⟨m, hm⟩ := respond_fixed t i id S n (r.2.state i)
  obtain ⟨f₁, e₁⟩ := hm c r.2 h0 rfl r₁ hr₁
  obtain ⟨f₂, e₂⟩ := hm 0 r₁.2 (leaves_support t _ (stays_honest i _ _ h0) r₁ hr₁) e₁ r₂ hr₂
  rw [(PMF.mem_support_pure_iff ..).1 ha, f₁, f₂, e₂]
  simp [timesShare, zero_scale]
/-- The shares of `T` corrupt parties give the key. -/
theorem thresholdRecovers : ThresholdRecovers := by
  intro Γ Qa Qs S h hS
  refine certain _ fun t => leaves_support t _ fun a d K => ⟨d, fun _ => rfl, rfl, ?_⟩
  refine Eq.trans (congrArg (· - _) ((sum_congr rfl fun i hi => ?_).trans (sum_share h d hS.ge))) (smul_sub ..).symm
  simp [hi, dealt]

end Glaze.Game.Witness
