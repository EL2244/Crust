import Aggregate.Descent.Statement.Players
import Aggregate.Descent.Proof.Descent
import Aggregate.Proof.Games
import Common.Tools.Law
/-! The class of classical players. -/
noncomputable section
namespace Aggregate.Descent.Proof
open Classical Common
open scoped ENNReal
variable {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {α β : Type}

/-- The player's copy of the record is the challenger's record. -/
theorem copy (p : Prog F.List' (fun _ => F.Salt) α) (L : List (F.List' × F.Salt)) :
    ((p.serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> call l) L).serve
      (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) L : Closed _) =
    (p.serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) L).bind
      fun r => .ret ((r.1, r.2), r.2) := by
  induction p generalizing L with
  | ret a => rfl
  | draw μ k ih => simp only [serve_draw, draw_bind, ih]
  | ask l k ih =>
    simp only [map_eq, sample_bind, call_bind] at ih
    simp only [serve_ask, map_eq, call_bind, ask_bind, ret_bind, sample_bind, draw_bind, ih]
theorem challenge_then (Z : F.Player α) (f : F.Held → α → β) :
    challenge (thenApply Z f) = (fun r => (r.1, f r.1 r.2)) <$> challenge Z := by
  have := fun z K T s => copy (Z.plays z K T s) []
  simp only [map_eq, sample_bind, call_bind] at this
  simp only [challenge, thenApply, bind_eq, map_eq, pure_eq, bind_assoc', ret_bind, sample_bind, draw_bind, serve_bind,
    serve_ret, call_bind, this]
theorem pr_law (p : Closed α) (E : α → Prop) : pr (Env.closed.law p) E = (wp p fun a => ind (E a)).toReal := by
  have := chance_eq (E <$> p)
  rw [map_eq, wp_bind] at this
  refine Eq.trans ?_ this
  rw [← map_eq, chance, Env.Pr, Env.law_map, ← mean_ind_true, mean_map, mean_ind, pr]

variable {S : Shape} {Named Size : Type} (run : F.Held → Named → S.Run)
theorem stepsDown : StepsDown run := fun j E => by
  simp only [law, lawExt, down, challenge_then, Env.law_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => ?_)
  by_cases h : S.level r.2.1.2.2 = j + 1 <;> simp only [Function.comp, out, step, h, if_true, if_false]
theorem idles : Idles (Size := Size) run := fun size h (Z : F.Player (Move S Named)) => by
  show lawExt run (thenApply Z _) = (law run Z).map _
  simp only [law, lawExt, challenge_then, Env.law_map, PMF.map_comp]
  rfl
theorem enters : Enters run := fun read lose Z J hl => by
  rw [law, pr_map, challenge_then, Env.law_map, pr_map, pr_law, wins_eq]
  simp only [atEnd, challenge, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
  congr 2; funext a; congr 1; funext z; congr 2; funext s; congr 2; funext r
  cases h : r.1 with
  | none => exact (ind_false (by simp)).trans (ind_false fun w => hl w.1).symm
  | some y => simp

theorem salts_le (X : Finset F.Salt) (p : Prog F.List' (fun _ => F.Salt) α) (q : ℕ) (L : List (F.List' × F.Salt))
    (hp : p.Calls (fun _ => true) q) :
    wp (p.serve (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) L)
      (fun r => ind (∃ x ∈ r.2, x.2 ∈ X)) ≤ ind (∃ x ∈ L, x.2 ∈ X) + q * (X.card / Fintype.card F.Salt) := by
  induction p generalizing q L with
  | ret a => exact le_self_add
  | draw μ k ih => exact mean_le μ fun b _ => ih b q L (hp b)
  | ask l k ih =>
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hp.1; simp at this; omega⟩
    have h1 := mean_unif_set (X : Set F.Salt) X.card (by simp)
    calc _ ≤ mean (unif F.Salt) fun s => Common.ind (s ∈ (X : Set F.Salt)) + (ind (∃ x ∈ L, x.2 ∈ X) +
          q * (X.card / Fintype.card F.Salt)) := by
          refine mean_mono (unif F.Salt) fun s _ => (ih s q _ (hp.2 s)).trans ?_
          rw [← add_assoc]
          exact add_le_add_left ((Common.ind_mono (by simp)).trans (ind_or_le _ _)) _
      _ ≤ _ := by
          rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, ← add_assoc _ (_ * _), add_comm]
          gcongr
theorem printed : Printed run := fun salt X Z q J ht hq => by
  rw [law, pr_map, pr_law]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  simp only [ENNReal.ofReal_natCast, challenge, bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
  refine (wp_mono _ fun a => mean_le D.world fun z _ => mean_le (unif F.Salt) fun s _ => ?_).trans (wp_const _ _).le
  refine le_trans (wp_mono _ fun r => ind_mono fun h => ?_) ((salts_le X _ q [] (hq _ _ _ _)).trans (by simp [ind]))
  obtain ⟨l, hl⟩ := ht _ _ _ h.1.2.1
  exact ⟨_, hl, h.2⟩
end Aggregate.Descent.Proof
