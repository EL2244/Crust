import Gyre.Async.Proof.Keys.Stage
import Gyre.Async.Proof.Signing.ReducePure
import Gyre.Async.Quantum.Proof.Rule.Plan
open Gyre.Async.Base.CoverRun Gyre.Async.Fallback Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Gyre.Async.Ahead Common.Ahead Classical
open Gyre.Async.Base.CoverRun (nodes)
open Common (mean ind mean_mono mean_congr mean_map mean_const mean_unif_prod mean_le)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {α : Type} (E : Coupling.Env L)
  (C : Finset (Call₂ (V L)))

def Refused (x : Call₂ (V L)) (n : ℕ) : Prop := x ∉ C ∨ (acts x = true ∧ n = 0)
def fence : Coin.Prog (Call₂ (V L)) Call₂.Reply α → ℕ → Coin.Prog (Call₂ (V L)) Call₂.Reply α
  | .ret a, _ => .ret a
  | .coin m k, n => .coin m fun i => fence (k i) n
  | .ask x k, n => if Refused C x n then fence (k (blankOf x)) n
      else .ask x fun r => fence (k r) (n - (acts x).toNat)
def host (b : Bool) (x : Call₂ (V L)) (s : Wide I × State ℕ (V L) × ℕ) : x.Reply × Wide I × State ℕ (V L) × ℕ :=
  if Refused C x s.2.2 then (blankOf x, s) else
    let r := if b = true ∧ (E.c s.1.1).NoLuck s.2.1 then realH E s.1.1 x s.2.1 else maskH E s.1 x s.2.1
    (r.1, s.1, r.2, s.2.2 - (acts x).toNat)

theorem fence_plain : ∀ {P : Coin.Prog (Call₂ (V L)) Call₂.Reply α} (n), Base.Plain P → Base.Plain (fence C P n)
  | .ret _, _, _ => trivial
  | .coin .., _, h => h.elim
  | .ask x k, n, h => by
    unfold fence
    split_ifs
    · exact fence_plain _ (h _)
    · exact fun r => fence_plain _ (h r)
theorem fence_within : ∀ (P : Coin.Prog (Call₂ (V L)) Call₂.Reply α) (n), Within C (fence C P n)
  | .ret _, _ => trivial
  | .coin _ k, n => fun i => fence_within (k i) n
  | .ask x k, n => by
    unfold fence
    split_ifs with h
    · exact fence_within _ _
    · exact ⟨not_not.1 fun e => h (.inl e), fun r => fence_within _ _⟩
theorem fence_calls : ∀ (P : Coin.Prog (Call₂ (V L)) Call₂.Reply α) (n), (fence C P n).Calls acts n
  | .ret _, _ => trivial
  | .coin _ k, n => fun i => fence_calls (k i) n
  | .ask x k, n => by
    unfold fence
    split_ifs with h
    · exact fence_calls _ _
    · refine ⟨?_, fun r => fence_calls _ _⟩
      cases e : acts x
      · exact Nat.zero_le _
      · exact Nat.one_le_iff_ne_zero.2 fun e' => h (.inr ⟨e, e'⟩)
variable {E C}
theorem real_still {ω : Ω I} {x : Call₂ (V L)} (hx : oracle x = true) (σ) : (realH E ω x σ).2 = σ := by
  rcases x with (y | _ | _ | a) | _ | _
  · cases y <;> rfl
  case old.act => cases hx
  all_goals rfl
theorem hid_oracle {ω : Ω I} {x : Call₂ (V L)} (h : Hid E ω x) : oracle x = true := by
  rcases x with (y | _ | _ | a) | _ | _
  case old.act => exact (h : False).elim
  all_goals rfl
theorem not_acts {x : Call₂ (V L)} (hx : oracle x = true) : acts x = false := by
  rcases x with (y | _ | _ | a) | _ | _
  case old.act => cases hx
  all_goals rfl
theorem mask_still {z : Wide I} {x : Call₂ (V L)} (hx : oracle x = true) (σ) : (maskH E z x σ).2 = σ := by
  unfold maskH
  split_ifs
  exacts [rfl, real_still hx σ]
theorem hid_stem {ω : Ω I} (x : Call₂ (V L)) : Hid E ω (stem x) ↔ Hid E ω x := by
  rcases x with (y | _ | _ | _) | _ | _
  · cases y <;> rfl
  all_goals rfl
theorem stem_stem (x : Call₂ (V L)) : stem (stem x) = stem x := by
  rcases x with (y | _ | _ | _) | _ | _
  · cases y <;> rfl
  all_goals rfl
def pick (C : Finset (Call₂ (V L))) (x : Call₂ (V L)) : Option (Call₂ (V L)) :=
  if h : ∃ y ∈ C, stem y = stem x then some h.choose else none
theorem pair : Ahead.Pair oracle (host (I := I) E C)
    fun s x => (∃ y ∈ C, stem y = stem x) ∧ Hid E s.1.1 x ∧ (E.c s.1.1).NoLuck s.2.1 where
  keep b x s hx := by
    unfold host
    split_ifs
    · rfl
    · simp only [real_still hx, not_acts hx, Bool.toNat_false, Nat.sub_zero]
    · simp only [mask_still hx, not_acts hx, Bool.toNat_false, Nat.sub_zero]
  same x s h := by
    unfold host
    split_ifs with h1 h2 h3 h3
    · rfl
    · exact absurd h3.1 (by simp)
    · have hn : ¬ Hid E s.1.1 x := fun hh => h ⟨hid_oracle hh, ⟨x, not_not.1 fun e => h1 (.inl e), rfl⟩, hh, h2.2⟩
      simp only [maskH, if_neg hn]
    · exact absurd h3.1 (by simp)
    · rfl

theorem false_eq (z : Wide I) (g : α → State ℕ (V L) → ℝ≥0∞) (P : Coin.Prog (Call₂ (V L)) Call₂.Reply α) : ∀ σ n,
    worth (host E C false) (fun r s => g r s.2.1) P (z, σ, n) = worth (maskH E z) g (fence C P n) σ := by
  induction P with
  | ret a => exact fun _ _ => rfl
  | coin m k ih => exact fun σ n => mean_congr _ fun i _ => ih i σ n
  | ask x k ih =>
    intro σ n
    unfold fence
    by_cases h : Refused C x n
    · simp only [worth, host, if_pos h, ih]
    · simp only [worth, host, if_neg h, Bool.false_eq_true, false_and, if_false, ih]
theorem not_refused {x : Call₂ (V L)} {n : ℕ} (hx : x ∈ C) (hn : (acts x).toNat ≤ n) : ¬ Refused C x n := by
  rintro (h | ⟨h, rfl⟩)
  · exact h hx
  · simp [h] at hn
theorem fence_eq {σ' : Type} (h : (x : Call₂ (V L)) → σ' → x.Reply × σ') (g : α → σ' → ℝ≥0∞)
    (P : Coin.Prog (Call₂ (V L)) Call₂.Reply α) : ∀ σ n, (∀ v ∈ CoverRun.nodes h P σ, ∀ x ∈ v.1, x ∈ C) → P.Calls acts n →
    worth h g (fence C P n) σ = worth h g P σ := by
  induction P with
  | ret a => exact fun _ _ _ _ => rfl
  | coin m k ih =>
    exact fun σ n hv hn => mean_congr _ fun i _ => ih i σ n (fun v h' => hv v (Set.mem_iUnion.2 ⟨i, h'⟩)) (hn i)
  | ask x k ih =>
    intro σ n hv hn
    rw [fence, if_neg (not_refused (hv _ (Set.mem_insert _ _) x rfl) hn.1)]
    exact ih _ _ _ (fun v h' => hv v (Set.mem_insert_of_mem _ h')) (hn.2 _)
theorem lucky_zero (ω : Ω I) (X : α → State ℕ (V L) → Prop) (P : Coin.Prog (Call₂ (V L)) Call₂.Reply α) : ∀ σ,
    ¬ (E.c ω).NoLuck σ → worth (realH E ω) (fun f σ => ind (X f σ ∧ (E.c ω).NoLuck σ)) P σ = 0 := by
  induction P with
  | ret a => exact fun σ h => if_neg fun k => h k.2
  | coin m k ih => exact fun σ h => (mean_congr _ fun i _ => ih i σ h).trans (mean_const _ _)
  | ask x k ih => exact fun σ h => ih _ _ fun k => h ((below_reply x σ).noLuck' k)
theorem le_true (z : Wide I) (X : α → State ℕ (V L) → Prop) (P : Coin.Prog (Call₂ (V L)) Call₂.Reply α) : ∀ σ n,
    (∀ v ∈ CoverRun.nodes (realH E z.1) P σ, ∀ x ∈ v.1, x ∈ C) → P.Calls acts n →
    worth (realH E z.1) (fun f σ => ind (X f σ ∧ (E.c z.1).NoLuck σ)) P σ ≤
      worth (host E C true) (fun f s => ind (X f s.2.1 ∧ (E.c z.1).NoLuck s.2.1)) P (z, σ, n) := by
  induction P with
  | ret a => exact fun _ _ _ _ => le_rfl
  | coin m k ih =>
    exact fun σ n hv hn => mean_mono _ fun i _ => ih i σ n (fun v h' => hv v (Set.mem_iUnion.2 ⟨i, h'⟩)) (hn i)
  | ask x k ih =>
    intro σ n hv hn
    by_cases hl : (E.c z.1).NoLuck σ
    · have e : host E C true x (z, σ, n) =
          ((realH E z.1 x σ).1, z, (realH E z.1 x σ).2, n - (acts x).toNat) := by
        simp only [host, if_neg (not_refused (hv _ (Set.mem_insert _ _) x rfl) hn.1), hl, and_self, if_true]
      rw [worth, worth, e]
      exact ih _ _ _ (fun v h' => hv v (Set.mem_insert_of_mem _ h')) (hn.2 _)
    · rw [lucky_zero z.1 X _ σ hl]
      exact zero_le
theorem pay_first (b : Bool) (z : Wide I) (g : Wide I → α → State ℕ (V L) → ℝ≥0∞)
    (P : Coin.Prog (Call₂ (V L)) Call₂.Reply α) : ∀ σ n, worth (host E C b) (fun r s => g s.1 r s.2.1) P (z, σ, n) =
      worth (host E C b) (fun r s => g z r s.2.1) P (z, σ, n) := by
  induction P with
  | ret a => exact fun _ _ => rfl
  | coin m k ih => exact fun σ n => mean_congr _ fun i _ => ih i σ n
  | ask x k ih =>
    intro σ n
    by_cases h : Refused C x n
    · simp only [worth, host, if_pos h, ih]
    · simp only [worth, host, if_neg h, ih]
theorem worth_mono {Q σ' : Type} {R : Q → Type} (h : (x : Q) → σ' → R x × σ') {g g' : α → σ' → ℝ≥0∞}
    (hg : ∀ a s, g a s ≤ g' a s) (P : Coin.Prog Q R α) : ∀ s, worth h g P s ≤ worth h g' P s := by
  induction P with
  | ret a => exact hg a
  | coin m k ih => exact fun s => mean_mono _ fun i _ => ih i s
  | ask x k ih => exact fun s => ih _ _
theorem worth_le_one {Q σ' : Type} {R : Q → Type} (h : (x : Q) → σ' → R x × σ') {g : α → σ' → ℝ≥0∞}
    (hg : ∀ a s, g a s ≤ 1) (P : Coin.Prog Q R α) : ∀ s, worth h g P s ≤ 1 := by
  induction P with
  | ret a => exact hg a
  | coin m k ih => exact fun s => mean_le _ fun i _ => ih i s
  | ask x k ih => exact fun s => ih _ _

theorem worth_after {Q σ' β : Type} {R : Q → Type} (h : (x : Q) → σ' → R x × σ') (g : β → σ' → ℝ≥0∞) (f : α → β)
    (P : Coin.Prog Q R α) : ∀ s, worth h g (f <$> P) s = worth h (fun a => g (f a)) P s := by
  induction P with
  | ret a => exact fun _ => rfl
  | coin m k ih => exact fun s => mean_congr _ fun i _ => ih i s
  | ask x k ih => exact fun s => ih _ _

variable [Fintype L]
theorem masked (hN : Named L) : Masked L := by
  intro E I C a b x e X hE ha hR hr
  have key := hr _ ((unif (Wide I)).map fun z => (z, State.init, b)) (host E C) _
    (fun f s => X s.1.1 f s.2.1 ∧ (E.c s.1.1).NoLuck s.2.1) pair
    (fun s y => by rw [stem_stem, hid_stem]) fun P hP => by
      rw [mean_map]
      refine le_trans (mean_mono _ fun z _ => ?_) (hN E I C b (fence C ((·.bind (pick C)) <$> P) b) hE
        (fence_plain C b (hP.map _)) (fence_within C _ b) (fence_calls C _ b) hR.aimed hR.all)
      rw [← false_eq, worth_after]
      refine (pay_first false z (fun z r σ => ind (∃ y ∈ r, oracle y = true ∧ (∃ y' ∈ C, stem y' = stem y) ∧
        Hid E z.1 y ∧ (E.c z.1).NoLuck σ)) P _ _).trans_le (worth_mono _ (fun r s => ind_mono ?_) P _)
      exact fun ⟨y, h1, _, h2, h3, h4⟩ => ⟨h2.choose, Option.mem_bind_iff.2 ⟨y, h1, dif_pos h2⟩, h2.choose_spec.1,
        (hid_stem _).1 (by rw [h2.choose_spec.2]; exact (hid_stem y).2 h3), h4⟩
  rw [mean_map, mean_map] at key
  have e1 : (mean (unif (Wide I)) fun z => worth (host E C false)
      (fun f s => ind (X s.1.1 f s.2.1 ∧ (E.c s.1.1).NoLuck s.2.1)) a (z, State.init, b)) =
      avgW fun z : Wide I => worth (maskH E z) (fun f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ)) a .init :=
    mean_congr _ fun z _ => (pay_first false z (fun z f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ)) a _ _).trans
      ((false_eq z (fun f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ)) a _ _).trans (fence_eq _ _ a _ _ (hR.masked z) ha))
  rw [e1] at key
  refine le_trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le _ fun z _ => worth_le_one _ (fun _ _ => ind_le_one _) a _)) ?_)) key
  rw [mean_unif_prod]
  refine mean_mono _ fun ω _ => (mean_const (unif (I.S → V L)) _).symm.trans_le (mean_mono _ fun ψ _ => ?_)
  exact (le_true (ω, ψ) (X ω) a _ b (hR.real ω) ha).trans_eq
    (pay_first true (ω, ψ) (fun z f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ)) a _ _).symm
end Gyre.Async.Rule
