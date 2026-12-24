import Gyre.Async.Proof.Keys.ReduceRest
import Gyre.Async.Quantum.Proof.Rule.CoreMap
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Classical
open Common (mean ind mean_congr mean_le mean_sum)
open scoped ENNReal

section Runs
variable {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ)
theorem worth_eval (g : α → σ → ℝ≥0∞) (d : α) : ∀ (p : Coin.Prog Q R α) (s : σ), Base.Plain p →
    worth h g p s = g (evalQ h d p s).1 (evalQ h d p s).2
  | .ret _, _, _ => rfl
  | .coin .., _, hp => hp.elim
  | .ask _ k, _, hp => worth_eval g d (k _) _ (hp _)
theorem worth_map (g : β → σ → ℝ≥0∞) (f : α → β) (p : Coin.Prog Q R α) :
    ∀ s, worth h g (f <$> p) s = worth h (fun a => g (f a)) p s := by
  induction p with
  | ret a => exact fun _ => rfl
  | coin n k ih => exact fun s => mean_congr _ fun i _ => ih i s
  | ask x k ih => exact fun s => ih _ _
theorem calls_map {c : Q → Bool} (f : α → β) (p : Coin.Prog Q R α) : ∀ n, p.Calls c n → (f <$> p).Calls c n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | coin n k ih => exact fun m hm i => ih i m (hm i)
  | ask x k ih => exact fun m hm => ⟨hm.1, fun r => ih r _ (hm.2 r)⟩
theorem calls_mono {c : Q → Bool} (p : Coin.Prog Q R α) : ∀ n m, n ≤ m → p.Calls c n → p.Calls c m := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | coin n k ih => exact fun n m e hm i => ih i n m e (hm i)
  | ask x k ih => exact fun n m e hm => ⟨hm.1.trans e, fun r => ih r _ _ (Nat.sub_le_sub_right e _) (hm.2 r)⟩
end Runs

variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Coupling.Env L} {α β : Type}
variable {t : Call₂ (V L) → Prop} {ψ : Place (V L) → V L} {C : Finset (Call₂ (V L))}
theorem within_map (f : α → β) (p : Coin.Prog (Call₂ (V L)) Call₂.Reply α) (h : Within C p) : Within C (f <$> p) := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem within_mask (p : Coin.Prog (Call₂ (V L)) Call₂.Reply α) (h : Within C p) : Within C (mask t ψ p) := by
  induction p with
  | ret a => trivial
  | coin n k ih => exact fun i => ih i (h i)
  | ask x k ih =>
    rw [mask_ask]
    split_ifs
    · exact ih _ (h.2 _)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_mask {c : Call₂ (V L) → Bool} (p : Coin.Prog (Call₂ (V L)) Call₂.Reply α) :
    ∀ n, p.Calls c n → (mask t ψ p).Calls c n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | coin n k ih => exact fun m hm i => ih i m (hm i)
  | ask x k ih =>
    intro m hm
    rw [mask_ask]
    split_ifs
    · exact calls_mono _ _ _ (Nat.sub_le _ _) (ih _ _ (hm.2 _))
    · exact ⟨hm.1, fun r => ih r _ (hm.2 r)⟩
def code (C : Finset (Call₂ (V L))) (r : Option (Call₂ (V L))) : Forgery :=
  ⟨List.replicate (r.elim 0 fun x => C.toList.idxOf x + 1) 0, [], 0, fun _ => false⟩
theorem code_inj {r : Option (Call₂ (V L))} {x} (hx : x ∈ C) (e : code C r = code C (some x)) : r = some x := by
  have e' := congrArg (·.msg.length) e
  simp only [code, List.length_replicate, Option.elim] at e'
  cases r with
  | none => cases e'
  | some y => exact congrArg some ((List.idxOf_inj (Finset.mem_toList.2 hx)).1 (Nat.succ_injective e').symm).symm
def Tells (E : Coupling.Env L) (C : Finset (Call₂ (V L))) (ω : Ω I) (f : Forgery) : Prop :=
  ∃ x ∈ C, f = code C (some x) ∧ Hid E ω x
theorem side_tells (hE : E.Fit) : Side (I := I) E (simH E) (rec0, ist0) (fun ω f _ => Tells E C ω f)
    fun ω f _ => Tells E C ω f where
  trade := simH_swap
  still z f _ := by simp only [Tells, swap_hid]
  carry a n ω ω' Δ f hp hF hL e h := ⟨f, (rel_all hE hp hF hL n le_rfl).prog.trans e, by
    simpa only [Tells, hid_env (linked_keys hL) hL.kept.2] using h⟩

variable [Fintype L]
theorem turns_one {x : Call₂ (V L)} (hx : Aimed I x) (ω : Ω I) :
    ∑ z : L × Fin (2 ^ 256), ind (Hid E (turn (E := E) z.1 z.2 ω) x) ≤ Fintype.card L := by
  have key (c : Prop) [Decidable c] (m : ℝ≥0∞) : (if c then m else 0) ≤ m := by split_ifs <;> simp
  have h := (turns_le (E := E) (a := .ask x fun _ => .ret (code (L := L) ∅ none)) ω 0).trans (key _ _)
  exact le_trans (Finset.sum_le_sum fun z _ => ind_mono fun k => ⟨x, rfl, hx, k⟩) h
theorem tells_le (hC : ∀ x ∈ C, Aimed I x) {a : Foe L} (hp : Base.Plain a) :
    avg (fun ω : Ω I => worth (simH E ω) (fun f _ => ind (Tells E C ω f)) a (rec0, ist0)) ≤ 1 / 2 ^ 256 := by
  have hL0 : (Fintype.card L : ℝ≥0∞) ≠ 0 := by simp
  have hT : (Fintype.card (L × Fin (2 ^ 256)) : ℝ≥0∞) = Fintype.card L * 2 ^ 256 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  let F (ω : Ω I) := worth (simH E ω) (fun f _ => ind (Tells E C ω f)) a (rec0, ist0)
  have key : avg F * (Fintype.card L * 2 ^ 256) ≤ Fintype.card L :=
    calc avg F * (Fintype.card L * 2 ^ 256)
        = avg fun ω => ∑ z : L × Fin (2 ^ 256), F (turn (E := E) z.1 z.2 ω) := by
          unfold avg
          rw [mean_sum]
          simp only [mean_turn (E := E) (G := F)]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hT, mul_comm]
      _ ≤ Fintype.card L := mean_le _ fun ω _ => by
          simp only [F, simH_turn, worth_eval _ _ (code C none) a _ hp]
          generalize (evalQ (simH E ω) (code C none) a (rec0, ist0)).1 = f
          by_cases hf : ∃ x ∈ C, f = code C (some x)
          · obtain ⟨x, hx, rfl⟩ := hf
            refine le_trans (Finset.sum_le_sum fun z _ => ind_mono fun h => ?_) (turns_one (E := E) (hC x hx) ω)
            obtain ⟨y, hy, e, h⟩ := h
            rwa [Option.some.inj (code_inj hy e)]
          · refine le_of_eq_of_le (Finset.sum_eq_zero fun z _ => if_neg fun ⟨y, hy, e, _⟩ => hf ⟨y, hy, e⟩) zero_le
  have h2 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl (by simp))]
  rw [← mul_assoc, mul_comm _ (Fintype.card L : ℝ≥0∞), mul_assoc] at key
  exact (ENNReal.mul_le_mul_iff_right hL0 (by simp)).1 (key.trans_eq (mul_one _).symm)

theorem named : Named L := fun E I C b P hE hp hC hb hA hS => by
  have h := core E I (code C <$> P) _ _ _ _ _ hE (hp.map _) (fun t ψ => hS _ (plain_mask (hp.map _))
    (within_mask _ (within_map _ _ hC)) (calls_mask _ _ (calls_map _ _ _ hb))) (side_tells (C := C) hE)
  refine le_trans (le_of_eq (mean_congr _ fun z _ => ?_)) (h.trans ((tells_le hA (hp.map _)).trans (le_of_eq ?_)))
  · rw [worth_map]
    refine congrArg (fun g => worth _ g P _) (funext fun r => funext fun σ => congrArg ind (propext ?_))
    exact ⟨fun ⟨x, hx, h1, h2, h3⟩ => ⟨⟨x, h1, by rw [Option.mem_def.1 hx], h2⟩, h3⟩,
      fun ⟨⟨x, h1, e, h2⟩, h3⟩ => ⟨x, code_inj h1 e, h1, h2, h3⟩⟩
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
end Gyre.Async.Rule
