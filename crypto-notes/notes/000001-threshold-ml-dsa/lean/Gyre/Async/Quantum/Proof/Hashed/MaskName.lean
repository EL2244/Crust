import Gyre.Async.Quantum.Proof.Hashed.Steps
import Gyre.Async.Quantum.Proof.Rule.CoreName
open Gyre.Async.Coupling Gyre.Async.Game Gyre.Async.Rule Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Classical
open Common (mean ind mean_congr mean_le mean_sum mean_mono mean_comm mean_unif_prod)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {T : Finset (In (V L))} {E : Coupling.Env L}

namespace Name
section Runs
variable {Q α β σ : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ)
theorem evalQ_map (f : α → β) (d : α) : ∀ (p : Coin.Prog Q R α) (s : σ), Base.Plain p →
    evalQ h (f d) (f <$> p) s = (f (evalQ h d p s).1, (evalQ h d p s).2)
  | .ret _, _, _ => rfl
  | .coin .., _, hp => hp.elim
  | .ask _ k, _, hp => evalQ_map f d (k _) _ (hp _)
theorem calls_map {c : Q → Bool} (f : α → β) (p : Coin.Prog Q R α) : ∀ n, p.Calls c n → (f <$> p).Calls c n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | coin n k ih => exact fun m hm i => ih i m (hm i)
  | ask x k ih => exact fun m hm => ⟨hm.1, fun r => ih r _ (hm.2 r)⟩
end Runs
theorem within_map {C : Finset (Call (V L))} {σ α β : Type} (k : (x : Call (V L)) → σ → x.Reply × σ) (f : α → β) :
    ∀ (p : Coin.Prog (Call (V L)) Call.Reply α) (s : σ), Within C k p s → Within C k (f <$> p) s
  | .ret _, _, _ => trivial
  | .coin _ a, s, h => fun i => within_map k f (a i) s (h i)
  | .ask _ a, _, h => ⟨h.1, within_map k f (a _) _ h.2⟩
def code (C : Finset (Call (V L))) (r : Option (Call (V L))) : Forgery :=
  ⟨List.replicate (r.elim 0 fun x => C.toList.idxOf x + 1) 0, [], 0, fun _ => false⟩
theorem code_inj {C : Finset (Call (V L))} {r : Option (Call (V L))} {x} (hx : x ∈ C) (e : code C r = code C (some x)) :
    r = some x := by
  have e' := congrArg (·.msg.length) e
  simp only [code, List.length_replicate, Option.elim] at e'
  cases r with
  | none => cases e'
  | some y => exact congrArg some ((List.idxOf_inj (Finset.mem_toList.2 hx)).1 (Nat.succ_injective e').symm).symm
def Tells (C : Finset (Call (V L))) (G : Call (V L) → Prop) (f : Forgery) : Prop := ∃ x ∈ C, f = code C (some x) ∧ G x

set_option maxHeartbeats 4000000 in
theorem answer_strip (p : Game.Setup L) (u H h h') (τ τ' : Place (V L) → V L) (ς π) :
    answer p u H h h' (strip τ) τ' ς π = answer p u H h h' τ τ' ς π := by
  funext x m
  cases x <;> rfl
theorem answer_open (p : Game.Setup L) (u H h h') (τ τ' : Place (V L) → V L) {ς ς₁ : SaltName (V L) → ℕ} (π)
    (e : p.open ς₁ = p.open ς) : answer p u H h h' τ τ' ς₁ π = answer p u H h h' τ τ' ς π := by
  funext x m
  cases x
  case act a way => simp only [answer, ahead, e]
  all_goals rfl
theorem simK_turn (d : L) (e : Fin (2 ^ 256)) (w : Wide I T) : simK E (turn (E := E) d e w.1, w.2) = simK E w := by
  have e1 : answer E.p E.u I.H w.h w.h' (turn (E := E) d e w.1).τ w.1.τ' (turn (E := E) d e w.1).ς w.1.π =
      answer E.p E.u I.H w.h w.h' w.1.τ w.1.τ' w.1.ς w.1.π := by
    rw [answer_open _ _ _ _ _ _ _ _ (open_turn d e w.1), ← answer_strip _ _ _ _ _ (turn (E := E) d e w.1).τ,
      strip_turn, answer_strip]
  funext x g
  exact congrArg (fun k => let r := evalQ (plain E w.1) ((fake w x, g.1) : x.Reply × Rec L) (k x g.1) g.2
    (r.1.1, r.1.2, r.2)) e1

variable [Fintype L]
theorem mean_wide (φ : Wide I T → ℝ≥0∞) : avg I T φ = mean (unif (Wide I T)) φ := by
  simp only [avg, mean_unif_prod]
theorem tells_le {C : Finset (Call (V L))} (hA : ∀ x ∈ C, Aimed I (tagOf x)) {a : Coin.Prog (Call (V L)) Call.Reply Forgery}
    (d : Forgery) : mean (unif (Wide I T)) (fun w => ind (Tells C (HidN E w.1)
      (evalQ (simK E w) d a (rec0, ist0)).1)) ≤ 1 / 2 ^ 256 := by
  have hL0 : (Fintype.card L : ℝ≥0∞) ≠ 0 := by simp
  have hT : (Fintype.card (L × Fin (2 ^ 256)) : ℝ≥0∞) = Fintype.card L * 2 ^ 256 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mean_unif_prod, mean_comm]
  refine mean_le _ fun r _ => ?_
  let out (ω : Ω I) := (evalQ (simK E (ω, r)) d a (rec0, ist0)).1
  have hout : ∀ z : L × Fin (2 ^ 256), ∀ ω, out (turn (E := E) z.1 z.2 ω) = out ω := fun z ω => by
    simp only [out]
    rw [simK_turn z.1 z.2 (ω, r)]
  let F (ω : Ω I) := ind (Tells C (HidN E ω) (out ω))
  have key : mean (unif (Ω I)) F * (Fintype.card L * 2 ^ 256) ≤ Fintype.card L :=
    calc mean (unif (Ω I)) F * (Fintype.card L * 2 ^ 256)
        = mean (unif (Ω I)) fun ω => ∑ z : L × Fin (2 ^ 256), F (turn (E := E) z.1 z.2 ω) := by
          rw [mean_sum]
          simp only [mean_turn (E := E) (G := F)]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hT, mul_comm]
      _ ≤ Fintype.card L := mean_le _ fun ω _ => by
          simp only [F, hout]
          by_cases hf : ∃ x ∈ C, out ω = code C (some x)
          · obtain ⟨x, hx, e⟩ := hf
            refine le_trans (Finset.sum_le_sum fun z _ => ind_mono fun h => ?_) (turns_one (E := E) (hA x hx) ω)
            obtain ⟨y, hy, e', h⟩ := h
            rw [e] at e'
            rw [Option.some.inj (code_inj hy e')]
            exact h
          · exact le_of_eq_of_le (Finset.sum_eq_zero fun z _ => if_neg fun ⟨y, hy, e, _⟩ => hf ⟨y, hy, e⟩) zero_le
  have h2 : (2 : ℝ≥0∞) ^ 256 ≠ 0 := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl (by simp))]
  rw [← mul_assoc, mul_comm _ (Fintype.card L : ℝ≥0∞), mul_assoc] at key
  exact (ENNReal.mul_le_mul_iff_right hL0 (by simp)).1 (key.trans_eq (mul_one _).symm)
end Name
open Gyre.Async.Hashed.Name in
variable (L) in
theorem named_ [Fintype L] (hM : Mapped L) : Named L := by
  intro E I T C b wit P hE hp hC hR hb hW
  obtain ⟨Ψ, hinj, hΨ⟩ := hM E I T C b wit (Hashed.Name.code C <$> P) (Hashed.Name.code C none) hE (hp.map _) hC hR (Hashed.Name.calls_map _ P b hb)
    fun w => Hashed.Name.within_map _ _ P _ (hW w)
  have hl : ∀ w : Wide I T, worth (maskK E w) (fun y z => ind (∃ x ∈ y, x ∈ C ∧ Hid E w x ∧ ¬ Bad w wit z.2)) P (.init, []) =
      ind (¬ Bad w wit (evalQ (maskK E w) (Hashed.Name.code C none) (Hashed.Name.code C <$> P) (.init, [])).2.2 ∧
        Hashed.Name.Tells C (Hid E w) (evalQ (maskK E w) (Hashed.Name.code C none) (Hashed.Name.code C <$> P) (.init, [])).1) := fun w => by
    rw [worth_eval _ _ none P _ hp, evalQ_map _ (Hashed.Name.code C) none P _ hp]
    exact congrArg ind (propext ⟨fun ⟨x, hx, h1, h2, h3⟩ => ⟨h3, x, h1, by rw [Option.mem_def.1 hx], h2⟩,
      fun ⟨h3, x, h1, e, h2⟩ => ⟨x, Hashed.Name.code_inj h1 e, h1, h2, h3⟩⟩)
  rw [mean_wide]
  simp only [hl]
  refine (Count.mean_le_of_injOn _ _ _ (fun w' : Wide I T => Hashed.Name.Tells C (HidN E w'.1)
    (evalQ (simK E w') (Hashed.Name.code C none) (Hashed.Name.code C <$> P) (rec0, ist0)).1) Ψ
    (fun x y hx hy e => hinj hx.1 hy.1 e) (fun x _ => by simp only [unif, PMF.uniformOfFintype_apply]; exact le_rfl)
    fun w hw => ?_).trans ((Hashed.Name.tells_le hR.aimed _).trans (le_of_eq ?_))
  · obtain ⟨e1, e2, -⟩ := hΨ w hw.1
    rw [e1, e2]
    exact hw.2
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
end Gyre.Async.Hashed
