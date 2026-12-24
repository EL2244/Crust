import Flurry.Proof.HideHost
import Flurry.Proof.Base.Plan
import Flurry.Proof.GuessBound
import Common.OracleGames.Statement.Hide
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.Tools.ChallengeSpectrum
import Common.MLDSA
import Common.Oracle
import Common.OracleGames.Proof.Law
import Common.Basic
/-! # The host of pair keys is a host of Hide, and its points are hidden at N/2^256 -/
noncomputable section
open Common
namespace Flurry.PairHide
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q α : Type} {R : Q → Type}

theorem ok : (host (G := G)).Ok := by
  refine ⟨fun b s p => ?_, fun s p => trivial, fun g s p h => ?_⟩
  · by_cases hb : b
    · simp only [host, hb, if_true]
      cases hitAt s p.1 p.2 <;> exact fun _ => trivial
    · simp only [host, hb]; exact fun _ => trivial
  · simp only [host, if_true]
    cases e : hitAt s p.1 p.2 with
    | none => rfl
    | some ij =>
      exfalso
      have h2 : PMF.pure (hitAt s p.1 p.2).isSome = PMF.pure false := h
      rw [e] at h2
      have := congrArg (fun q : PMF Bool => q true) h2
      simp at this

/-- A value at one place of a uniform function is uniform. -/
theorem mean_eval {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Nonempty β] (i : ι)
    (P : β → Prop) : mean (unif (ι → β)) (fun f => ind (P (f i))) = mean (unif β) fun b => ind (P b) := by
  rw [mean_unif_ind, mean_unif_ind]
  have hc : (#{f : ι → β | P (f i)} : ℝ≥0∞) = #{b : β | P b} * Fintype.card β ^ (Fintype.card ι - 1) := by
    have : #{f : ι → β | P (f i)} = ∑ b ∈ ({b : β | P b} : Finset β), #{f : ι → β | f i = b} := by
      rw [← card_biUnion]
      · congr 1; ext f; simp
      · intro b _ b' _ hb; simp only [Function.onFun]
        rw [disjoint_filter]; intro f _ h1 h2; exact hb (h1.symm.trans h2)
    rw [this]
    have e : ∀ b : β, #{f : ι → β | f i = b} = Fintype.card β ^ (Fintype.card ι - 1) := fun b => by
      have := Fintype.card_filter_piFinset_const (univ : Finset β) i b
      simpa [Fintype.piFinset_univ] using this
    simp only [e, sum_const, smul_eq_mul]; rw [Nat.cast_mul, Nat.cast_pow, mul_comm]
  have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [hc, Fintype.card_fun]; push_cast
  have h0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  have ht : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := by simp
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hι).symm⟩
  rw [hm, Nat.add_sub_cancel, pow_succ, mul_comm ((Fintype.card β : ℝ≥0∞) ^ m)]
  exact ENNReal.mul_div_mul_right _ _ (pow_ne_zero _ h0) (ENNReal.pow_ne_top ht)

theorem key_card : (Fintype.card PairKey : ℝ≥0∞) = 2 ^ 256 := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

/-- One key of a pair meets a given key with probability 2^-256. -/
theorem mean_key (a b : Party G) (p : PairKey) : mean (unif (Keys G)) (fun s => ind (s a b = p)) = 1 / 2 ^ 256 := by
  rw [mean_eval a (fun t : Party G → PairKey => t b = p), mean_eval b (fun x : PairKey => x = p), mean_unif_ind, key_card]
  congr 1
  rw [Finset.card_eq_one.2 ⟨p, by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]⟩, Nat.cast_one]

theorem mean_hit (p : Pt G) : mean (unif (Keys G)) (fun s => ind ((hitAt s p.1 p.2).isSome)) ≤ 1 / 2 ^ 256 := by
  obtain ⟨p, x⟩ := p
  cases x with
  | deal grp a b d =>
    rw [← mean_key (min a b) (max a b) p]
    exact le_of_eq (mean_congr _ fun s _ => by simp only [hitAt]; split_ifs <;> simp [ind, *])
  | mask kid β lo hi =>
    rw [← mean_key (min lo hi) (max lo hi) p]
    exact le_of_eq (mean_congr _ fun s _ => by simp only [hitAt]; split_ifs <;> simp [ind, *])
  | tag kid a b x =>
    rw [← mean_key (min a b) (max a b) p]
    exact le_of_eq (mean_congr _ fun s _ => by simp only [hitAt]; split_ifs <;> simp [ind, *])
  | key grp a b =>
    rw [← mean_key (min a b) (max a b) p]
    exact le_of_eq (mean_congr _ fun s _ => by simp only [hitAt]; split_ifs <;> simp [ind, *])
  | keep i grp r ds F =>
    rw [← mean_key i i p]
    exact le_of_eq (mean_congr _ fun s _ => by simp only [hitAt]; split_ifs <;> simp [ind, *])

theorem prog_map_bind {β γ δ : Type} (f : β → γ) (p : Prog Q R δ) (g : δ → Prog Q R β) :
    f <$> p.bind g = p.bind fun a => f <$> g a := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem prog_bind_map {β γ δ : Type} (f : δ → β) (p : Prog Q R δ) (g : β → Prog Q R γ) :
    (f <$> p).bind g = p.bind fun a => g (f a) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- A host that keeps the state s serves a program as the program with each call answered alone. -/
theorem serve_same {Q' σ β : Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → Prog Q' R' (R x)}
    {s : σ} (e : ∀ x, h x s = (·, s) <$> h' x) (p : Prog Q R β) : p.serve h s = (·, s) <$> p.via h' := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask x k ih =>
    rw [Prog.serve, Prog.via, e]
    show (_ <$> h' x).bind _ = _
    rw [prog_bind_map, prog_map_bind]
    exact congrArg _ (funext fun a => ih a)
/-- The host's answers in world b on the keys s. -/
def ans (b : Bool) (s : Keys G) : (c : HCall G) → Prog (Own G) Own.Ans (HReply G c)
  | .send m => call (Own.hidden m.1 m.2.1 m.2.2)
  | .ask p => host.read b s p
  | .look p => host.read b s p
/-- The probability in world b is a mean over the keys of a program with each call answered alone. -/
theorem chance_eq (b : Bool) (D : Hide.Player (Msg.Reply (G := G)) (Pt.Ans (G := G)) α)
    (out : α → Keys G → Prog (Own G) Own.Ans Bool) : Hide.chance host b D out =
      (mean (unif (Keys G)) fun s => lazy Own.law (D.via (ans b s) >>= fun a => out a s) (fun _ => none) true).toReal := by
  have e (s : Keys G) : (D.serve ((host (G := G)).answer b) s >>= fun r => out r.1 r.2) =
      (D.via (ans b s) >>= fun a => out a s) := by
    have := serve_same (h := (host (G := G)).answer b) (h' := ans b s) (s := s) (fun c => by cases c <;> rfl) D
    exact (congrArg (· >>= fun r => out r.1 r.2) this).trans (prog_bind_map _ _ _)
  exact congrArg ENNReal.toReal ((PMF.bind_apply _ _ _).trans (congrArg (mean (unif (Keys G)))
    (funext fun s => congrArg (fun p => lazy Own.law p (fun _ => none) true) (e s))))
theorem hidden : Hide.Hidden (host (G := G)) (1 / 2 ^ 256) := by
  intro P
  let v : Keys G → Option (Pt G) → Bool := fun s o => o.elim false fun p => (hitAt s p.1 p.2).isSome
  have e (s : Keys G) : (P.via (ans false s) >>= fun o => o.elim (pure false) ((host (G := G)).hit s)) =
      v s <$> P.via (ans false 0) := by
    rw [show ans false s = ans false 0 from funext fun c => by cases c <;> rfl]
    exact congrArg (Prog.bind _) (funext fun o => by cases o <;> rfl)
  have key : (mean (unif (Keys G)) fun s => lazy Own.law (v s <$> P.via (ans false 0)) (fun _ => none) true) ≤
      1 / 2 ^ 256 := by
    simp_rw [lazy_map, ← mean_ind_eq, mean_map]
    rw [mean_comm]
    refine mean_le _ fun o _ => ?_
    cases o with
    | none => simp [v, ind]
    | some p => exact mean_hit p
  refine (chance_eq false P _).trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  refine (le_of_eq (congrArg (mean (unif (Keys G)))
    (funext fun s => congrArg (fun p => lazy Own.law p (fun _ => none) true) (e s)))).trans (key.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
end Flurry.PairHide
