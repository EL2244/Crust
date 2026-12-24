import Common.Tools.OracleTable
import MoulinHelped.Live.Proof.Commit
import MoulinMajority.Live.Proof.Step
/-! # The potential, with a bound on the number of answers drawn -/
open MoulinMajority MoulinMajority.Live
open Common
noncomputable section
namespace MoulinHelped.Live
open Classical Function Shared.Games
open scoped ENNReal
variable {Z Q α σ : Type} {V : Z → Type} {R : Q → Type} (ν : (z : Z) → PMF (V z))

theorem size_empty : Tab.size (V := V) (fun _ => none) = 0 := by simp [Tab.size, Tab.dom]
theorem size_update (T : Tab V) (z : Z) (v : V z) : Tab.size (update T z (some v)) ≤ T.size + 1 := Tab.size_update_le T z v
theorem size_spends {P : α → Prop} (p : Prog Z V α) : ∀ n, Law.Spends (fun _ => true) p n (fun a _ => P a) →
    ∀ T, ∀ r ∈ (lazyT ν p T).support, P r.1 ∧ r.2.size ≤ T.size + n := by
  induction p with
  | ret a => intro n h T r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨h, le_self_add⟩
  | draw q k ih =>
    intro n h T r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b n (h b hb) T r hr
  | ask z k ih =>
    intro n h T r hr
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel h.1).symm⟩
    cases e : T z with
    | some v =>
      rw [lazyT_ask_some k e] at hr
      exact (ih v m (h.2 v) T r hr).imp_right fun l => l.trans (by gcongr; exact_mod_cast Nat.le_succ m)
    | none =>
      rw [lazyT_ask_none k e] at hr
      obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      refine (ih v m (h.2 v) _ r hr).imp_right fun l => l.trans ?_
      calc _ ≤ T.size + 1 + m := by gcongr; exact size_update T z v
        _ = _ := by push_cast; ring
theorem size_calls {p : Prog Z V α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) (T : Tab V) :
    ∀ r ∈ (lazyT ν p T).support, r.2.size ≤ T.size + n := fun r hr => (size_spends ν p n (Law.calls_iff.1 h) T r hr).2

theorem lazy_serve_moves (h : (x : Q) → σ → Prog Z V (R x × σ)) (last : α → σ → Prog Z V Bool) (Φ : ℕ → σ → Tab V → ℝ≥0∞)
    (hl : ∀ n a s T, lazy ν (last a s) T true ≤ Φ n s T)
    (hs : ∀ n x s T, ∑' r, lazyT ν (h x s) T r * Φ n r.1.2 r.2 ≤ Φ (n + 1) s T) (p : Prog Q R α) :
    ∀ n s T, Law.Calls (fun _ => true) p n → lazy ν (p.serve h s >>= fun r => last r.1 r.2) T true ≤ Φ n s T := by
  induction p with
  | ret a => intro n s T _; exact hl n a s T
  | draw q k ih =>
    intro n s T c
    show lazy ν (.draw q fun b => (k b).serve h s >>= fun r => last r.1 r.2) T true ≤ _
    rw [lazy_draw, PMF.bind_apply]
    exact MoulinHelped.Live.avg_le_of q _ _ fun b hb => ih b n s T (c b hb)
  | ask x k ih =>
    intro n s T c
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel c.1).symm⟩
    show lazy ν ((h x s >>= fun r => (k r.1).serve h r.2) >>= fun r => last r.1 r.2) T true ≤ _
    rw [lazy_bind, lazyT_bind, PMF.bind_bind, PMF.bind_apply]
    refine (ENNReal.tsum_le_tsum fun r => ?_).trans (hs m x s T)
    gcongr
    exact (congrArg (· true) (lazy_bind _ _ _)).symm.trans_le (ih r.1.1 m r.1.2 r.2 (c.2 _))
end MoulinHelped.Live

namespace MoulinHelped.Live
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_sample)
open scoped ENNReal
variable {G : Setup} {α Values : Type}

theorem spends_pickX {β : Type} (p : PMF β) (s : State G × Bool) {P : β × State G × Bool → Prop} (h : ∀ b, P (b, s)) :
    Law.Spends (fun _ => true) ((pickX p).run s) 0 fun y _ => P y := fun b _ => h b
theorem counts_mid : (plainHooks midWide : Hooks G X).Counts (fun _ => true) 1 0 where
  lift p n h := by rw [Nat.one_mul]; exact h
  leaves p P h := h
  wide b := by cases b; exacts [Law.calls_map.2 (calls_sample _), trivial]
  before _ _ _ hs := hs
  pad a f x s hs := Fast.Top.spends_padded _ a f x s hs
theorem midX_counts : (middleMode (G := G)).Counts (fun _ => true) (fun s => s.1.Tame) 0 1024 where
  table w s hs := spends_pickX _ s fun _ => hs
  dith w r s hs := spends_pickX _ s fun _ => hs
  takes t j s hs := hs
  first w r κ s _ hs := by
    refine spends_free (Q' := fun y => y.2.1.Tame) ?_ fun y hy => spends_free (Q' := fun y => y.2.1.Tame) (spends_pickX _ _ fun _ => hy) fun _ h => h
    split_ifs
    exacts [spends_pickX _ s fun _ => hs, hs, hs]
  enter e s hs := Law.spends_map.2 (spends_enter counts_mid e s.1 hs)
  after x s hs := Law.spends_map.2 (spends_answer counts_mid x s.1 hs)
theorem spends_midHost (x : Move G) (z : World G × State G × Bool) (hz : z.1.Oks ∧ z.2.1.Tame) :
    Law.Spends (fun _ => true) (middleHost x z) 1024 fun y _ => y.2.1.Oks ∧ y.2.2.1.Tame :=
  Law.spends_map.2 (spends_answerW midX_counts Task.plan x z.1 z.2 hz.1 hz.2 (Nat.zero_le _))
theorem calls_listFail {bad : Values → X Bool} {c : ℕ} (h : ∀ b, Law.Calls (fun _ => true) (bad b) c) :
    ∀ l : List Values, Law.Calls (fun _ => true) (listFail bad l) (c * l.length)
  | [] => trivial
  | b :: l => by
    rw [listFail, List.length_cons, Nat.mul_succ]
    refine Hop.calls_add (calls_listFail h l) fun y => ?_
    split_ifs
    exacts [h b, trivial]

variable {V : World G × State G × Bool → List Values} {vals : World G × State G × Bool → World G → PrepRun G → PrepResult G → OutputShares → Values}
theorem length_step (hG : G.Ok) (R : Reads V fun z w' a κ aim => vals z w' a κ aim :: V z) {z : World G × State G × Bool} {T}
    (h : Reach z T) (un : z.2.2 = false) (x : Move G) :
    ∀ r ∈ (lazyT Ora.law (middleHost x z) T).support, r.1.2.2.2 = false → (V r.1.2).length ≤ (V z).length + 1 := by
  intro r hr ur
  have le := pass_step_cons (fun _ => pure true) (fun k => if k ≤ (V z).length + 1 then 0 else 1) hG R h un x
  have zero := le.trans_eq (ENNReal.tsum_eq_zero.2 fun ξ => by cases ξ <;> simp)
  have := ENNReal.tsum_eq_zero.1 (le_zero_iff.1 zero) r
  by_contra c
  simp [ur, c, lazy_pure, (PMF.mem_support_iff _ _).1 hr] at this

theorem live_of_reads (hG : G.Ok) (R : Reads V fun z w' a κ aim => vals z w' a κ aim :: V z)
    (init : V (World.empty, GameState.init.2, false) = []) (bad : Values → X Bool) {c m n : ℕ} {p : ℝ≥0∞} (hp : p < 1)
    (calls : ∀ b, Law.Calls (fun _ => true) (bad b) c) (A : Adversary G α) (moves : Law.Calls (fun _ => true) (A ()) m)
    (new : ∀ z x T, Reach z T → z.2.2 = false → T.size ≤ ((1024 + c) * m : ℕ) → ∀ ξ, some ξ ∈ (passes z x).support →
      ∑' b, (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (vals z ξ.1 ξ.2.1 ξ.2.2) b * lazy Ora.law (bad b) T true ≤ 1 - p)
    (last : α → World G × State G × Bool → X Bool)
    (fin : ∀ o z T, Reach z T → lazy Ora.law (last o z) T true ≤
      if z.2.2 = false ∧ n ≤ (V z).length then lazy Ora.law (listFail bad (V z)) T true else 0) :
    lazy Ora.law (middleGame A last) (fun _ => none) true ≤ (1 - p) ^ n := by
  let Inv (k : ℕ) (z : World G × State G × Bool) (T : Tab Ora.Ans) : Prop := Reach z T ∧ (z.1.Oks ∧ z.2.1.Tame) ∧
    T.size + (1024 * k : ℕ) ≤ (1024 * m : ℕ) ∧ (z.2.2 = false → (V z).length + k ≤ m)
  let Ψ (z : World G × State G × Bool) (T : Tab Ora.Ans) : ℝ≥0∞ :=
    if z.2.2 = true then 0 else (1 - p)⁻¹ ^ (V z).length * lazy Ora.law (listFail bad (V z)) T true
  have ne : (1 - p) ≠ 0 := (tsub_pos_of_lt hp).ne'
  have nt : (1 - p) ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have keeps k x z T (h : Inv (k + 1) z T) : ∀ r ∈ (lazyT Ora.law (middleHost x z) T).support, Inv k r.1.2 r.2 := fun r hr => by
    obtain ⟨tame, sz⟩ := size_spends Ora.law _ _ (spends_midHost x z h.2.1) T r hr
    refine ⟨reach_step h.1 x r hr, tame, le_trans ?_ h.2.2.1, fun ur => ?_⟩
    · calc _ ≤ T.size + (1024 : ℕ) + (1024 * k : ℕ) := by gcongr
        _ = _ := by push_cast; ring
    · have un : z.2.2 = false := by
        by_contra d
        exact absurd (lost_step (by simpa using d) x T r hr) (by simp [ur])
      have := length_step hG R h.1 un x r hr ur
      have := h.2.2.2 un
      omega
  have step k x z T (h : Inv (k + 1) z T) : ∑' r, lazyT Ora.law (middleHost x z) T r * Ψ r.1.2 r.2 ≤ Ψ z T := by
    by_cases d : z.2.2 = true
    · exact (avg_le_of _ _ 0 fun r hr => (if_pos (lost_step d x T r hr)).le).trans zero_le
    · have un : z.2.2 = false := by simpa using d
      refine ((pass_step_cons (listFail bad) ((1 - p)⁻¹ ^ ·) hG R h.1 un x).trans (((tsum_congr fun ξ => by cases ξ <;> rfl).le).trans
        (pot_step bad p hp (V z) T (passes z x) (fun ξ => (ξ.1.idealOn Task.blurred ξ.2.1 ξ.2.2).map (vals z ξ.1 ξ.2.1 ξ.2.2))
        (fun T' => Common.Ext T T' ∧ T'.size ≤ ((1024 + c) * m : ℕ)) (fun u hu => ⟨grows _ _ u hu, ?_⟩) ?_))).trans_eq (if_neg d).symm
      · refine (size_calls Ora.law (calls_listFail calls _) T u hu).trans ?_
        have l : (V z).length ≤ m := le_trans (Nat.le_add_right ..) (h.2.2.2 un)
        calc _ ≤ ((1024 * m : ℕ) : ℕ∞) + (c * m : ℕ) := add_le_add (le_self_add.trans h.2.2.1) (by exact_mod_cast Nat.mul_le_mul_left c l)
          _ = _ := by push_cast; ring
      · rintro _ hξ ξ rfl T' hT'
        exact new z x T' (fun g hg => h.1 g (hT'.1.agrees hg)) un hT'.2 ξ hξ
  have start : Inv m (World.empty, GameState.init.2, false) fun _ => none :=
    ⟨reach_init, calm_init, by rw [size_empty, zero_add], fun _ => by rw [init]; simp⟩
  refine (lazy_serve_moves Ora.law middleHost last (fun k z T => if Inv k z T then (1 - p) ^ n * Ψ z T else ⊤) (fun k o z T => ?_)
    (fun k x z T => ?_) (A ()) m _ _ moves).trans_eq ?_
  · split_ifs with h
    · refine (fin o z T h.1).trans ?_
      split_ifs with e
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le e.2
        simp only [Ψ, e.1, Bool.false_eq_true, if_false]
        rw [hd, pow_add, ← mul_assoc, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel ne nt, one_pow, one_mul]
        exact le_mul_of_one_le_left' (one_le_pow_of_one_le' (ENNReal.one_le_inv.2 tsub_le_self) d)
      · exact zero_le
    · exact le_top
  · by_cases h : Inv (k + 1) z T
    · rw [if_pos h]
      refine (avg_mono' _ (F' := fun r => (1 - p) ^ n * Ψ r.1.2 r.2) fun r hr => (if_pos (keeps k x z T h r hr)).le).trans ?_
      unfold avg
      simp only [mul_left_comm _ ((1 - p) ^ n), ENNReal.tsum_mul_left]
      gcongr
      exact step k x z T h
    · rw [if_neg h]; exact le_top
  · rw [if_pos start]
    simp only [Ψ, init, Bool.false_eq_true, if_false, List.length_nil, pow_zero, one_mul, listFail, lazy_pure, PMF.pure_apply, if_true, mul_one]
end MoulinHelped.Live
