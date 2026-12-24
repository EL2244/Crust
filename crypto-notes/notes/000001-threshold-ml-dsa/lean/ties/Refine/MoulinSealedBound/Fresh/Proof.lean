import Refine.MoulinSealedBound.Fresh.Statement
import Refine.MoulinSealedBound.Refused.Proof
import MoulinMajority.Sealed.OnBytes.Fresh.Main
/-! # A sound attacker on the code copies nothing and repeats nothing on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound.Fresh
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sessions (types)
open Common.Threshold.Refused
set_option exponentiation.threshold 2100
variable {G : Setup} {V α : Type} {N : Setting G V}

theorem step_log {g i run x} {c : Config (onBytes N)} : ∀ r ∈ (fixed g ((Model.static fun c => c.T - 1 : Model (onBytes N)).answer (.step i run x) c)).support,
    r.2.log = c.log ∨ ∃ y n, r.2.log = c.log.add (.step i run x y n) := by
  refine leaves_at ?_
  rw [Model.answer]; split_ifs
  · exact Hop.Rule.leaves_bind (Hop.Rule.leaves_true _) fun _ _ => Hop.Rule.leaves_bind (Hop.Rule.leaves_true _) fun ⟨⟨_, _⟩, _⟩ _ => .inr ⟨_, _, rfl⟩
  · exact .inl rfl
theorem once_serve (g) (p : Prog (Call G V) Call.Reply α) : ∀ L (c : Config (onBytes N)), Sound p L → Once c.log → (∀ i, ∀ z ∈ draws c.log i, (i, z) ∈ L) →
    ∀ r ∈ (fixed g ((p.via (passed N)).serve (Model.static fun c => c.T - 1 : Model (onBytes N)).answer c)).support, Once r.2.log := by
  induction p with
  | ret a => exact fun _ c _ o _ r m => by cases (PMF.mem_support_pure_iff ..).1 m; exact o
  | draw q k ih => exact fun L c s o u r m => let ⟨b, mb, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih b L c (s b mb) o u r m
  | ask x k ih =>
    intro L c s o u r m
    have keep (i) (z) (mz : z ∈ draws c.log i) : (i, z) ∈ named x ++ L := List.mem_append_right _ (u i z mz)
    cases x with
    | ora z => exact ih _ _ c (s.2.2 _) o keep r m
    | fn f => exact ih _ _ c (s.2.2 _) o keep r m
    | step i run x =>
      by_cases short : Short x
      swap
      · simp only [Prog.via, passed, if_neg short] at m; exact ih _ _ c (s.2.2 none) o keep r m
      simp only [Prog.via, passed, if_pos short] at m
      obtain ⟨y, my, m⟩ := (PMF.mem_support_bind_iff ..).1 (Hop.fixed_bind .. ▸ m :)
      rcases step_log y my with e | ⟨w, n, e⟩
      · exact ih _ _ y.2 (s.2.2 _) (e ▸ o) (e ▸ keep) r m
      have b (j) : draws (c.log.add (.step i run x w n)) j = (if i = j then (named (.step i run x)).map (·.2) else []) ++ draws c.log j := by
        rw [Sealed.OnBytes.Fresh.draws_add]; rcases x with _ | _ | _ | _ <;> rfl
      have mine (z) (mz : z ∈ (named (G := G) (V := V) (.step i run x)).map (·.2)) : (i, z) ∈ named (.step i run x) := by
        rcases x with _ | _ | _ | _ <;> simp_all [named]
      refine ih _ _ y.2 (s.2.2 _) (e ▸ ⟨fun j k p p' w' n' v => (List.mem_cons.1 v).elim (fun v => by cases v; exact s.1 _ _ _ _ rfl) (o.1 _ _ _ _ _ _), fun j => ?_⟩)
        (e ▸ fun j z mz => ?_) r m
      · rw [b]; split_ifs with q
        · subst q
          refine List.nodup_append.2 ⟨by rcases x with _ | _ | _ | _ <;> simp [named], o.2 _, fun z mz z' mz' v => s.2.1 _ (mine z mz) (u _ _ (v ▸ mz'))⟩
        · exact o.2 j
      · rw [b] at mz
        refine (List.mem_append.1 mz).elim (fun v => ?_) (keep j z)
        split_ifs at v with q
        exacts [q ▸ List.mem_append_left _ (mine z v), nomatch v]
theorem free_le (K r) (hN : Suits N) (hK : Refine.Moulin.Sized K) {win : Goal (layered N.form) α} (hw : Reads win) {A : Adversary G V α} (s : ∀ i, Sound (A i) []) :
    free N K r win A ≤ reach N win (lifted N A) + forkOnce N (lifted N A) := by
  refine le_trans (upper_le K r _ _ fun d e => (play_le onlinePart batch_holds hN hK hw (fun _ => True) A e).trans ?_) (once_within G V α N win _ hN.laid.ok)
  simp only [Model.game, Model.play, Hop.fixed_bind, PMF.bind_bind]
  rw [← avg_true, ← avg_true, avg_bind, avg_bind]
  refine Hop.avg_le_avg fun y _ => ?_
  rw [avg_bind, avg_bind]
  refine Hop.avg_le_avg fun z m => le_of_eq ?_
  rw [lifted_eq] at m
  have := once_serve _ _ _ _ (s _) ⟨fun _ _ _ _ _ _ v => by simp at v, fun i => ?_⟩ (fun i z v => ?_) z m
  · simp only [eq_true this]
  all_goals have : draws (N := N) ⟨y.1, G.corrupt.toList.map .corrupt⟩ i = [] := List.filterMap_eq_nil_iff.2 fun e u => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 u; rfl
  · exact this ▸ List.nodup_nil
  · exact nomatch this ▸ v
theorem unforgeable : Unforgeable := fun G V N K r n₀ M₀ S₀ n M level A hN hK f a m s => by
  intro c
  have h₁ := free_le K r hN hK (Refused.Proof.reads_voided (reads_forged level)) s
  rw [Refused.Proof.reach_voided] at h₁
  have h₂ := bytes_unforgeable G V N n₀ M₀ S₀ n M level _ f hN.apart (swap_oracles (lifted_calls a)) (swap_sends (lifted_sends m))
  have h₃ := (fork_rare G V _ N M f.1 hN.apart).1 n _ (lifted_calls a) (lifted_sends m)
  have : (2 : ℝ) / 2 ^ 2000 = 1 / 2 ^ 2000 + 1 / 2 ^ 2000 := by ring
  unfold forgeryOnBytes at h₂
  linarith
theorem secret : Secret := fun G V N K r n₀ M₀ S₀ n M pre A hN hK f a m s => by
  intro c
  have h₁ := free_le K r hN hK reads_found s
  have h₂ := bytes_secret G V N n₀ M₀ S₀ n M pre _ f hN.apart (lifted_calls a) (lifted_sends m)
  have h₃ := (fork_rare G V _ N M f.1 hN.apart).1 n _ (lifted_calls a) (lifted_sends m)
  have : (2 : ℝ) / 2 ^ 2000 = 1 / 2 ^ 2000 + 1 / 2 ^ 2000 := by ring
  unfold exposureOnBytes at h₂
  linarith
theorem quantum : UnforgeableQuantum := fun G V N K r n₀ M₀ S₀ n d h M level A hN hK f a m s => by
  intro L v c
  have gains := lifted_gains (N := N) m ((Hop.meets _ _ _ _ Call.isOra).2 A n d h a)
  have h₁ := free_le K r hN hK (Refused.Proof.reads_voided (reads_forged level)) s
  rw [Refused.Proof.reach_voided] at h₁
  have h₂ := (Real.sqrt_le_iff.1 (bytes_unforgeable_by G V N n₀ M₀ S₀ n d h M level _ f hN.apart (swap_gains (lifted_sends m) gains) (swap_sends (lifted_sends m)))).2
  have h₃ := (fork_rare G V _ N M f.1 hN.apart).2 n d h _ gains (lifted_sends m)
  unfold forgeryOnBytes at h₂
  linarith
theorem figure : Figure := fun G h => by
  have root {x y : ℝ} (h : x ≤ y ^ 2) (y0 : 0 ≤ y) : √x ≤ y := Real.sqrt_le_iff.2 ⟨y0, h⟩
  refine ⟨?_, ?_⟩
  · unfold forkTerm own secrets
    dsimp only [Gains.counted]
    rw [h]; norm_num
  intro v
  have a : forkRoot v G (2 ^ 59) ≤ 6 * (1 / 2 ^ 139) := by
    unfold forkRoot own secrets
    dsimp only [v, Gains.quantum, Gains.under]
    rw [h, ← mul_assoc, show (3 * 2 : ℝ) = 6 by norm_num]
    exact mul_le_mul_of_nonneg_left (root (by norm_num) (by positivity)) (by norm_num)
  have b : forkTerm v G (2 ^ 59) ≤ (1 / 2 ^ 92) ^ 2 := by
    have : √(2 * (3 * (2 : ℝ) ^ 32 + 2 * 2 ^ 64) * (3 * 2 ^ 128 + 2 * 2 ^ 64)) ≤ 1.75 * 2 ^ 97 := root (by norm_num) (by positivity)
    have e (n : ℕ) : (Gains.quantum (2 ^ 128) (2 ^ 32) (2 ^ 64)).collide (1 + 1) n (1 / 2 ^ 512) ≤
        (2 * (1.75 * 2 ^ 97) + n) ^ 2 * ((3 * 2 ^ 128 + 2 * 2 ^ 64 + n) * (1 / 2 ^ 512)) := by
      simp only [Gains.quantum, show max ((2 : ℝ) * 2 - 1) 0 = 3 by norm_num, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, Nat.cast_pow]
      gcongr
    unfold forkTerm
    refine le_trans (add_le_add le_rfl (e _)) ?_
    unfold own secrets
    dsimp only [v, Gains.quantum, Gains.under]
    rw [h]; norm_num
  have a0 : 0 ≤ forkRoot v G (2 ^ 59) := by simp only [forkRoot, v, Gains.under, Gains.quantum]; positivity
  refine (pow_le_pow_left₀ (by positivity) (add_le_add a (root b (by positivity))) 2).trans (by norm_num)
end Refine.MoulinSealedBound.Fresh
