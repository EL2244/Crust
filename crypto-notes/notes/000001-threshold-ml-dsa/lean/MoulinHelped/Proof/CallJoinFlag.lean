import MoulinHelped.Proof.CallJoinClash
import MoulinHelped.Proof.CallJoinLoud
open Common Common.Hop
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Common.Hop (val play lower raise)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G) (g : Fix')

theorem names_grow {s s' : HiddenStore G} {x : SecretCall G} {y} (h : Acts k g s x y s') : s'.names = s.names ∨ ∃ e, s'.names = s.names ++ [e] := by
  rcases x with f | y | ⟨y, n⟩ | _ | _ | _ | (c | key) | ⟨c, ct, n, x, y⟩ | ⟨c, ct, y⟩ | ⟨n, y⟩ | ⟨n, y⟩ | ⟨n, y, τ⟩ | ⟨n, key, y⟩ |
    ⟨n, y, c⟩ | ⟨n, x⟩ | ⟨n, y, r⟩ | _ | ⟨n, l⟩ | ⟨n, x⟩
  case enc.inl =>
    rcases h with h | ⟨ct, -, -, h⟩
    exacts [.inl (congrArg _ h.2), .inl (h ▸ rfl)]
  case enc.inr =>
    rcases h with h | ⟨ct, -, -, b, h⟩
    exacts [.inl (congrArg _ h.2), .inl (h ▸ rfl)]
  case pair =>
    have := h.2; split at this
    · obtain ⟨b, rfl⟩ := this; exact .inl rfl
    · subst this; split_ifs <;> exact .inl rfl
  case run =>
    have := h.2; split at this
    · obtain ⟨b, rfl⟩ := this; exact .inr ⟨_, rfl⟩
    · subst this; exact .inr ⟨_, rfl⟩
  case seed => exact .inr ⟨_, congrArg HiddenStore.names h.2⟩
  case tag => exact .inl ((show s' = _ from h) ▸ rfl)
  all_goals first | exact .inl (congrArg HiddenStore.names h.1) | exact .inl (congrArg HiddenStore.names h)
theorem within_answer (x : Vault G) (h : ∀ y u, x ≠ .sec y u) : Only Within (x.answer false) := by
  have inner {γ : Type} {p : Low G γ} (h : Only Mch.Inner p) : Only Within p := h.mono fun | .inl _, _ => trivial | .inr _, u => u
  have one (x : StepCall G) : Only Within (bare x) := ⟨trivial, fun _ => trivial⟩
  have pads (l : Link G) : Only Within (l.pads false) :=
    inner (only_map _ (only_mapM fun _ => only_seq (only_map _ (only_safely rfl)) (only_safely rfl)))
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l
  · exact one _
  · exact only_map _ (one _)
  · exact only_map _ (one _)
  · exact one _
  · exact one _
  · simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (inner (only_mapM fun j => only_seq (only_map _ (only_arc ..)) (only_arc ..))) fun _ => ?_
      have last (c : Prop) [Decidable c] (f : MoulinMajority.Vals → Low G (Response G)) (u : ∀ v, Only Within (f v)) :
          Only Within (if c then safely .wideMask >>= f else pure 0 >>= f) :=
        only_ite (only_bind (inner (only_safely rfl)) u) (only_bind (only_pure _) u)
      exact only_ite (only_bind (inner (only_mapM fun _ => only_safely rfl)) fun _ => last _ _ fun _ => one _)
        (only_bind (only_pure _) fun _ => last _ _ fun _ => one _)
    · exact only_ite (only_bind (pads l) fun _ => one _) (one _)
  · simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine only_bind (one _) fun y => ?_
      split
      exacts [inner (only_seq (only_map _ (only_seeds ..)) (only_keys ..)), trivial]
    · trivial
  · exact inner (only_seeds ..)
  · exact (h _ _ rfl).elim
  · exact only_bind (pads l) fun _ => one _
  · exact one _
  · exact inner (only_repad ..)
def owes (τ : Flagged G) (m : ℕ) : ℝ≥0∞ := if τ.2 then 1 else ((#(hidden (sh τ.1)) + m) * (load (sh τ.1) + 2 * m) : ℕ) * each512
theorem owes_step (ok : k.Ok) (x : Vault G) (τ : Flagged G) (n : ℕ) :
    avg (fixed g (hostW k x τ)) (fun r => owes r.2 n) ≤ owes τ (n + (!Vault.isOra x).toNat) := by
  by_cases o : Vault.isOra x
  · obtain ⟨f, e, -⟩ := hostW_ora k x τ o
    rw [e, fixed_map, avg_map, o]; exact (avg_const _ (owes τ n)).le
  rw [hostW, fixed_map, avg_map, show (!Vault.isOra x).toNat = 1 by simp [o]]
  by_cases h : τ.2
  · exact (avg_le_avg fun r _ => by simp [owes, h]).trans (avg_const _ _).le
  rw [owes, if_neg h]
  by_cases c : ∃ y u, x = .sec y u
  · obtain ⟨y, u, rfl⟩ := c
    refine (avg_le_avg fun r m => ?_).trans (avg_const _ _).le
    have e : (sh r.2).disclosed = (sh τ.1).disclosed := (at_map (U := fun r : _ × Mach G => (sh r.2).disclosed = (sh τ.1).disclosed) (by
      show At g _ ((safely y).serve _ _)
      rw [safely, serve_one]
      exact at_map (at_cell g (at_map (at_shown k g _ y fun n l e => by subst e; cases u))))) r m
    have q : Quiet (sh τ.1) (sh r.2) := fun p mp np => (np (List.mem_map_of_mem (e ▸ mp))).elim
    have a : (sh r.2).names.length ≤ (sh τ.1).names.length + 1 ∧ #(hidden (sh r.2)) ≤ #(hidden (sh τ.1)) + 1 := by
      rcases names_grow k g (does k g ok _ τ.1 r m).1.2.1 with w | ⟨z, w⟩ <;> change (sh r.2).names = _ at w <;> unfold hidden <;> rw [w, e]
      · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
      · refine ⟨by simp [view, cl, clean, sh], (card_le_card (t := insert (z.getLeft?.getD 0) _) fun i => ?_).trans (card_insert_le ..)⟩
        cases z <;> simp [view, cl, clean, sh] <;> tauto
    simp only [Function.comp, owes, h, q, not_true, decide_false, Bool.or_false, Bool.false_eq_true, if_false]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul (by omega) ?_)) _
    simp only [load, values, e]; omega
  · obtain ⟨a, b⟩ := serve_due k g (s₀ := sh τ.1) ok (within_answer x fun y u e => c ⟨y, u, e⟩) τ.1.1 rfl (Nat.le_add_right _ (2 * n)) n
    rw [hostM, fixed_map, avg_map]
    refine (avg_le_avg fun r m => ?_).trans (b.trans ?_)
    · simp only [Function.comp, owes, due, h, Bool.false_or, decide_eq_true_eq, ite_not]
      split_ifs
      exacts [mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right (a r m) _))) _, le_rfl]
    · rw [due, if_pos (quiet_refl _)]
      exact mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul (by unfold sh; omega) (by unfold sh; omega))) _
theorem flag_rare (ok : k.Ok) (B : Linking.Above G (Account G)) (N : ℕ) (sends : Common.Sends Vault.isOra B N) :
    (machW k fun _ _ τ => τ.2 = true).chance B ≤ (2 * N) ^ 2 / 2 ^ 513 := by
  rw [machW, chance_on]
  have := lazy_le (laws Ora.law Cell.law) (play (firstW k) (hostW k) (lastW fun _ _ τ => τ.2 = true) B) (pure false) (pure false) 1
    ((N * (2 * N) : ℕ) * each512) fun g => by
    refine le_trans ?_ le_add_self
    rw [play, fixed_bind, bind_true]
    have first : At g (fun y => owes y.2 N = (N * (2 * N) : ℕ) * each512) (firstW k) :=
      at_map (at_map (at_map (at_map (at_any fun _ => by simp [owes, load, hidden, values]))))
    refine (avg_le_avg fun y m => ?_).trans (avg_const _ _).le
    refine (fixed_run g (hostW k) (lastW fun _ _ τ => τ.2 = true) ..).trans_le <|
      (val_le_count Vault.isOra owes (fun a τ n => ?_) (owes_step k g ok) _ _ _ (sends y.1)).trans_eq (first y m)
    rw [fixed_lastW]
    by_cases h : τ.2
    · rw [owes, if_pos h]; exact PMF.coe_le_one ..
    · exact (PMF.pure_apply_of_ne _ _ fun u => h (@of_decide_eq_true _ (propDecidable _) u.symm)).trans_le zero_le
  simp only [lazy_pure, PMF.pure_apply, Bool.true_eq_false, if_false, mul_zero, zero_add] at this
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (this.trans ?_)
  rw [each512, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' ..]
  refine ENNReal.ofReal_le_ofReal ?_
  have p : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = t at *
  rw [mul_one_div, ← div_div]
  refine div_le_div_of_nonneg_right ?_ p.le
  push_cast; nlinarith [sq_nonneg (N : ℝ)]
end MoulinHelped.ByteBlame.Road
