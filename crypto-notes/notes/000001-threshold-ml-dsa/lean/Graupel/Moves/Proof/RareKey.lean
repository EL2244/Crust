import Graupel.Moves.Proof.RareCoin
import Graupel.Moves.Proof.RareKeyNear
import Graupel.Moves.Proof.RareKeyTied
import Graupel.Moves.Proof.RareKeyWon
/-! # Guesses at hidden keys other than secrets of capsules, and two names with one key -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {z : Aim L kem} {δ : Key} {g g' : Table L kem}
  {κ : Pairs L kem} {Q M : ℕ} {ρ : Room L} {N : List (Note L kem)} {α : Type} {p : Prog (Visit L kem) Visit.Reply α}

theorem wagers_idle {n : List (Note L kem)} (o : ∀ a ∈ n, claim a.1 = none ∧ query a.1 = none) : wagers (n ++ N) = wagers N := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    obtain ⟨u, v⟩ := o a List.mem_cons_self
    simp only [List.cons_append, wagers, raw, u, v, Option.elim, List.append_nil, List.filter_nil, List.nil_append]
    exact ih fun b m => o b (List.mem_cons_of_mem _ m)
theorem wagers_named {b} (m : b ∈ wagers N) : ∃ h, Names b.1 h := ((wagers_live (t := []) N (by simpa)).resolve_left nofun).named
/-- A step after which z is no longer live places no bet on z. -/
theorem wagers_step {s γ d} {x : Door L kem} (b : γ.2.map (·.1) = s.2.filter (· ≠ .zero)) (o : ¬ Live (added F g x s ++ s.2) z)
    (m : (z, d) ∈ wagers (track F noting g x (s, γ)).2.2.2) : (z, d) ∈ wagers γ.2 := by
  rw [track_noting] at m
  by_cases f : ∃ a share, x = .fall a share
  · obtain ⟨a, share, rfl⟩ := f
    rwa [wagers_idle fun e i => ?_] at m
    obtain ⟨e, j, rfl⟩ := List.mem_map.1 i
    replace i := (List.mem_filter.1 j).1
    cases q : s.1.origin a <;> simp [added, noted, news, warned, q] at i
    · subst i; exact ⟨rfl, rfl⟩
    · rcases i with rfl | rfl; exacts [⟨rfl, rfl⟩, ⟨if_neg fun p => p.2 trivial, rfl⟩]
  simp only [added, List.filter_append, List.map_append, List.append_assoc] at m
  rw [← List.append_assoc] at m
  refine (wagers_live _ m).elim (fun m => ?_) fun w => absurd (w.mono fun e i j => ?_) o
  · rwa [wagers_idle fun e i => ?_] at m
    obtain ⟨e, j, rfl⟩ := List.mem_map.1 i
    obtain ⟨_, _, _, -, rfl | ⟨_, _, _, _, _, _, -, rfl⟩⟩ := mem_warned (List.mem_filter.1 j).1 <;> exact ⟨rfl, rfl⟩
  · have n : e ≠ .zero := by rintro rfl; simp at j
    simp only [List.map_append, b, List.map_map, Function.comp_def, List.map_id', List.mem_append, List.mem_filter, added, List.mem_map] at i ⊢
    rcases i with ((i | ⟨_, -, rfl⟩) | i) | i
    · rcases mem_noted F i with ⟨_, _, q, -⟩ | ⟨_, _, _, _, _, _, _, -, _, rfl⟩ | q
      · exact absurd ⟨_, _, q⟩ f
      · simp at j
      · rcases j with rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · unfold noted at i; (repeat' split at i) <;> simp at i
        · exact absurd rfl (q.2.1 _)
        · exact q.1.elim
    · simp at j
    · exact .inl ⟨i, by simpa⟩
    · exact .inr ⟨i, by simpa⟩
/-- A bet on z that is won in one run is placed in the other, moved by δ. -/
theorem key_le (e : Agree z δ g g') (o : Meek ρ p) {t t'} (a : Sane κ Q ρ t.1) (a' : Sane κ Q ρ t'.1) (b : Tied M ρ t.1 t.2)
    (b' : Tied M ρ t'.1 t'.2) (r : Near z δ t t') : walk (looked (track F noting g)) (fun t => ind ((z, 0) ∈ wagers t.2.2)) p t ≤
      walk (looked (track F noting g')) (fun t => ind ((z, δ) ∈ wagers t.2.2)) p t' := by
  have moved {t t'} (r : Near z δ t t') (m : (z, 0) ∈ wagers t.2.2) : (z, δ) ∈ wagers t'.2.2 := by
    simpa only [xor_comm 0, xor_zero] using kin_wagers r.notes m
  have grow {g : Table L kem} (x t) : t.2.2 <:+ (track F noting g x t).2.2.2 := by rw [track_noting]; exact List.suffix_append ..
  let Done := Above α (track F noting g) (track F noting g') (fun t => ind ((z, 0) ∈ wagers t.2.2)) fun t => ind ((z, δ) ∈ wagers t.2.2)
  have won {ρ t t'} (m : (z, δ) ∈ wagers t'.2.2) : Done ρ t t' := .won (fun _ => ind_le_one _) (fun t => (z, δ) ∈ wagers t.2.2)
    (fun _ i => (ind_pos i).ge) (fun x t i => wagers_suffix (grow x t) i) m
  have dead {ρ t t'} (b : Tied M ρ t.1 t.2) (w : ¬ Live t.1.2 z) (m : (z, 0) ∉ wagers t.2.2) : Done ρ t t' := by
    refine .dead (fun _ t => ¬ Live (t.2.2.map (·.1)) z ∧ (z, 0) ∉ wagers t.2.2) (fun _ _ i => ind_neg i.2) (fun _ x t _ i => ?_)
      ⟨fun i => w (i.mono fun e j n => ?_), m⟩
    · obtain ⟨q, u⟩ := grow (g := g) x t
      rw [← u]
      exact ⟨fun j => i.1 (j.mono fun e m _ => by simp [m]), fun j => (wagers_live q j).elim i.2 i.1⟩
    · rw [b.marks]
      exact List.mem_filter.2 ⟨j, decide_eq_true (by rintro rfl; simp at n)⟩
  refine look_sim (fun ρ t t' => Sane κ Q ρ t.1 ∧ Sane κ Q ρ t'.1 ∧ Tied M ρ t.1 t.2 ∧ Tied M ρ t'.1 t'.2 ∧ Near z δ t t')
    (fun _ _ _ r => ind_mono (moved r.2.2.2.2)) (fun ρ k x t t' ⟨a, a', b, b', r⟩ => ?_) (fun ρ x t t' o ⟨a, a', b, b', r⟩ => ?_) o ⟨a, a', b, b', r⟩
  · by_cases w : Live t.1.2 z
    · have lv := r.level a a' b b' w
      exact .inl (by simp only [track, step, turn, lv.shown, lv.ask w.named e])
    · exact .inr ((Classical.em _).elim (fun m => won (moved r m)) (dead b w))
  by_cases w : Live (added F g x t.1 ++ t.1.2) z
  · exact .inl ((r.step a a' b b' e o w).imp_right fun r => ⟨a.step F g o, a'.step F g' o, b.step F g a o, b'.step F g' a' o, r⟩)
  by_cases m : (z, 0) ∈ wagers t.2.2
  · exact .inr (won (wagers_suffix (grow x t') (moved r m)))
  exact .inr (dead (b.step F g a o) w fun i => m (wagers_step b.marks w i))
theorem near_start (f : Early L → Key) (i y) : Near (.inl i) (xor (f i) y) ((start κ (update f i y), []), Cells.first, [])
    ((start κ f, []), Cells.first, []) := by
  have one (j : Early L) : f j = xor (update f i y j) (shift (.inl i : Aim L kem) (xor (f i) y) [.inl j]) := by
    by_cases o : j = i
    · subst o; rw [update_self, shift, if_pos List.mem_cons_self, xor_comm (f j), ← xor_assoc, xor_self, xor_comm, xor_zero]
    · rw [update_of_ne o, shift, if_neg (by simpa using Ne.symm o), xor_zero]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun a u => ?_, fun a n n' => ?_⟩, rfl, .nil⟩
  · rcases u with _ | j | _ | _ | _
    · exact one _
    · simp only [start, Vault.first, ringOf, keyAt, Cells.first]; split <;> exact one _
    all_goals exact (xor_zero _).symm.trans (congrArg _ (if_neg List.not_mem_nil).symm)
  · have u : .inl a ≠ i := by rintro rfl; exact n rfl
    simp only [start, Vault.first, ringOf, update_of_ne u]
    congr 1; funext j; split; swap; · rfl
    refine (update_of_ne ?_ ..).symm
    rintro rfl
    rcases le_total a.2 j with o | o
    · exact n (Prod.ext ‹_› (by simp [ends, o]))
    · exact n' (Prod.ext ‹_› (by simp [ends, o]))
theorem near_same (f : Early L → Key) (q : Spot L kem.CT) : Near (.inr q) δ ((start κ f, []), Cells.first, []) ((start κ f, []), Cells.first, []) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun a u => ?_, fun _ _ _ => rfl⟩, rfl, .nil⟩
  rw [shift, if_neg, xor_zero]
  cases u <;> simp only [Cells.first] <;> (try split) <;> simp
/-- The weight of the bets on z. -/
def stake (z : Aim L kem) (N : List (Note L kem)) : ℝ≥0∞ := ((wagers N).countP (·.1 = z) : ℕ) / 2 ^ 256
theorem mean_stake (a : Key) : mean (unif Key) (fun y => ind ((z, xor a y) ∈ wagers N)) ≤ stake z N := by
  have c : (Fintype.card Key : ℝ≥0∞) = 2 ^ 256 := by
    rw [show Fintype.card Key = 256 ^ 32 by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]; norm_num
  rw [stake, ← c]
  refine mean_unif_set {y | (z, xor a y) ∈ wagers N} _ ?_
  induction wagers N with
  | nil => simp
  | cons b W ih =>
    rw [List.countP_cons]
    by_cases o : b.1 = z
    · refine (Set.encard_le_encard (t := insert (xor a b.2) {y | (z, xor a y) ∈ W}) fun y m => ?_).trans ((Set.encard_insert_le ..).trans ?_)
      · refine (List.mem_cons.1 m).imp_left fun e => ?_
        rw [← e, ← xor_assoc, xor_self, xor_comm, xor_zero]
      · simpa [o] using ih
    · simpa [o, show ∀ y, (z, xor a y) ≠ b from fun y e => o (e ▸ rfl)] using ih
theorem sum_stake : ∑' z, stake z N ≤ ((wagers N).length : ℕ) / 2 ^ 256 := by
  simp only [stake, div_eq_mul_inv, ENNReal.tsum_mul_right]
  refine mul_le_mul_left ?_ _
  induction wagers N with
  | nil => simp
  | cons b W ih =>
    simp only [List.countP_cons, Nat.cast_add, ENNReal.tsum_add, List.length_cons, Nat.cast_one]
    refine add_le_add ih (le_of_eq ?_)
    rw [tsum_eq_single b.1 fun z o => by simp [Ne.symm o]]; simp
/-- **Guesses at the other keys.** -/
theorem keys_share : Share KeyGuess fun _ _ _ q m _ => (2 * (q + 128 * m) + 128 * m) / 2 ^ 256 := fun E L kem F B _ _ q m n o _ _ => by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), viewed_eq]
  refine mean_le _ fun κ _ => ?_
  have t := o (publics κ)
  have d := noDraw_looking (noDraw_tracked F noting)
  have b := Hk.bets' (ν := Spot.law) (p := B (publics κ)) (p' := B (publics κ)) d d (fun f => ((start κ f, []), Cells.first, []))
    (fun f => ((start κ f, []), Cells.first, [])) (fun z σ => ind ((z, 0) ∈ wagers σ.2.2)) fun z τ => stake z τ.2.2
  have inv (g) (ρ x) (σ : St L kem × Ghost L kem) (i : ρ.Lets x) (a : Sane κ (q + 128 * m) ρ σ.1 ∧ Tied (128 * m) ρ σ.1 σ.2) :
      Sane κ (q + 128 * m) (ρ.next x) (track F noting g x σ).2.1 ∧ Tied (128 * m) (ρ.next x) (track F noting g x σ).2.1 (track F noting g x σ).2.2 :=
    ⟨a.1.step F g i, a.2.step F g a.1 i⟩
  refine le_trans (mean_mono _ fun f _ => run_le (noDraw_looking (noDraw_booked F)) d fun g => ?_) (le_trans (b (fun f g i => ?_) fun f g z => ?_)
    (mean_le _ fun f _ => run_le_const d fun g => ?_))
  · rw [ev_looking, ev_looking, ev_booked, ev_tracked]
    refine (look_track F noting g _ _ ((start κ f, []), Cells.first, [])).trans_le
      (look_inv _ (fun ρ σ a => ?_) (inv g) t ⟨.start κ f q m n, .start κ f q m n⟩)
    by_cases z : Leads σ.1.2 KeyGuess
    · obtain ⟨z, h⟩ := a.2.won a.1 z
      exact (ind_le_one _).trans (le_trans (by exact (ind_pos h).ge) (ENNReal.le_tsum z))
    · exact (ind_neg z).trans_le zero_le
  · rw [ev_looking, ev_tracked]
    refine (mean_mono _ fun y _ => key_le ⟨fun _ _ => rfl, fun _ e => by cases e⟩ t (.start κ _ q m n) (.start κ _ q m n) (.start κ _ q m n) (.start κ _ q m n)
      (near_start f i y)).trans ((mean_walk ..).trans_le (walk_mono (fun _ => mean_stake _) ..))
  · simp only [ev_looking, ev_tracked]
    by_cases w : ∃ h, Names (.inr z : Aim L kem) h
    swap; · exact (mean_le _ fun y _ => walk_le 0 (fun _ => (ind_neg fun i => w (wagers_named i)).le) ..).trans zero_le
    refine (mean_mono _ fun y _ => key_le (δ := xor (keyed g (.inr z)) (keyed (update g z y) (.inr z)))
      ⟨fun p i => (update_of_ne (fun e => i (e ▸ rfl)) ..).symm, fun _ _ => by rw [xor_comm (keyed g _), ← xor_assoc, xor_self, xor_comm, xor_zero]⟩
      t (.start κ _ q m n) (.start κ _ q m n) (.start κ _ q m n) (.start κ _ q m n) (near_same f z)).trans
      ((mean_walk ..).trans_le (walk_mono (fun τ => ?_) ..))
    obtain ⟨h, w⟩ := w
    unfold Names at w
    split at w <;> first | exact w.elim | skip
    all_goals rename_i e; cases e
    all_goals simp only [keyed, update_self]; exact mean_stake _
  · rw [ev_looking, ev_tracked]
    refine look_bound _ (fun ρ σ a => sum_stake.trans ?_) (inv g) t ⟨.start κ f q m n, .start κ f q m n⟩
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
      show (2 * (q + 128 * m) + 128 * m : ℝ) = (2 * (q + 128 * m) + 128 * m : ℕ) by push_cast; rfl, ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div_right (Nat.cast_le.2 (a.2.count a.1)) _
theorem keys : Keys := keys_share.part
end Graupel.Reshare.Moves.Rare
