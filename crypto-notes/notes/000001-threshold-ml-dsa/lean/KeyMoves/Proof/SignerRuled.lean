import KeyMoves.Proof.SignerRuledReal
import MoulinTables.Proof.Spread
import MoulinCores.Proof.Matrices

/-! # The game on many working keys is at most the game of the signer with rules -/
noncomputable section
namespace ManyBooks
open Common Common.KeyOnly Common.Ladder Function Classical MoulinTables MoulinTables.Ruled
open KeyMoves (Crew CrewCalls VaultCalls Books aroundAll)
open scoped ENNReal
open MoulinCores (bits Good)
open MoulinCores.Hash (fixed_served)
variable {ι : Type} {s : ι → Crew} {α : Type} {g : Bytes → Out} {key : Key} {N : Counts}

section One
variable {p : Profile} {C C' : Finset p.Party}
theorem tied_step (Q : ℕ) (x : Call p) (B : Book p) (t : St p × (Name → Toss)) (i : Tied B t) :
    ∀ r ∈ (lawWith (withHash g (eager g key N)) (Book.step C C' Q x B) t).support, Tied r.1.2 r.2 := by
  intro r hr
  unfold Book.step at hr
  split at hr
  · rename_i k e
    by_cases hx : ∀ j l, x ≠ .list j l
    · obtain ⟨a, b⟩ := act_still (C := C) (C' := C') (Q := Q) k x hx B
      obtain ⟨c, d⟩ := lawWith_leaves b t r hr
      obtain ⟨f, h⟩ := still_run a t r hr
      exact ⟨fun n => f (i.1 (c ▸ n)), fun m hm => d ▸ i.2 m (h ▸ hm)⟩
    · push Not at hx
      obtain ⟨j, l, rfl⟩ := hx
      simp only [Book.act] at hr
      split_ifs at hr
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        rw [vault, Common.lawWith_call] at hy
        obtain ⟨a, b, -, d⟩ := eager_step (.inr (.complete l)) t y hy
        exact ⟨fun n => (i.1 n).elim (.inl ∘ a) (b ∘ .inl), fun m hm => List.mem_cons.2 ((d l rfl m hm).imp_right (i.2 m))⟩
      all_goals rw [mem_lawWith_pure.1 hr]; exact i
  · split at hr
    · split_ifs at hr
      · rw [mem_lawWith_pure.1 hr]; exact i
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        rw [vault, Common.lawWith_call] at hy
        obtain ⟨-, b, d, -⟩ := eager_step (.inr .key) t y hy
        exact ⟨fun _ => b (.inr rfl), fun m hm => i.2 m (d trivial ▸ hm)⟩
    · rw [mem_lawWith_pure.1 hr]; exact i
theorem unstored_step (h : ¬ KeyTest key.2) (Q : ℕ) (x : Call p) (B : Book p) (t : Vault p) (hB : B.key = none) :
    ∀ r ∈ (lawWith (withHash g (Vault.answer key)) (Book.step C C' Q x B) t).support, r.1.2.key = none := by
  intro r hr
  unfold Book.step at hr
  rw [hB] at hr
  dsimp only at hr
  split at hr
  · split_ifs at hr
    · rw [mem_lawWith_pure.1 hr]; exact hB
    · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [vault, Common.lawWith_call] at hy
      rw [(PMF.mem_support_pure_iff ..).1 hy]; exact if_neg h
  · rw [mem_lawWith_pure.1 hr]; exact hB
end One

variable (Q : ℕ) (A : KeyMoves.Forger s (Bytes × Sig))
theorem fixed_many : fixed (V := fun _ => Out) g (KeyMoves.gameMany s Q A) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (side g fun _ => Vault.answer key) (aroundAll s Q A) fun _ => {})
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ i, (r.1.2.1 i).key ≠ none) ∧ ∀ i, r.1.1.1 ∉ (r.1.2.1 i).signed) := by
  simp only [KeyMoves.gameMany, fixed_bind, fixed_sample, bind_true, fixed_served, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true]
  refine congrArg _ (funext fun key => ?_)
  congr 2
  funext x V
  rcases x with x | ⟨i, x⟩
  · rfl
  · exact (fixed_map ..).trans (congrArg _ (fixed_sample g _))
theorem fixed_all : fixed (V := fun _ => Out) g (gameAll (ruledAll s N) N.caps (Prod.fst <$> aroundAll s Q A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (signerAll s g key N) (aroundAll s Q A) ((fun _ => some ({}, {}), N.tries, N.calls), []))
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (ruledAll s N).valid r.2.1 ∧ r.1.1.1 ∉ r.2.2) := by
  simp only [gameAll, fixed_bind, fixed_sample, bind_true, fixed_served, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true, mean_lawWith_map]
  rfl

theorem good_all {rank} (ok : ∀ i, (s i).Ok rank) {n : ℕ} (good : GoodKey key) (hc : Law.Calls (!Sum.isLeft ·) (aroundAll s N.tries A) n)
    (room : n < N.calls) : mean (lawWith (side g fun _ => Vault.answer key) (aroundAll s N.tries A) fun _ => {})
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ i, (r.1.2.1 i).key ≠ none) ∧ ∀ i, r.1.1.1 ∉ (r.1.2.1 i).signed)) ≤
    mean (lawWith (signerAll s g key N) (aroundAll s N.tries A) ((fun _ => some ({}, {}), N.tries, N.calls), []))
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (ruledAll s N).valid r.2.1 ∧ r.1.1.1 ∉ r.2.2)) + n * (1 / 2 ^ 512) := by
  refine (real_all (N := N) good (φ := fun r : (Bytes × Sig) × Books s => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ (∃ i, (r.2.1 i).key ≠ none) ∧
    ∀ i, r.1.1 ∉ (r.2.1 i).signed)) (fun _ => ind_le_one _) (T := fun r u => ∀ i, Tied (r.2.1 i) (u i)) ?_ _ (fun _ => ({}, 0)) N.tries n N.calls []
    (keeps_around ok A) hc (fun _ => (zero_add n).trans_lt room) (fun _ => id) room.le (by simp only [List.length_nil]; omega) nofun
    (around_inv (fun i => tied_step) A fun _ => ⟨fun e => (e rfl).elim, nofun⟩)).trans (add_le_add_right (hit_all hc) _)
  intro a u c log t alive sub
  refine ind_mono fun ⟨w₁, ⟨i, w₂⟩, w₃⟩ => ⟨w₁, ⟨fun _ => nofun, i, _, rfl, ((t i).1 w₂).resolve_left (alive i)⟩, fun m => ?_⟩
  obtain ⟨j, hj⟩ := sub _ m
  exact w₃ j ((t j).2 _ hj)

theorem ruledAll_le : RuledAll := by
  intro ι s rank Q A m ok asks N
  have bad : mean (ideal Stock.key) (fun key => ind (¬ Good key.1.2 ∨ ¬ Spread key.1.2)) ≤ 1 / 2 ^ 217 + .ofReal (bits 300) := by
    refine (mean_ind_or_le ..).trans (add_le_add (MoulinCores.Hash.bad_matrices MoulinCores.goodMatrices) ?_)
    simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]
    rw [mean_ind]; exact mostSpread
  have := Whole.lift (fun _ : Bytes => unif Out) (KeyMoves.gameMany s Q A) (gameAll (ruledAll s N) N.caps (Prod.fst <$> aroundAll s Q A)) (pure False) (pure False) 1
    (((32 * m : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + (1 / 2 ^ 217 + .ofReal (bits 300))) fun g => by
      rw [fixed_false, add_zero, add_zero, one_mul, fixed_many, fixed_all, ← add_assoc, ← mean_add_const]
      refine le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun key hk good => ?_) (add_le_add_right bad _)
      have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
        obtain ⟨a, -, s, hs, rfl⟩ := hk
        exact Stock.key_short hs
      rw [not_or, not_not, not_not] at good
      by_cases t : KeyTest key.2
      · exact good_all (N := N) A ok ⟨good.1, good.2, short.1, short.2, t⟩ asks (Nat.lt_succ_self _)
      · exact (mean_le _ fun r hr => (ind_neg fun ⟨_, ⟨i, w⟩, _⟩ => w (around_inv (Inv := fun _ B _ => B.key = none)
          (fun i => unstored_step t) A (fun _ => rfl) r hr i)).le).trans zero_le
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← Common.law_eq_lazy,
    ← Common.law_eq_lazy] at this
  have b := MoulinCores.Join.bits_pos 300
  have e : ((32 * m : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + (1 / 2 ^ 217 + .ofReal (bits 300)) = .ofReal (bits 217 + bits 300 + 32 * m * bits 512) := by
    rw [MoulinCores.Join.bits_ofNat 217, MoulinCores.Join.bits_ofNat 512, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) b.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), add_comm]
    simp only [one_div, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 512 by positivity), ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 217 by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [e] at this
  rw [add_comm]
  have b' := MoulinCores.Join.bits_pos 217; have b'' := MoulinCores.Join.bits_pos 512
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) this

end ManyBooks
