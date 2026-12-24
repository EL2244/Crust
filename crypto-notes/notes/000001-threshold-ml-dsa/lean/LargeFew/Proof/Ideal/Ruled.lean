import LargeFew.Proof.Plan
import LargeTables.Proof.Signer.Ruled.Top

/-! # Any program that keeps the rules of the vault for large groups wins at most as often as beside the signer with rules -/
noncomputable section
namespace LargeFew.Ideal
open Common Common.KeyOnly Function Classical
open MoulinCores (bits Good GoodMatrices)
open MoulinCores.Hash (fixed_served)
open MoulinTables (Name Counts GoodKey KeyTest Spread MostSpread)
open LargeTables.Signer (Keeps ruled)
open LargeTables.Signer.Ruled
open scoped ENNReal
variable {p : LargeTables.Profile} {g : Bytes → Out} {key : Key} {N : Counts}

theorem tells_ask {x : Bytes ⊕ LargeTables.Ask p} {k} {keyed log} (h : Tells (.ask x k) keyed log) (hk : x ≠ .inr .key) (hl : Still x) :
    ∀ r, Tells (k r) keyed log := by
  rcases x with x | x
  · exact h
  · cases x <;> first | exact h | exact (hk rfl).elim | exact hl.elim

theorem told_run {c : LargeTables.Code p ((Bytes × Sig) × Prop)} {keyed log} (h : Tells c keyed log) (s : St p × (Name → p.Toss))
    (a : keyed → s.1.lost ∨ s.1.seen.keyed) (b : ∀ m ∈ s.1.log, m ∈ log) :
    ∀ r ∈ (lawWith (withHash g (eager g key N)) c s).support, r.1.2 → (r.2.1.lost ∨ r.2.1.seen.keyed) ∧ r.1.1.1 ∉ r.2.1.log := by
  induction c generalizing s keyed log with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fun ok => ⟨a (h ok).1, fun m => (h ok).2 (b _ m)⟩
  | draw q k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y (h y) s a b r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨e₁, e₂, e₃, e₄⟩ := eager_step x s y hy
    have up (i : s.1.lost ∨ s.1.seen.keyed) : y.2.1.lost ∨ y.2.1.seen.keyed := i.elim (.inl ∘ e₁) (e₂ ∘ .inl)
    by_cases hk : x = .inr .key
    · subst hk
      exact ih y.1 (h y.1) y.2 (fun _ => e₂ (.inr rfl)) (fun m hm => b m (e₃ trivial ▸ hm)) r hr
    by_cases hl : Still x
    · exact ih y.1 (tells_ask h hk hl y.1) y.2 (up ∘ a) (fun m hm => b m (e₃ hl ▸ hm)) r hr
    · obtain ⟨l, rfl⟩ : ∃ l, x = .inr (.complete l) := by
        rcases x with x | x
        · exact (hl trivial).elim
        · cases x <;> first | exact (hl trivial).elim | exact ⟨_, rfl⟩
      exact ih y.1 (h y.1) y.2 (up ∘ a) (fun m hm => List.mem_cons.2 ((e₄ l rfl m hm).imp_right (b m))) r hr

/-- Under a key that fails its test the flag never holds. -/
theorem never_flagged (t : ¬ KeyTest key.2) {c : LargeTables.Code p ((Bytes × Sig) × Prop)} {keyed log} (h : Tells c keyed log) (a : ¬ keyed) (V) :
    ∀ r ∈ (lawWith (withHash g (LargeTables.Vault.answer key)) c V).support, ¬ r.1.2 := by
  induction c generalizing V keyed log with
  | ret x => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fun ok => a (h ok).1
  | draw q k ih => intro r hr; obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y (h y) a V r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    by_cases hk : x = .inr .key
    · subst hk
      refine ih y.1 (h y.1) (fun e => e.elim a fun e => e ?_) y.2 r hr
      rw [(PMF.mem_support_pure_iff ..).1 hy]; exact if_neg t
    by_cases hl : Still x
    · exact ih y.1 (tells_ask h hk hl y.1) a y.2 r hr
    · obtain ⟨l, rfl⟩ : ∃ l, x = .inr (.complete l) := by
        rcases x with x | x
        · exact (hl trivial).elim
        · cases x <;> first | exact (hl trivial).elim | exact ⟨_, rfl⟩
      exact ih y.1 (h y.1) a y.2 r hr

variable (c : LargeTables.Code p ((Bytes × Sig) × Prop))
theorem keeper_fixed (key : Key) :
    (fun x s => fixed (V := fun _ => Out) g (LargeTables.keeper (p := p) key x s)) = withHash g (LargeTables.Vault.answer key) := by
  funext x s; rcases x with x | x
  · rfl
  · exact fixed_sample g _
theorem fixed_flagged : fixed (V := fun _ => Out) g (flagged c) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (withHash g (LargeTables.Vault.answer key)) c {}) fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2) := by
  simp only [flagged, fixed_bind, fixed_sample, bind_true, fixed_served, keeper_fixed, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true]
theorem fixed_gameAll : fixed (V := fun _ => Out) g (gameAll (ruled p N) N.caps (Prod.fst <$> c)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (withHash g (signer g key N)) c (some ({}, {}), []))
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ r.1.1.1 ∉ r.2.2) := by
  have e (key : Key) : (fun x s => fixed (V := fun _ => Out) g (hostAll (ruled p N) N.caps key x s)) = withHash g (signer g key N) := by
    funext x s; rcases x with x | x <;> rfl
  simp only [gameAll, fixed_bind, fixed_sample, bind_true, fixed_served, e, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true, mean_lawWith_map]

theorem serve_alone {X α : Type} {Y : X → Type} (c : Prog X Y α) : c.serve (σ := Unit) (fun x s => (·, s) <$> call (R := Y) x) () = (·, ()) <$> c := by
  induction c with
  | ret a => rfl
  | draw q k ih => simp only [Prog.serve, ih]; rfl
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem one_pair (x : Bytes ⊕ LargeTables.Ask p) : ∃ e : List (Guess p), e.length ≤ (!Sum.isLeft x).toNat ∧
    Only (On e) ((·, ()) <$> call (R := Two (fun _ => Out) LargeTables.Ask.Reply) x) := by
  rcases x with x | x
  · exact ⟨[], Nat.zero_le _, only_map _ (only_call trivial)⟩
  cases x with
  | plus κ l i => exact ⟨[(κ, l)], le_rfl, only_map _ (only_call (List.mem_singleton_self _))⟩
  | _ => exact ⟨[], Nat.zero_le _, only_map _ (only_call trivial)⟩
theorem good_le {n : ℕ} (good : GoodKey key) (keep : Keeps N.tries g key.pub c {}) (tells : Tells c False [])
    (hc : Law.Calls (!Sum.isLeft ·) c n) (room : n < N.calls) :
    mean (lawWith (withHash g (LargeTables.Vault.answer key)) c {}) (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2)) ≤
    mean (lawWith (withHash g (signer g key N)) c (some ({}, {}), []))
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ r.1.1.1 ∉ r.2.2)) + n * (1 / Fintype.card p.Toss) := by
  have hit := hit_le (g := g) (key := key) (N := N) (σ := Unit) (fun x s => (·, s) <$> call (R := Two (fun _ => Out) LargeTables.Ask.Reply) x) (!Sum.isLeft ·)
    (fun x _ => one_pair x) hc ()
  rw [serve_alone, mean_lawWith_map] at hit
  refine (real_le (N := N) (fun r : (Bytes × Sig) × Prop => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2)) _ {} default n keep hc
    ((zero_add n).trans_lt room) id).trans ?_
  refine le_trans ?_ (add_le_add ((eager_le good (fun (r : (Bytes × Sig) × Prop) s l => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ s.keyed ∧ r.1.1 ∉ l)) _ {} default
    (fun e => e.elim id id) (Nat.zero_le _)).trans (mean_mono _ fun r _ => ?_)) hit)
  · rw [← mean_add]
    refine mean_mono _ fun r hr => ?_
    have a := told_run tells ({}, default) False.elim nofun r hr
    by_cases lost : r.2.1.lost
    · rw [if_pos lost]; exact zero_le
    by_cases hit : r.2.1.hit
    · rw [if_neg lost, ind_pos hit]; exact (ind_le_one _).trans le_add_self
    · rw [if_neg lost, if_neg (not_or.2 ⟨lost, hit⟩)]
      exact (ind_mono fun w => ⟨w.1, (a w.2).1.resolve_left lost, (a w.2).2⟩).trans le_self_add
  · cases e : r.2.1 with
    | none => exact zero_le
    | some t => exact ind_mono fun w => ⟨w.1, ⟨t, rfl, w.2.1⟩, w.2.2⟩

theorem ruled_le (spread : MostSpread) (hm : GoodMatrices) (Q m : ℕ) (keep : ∀ H k, Keeps Q H k c {}) (tells : Tells c False [])
    (asks : Law.Calls (!Sum.isLeft ·) c (32 * m)) : let N : Counts := ⟨Q, 32 * m + 1⟩
    Pr (flagged c) ≤ bits 217 + bits 300 + 32 * m * p.luck + Pr (gameAll (ruled p N) N.caps (Prod.fst <$> c)) := by
  intro N
  have bad : mean (ideal Stock.key) (fun key => ind (¬ Good key.1.2 ∨ ¬ Spread key.1.2)) ≤ 1 / 2 ^ 217 + .ofReal (bits 300) := by
    refine (mean_ind_or_le ..).trans (add_le_add (MoulinCores.Hash.bad_matrices hm) ?_)
    simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]
    rw [mean_ind]; exact spread
  have := Whole.lift (fun _ : Bytes => unif Out) (flagged c) (gameAll (ruled p N) N.caps (Prod.fst <$> c)) (pure False) (pure False) 1
    (((32 * m : ℕ) : ℝ≥0∞) * (1 / Fintype.card p.Toss) + (1 / 2 ^ 217 + .ofReal (bits 300))) fun g => by
      rw [fixed_false, add_zero, add_zero, one_mul, fixed_flagged, fixed_gameAll, ← add_assoc, ← mean_add_const]
      refine le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun key hk good => ?_) (add_le_add_right bad _)
      have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
        obtain ⟨a, -, s, hs, rfl⟩ := hk
        exact Stock.key_short hs
      rw [not_or, not_not, not_not] at good
      by_cases t : KeyTest key.2
      · exact good_le (N := N) c ⟨good.1, good.2, short.1, short.2, t⟩ (keep g key.pub) tells asks (Nat.lt_succ_self _)
      · exact (mean_le _ fun r hr => (ind_neg fun w => never_flagged t tells id _ r hr w.2).le).trans zero_le
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← law_eq_lazy,
    ← law_eq_lazy] at this
  have b := MoulinCores.Join.bits_pos 300
  have c : (0 : ℝ) < Fintype.card p.Toss := Nat.cast_pos.2 Fintype.card_pos
  have e : ((32 * m : ℕ) : ℝ≥0∞) * (1 / Fintype.card p.Toss) + (1 / 2 ^ 217 + .ofReal (bits 300)) = .ofReal (bits 217 + bits 300 + 32 * m * p.luck) := by
    rw [MoulinCores.Join.bits_ofNat 217, LargeTables.Profile.luck, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) b.le, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), add_comm]
    simp only [one_div, ENNReal.ofReal_inv_of_pos c, ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 ^ 217 by positivity),
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_ofNat]
  rw [e] at this
  rw [add_comm]
  have b' := MoulinCores.Join.bits_pos 217
  have l : 0 ≤ p.luck := by rw [LargeTables.Profile.luck]; positivity
  exact toReal_le_add_ofReal (PMF.apply_ne_top _ _) (by positivity) this

end LargeFew.Ideal
