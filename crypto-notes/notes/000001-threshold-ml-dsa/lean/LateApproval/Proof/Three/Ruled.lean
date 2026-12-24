import LateApproval.Proof.Three.Defs
import MoulinTables.Proof.Ruled.Top
import MoulinTables.Proof.Use.Strong
import MoulinTables.Proof.Spread
import MoulinCores.Proof.Matrices

/-! # Three rounds: the game is at most the strict game of the signer with rules -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical MoulinTables MoulinTables.Ruled
open MoulinCores (bits Good)
open MoulinCores.Hash (fixed_served)
open scoped ENNReal
variable {p : Profile} {α : Type} {g : Bytes → Out} {key : Key} {N : Counts}

/-- The honest preparers keep the strong rules, and their book stays linked to the record. -/
theorem abides_linked (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p α) (H : Bytes → Out) (k : Public) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) :
    Abides (strongUser Q H k) (fun o s => o.2.Sound C C' ∧ Linked C' H k o.2 s) (around C C' Q A) {} :=
  Abides.serve (M := strongUser Q H k) (fun B s => B.Sound C C' ∧ Linked C' H k B s) _ (fun x B s h => by
    rcases x with x | x
    · exact fun _ _ => h
    · show Abides _ _ (Book.step C C' Q x B) s
      unfold Book.step
      split
      · next k' e => exact h.2.key k' e ▸ (follows_strong ok hC hf).act ok hC hf h.1 h.2 x
      · split
        · simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
          exact ⟨fun _ => h, fun _ => ⟨trivial, fun r _ ⟨_, g, e⟩ => e ▸ ⟨h.1.fades (.grow h.1.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e),
            { h.2 with
              key := fun k' z => g.elim (fun g => by cases g.symm.trans z) fun g => Option.some.inj (z.symm.trans g)
              masks := { h.2.masks with } }⟩⟩⟩
        · exact h) A {} {} ⟨Book.Sound.first ok hC hf, by simp, by simp, by simp, by simp, by simp, rfl, by simp, by simp, ⟨by simp, by simp⟩, by simp⟩

/-- Each end of a run beside the vault with its record is lost, or meets what the rules promise. -/
theorem abides_run {P : α → Seen₃ p → Prop} {c : Code p α} {s : St p × (Name → Toss)} (h : Abides (strongUser N.tries g key.pub) P c s.1.seen) :
    ∀ r ∈ (lawWith (withHash g (eager g key N)) c s).support, r.2.1.lost ∨ P r.1 r.2.1.seen := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .inr h
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [(PMF.mem_support_pure_iff ..).1 hy] at hr; exact ih _ (h _ rfl) r hr
    by_cases go : s.1.Goes N x
    swap
    · rw [withHash, eager_no go, PMF.mem_support_pure_iff] at hy
      subst hy
      exact .inl (lawWith_inv (Inv := fun s : St p × (Name → Toss) => s.1.lost) (fun x s l r hr => (eager_step x s r hr).1 l) _ trivial r hr)
    by_cases pl : Plain x
    · rw [withHash, eager_plain pl go] at hy
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      exact ih _ (h.2 z.1 _ ⟨[], other_gives pl hz, (other_mem pl hz).1⟩) r hr
    · cases x
      case coin j =>
        rw [withHash, eager_coin go] at hy
        obtain ⟨κ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact ih _ (h.2 () _ ⟨[], trivial, rfl⟩) r hr
      case complete l =>
        rw [withHash, eager_complete go] at hy
        obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
        exact ih _ (h.2 _ _ ⟨o, by simpa only [Seen.Gives, zero_add] using fill_mem g key.pub _ _ o ho, rfl⟩) r hr
      all_goals exact (pl trivial).elim

/-- A pass in the record is a pass in the book. -/
theorem released_of {C' : Finset p.Party} {k : Public} {B : Book p} {s : Seen₃ p} (h : Linked C' g k B s) {msg : Bytes} (w : Passed s msg) :
    Released B msg := by
  obtain ⟨n, e, he, a, b⟩ := w
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 fun z => by rw [h.none n z] at he; cases he
  obtain ⟨ps, u, -⟩ := h.some n r hr
  obtain rfl := Option.some.inj (u.symm.trans he)
  exact ⟨n, r, hr, a, b⟩

variable (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig))
theorem fixed_but (E : Book p → Bytes → Prop) : fixed (V := fun _ => Out) g (but C C' Q E A) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (withHash g (Vault.answer key)) (around C C' Q A) {})
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2.key ≠ none ∧ ¬ E r.1.2 r.1.1.1) := by
  have e (key : Key) : (fun x s => fixed (V := fun _ => Out) g (keeper (p := p) key x s)) = withHash g (Vault.answer key) := by
    funext x s; rcases x with x | x
    · rfl
    · exact fixed_sample g _
  simp only [but, fixed_bind, fixed_sample, bind_true, fixed_served, e, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    PMF.pure_bind, fixed_pure, pure_true]
theorem fixed_strictAll : fixed (V := fun _ => Out) g (strictAll (ruled p N) N.caps excused (Prod.fst <$> around C C' Q A)) True =
    mean (ideal Stock.key) fun key => mean (lawWith (withHash g (signer g key N)) (around C C' Q A) (some ({}, {}), []))
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ ¬ ∃ t ∈ r.2.1, Passed t.1 r.1.1.1) := by
  have e (key : Key) : (fun x s => fixed (V := fun _ => Out) g (hostAll (ruled p N) N.caps key x s)) = withHash g (signer g key N) := by
    funext x s; rcases x with x | x <;> rfl
  simp only [strictAll, recompute, excused, fixed_bind, fixed_sample, bind_true, fixed_served, e, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    fixed_digest (g := g) (h := call) (f := g) (fun _ => rfl), fixed_call, PMF.pure_bind, fixed_pure, pure_true, mean_lawWith_map]

theorem good_le {n : ℕ} (good : GoodKey key) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
    (hc : Law.Calls (!Sum.isLeft ·) (around C C' N.tries A) n) (room : n < N.calls) :
    mean (lawWith (withHash g (Vault.answer key)) (around C C' N.tries A) {})
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2.key ≠ none ∧ ¬ Released r.1.2 r.1.1.1)) ≤
    mean (lawWith (withHash g (signer g key N)) (around C C' N.tries A) (some ({}, {}), []))
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ ¬ ∃ t ∈ r.2.1, Passed t.1 r.1.1.1)) + n * (1 / 2 ^ 512) := by
  have rules := abides_linked C C' N.tries A g key.pub ok hC hf
  refine (real_le (N := N) (fun r : (Bytes × Sig) × Book p => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2.key ≠ none ∧ ¬ Released r.2 r.1.1)) _ {} 0 n
    rules.keeps hc ((zero_add n).trans_lt room) id).trans ?_
  refine le_trans ?_ (add_le_add ((eager_le good (fun (r : (Bytes × Sig) × Book p) s _ => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ s.keyed ∧ ¬ Passed s r.1.1))
    _ {} 0 (fun e => e.elim id id) (Nat.zero_le _)).trans (mean_mono _ fun r _ => ?_)) (hit_le (g := g) (key := key) (N := N) hc))
  · rw [← mean_add]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨a, -⟩ := tied_run C C' N.tries A r hr
    have b := abides_run (s := ({}, 0)) rules r hr
    by_cases lost : r.2.1.lost
    · rw [if_pos lost]; exact zero_le
    by_cases hit : r.2.1.hit
    · rw [if_neg lost, ind_pos hit]; exact (ind_le_one _).trans le_add_self
    · rw [if_neg lost, if_neg (not_or.2 ⟨lost, hit⟩)]
      exact (ind_mono fun w => ⟨w.1, (a w.2.1).resolve_left lost, fun m => w.2.2 (released_of (b.resolve_left lost).2 m)⟩).trans le_self_add
  · cases e : r.2.1 with
    | none => exact zero_le
    | some t => exact ind_mono fun w => ⟨w.1, ⟨t, rfl, w.2.1⟩, fun ⟨_, e, z⟩ => w.2.2 (Option.some.inj e ▸ z)⟩

/-- The rules never refuse, bad keys and matrices are paid for, and so is a guess of a coin. -/
theorem ruled_le (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (m : ℕ) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f)
    (asks : Law.Calls (!Sum.isLeft ·) (around C C' Q A) (32 * m)) : let N : Counts := ⟨Q, 32 * m + 1⟩
    Pr (but C C' Q Released A) ≤ bits 217 + bits 300 + 32 * m * bits 512 +
      Pr (strictAll (ruled p N) N.caps excused (Prod.fst <$> around C C' Q A)) := by
  intro N
  have bad : mean (ideal Stock.key) (fun key => ind (¬ Good key.1.2 ∨ ¬ Spread key.1.2)) ≤ 1 / 2 ^ 217 + .ofReal (bits 300) := by
    refine (mean_ind_or_le ..).trans (add_le_add (MoulinCores.Hash.bad_matrices MoulinCores.goodMatrices) ?_)
    simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]
    rw [mean_ind]; exact mostSpread
  have := Whole.lift (fun _ : Bytes => unif Out) (but C C' Q Released A) (strictAll (ruled p N) N.caps excused (Prod.fst <$> around C C' Q A))
    (pure False) (pure False) 1 (((32 * m : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) + (1 / 2 ^ 217 + .ofReal (bits 300))) fun g => by
      rw [fixed_false, add_zero, add_zero, one_mul, fixed_but, fixed_strictAll, ← add_assoc, ← mean_add_const]
      refine le_trans (mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun key hk good => ?_) (add_le_add_right bad _)
      have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
        obtain ⟨a, -, s, hs, rfl⟩ := hk
        exact Stock.key_short hs
      rw [not_or, not_not, not_not] at good
      by_cases t : KeyTest key.2
      · exact good_le (N := N) C C' A ⟨good.1, good.2, short.1, short.2, t⟩ ok hC hf asks (Nat.lt_succ_self _)
      · exact (mean_le _ fun r hr => (ind_neg fun w => w.2.1 (never_stored C C' Q A t r hr)).le).trans zero_le
  rw [one_mul, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero, add_zero, ← law_eq_lazy,
    ← law_eq_lazy] at this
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

end LateApproval.Three
