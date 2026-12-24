import LateApproval.Proof.Two.Plan
import MoulinTables.Proof.Two.Ruled
import MoulinTables.Proof.Two.Use.Strong
import MoulinTables.Proof.Spread
import MoulinCores.Proof.Matrices

/-! # Two rounds: the game is at most the strict game of the signer with rules -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Function Classical
open MoulinTables (Counts GoodKey Spread KeyTest Name Toss mostSpread)
open MoulinTables.Two MoulinTables.Two.Ruled
open MoulinTables.Ruled (withHash fill_mem)
open MoulinCores (bits Good)
open MoulinCores.Hash (fixed_served)
open scoped ENNReal
variable {p : Profile} {α : Type} {g : Bytes → Out} {key : Key} {N : Counts} {Q : ℕ}

/-- What holds at each end of code that keeps the rules holds beside the vault with its record, unless the run is lost. -/
theorem along_run {T : α → Seen₂ p → Prop} {c : Code p α} (s : St p × (Name → Toss)) (h : Along Q g key.pub T c s.1.seen) :
    ∀ r ∈ (lawWith (withHash g (eager g key N)) c s).support, r.2.1.lost ∨ T r.1 r.2.1.seen := by
  induction c generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact .inr h
  | draw q k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s (h b) r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · rw [(PMF.mem_support_pure_iff ..).1 hy] at hr; exact ih _ s h r hr
    by_cases go : s.1.Goes N x
    · by_cases pl : Plain x
      · rw [withHash, eager_plain pl go] at hy
        obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact ih _ (z.2, s.2) ((other_mem pl hz).1 ▸ h.2 z.1 [] (other_gives pl hz)) r hr
      · cases x
        case coin n _ =>
          rw [withHash, eager_coin go] at hy
          obtain ⟨κ, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
          exact ih () (s.1.made n, update s.2 n κ) (h.2 () [] trivial) r hr
        case complete l _ =>
          rw [withHash, eager_complete go] at hy
          obtain ⟨_, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
          obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
          exact ih _ (s.1.done l (s.2 l.coin) o, s.2) (h.2 _ o (by simpa only [Gives, zero_add] using fill_mem g key.pub _ _ o ho)) r hr
        all_goals exact (pl trivial).elim
    · rw [withHash, eager_no go] at hy; rw [(PMF.mem_support_pure_iff ..).1 hy] at hr
      exact .inl (lawWith_inv (Inv := fun s => s.1.lost) (fun x s i r hr => (eager_step x s r hr).1 i) _ trivial r hr)

variable (C C' : Finset p.Party) (Q)
/-- The book and the record of calls are linked at each end. -/
theorem along_around (ok : p.Ok) (hs : C ⊆ C') (hC : C'.card ≤ p.f) (A : Adversary p α) (H k) :
    Along Q H k (fun o s => Strong C C' H k o.2 s) (around C C' Q A) {} := by
  have key (B : Book p) (s : Seen₂ p) (h : Strong C C' H k B s) : Along Q H k (fun o s => Strong C C' H k o.2 s)
      (A.serve (fun | .inl x, B => (·, B) <$> hash x | .inr x, B => Book.step C C' Q x B) B) s := by
    induction A generalizing B s with
    | ret => exact h
    | draw _ f ih => exact fun b => ih b B s h
    | ask x f ih =>
      cases x with
      | inl x => exact ih _ B s h
      | inr x => exact (h.step ok hs hC x).bind fun o s h => ih o.1 o.2 s h
  exact key {} {} ⟨.first, .first ok hs hC, by constructor <;> simp, nofun⟩
/-- A list of the record with a pass is released in the book. -/
theorem released_of_passed {H k} {B : Book p} {s : Seen₂ p} (h : Link H k B s) {msg} (e : Passed s msg) : Released B msg := by
  obtain ⟨n, t, ht, rfl, pass⟩ := e
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (h.lists n t ht)
  obtain ⟨t', ht', m⟩ := h.records n r hr
  obtain rfl := Option.some.inj ((Option.mem_def.1 ht).symm.trans ht')
  exact ⟨n, r, hr, by rw [m.list], by_contra fun z => pass (m.open' z)⟩

variable (A : Adversary p (Bytes × Sig))
theorem fixed_but : fixed (V := fun _ => Out) g (but C C' Q Released A) True = mean (ideal Stock.key) fun key =>
    mean (lawWith (withHash g (Vault.answer key)) (around C C' Q A) {})
      fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2.key ≠ none ∧ ¬ Released r.1.2 r.1.1.1) := by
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
  simp only [strictAll, fixed_bind, fixed_sample, bind_true, fixed_served, e, fixed_accepts (g := g) (h := call) (f := g) (fun _ => rfl),
    fixed_recompute (g := g) (h := call) (f := g) (fun _ => rfl), PMF.pure_bind, fixed_pure, pure_true, mean_lawWith_map, excused]

theorem good_le {n : ℕ} (ok : p.Ok) (hs : C ⊆ C') (hC : C'.card ≤ p.f) (good : GoodKey key)
    (hc : Law.Calls (!Sum.isLeft ·) (around C C' N.tries A) n) (room : 2 * n < N.calls) :
    mean (lawWith (withHash g (Vault.answer key)) (around C C' N.tries A) {})
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ r.1.2.key ≠ none ∧ ¬ Released r.1.2 r.1.1.1)) ≤
    mean (lawWith (withHash g (signer g key N)) (around C C' N.tries A) (some ({}, {}), []))
      (fun r => ind (acc g key.pub.pk r.1.1.1 r.1.1.2 ∧ (∃ t ∈ r.2.1, t.1.keyed) ∧ ¬ ∃ t ∈ r.2.1, Passed t.1 r.1.1.1)) + n * (1 / 2 ^ 512) := by
  have along := along_around N.tries C C' ok hs hC A g key.pub
  refine (real_le (N := N) (fun r : (Bytes × Sig) × Book p => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ r.2.key ≠ none ∧ ¬ Released r.2 r.1.1)) _ {} 0 n
    along.keeps hc ((zero_add _).trans_lt room) id).trans ?_
  refine le_trans ?_ (add_le_add ((eager_le good (fun (r : (Bytes × Sig) × Book p) s _ => ind (acc g key.pub.pk r.1.1 r.1.2 ∧ s.keyed ∧ ¬ Passed s r.1.1))
    _ {} 0 (fun e => e.elim id id) (Nat.zero_le _)).trans (mean_mono _ fun r _ => ?_)) (hit_le (g := g) (key := key) (N := N) hc))
  · rw [← mean_add]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨a, -⟩ := tied_run C C' N.tries A r hr
    have b := along_run (N := N) ({}, 0) along r hr
    by_cases lost : r.2.1.lost
    · rw [if_pos lost]; exact zero_le
    by_cases hit : r.2.1.hit
    · rw [if_neg lost, ind_pos hit]; exact (ind_le_one _).trans le_add_self
    · rw [if_neg lost, if_neg (not_or.2 ⟨lost, hit⟩)]
      exact (ind_mono fun w => ⟨w.1, (a w.2.1).resolve_left lost, fun m => w.2.2 (released_of_passed (b.resolve_left lost).link m)⟩).trans le_self_add
  · cases e : r.2.1 with
    | none => exact zero_le
    | some t => exact ind_mono fun w => ⟨w.1, ⟨t, rfl, w.2.1⟩, fun ⟨_, z, m⟩ => w.2.2 (Option.some.inj z ▸ m)⟩

theorem stepRules : StepRules := by
  intro p C C' Q A h m ok hC hf calls N
  have asks := around_asks C C' Q calls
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
      · refine (good_le (N := N) C C' A ok hC hf ⟨good.1, good.2, short.1, short.2, t⟩ asks (by show _ < 32 * m + 1; omega)).trans ?_
        exact add_le_add_right (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) _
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

end LateApproval.Two
