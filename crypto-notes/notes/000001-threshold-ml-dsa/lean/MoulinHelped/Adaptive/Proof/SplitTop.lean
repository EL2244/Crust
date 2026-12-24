import MoulinHelped.Adaptive.Proof.SplitTopA
/-! # Shares that disagree at some time: the bound from its parts -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Apart (Went plays)
open MoulinHelped.Adaptive.Liar (val_mono val_plus val_mul Twice val_torn torn_mem along cutAt val_le_along along_le)
open scoped ENNReal
variable {G : Setup} {α β : Type} {g : Oracles}

theorem val_tsum {Q σ ι : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (f : ι → α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a z => ∑' i, f i a z) p s = ∑' i, val h (f i) p s := Liar.mean_tsum ..
theorem tries_one {s : State G} {k I I' m} (h : Tries g s k I m) (h' : Tries g s k I' m) : I = I' := by
  obtain ⟨a, ha, -, e, -⟩ := h
  obtain ⟨a', ha', -, e', -⟩ := h'
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  exact Option.some.inj (e.symm.trans e')
/-- All moves that try step k cost at most one for each run. -/
theorem tries_le (tolls : Tolls) (fit : G.Fit) (k : ℕ) (A : Prog (Act G) Act.Reply α) : ∑' t, ∑' I, val (flags g)
    (fun o z => if ∃ m ∈ o.bind shotOf, Tries g z.1.1.s k I m then 400 / 2 ^ 346 else 0) (cutAt t A) ((.init, ()), false) ≤
      400 / 2 ^ 346 * G.maxRuns := by
  obtain ⟨Ψ, start, drop⟩ := tolls G g k fit
  let j (x : Act G) (z : Flagged G) : ℝ≥0∞ := if ∃ I, ∃ m ∈ shotOf x, Tries g z.1.1.s k I m then 1 else 0
  have sum := along_le (h := flags g) (j := j) (fun z => if Reach g z.1.1 then Ψ z.1.1 else ⊤) (fun x z r hr => by
    by_cases re : Reach g z.1.1
    · rw [if_pos re, if_pos (reach_step x z re r hr)]; exact drop x z.1.1 re _ (flags_mem hr).1
    · rw [if_neg re]; exact le_top) A ((.init, ()), false)
  rw [if_pos (show Reach g Stand.init from .refl)] at sum
  refine le_trans ?_ (mul_le_mul_right (sum.trans start) _)
  rw [along, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun t => ?_
  rw [← val_tsum, ← val_mul]
  refine val_mono (fun o z => ?_) ..
  by_cases c : ∃ I, ∃ m ∈ o.bind shotOf, Tries g z.1.1.s k I m
  · obtain ⟨I, m, hm, tr⟩ := c
    obtain ⟨x, rfl, hx⟩ := Option.bind_eq_some_iff.1 hm
    rw [tsum_eq_single I fun I' ne => if_neg fun ⟨m', hm', tr'⟩ => ne (tries_one (Option.some.inj (hm'.symm.trans hm) ▸ tr') tr),
      Option.elim, show j x z = 1 from if_pos ⟨I, m, hx, tr⟩, mul_one]
    exact ind_le fun _ => le_rfl
  · exact (ENNReal.tsum_eq_zero.2 fun I => if_neg fun h => c ⟨I, h⟩).trans_le zero_le
theorem price_le (n s : ℝ≥0∞) : 3 * (s * (400 / 2 ^ 346 * n)) ≤ n * s / 2 ^ 335 := by
  have : (3 * (400 / 2 ^ 346) : ℝ≥0∞) ≤ (2 ^ 335)⁻¹ := by
    rw [Liar.inv_pow 335 11, ← mul_div_assoc, div_eq_mul_inv]
    exact mul_le_mul_left (by norm_num) _
  calc 3 * (s * (400 / 2 ^ 346 * n)) = n * s * (3 * (400 / 2 ^ 346)) := by ring
    _ ≤ _ := by rw [div_eq_mul_inv (n * s)]; exact mul_le_mul_right this _

/-- A miss is decided at some set that may still fall. -/
def Pending (z : Stand G) : Prop := ∃ D, Open z D ∧ ∃ k ∈ [2, 4, 5], Latent z D k
theorem open_self {z : Stand G} (t : z.Tidy) (c : z.Capped) : Open z z.fallen := ⟨subset_rfl, t.bears, c⟩
theorem splitsEver_of (both : WrapsBoth) (split : ∀ (G : Setup) (z : Stand G), z.Split → SpoiltAt z.fallen z.s) (shows : Shows) (mirrors : Mirrors)
    (backs : Backs) (caps : Caps) (narrows : Narrows) (fells : Fells) (fills : Fills) (tolls : Tolls) (nices : ∀ [Bad], Nices)
    (wholes : ∀ [Bad], Wholes) (rates : ∀ [Bad], Rates) : SplitsEver := by
  intro G α g A fit
  let z₀ : Twice G := (((.init, ()), false), false)
  let live (z : Twice G) : Prop := z.1.2 = false ∧ z.1.1.1.Capped
  let Φ (z : Twice G) : ℝ≥0∞ := if live z ∧ ¬ Odd z.1.1.1 ∧ (z.2 = true ∨ Pending z.1.1.1) then 1 else 0
  let odd (z : Flagged G) : ℝ≥0∞ := if z.2 = false ∧ Odd z.1.1 then 1 else 0
  let hit (k i : ℕ) (I : SessionId G) (o : Option (Act G)) (z : Flagged G) : ℝ≥0∞ :=
    if z.2 = false ∧ ∃ m ∈ o.bind shotOf, Hits g z.1.1 k i I m then 1 else 0
  let jump (x : Act G) (z : Twice G) : ℝ≥0∞ := odd z.1 + ∑ k ∈ ({2, 4, 5} : Finset ℕ), ∑ i ∈ range G.sets, ∑' I, hit k i I (some x) z.1
  have zero {β : Type} (B : Prog (Act G) Act.Reply β) : val (tornHost g) (fun _ z => odd z.1) B z₀ = 0 :=
    (val_torn (fun _ => odd) B z₀).trans (odd_never both mirrors fells fit nices wholes B)
  have pend {z : Stand G} (no : ¬ Odd z) {D} (op : Open z D) (b : BrokenAt D z.s) : Pending z :=
    ⟨D, op, shows G z D (not_not.1 fun c => no ⟨D, op, .inl c⟩) b⟩
  have first : val (tornHost g) (fun _ => Φ) A z₀ ≤ Φ z₀ + along (tornHost g) jump A z₀ := by
    refine val_le_along (fun z : Twice G => Reach g z.1.1.1) Φ (fun _ _ _ => le_rfl) (fun x z re r hr => ?_) A z₀ .refl
    obtain ⟨m, f, e⟩ := torn_mem hr
    obtain ⟨y, hy, ey⟩ := (PMF.mem_support_map_iff ..).1 m
    rw [Apart.plays_eq] at hy
    have ez : y.2 = r.2.1.1.1 := congrArg (·.2.1) ey
    have w : Went g z.1.1.1 r.2.1.1.1 := ez ▸ Apart.went_of hy
    have re' : Reach g r.2.1.1.1 := re.tail w
    refine ⟨re', ind_le fun ⟨lv, no, c⟩ => ?_⟩
    have back {D} (op : Open r.2.1.1.1 D) : Open z.1.1.1 D := ⟨w.fallen.trans op.1, op.2.1, fun D' h => caps G g x _ y hy D' (ez ▸ op.2.2 D' h)⟩
    have lv' : live z := ⟨f lv.1, fun D s => (back (open_self re'.tidy lv.2)).2.2 D (s.trans w.fallen)⟩
    by_cases o : Odd z.1.1.1
    · exact (if_pos ⟨lv'.1, o⟩).ge.trans (le_self_add.trans le_add_self)
    by_cases p : z.2 = true ∨ Pending z.1.1.1
    · exact (if_pos ⟨lv', o, p⟩).ge.trans le_self_add
    obtain ⟨p1, p2⟩ := not_or.1 p
    obtain ⟨D, op, k, hk, la⟩ : Pending r.2.1.1.1 := c.elim (fun t => by
      have sp : r.2.1.1.1.Split := by simpa [e, p1] using t
      have op := open_self re'.tidy lv.2
      exact pend no op (not_not.1 fun b => no ⟨_, op, .inr ⟨b, split G _ sp⟩⟩)) id
    obtain ⟨I, m, hm, fi⟩ := (backs G g x z.1.1.1 fit re y hy D k hk (ez ▸ op.1) op.2.1 (not_not.1 fun c => o ⟨D, back op, .inl c⟩)
      (ez ▸ la)).resolve_left fun l => p2 ⟨D, back op, k, hk, l⟩
    obtain ⟨i, hi, op', fi'⟩ := narrows G g _ D k I m fit re (back op) fi
    refine le_trans ?_ (le_add_self.trans le_add_self)
    refine le_trans ?_ (single_le_sum (f := fun k => ∑ i ∈ range G.sets, ∑' I, hit k i I (some x) z.1) (fun _ _ => zero_le)
      (show k ∈ ({2, 4, 5} : Finset ℕ) by simpa using hk))
    refine le_trans ?_ (single_le_sum (f := fun i => ∑' I, hit k i I (some x) z.1) (fun _ _ => zero_le) (mem_range.2 hi))
    exact (if_pos ⟨lv'.1, m, hm, op', fun b => p2 (pend o op' b), fi'⟩).ge.trans (ENNReal.le_tsum (f := fun I => hit k i I (some x) z.1) I)
  have none : Φ z₀ = 0 := if_neg fun ⟨_, _, h⟩ => h.elim nofun fun ⟨_, _, _, _, _, h, _⟩ => nomatch h
  refine (val_mono (f' := fun _ z => odd z.1 + Φ z) (fun o z => ind_le fun c => ?_) ..).trans ?_
  · by_cases o : Odd z.1.1.1
    exacts [(if_pos ⟨c.1, o⟩).ge.trans le_self_add, (if_pos ⟨⟨c.1, c.2.2⟩, o, .inl c.2.1⟩).ge.trans le_add_self]
  rw [val_plus, zero, zero_add]
  by_cases sets : G.sets = 0
  · refine first.trans ?_
    simp only [none, zero_add, jump, sets, range_zero, sum_empty, sum_const_zero, add_zero, along]
    refine (ENNReal.tsum_eq_zero.2 fun t => le_antisymm (le_of_le_of_eq (val_mono (fun o z => ?_) ..) (zero (cutAt t A))) zero_le).trans_le zero_le
    cases o; exacts [zero_le, le_rfl]
  by_cases small : G.maxRuns ≤ 2 ^ 340
  swap
  · refine (Up.mean_le (c := 1) _ fun _ _ => ind_one).trans ?_
    rw [ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul]
    refine le_trans ?_ (le_mul_of_one_le_right zero_le (by exact_mod_cast Nat.pos_of_ne_zero sets))
    refine (pow_le_pow_right₀ one_le_two (show 335 ≤ 340 by decide)).trans ?_
    have := (Nat.cast_le (α := ℝ≥0∞)).2 (not_le.1 small).le
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  refine first.trans (le_trans ?_ (price_le _ _))
  rw [none, zero_add, along]
  refine (ENNReal.tsum_le_tsum (g := fun t => ∑ k ∈ ({2, 4, 5} : Finset ℕ), ∑ _i ∈ range G.sets, ∑' I, val (flags g)
    (fun o z => if ∃ m ∈ o.bind shotOf, Tries g z.1.1.s k I m then 400 / 2 ^ 346 else 0) (cutAt t A) ((.init, ()), false)) fun t => ?_).trans ?_
  · refine (val_mono (f' := fun o z => odd z.1 + ∑ k ∈ ({2, 4, 5} : Finset ℕ), ∑ i ∈ range G.sets, ∑' I, hit k i I o z.1) (fun o z => ?_) ..).trans ?_
    · cases o; exacts [zero_le, le_rfl]
    rw [val_plus, zero, zero_add, val_torn (fun o z => ∑ k ∈ ({2, 4, 5} : Finset ℕ), ∑ i ∈ range G.sets, ∑' I, hit k i I o z), val_sum]
    refine sum_le_sum fun k hk => ?_
    rw [val_sum]
    refine sum_le_sum fun i _ => ?_
    rw [val_tsum]
    exact ENNReal.tsum_le_tsum fun I => strike_le both mirrors fells fit fills rates small (by simpa using hk) i I _
  · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [nsmul_eq_mul]; rfl)
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    exact (sum_le_card_nsmul _ _ _ fun _ _ => tries_le tolls fit k A).trans_eq (by rw [card_range, nsmul_eq_mul])
end MoulinHelped.Adaptive.Rift
