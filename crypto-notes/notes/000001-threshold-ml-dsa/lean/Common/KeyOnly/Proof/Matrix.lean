import Common.KeyOnly.Statement.Matrix
import Common.KeyOnly.Proof.Top
/-! # Any distribution of the seed and the matrix: proof -/
noncomputable section
namespace Common.KeyOnly.OnKeys
open Classical Function Hop
open scoped ENNReal
variable (F : Signer) (C : Caps) (ι : PMF Key) (A : Forger F)
def forging : P Prop := do
  let k ← sample ι; let a ← toNma F A k.pub
  accepts call 55 k.pub.pk a.1 a.2
def clashing : P Prop := do
  let k ← sample ι; let o ← call k.pub.pk.encode
  let r ← A.serve (simHost F k.pub) (F.simStart, [], fun _ => none)
  let l ← seen (points k.pub.pk (take 64 o) (r.1.1 :: r.2.2.1))
  pure (∃ a ∈ l, ∃ b ∈ l, take 64 a.2 = take 64 b.2 ∧ a.1 ≠ b.1)
def looping : P Prop := do
  let k ← sample ι; let o ← call k.pub.pk.encode
  pure (take 64 o = k.pub.pk.encode.take 64)

variable (g : Bytes → Out)
theorem fixed_forging : fixed (V := fun _ => Out) g (forging F ι A) True =
    mean ι fun k => mean (simRun F A g k.pub) fun r => ind (acc g k.pub.pk r.1.1 r.1.2) := by
  simp only [forging, toNma, fixed_bind, fixed_sample, fixed_map, fixed_accepts (fixed_call g), bind_true, pure_true,
    mean_map', simRun]
theorem fixed_clashing : fixed (V := fun _ => Out) g (clashing F ι A) True =
    mean ι fun k => mean (simRun F A g k.pub) fun r => ind (Clash g k.pub.pk (r.1.1 :: r.2.2.1)) := by
  simp only [clashing, fixed_bind, fixed_sample, fixed_call, fixed_seen, PMF.pure_bind, fixed_pure, bind_true, pure_true,
    simRun, Clash, tr, List.mem_map, exists_exists_and_eq_and]
theorem fixed_looping : fixed (V := fun _ => Out) g (looping ι) True = mean ι fun k => ind (Self g k.pub.pk) := by
  simp only [looping, fixed_bind, fixed_sample, fixed_call, PMF.pure_bind, fixed_pure, bind_true, pure_true, Self, tr]
variable {F C ι} {good : Key → Prop} {Φ : ℝ → ℝ} {κ c d : ℝ}
theorem fixed_swap (close : Close F C good Φ) (ratio : RatioLe (.ofReal κ) F.key ι) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (line : ∀ x, 0 ≤ x → Φ x ≤ c * x + d) : fixed (V := fun _ => Out) g (written F C A) True ≤
    .ofReal c * .ofReal κ * (fixed (V := fun _ => Out) g (forging F ι A) True + fixed (V := fun _ => Out) g (clashing F ι A) True +
      fixed (V := fun _ => Out) g (looping ι) True) + (.ofReal d + F.key.toOuterMeasure {k | ¬ good k}) := by
  rw [fixed_written, fixed_forging, fixed_clashing, fixed_looping, ← mean_add, ← mean_add, ← add_assoc, ← mean_ind]
  refine (mean_le_add_bad _ (B := fun k => ¬ good k)
    (g' := fun k => .ofReal c * mean (simRun F A g k.pub) (fun r => ind (wins g k.pub.pk r.1 r.2.2)) + .ofReal d)
    (fun _ => measure_le_one ..) fun k _ hk => ?_).trans ?_
  · have h := (close (fun ct => g (List.ofFn ct)) k (around g F k.pub.pk A) (not_not.1 hk)).trans (line _ ENNReal.toReal_nonneg)
    rw [sim_eq] at h
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top (simRun F A g k.pub) _), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (by positivity) hd]
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..))).ge.trans
      (ENNReal.ofReal_le_ofReal h)
  · rw [mean_add_const, mean_mul, mul_assoc]
    gcongr
    exact (ratio.mean_le _).trans (by gcongr; exact mean_mono _ fun k _ => sim_le F A g k.pub)

theorem looping_le : Pr (looping ι) ≤ 1 / 2 ^ 512 := by
  have : law (looping ι) (fun _ => none) True ≤ 1 / 2 ^ 512 := by
    refine mean_le ι (g := fun k => law _ _ True) fun k _ => ?_
    refine le_trans (le_of_eq ?_) ((mean_take_set 64 (by norm_num) {k.pub.pk.encode.take 64} 1 (by simp)).trans (le_of_eq ?_))
    · exact mean_congr _ fun o _ => pure_true _
    · norm_num
  refine (ENNReal.toReal_mono (by simp) this).trans (le_of_eq ?_); simp
/-- The written game, bounded by key-only forgery and two events on the hash. -/
theorem swap {l : List Stage} (ok : ∀ s ∈ l, s.Ok) (close : Close F C good (chain l)) (hκ : 0 ≤ κ)
    (ratio : RatioLe (.ofReal κ) F.key ι) {y : ℝ} (hy : 0 < y)
    (bound : κ * (Pr (forging F ι A) + Pr (clashing F ι A) + 1 / 2 ^ 512) ≤ y) :
    Pr (written F C A) ≤ chain l y + (F.key.toOuterMeasure {k | ¬ good k}).toReal := by
  obtain ⟨-, -, c, d, hc, hd, line, touch⟩ := tangent ok hy
  have h := Whole.lift (fun _ : Bytes => unif Out) _ _ _ _ _ _ fun g => fixed_swap A g close ratio hc hd line
  simp only [← Ladder.law_eq_lazy] at h
  have top (p : P Prop) : law p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  have bad := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one F.key {k | ¬ good k})
  have t1 := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) (ENNReal.ofReal_ne_top (r := κ)))
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨top (forging F ι A), top (clashing F ι A)⟩, top (looping ι)⟩)
  have t2 := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top (r := d), bad⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1, t2⟩) h
  rw [ENNReal.toReal_add t1 t2, ENNReal.toReal_add ENNReal.ofReal_ne_top bad, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨top _, top _⟩) (top _), ENNReal.toReal_add (top _) (top _),
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hκ, ENNReal.toReal_ofReal hd] at h
  have e' := looping_le (ι := ι)
  generalize (1 : ℝ) / 2 ^ 512 = u at *
  unfold Pr at *
  nlinarith [mul_le_mul_of_nonneg_left bound hc, mul_le_mul_of_nonneg_left e' (mul_nonneg hc hκ)]
omit g
section Clash
variable {σ α : Type} (ι : PMF Key) (s₀ : σ) (h : Public → (x : Bytes ⊕ F.Call) → σ → P (Two (fun _ => Out) F.Reply x × σ))
  (log : σ → List Bytes)
def clashOf : P Prop := do
  let k ← sample ι; let o ← call k.pub.pk.encode
  let r ← A.serve (h k.pub) s₀
  let l ← seen (points k.pub.pk (take 64 o) (r.1.1 :: log r.2))
  pure (∃ a ∈ l, ∃ b ∈ l, take 64 a.2 = take 64 b.2 ∧ a.1 ≠ b.1)
def opening : P (Unit × Public × Out × σ) := do
  let k ← sample ι; let o ← call k.pub.pk.encode; pure ((), k.pub, o, s₀)
def watched : Game Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig) :=
  .on (fun _ => unif Out) (opening ι s₀) (carry h) fun _ _ => pure true
theorem clash_le (tab : σ → Table) (left : ∀ k x s, h k (.inl x) s = (·, s) <$> read (tab s) x) {j N : ℕ} (start : log s₀ = [])
    (right : ∀ k x s n, Law.Spends (fun _ => true) (h k (.inr x) s) (j + (log s).length + n) fun r m => (log r.2).length + n ≤ m)
    {v : Gains} (sends : Sends Sum.isLeft (fun _ : Unit => A) N) (bounds : v.Bounds Sum.isLeft fun _ : Unit => A) :
    Pr (clashOf A ι s₀ h log) ≤ v.collide 1 (N * j + 3) (1 / 2 ^ 512) := by
  let pts (a : Bytes × Sig) (s : Public × Out × σ) := points s.1.pk (take 64 s.2.1) (a.1 :: log s.2.2)
  let mark (_ : Bytes) (y : Out) := take 64 y
  let last (a : Bytes × Sig) (s : Public × Out × σ) : P Bool :=
    (fun l => @decide (¬ Apart mark l) (propDecidable _)) <$> reads ((pts a s).filter fun _ => true)
  have el (a s) : ((watched ι s₀ h).ending (fun _ => true) pts fun _ l => ¬ Apart mark l).last a s = lower (last a s) :=
    (Hop.via_map (fun z => call (R := Two Nothing fun _ : Bytes => Out) (Sum.inr z)) (reads _) _).symm
  have e : (watched ι s₀ h).ending (fun _ => true) pts (fun _ l => ¬ Apart mark l) =
      Game.on (fun _ => unif Out) (opening ι s₀) (carry h) last :=
    congrArg (fun l => ({ watched ι s₀ h with last := l } : Game Unit (Two (fun _ : Bytes => Out) F.Reply) (Bytes × Sig)))
      (funext₂ el)
  have own : ((watched ι s₀ h).ending (fun _ => true) pts fun _ l => ¬ Apart mark l).Own (hashes F) (onSide fun _ => true)
      (fun _ => A) (N * j + 3) := by
    refine (Hop.Pass.owns _ _ _ _ _ _ _ _ _ _ _ _ N sends).2.1 (fun (s : Public × Out × σ) m => m * j + (log s.2.2).length + 2) _ ⟨fun _ => ?_, ?_, ?_⟩
    · exact spends_lower fun k _ => ⟨by show 1 ≤ _; omega, fun o => by show N * j + (log s₀).length + 2 ≤ _ - 1; rw [start]; simp⟩
    · rintro (x | x) s m hx
      · exact absurd rfl hx
      · exact spends_lower (spends_bind (spends_mono (right s.1 x s.2.2 (m * j + 2)) (le_of_eq (by ring)) fun r a b le y => by
          show m * j + (log r.2).length + 2 ≤ b; omega))
    · intro a s m
      refine el a s ▸ calls_of_spends (spends_lower (spends_true ((calls_reads _).map.mono ((List.length_filter_le ..).trans ?_))))
      simp only [pts, points, List.length_cons, List.length_map]; omega
  have := (((Hop.Rule.collides Hop.plays Hop.fixes Hop.splits _ _ _ _ (watched ι s₀ h) (hashes F) (fun _ => true)
    fun _ => A).2 v 1 (N * j + 3) ?_ bounds).1 _ mark (1 / 2 ^ 512) (by positivity) ?_).2 pts
  · refine le_trans (le_of_eq ?_) (this own).1
    refine Eq.trans ?_ (congrArg (Game.chance · fun _ => A) e).symm
    rw [(Hop.fixes ..).2.1]
    refine (lazy_same fun g => ?_).symm
    simp only [play, opening, clashOf, last, bind_assoc, pure_bind, fixed_bind, fixed_sample, fixed_call, PMF.pure_bind,
      fixed_carry, PMF.bind_map, fixed_map, fixed_reads, fixed_seen, PMF.pure_map, fixed_pure, List.filter_true, comp_def, PMF.bind_bind]
    refine mean_congr ι fun k _ => mean_congr (fixed (V := fun _ => Out) g (A.serve (h k.pub) s₀)) fun r _ => ?_
    rw [pure_true, ← mean_ind_eq, mean_pure]
    refine ind_congr ?_
    simp only [decide_eq_true_iff, Apart, List.forall_mem_map, List.mem_map, exists_exists_and_eq_and, pts, mark]
    push Not
    simp only [exists_exists_and_eq_and]
  · rintro (x | x) s hx
    · refine ⟨lower (read (tab s.2.2) x), ?_, fun k => ?_⟩
      · show lower (carry h (.inl x) s) = _
        unfold carry; rw [left]; unfold read; cases tab s.2.2 x <;> rfl
      · unfold read; cases tab s.2.2 x with
        | none => exact ⟨le_rfl, fun _ => trivial⟩
        | some o => trivial
    · cases hx
  · intro z z' y' _ _ _
    refine (mean_ind _ _).ge.trans ((mean_take_set 64 (by norm_num) {take 64 y'} 1 (by simp)).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; norm_num
end Clash

theorem anyMatrix : AnyMatrix := by
  intro F C μ χ good l κ y A v N w ok close hκ ratio hε light sends bounds hy W bound
  have e : Pr (forging F (idealOn μ χ) A) = W.nma true χ 55 (toNma F A) := by
    refine Eq.trans ?_ (Ladder.nma_eq (W := W) true χ 55 (toNma F A)).symm
    rw [← Ladder.rom_pr]
    refine Ladder.Same.pr ?_ _
    refine Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun a => ?_)
    exact Ladder.Same.trans (Ladder.Same.sample_bind _ _ _) (Ladder.Same.right _ fun s => Ladder.Same.sample_pure _ _)
  refine near_mono (near_bare C A (p := fun b => if b then written F C A else game F C A) false (fun b g => ?_)
    (some_key.map (·, F.start, [])) (profile_relaying C (toRedraw F C).last) (steps_relaying C light.step _ fun a s =>
      (Prog.Calls.accepts calls_look ..).map.mono (by omega)) hε sends bounds) (swap A ok close hκ ratio hy ?_)
  · cases b
    · exact played_false ..
    · exact played_true ..
  · have := clash_le A (idealOn μ χ) (F.simStart, [], fun _ => none) (simHost F) (·.2.1) (·.2.2) (fun _ _ _ => rfl) rfl
      (spends_simHost light.sim) sends bounds
    rw [e]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right this _) _) hκ) bound
end Common.KeyOnly.OnKeys
