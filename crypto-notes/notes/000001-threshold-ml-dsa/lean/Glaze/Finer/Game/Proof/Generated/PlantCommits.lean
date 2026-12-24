import Glaze.Finer.Game.Proof.Generated.PlantCommitsCode
-- A copy of `Glaze.Game.Proof.Generated.PlantCommits` for cells of 11 bits and more signers.
/-! # Honest commitments are uniform, and coins and fresh strings are drawn when they open -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Committing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing (Anew Host machine_of chance_eq ending)
variable {Γ : Setting} {R : ℕ} {σ α β γ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ Q q q' : ℕ}
  {μ : PMF (Strings Γ.ρ)} {u : Mach Γ R} {ω : Strings Γ.ρ} {T : Spots Γ.ρ} {k k' : Core Γ.ρ} {L ε : ℝ≥0∞}

section
variable (C R₀ Q q)
def Fits (u : Mach Γ R) : Strings Γ.ρ → Spots Γ.ρ → Prop := Fit Q q (Waits C (core u)) (core u).pub
/-- The largest value of a state of level 1 that fits `u` and `ω`, and zero if there is none. -/
def best (u : Mach Γ R) (ω : Strings Γ.ρ) (F : Mach Γ R → ℝ≥0∞) : ℝ≥0∞ := ⨆ T, ⨆ _ : Fits C Q q u ω T, F (lower u ω T)
structure Inv (μ : PMF (Strings Γ.ρ)) (k : Core Γ.ρ) : Prop where
  tidy : Tidy R₀ k
  blind : Blind μ (Waits C k)
/-- What new strings and the calls to come can cost. -/
def left (k : Core Γ.ρ) : ℝ≥0∞ := due R₀ k * (Q / 2 ^ 256) + q * (R₀ / 2 ^ 256)
/-- The values of the rest of a run at the levels 1 and 2. -/
structure Next (F F' : (β × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ r, F r ≤ 1
  le : ∀ a u h μ, Inv C R₀ μ (core u) → mean μ (fun ω => best C Q q u ω fun m => F ((a, m), h)) ≤ F' ((a, u), h) + left R₀ Q q (core u)
end
theorem le_best (f : Fits C Q q u ω T) (F : Mach Γ R → ℝ≥0∞) : F (lower u ω T) ≤ best C Q q u ω F :=
  le_iSup₂ (f := fun T (_ : Fits C Q q u ω T) => F (lower u ω T)) T f
theorem left_mono (a : due R₀ k' ≤ due R₀ k) (b : q' ≤ q) : left R₀ Q q' k' ≤ left R₀ Q q k := by
  unfold left; gcongr
theorem left_new (a : due R₀ k' + 1 ≤ due R₀ k) (b : q' ≤ q) : left R₀ Q q' k' + Q / 2 ^ 256 ≤ left R₀ Q q k := by
  have : (due R₀ k' : ℝ≥0∞) + 1 ≤ due R₀ k := by exact_mod_cast a
  rw [left, left, add_right_comm, ← add_one_mul]; gcongr
theorem left_read : left R₀ Q q k + R₀ / 2 ^ 256 = left R₀ Q (q + 1) k := by rw [left, left, Nat.cast_add_one, add_one_mul, add_assoc]
theorem Fits.alike (f : Fits C Q q u ω T) : Alike C u T := fun l hl x c => f.pub (l, x) c fun _ _ w => (w.honest hl).elim
/-- Both levels make the draw `p`, but for an event `B`. -/
theorem along (p : PMF γ) {V : Strings Γ.ρ → Mach Γ R → ℝ≥0∞} (G : γ → Strings Γ.ρ → ℝ≥0∞) {G' : γ → ℝ≥0∞} (B : Strings Γ.ρ → ℝ≥0∞)
    (sim : ∀ ω T, Fits C Q q u ω T → V ω (lower u ω T) ≤ mean p (G · ω) + B ω) (rare : mean μ B ≤ ε)
    (next : ∀ r ∈ p.support, mean μ (G r) + ε ≤ G' r + L) : mean μ (fun ω => best C Q q u ω (V ω)) ≤ mean p G' + L :=
  calc _ ≤ mean μ fun ω => mean p (G · ω) + B ω := mean_mono _ fun ω _ => iSup₂_le (sim ω)
    _ ≤ mean p (fun r => mean μ (G r)) + ε := by rw [mean_add, mean_comm]; gcongr
    _ ≤ _ := by rw [← mean_add_const, ← mean_add_const]; exact mean_mono _ next

section
variable {H : Host Γ σ} {h : σ}
theorem mean_spot (p) (m : Mach Γ R) (F) : mean (lawWith H (spot p m) h) F =
    mean ((look m.table p).elim (Common.unif Dig) .pure) fun d => F ((d, write m p d), h) := by
  unfold spot
  rcases e : look m.table p with _ | a
  · simp only [Option.elim_none, mean_lawWith_map, mean_lawWith_sample]
  · simp only [Option.elim_some, mean_lawWith_pure, mean_pure]
    simp only [write, ← e, update_eq_self, mix_look]
theorem waits_pub (P) : Waits C { k with pub := P } = Waits C k := by funext ⟨i, x⟩; cases x <;> rfl
variable {F F' : (Dig × Mach Γ R) × σ → ℝ≥0∞} (N : Next C R₀ Q q F F')
include N
/-- A public call at a point for coins or commitments. -/
theorem step_spot (I : Inv C R₀ μ (core u)) (p) : mean μ (fun ω => best C Q (q + 1) u ω fun m => mean (lawWith H (spot p m) h) F) ≤
    mean (lawWith H (spot p u) h) F' + left R₀ Q (q + 1) (core u) := by
  obtain ⟨hd, c⟩ := p
  rw [mean_spot]
  refine along _ (fun d ω => best C Q q (write u (hd, c) d) ω fun m => F ((d, m), h)) _ (fun ω T f => ?_) (I.blind.hit (I.tidy.few hd) c)
    fun d _ => ?_
  · by_cases b : ∃ r d, Waits C (core u) hd r d ∧ ω (key hd r) = c
    · rw [ind_pos b]; exact (mean_le_one _ N.one).trans le_add_self
    have free (r d) (w : Waits C (core u) hd r d) : ω (key hd r) ≠ c := fun e => b ⟨r, d, w, e⟩
    rw [mean_spot, show look (lower u ω T).table = T from look_mix .., f.pub hd c free]
    refine le_trans (mean_mono _ fun d _ => ?_) le_self_add
    rw [write_lower, ← lower_write u ω _ (hd, c) d]
    refine le_best (by rw [Fits, core_write, waits_pub]; exact f.read free _) fun m => F ((d, m), h)
  · rw [← left_read, ← add_assoc]
    refine add_le_add ((N.le d _ h μ ?_).trans_eq (by rw [core_write]; rfl)) le_rfl
    rw [core_write]
    exact ⟨⟨I.tidy.tosses, I.tidy.owner, I.tidy.free, I.tidy.shown⟩, waits_pub (C := C) _ ▸ I.blind⟩
/-- A run draws a new string and commits to it. -/
theorem step_new {V : Strings Γ.ρ → Mach Γ R → ℝ≥0∞} (hd : Head Γ.ρ) (fin : Strings Γ.ρ → B32 → Dig → Mach Γ R → Mach Γ R)
    (fin' : B32 → Dig → Mach Γ R) (k' : Dig → Core Γ.ρ) (new : Strings Γ.ρ → B32 → Strings Γ.ρ) (μ' : PMF (Strings Γ.ρ))
    (hμ : ∀ g, mean μ' g = mean (Common.unif B32) fun c => mean μ fun ω => g (new ω c))
    (hV : ∀ ω T, V ω (lower u ω T) = mean (Common.unif B32) fun c =>
      mean (lawWith H (spot (hd, c) (lower u ω T)) h) fun r => F ((r.1.1, fin ω c r.1.1 r.1.2), r.2))
    (e : ∀ ω T c c' d, fin ω c d (lower u ω T) = lower (fin' c' d) (new ω c) T) (ck : ∀ c' d, core (fin' c' d) = k' d)
    (fit : ∀ ω T c d, Fits C Q q' u ω T → T (hd, c) = none → Fit Q q (Waits C (k' d)) (k' d).pub (new ω c) (update T (hd, c) (some d)))
    (inv : ∀ d, Inv C R₀ μ' (k' d)) (l : ∀ d, left R₀ Q q (k' d) + Q / 2 ^ 256 ≤ L) :
    mean μ (fun ω => best C Q q' u ω (V ω)) ≤
      mean (Common.unif B32) (fun c => mean (Common.unif Dig) fun d => F' ((d, fin' c d), h)) + L := by
  rw [← mean_add_const]
  refine le_mean _ fun c' _ => along _ (fun d ω => mean (Common.unif B32) fun c => best C Q q (fin' c' d) (new ω c) fun m => F ((d, m), h))
    (fun _ => Q / 2 ^ 256) (fun ω T f => ?_) (mean_const ..).le fun d _ => ?_
  · rw [hV, mean_comm]
    refine le_trans ?_ (add_le_add le_rfl (f.hit hd))
    rw [← mean_add]
    refine mean_mono _ fun c _ => ?_
    by_cases b : T (hd, c) = none; swap
    · rw [ind_pos b]; exact (mean_le_one _ fun _ => N.one _).trans le_add_self
    rw [mean_spot, show look (lower u ω T).table = T from look_mix .., b]
    refine le_trans (mean_mono _ fun d _ => ?_) le_self_add
    simp only [write_lower, e ω _ c c']
    exact le_best (by rw [Fits, ck]; exact fit ω T c d f b) fun m => F ((d, m), h)
  · rw [mean_comm, ← hμ fun ω => best C Q q (fin' c' d) ω fun m => F ((d, m), h)]
    refine (add_le_add (N.le d _ h μ' (ck c' d ▸ inv d)) le_rfl).trans ?_
    rw [add_assoc, ck]; exact add_le_add le_rfl (l d)
omit N in
/-- A run shows a string. -/
theorem step_show {F F' : (β × Mach Γ R) × σ → ℝ≥0∞} (N : Next C R₀ Q q F F') {j} (b : Anew μ (Common.unif B32) j) {V : Mach Γ R → ℝ≥0∞}
    (out : B32 → β × Mach Γ R)
    (e : ∀ ω T, Fits C Q q' u ω T → V (lower u ω T) = F (down ω T (out (ω j)), h) ∧ Fits C Q q (out (ω j)).2 ω T)
    (inv : ∀ c, Inv C R₀ (μ.map (update · j c)) (core (out c).2)) (l : ∀ c, left R₀ Q q (core (out c).2) ≤ L) :
    mean μ (fun ω => best C Q q' u ω V) ≤ mean (Common.unif B32) (fun c => F' (out c, h)) + L := by
  refine (mean_mono _ (g' := fun ω => best C Q q (out (ω j)).2 ω fun m => F (((out (ω j)).1, m), h)) fun ω _ =>
    iSup₂_le fun T f => (e ω T f).1.trans_le (by exact le_best (e ω T f).2 fun m => F (((out (ω j)).1, m), h))).trans ?_
  rw [b, ← mean_add_const]
  refine mean_mono _ fun c _ => le_trans (le_of_eq ?_) ((N.le (out c).1 _ h _ (inv c)).trans (add_le_add le_rfl (l c)))
  simp only [update_self, mean_map]
end

variable (test C n Qr R₀) in
/-- One call that comes in order. -/
def Step (y : Inner Γ) : Prop := ∀ (R : ℕ) (σ : Type) (H : Host Γ σ) (X : Fin R → Full Γ) Q q F F' u h μ,
  Next C R₀ Q q F F' → Inv C R₀ μ (core u) → u.Allows C n Qr R₀ y →
  mean μ (fun ω => best C Q (q + cost y) u ω fun m => mean (lawWith H (machine test C n Qr R₀ 1 X y m) h) F) ≤
    mean (lawWith H (machine test C n Qr R₀ 2 X y u) h) F' + left R₀ Q (q + cost y) (core u)
theorem step_even (y) (e : Even y) : Step test C n Qr R₀ y := by
  intro R σ H X Q q F F' u h μ N I a
  have same : Tidy R₀ (moved (core u) y) ∧ Waits C (moved (core u) y) = Waits C (core u) ∧ (moved (core u) y).pub = (core u).pub ∧
      due R₀ (moved (core u) y) ≤ due R₀ (core u) := by
    rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try exact ⟨I.tidy, rfl, rfl, le_rfl⟩
    cases x <;> try exact ⟨I.tidy, rfl, rfl, le_rfl⟩
    exact ⟨deal_tidy I.tidy a.2.2.2 a.2.1 a.2.2.1, deal_waits I.tidy a.2.2.2, rfl, deal_due a.2.2.2⟩
  have lv := lawWith_leaves (h := H) (machine_core (test := test) X y e a) h
  refine along _ (fun r ω => best C Q q r.1.2 ω fun m => F ((r.1.1, m), r.2)) 0 (fun ω T f => ?_) (ε := 0) (mean_const ..).le fun r hr => ?_
  · rw [machine_lower ω T X y e a, mean_lawWith_map]
    refine le_trans (mean_mono _ fun r hr => ?_) le_self_add
    exact le_best (by rw [Fits, lv r hr, same.2.1, same.2.2.1]; exact f.mono le_self_add) fun m => F ((r.1.1, m), r.2)
  · rw [add_zero]
    refine (N.le _ _ _ μ (lv r hr ▸ ⟨same.1, same.2.1 ▸ I.blind⟩)).trans (add_le_add le_rfl ?_)
    rw [lv r hr]; exact left_mono same.2.2.2 le_self_add
theorem step_read {z} (o : own z) : Step test C n Qr R₀ (.ora z) ∧ ∀ i run, Step test C n Qr R₀ (.act i run (.ora z)) := by
  refine ⟨?_, fun i run => ?_⟩ <;> intro R σ H X Q q F F' u h μ N I a <;>
    refine (mean_mono _ fun ω _ => iSup₂_le fun T f => ?_).trans ((show mean μ (fun ω => best C Q (q + 1) u ω fun m =>
      mean (lawWith H (m.read z) h) F) ≤ mean (lawWith H (u.read z) h) F' + left R₀ Q (q + 1) (core u) from ?_).trans_eq ?_)
  all_goals first
    | exact (congrArg (fun p => mean (lawWith H p h) F) ((machine_of test ((allows_lower u ω T _).2 a)).trans (id_map _))).trans_le
        (le_best f fun m => mean (lawWith H (m.read z) h) F)
    | exact congrArg (fun p => mean (lawWith H p h) F' + _) ((machine_of test a).trans (id_map _)).symm
    | (cases z <;> first | (simp only [read_coin]; exact step_spot N I _) | (simp only [read_commit]; exact step_spot N I _) | cases o)
theorem step_toss (i run) : Step test C n Qr R₀ (.act i run .toss) := by
  intro R σ H X Q q F F' u h μ N I a
  have new (h r d) (w : Waits C (core u) h r d) := toss_new I.tidy a.2.2 w
  refine (step_new (H := H) (h := h) N (i, none) (fun _ => started i run (u.keys i)) (fun c d => started i run (u.keys i) c d u) ((core u).toss i run)
    (fun ω c => update (update ω (.fresh (i, run)) 0) (.coin (i, run)) c) (renew (μ.map (update · (.fresh (i, run)) 0)) (.coin (i, run)))
    (fun g => by simp only [renew, mean_bind, mean_map]) (fun ω T => ?_) (fun ω T c c' d => started_lower ..) (fun c d => core_started ..)
    (fun ω T c d f b => (f.reset (fun h r d w => (new h r d w).2) 0).make (run := run) b (fun h r d w => (new h r d w).1)
      (toss_waits I.tidy a.2.2 a.1 d))
    (fun d => ⟨toss_tidy I.tidy a.2.2 a.2.1 d, (I.blind.fix (fun h r d w => ⟨w, (new h r d w).2⟩) 0).renew fun h r d' w =>
      ((toss_waits I.tidy a.2.2 a.1 d h r d').1 w).imp_right fun ⟨x, y, _⟩ => by rw [x, y]; rfl⟩)
    fun d => left_new (toss_due a.2.1 d) le_self_add).trans_eq (congrArg (· + _) ?_)
  · simp only [machine_toss i run 1 X ((allows_lower u ω T _).2 a), mean_lawWith_sample_seq, mean_lawWith_map, low, Nat.reduceLeDiff, if_false,
      read_coin]
    rfl
  · simp only [machine_toss i run 2 X a, mean_lawWith_sample_seq, mean_lawWith_map, low, le_refl, if_true, mean_lawWith_sample]
theorem step_commit (i run t salt A) : Step test C n Qr R₀ (.act i run (.commit t salt A)) := by
  intro R σ H X Q q F F' u h μ N I a
  have one : q + 1 ≤ q + cost (.act i run (.commit t salt A)) := by
    have := Nat.one_le_two_pow (n := Γ.ρ.N); simp only [cost]; omega
  have lv := lawWith_leaves (h := H) (front_core (C := C) u i run t salt A) h
  have own : (core u).owner (t.step 1, i) = some run := a.2.1
  have free : (core u).made (t.step 1, i) = none := a.2.2.2.1
  rw [machine_commit i run t (by decide) X salt A a, mean_lawWith_seq]
  refine along _ (fun r ω => best C Q (q + 1) r.1.2 ω fun m => mean (Common.unif B32) fun s =>
    mean (lawWith H (spot ((i, some (t, r.1.1.1.2.2)), s) m) r.2) fun x =>
      F ((x.1.1, sealed i run t (r.1.1.1, hide ω (i, run) r.1.1.2.1, r.1.1.2.2) s x.1.1 x.1.2), x.2)) 0 (fun ω T f => ?_) (ε := 0)
      (mean_const ..).le fun ⟨⟨⟨y, s, L⟩, u'⟩, h'⟩ hr => ?_
  · rw [machine_commit i run t (by decide) X salt A ((allows_lower u ω T _).2 a), front_lower, mean_lawWith_seq, mean_lawWith_map]
    refine le_trans (mean_mono _ fun r hr => le_trans (le_of_eq ?_) (le_best (T := T) (by rw [Fits, lv r hr]; exact f.mono one) _)) le_self_add
    simp only [mean_lawWith_sample_seq, mean_lawWith_map, low, Nat.reduceLeDiff, if_false, read_commit]
  · have ck : core u' = core u := lv _ hr
    rw [add_zero]
    refine (step_new (H := H) (h := h') N (i, some (t, y.2.2)) (fun ω => sealed i run t (y, hide ω (i, run) s, L))
      (fun c d => sealed i run t (y, s, L) c d u') ((core u).commit i run t y.2.2) (fun ω c => update ω (.fresh (i, run)) c)
      (renew μ (.fresh (i, run))) (fun g => by simp only [renew, mean_bind, mean_map]) (fun ω T => rfl) (fun ω T c c' d => sealed_lower ..)
      (fun c d => ck ▸ core_sealed ..)
      (fun ω T c d f b => Fit.make (run := run) (by rwa [Fits, ck] at f) b (fun h r d w => commit_new I.tidy own free _ w)
        (commit_waits I.tidy own free a.1 _ d))
      (fun d => ⟨commit_tidy I.tidy own _ d, I.blind.renew fun h r d' w =>
        ((commit_waits I.tidy own free a.1 _ d h r d').1 w).imp_right fun ⟨x, y, _⟩ => by rw [x, y]; rfl⟩)
      fun d => left_new (commit_due I.tidy own free _ d) le_self_add).trans_eq (congrArg (· + _) ?_)
    simp only [mean_lawWith_sample_seq, mean_lawWith_map, low, le_refl, if_true, mean_lawWith_sample]
theorem step_coin (i run v) : Step test C n Qr R₀ (.act i run (.coin v)) := by
  intro R σ H X Q q F F' u h μ N I a
  have own : (core u).owner (v, i) = some run := a.2.1
  have w := coin_wait I.tidy own a.1 a.2.2.1
  have ck (c) : core (numbered C v (opening (write u ((i, none), c) (v i).digest) i run v c)) =
      (core u).coin i v c (u.secrets (i, run)).seeds := (core_numbered ..).trans
    (Core.ext rfl rfl rfl rfl rfl rfl rfl (congrArg Core.pub (core_write u ((i, none), c) (v i).digest) :))
  rw [coin_high i run v X a, mean_lawWith_map, mean_lawWith_sample]
  refine step_show N (I.blind _ _ _ w) (fun c => (c, numbered C v (opening (write u ((i, none), c) (v i).digest) i run v c))) (fun ω T f => ?_)
    (fun c => ?_) fun c => ?_
  · have f' : Fit Q q (Waits C _) _ ω T := (f.mono le_self_add).show w
      (coin_waits I.tidy own (ω (key (i, none) run)) (u.secrets (i, run)).seeds) fun _ _ _ _ => coin_one
    refine ⟨?_, by rw [Fits, ck]; exact f'⟩
    have f'' : Fits C Q q (opening (write u ((i, none), ω (key (i, none) run)) (v i).digest) i run v (ω (key (i, none) run))) ω T := by
      rw [Fits, ← core_numbered (C := C) _ v, ck]; exact f'
    rw [coin_low i run v X ((allows_lower u ω T _).2 a), mean_lawWith_pure, down, ← numbered_lower ω v f''.alike, ← lower_write u ω T]
    rfl
  · rw [ck]; exact ⟨coin_tidy I.tidy own .., I.blind.fix (fun h r d => (coin_waits I.tidy own _ _ h r d).1) c⟩
  · rw [ck]; exact left_mono le_rfl le_self_add
theorem step_open (i run t) : Step test C n Qr R₀ (.act i run (.open t)) := by
  intro R σ H X Q q F F' u h μ N I a
  have own : (core u).owner (t.step 1, i) = some run := a.2.1
  have made : (core u).made (t.step 1, i) = some (t.take 4, (t.step 5 i).digest) := a.2.2.2.2.1 i a.1
  have w := show_wait (C := C) own made a.1 a.2.2.1
  have ck (s) : core ((write (u.before C (.act i run (.open t))) ((i, some (t.take 4, (u.secrets (i, run)).part)), s) (t.step 5 i).digest).after
      (.act i run (.open t)) ((u.secrets (i, run)).part, s)) = (core u).show i run t s :=
    Core.ext rfl rfl rfl rfl rfl rfl rfl (congrArg Core.pub (core_write u ((i, some (t.take 4, (u.secrets (i, run)).part)), s) (t.step 5 i).digest) :)
  rw [open_high i run t X a, mean_lawWith_map, mean_lawWith_sample]
  refine step_show N (I.blind _ _ _ w) _ (fun ω T f => ⟨?_, ?_⟩) (fun c => ?_) fun c => ?_
  · rw [open_low i run t X ((allows_lower u ω T _).2 a), mean_lawWith_pure, down, ← after_lower, lower_write, before_lower ω i run t f.alike]
    rfl
  · rw [Fits, ck]
    exact (f.mono le_self_add).show w (show_waits I.tidy own _) fun _ _ _ => show_one I.tidy own made
  · rw [ck]; exact ⟨show_tidy I.tidy made _, I.blind.fix (fun h r d => (show_waits I.tidy own _ h r d).1) c⟩
  · rw [ck]; exact left_mono le_rfl le_self_add
theorem step (y) : Step test C n Qr R₀ y := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact step_even _ trivial
  · by_cases o : own z
    exacts [(step_read o).1, step_even _ o]
  · exact step_even _ trivial
  cases x with
  | ora z =>
    by_cases o : own z
    exacts [(step_read o).2 i run, step_even _ (.inr ⟨z, rfl, o⟩)]
  | toss => exact step_toss i run
  | coin v => exact step_coin i run v
  | commit t salt A => exact step_commit i run t salt A
  | «open» t => exact step_open i run t
  | _ => exact step_even _ (.inl trivial)

theorem run_le (H : Host Γ σ) (X : Fin R → Full Γ) {φ : (α × Mach Γ R) × σ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1) (stop : ∀ r, r.1.2.stop → φ r = 0)
    (same : ∀ a u ω T h, φ ((a, lower u ω T), h) = φ ((a, u), h)) (D : Prog (Inner Γ) Inner.Ans α) (paid : Hybrid.Paid cost D q)
    (I : Inv C R₀ μ (core u)) (h : σ) :
    mean μ (fun ω => best C Q q u ω fun m => mean (lawWith H (D.serve (machine test C n Qr R₀ 1 X) m) h) φ) ≤
      mean (lawWith H (D.serve (machine test C n Qr R₀ 2 X) u) h) φ + left R₀ Q q (core u) := by
  induction D using Prog.induction_do generalizing q μ u h with
  | hp a => exact mean_le _ fun ω _ => iSup₂_le fun T _ => by simp only [serve_pure, mean_lawWith_pure, same]; exact le_self_add
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, _root_.bind_map_left, mean_lawWith_sample_seq]
    exact along l _ 0 (fun ω T f => (mean_mono _ fun b _ => le_best f fun m =>
      mean (lawWith H ((k b).serve (machine test C n Qr R₀ 1 X) m) h) φ).trans le_self_add) (ε := 0) (mean_const ..).le
      fun b hb => (add_zero _).trans_le (ih b (paid b hb) I h)
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    by_cases a : u.Allows C n Qr R₀ y
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' paid.1
      exact step y R σ H X Q q (fun r => mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 1 X) r.1.2) r.2) φ)
        (fun r => mean (lawWith H ((k r.1.1).serve (machine test C n Qr R₀ 2 X) r.1.2) r.2) φ) u h μ
        ⟨fun r => mean_le_one _ one, fun a u h μ I => ih a (Nat.add_sub_cancel q _ ▸ paid.2 a) I h⟩ I a
    · refine (mean_le _ fun ω _ => iSup₂_le fun T _ => mean_le _ fun r hr => mean_le _ fun z hz => (stop z ?_).le).trans zero_le
      exact lawWith_leaves (run_stop X _ (lawWith_leaves (machine_stop X y (.inr (mt (allows_lower u ω T y).1 a))) _ r hr)) _ z hz
theorem _root_.Glaze.Game.Generated.Plant.commits : Commits := by
  intro Γ test C n Qr R R₀ D Q _ _ _ paid
  rw [chance_eq, chance_eq]
  have e : ((2 * Γ.ρ.N + 2) * R₀ * Q / 2 ^ 256 : ℝ≥0∞).toReal = (2 * Γ.ρ.N + 2) * R₀ * Q / 2 ^ 256 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  beta_reduce
  rw [← e]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ Writing.final.one) (by finiteness) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun h _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun X _ => ?_
  have low : lower ({} : Mach Γ R) 0 (look fun _ => none) = {} := by simp only [lower, mix_look]; rfl
  have none' (p) : look (ρ := Γ.ρ) (fun _ => none) p = none := by rcases p with ⟨⟨_, _ | _⟩, _⟩ <;> rfl
  have idle (hd r d) : ¬ Waits C (core ({} : Mach Γ R)) hd r d := by rcases hd with ⟨_, _ | _⟩ <;> exact fun w => nomatch w.2.1
  have := run_le (test := test) (n := n) (Qr := Qr) (R₀ := R₀) (Q := Q) (μ := .pure 0) (u := {}) (φ := ending C) (world₃ Γ).env.answer X Writing.final.one
    Writing.final.stop (fun _ _ _ _ _ => rfl) D paid
    ⟨⟨fun _ => ⟨Nat.zero_le _, by simp [core]⟩, nofun, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun hd r d w => (idle hd r d w).elim⟩ h
  rw [mean_pure] at this
  refine ((low ▸ le_best (T := look fun _ => none) ⟨fun hd r d w => (idle hd r d w).elim, fun _ _ _ => rfl, by simp [none']⟩ _).trans this).trans
    (add_le_add le_rfl ?_)
  have : due R₀ (core ({} : Mach Γ R)) = (2 * (Γ.ρ.N * R₀) : ℕ) := by simp [due, unmade, core]
  rw [left, this]
  simp only [div_eq_mul_inv]
  calc _ = (2 * Γ.ρ.N + 1) * R₀ * Q * (2 ^ 256 : ℝ≥0∞)⁻¹ := by push_cast; ring
    _ ≤ _ := by gcongr; norm_num

end Glaze.Game.Generated.Plant.Committing
