import Glaze.Game.Proof.RimeKeys.HidesCode
/-! # The digest and the padded image of `j` are uniform, and its coin and opening are drawn when they open -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (Anew Host leaves_bind leaves_map leaves_mono)
variable {Γ : Setting} {R R₀ : ℕ} {σ α β γ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {j : Party Γ.ρ} {n : Numbers} {Qr Q q q' : ℕ}
  {runs : Party Γ.ρ → ℕ} {μ : PMF Strings} {W : Waiting Γ.ρ} {u u' : Mach Γ R} {ω : Strings} {T : Table Γ.ρ} {k k' : Core Γ.ρ} {L ε : ℝ≥0∞}

section
variable (j R₀ Q q)
/-- The largest value of a state of level 1 that fits `u` and `ω`, and zero if there is none. -/
def best (W : Waiting Γ.ρ) (u : Mach Γ R) (ω : Strings) (F : Mach Γ R → ℝ≥0∞) : ℝ≥0∞ := ⨆ T, ⨆ _ : Fit j Q q W u.table ω T, F (lower j u ω T)
structure Inv (μ : PMF Strings) (W : Waiting Γ.ρ) (u : Mach Γ R) : Prop where
  tidy : Tidy R₀ (core j u) (fun v => (u.seed v).2.2) W
  found : ∀ v, (core j u).made v ≠ none → Found u v
  blind : Blind μ W
/-- What new strings and the calls to come can cost. -/
def left (k : Core Γ.ρ) : ℝ≥0∞ := due R₀ k * (Q / 2 ^ 256) + q * ((2 * R₀ : ℕ) / 2 ^ 256)
/-- The values of the rest of a run at the levels 1 and 2. -/
structure Next (F F' : (β × Mach Γ R) × σ → ℝ≥0∞) : Prop where
  one : ∀ r, F r ≤ 1
  stop : ∀ r, r.1.2.stop → F r = 0
  le : ∀ a u h μ W, Inv R₀ j μ W u → mean μ (fun ω => best j Q q W u ω fun m => F ((a, m), h)) ≤ F' ((a, u), h) + left R₀ Q q (core j u)
end
theorem le_best (f : Fit j Q q W u.table ω T) (F : Mach Γ R → ℝ≥0∞) : F (lower j u ω T) ≤ best j Q q W u ω F :=
  le_iSup₂ (f := fun T (_ : Fit j Q q W u.table ω T) => F (lower j u ω T)) T f
theorem Inv.keep (I : Inv R₀ j μ W u) (e : Keep j u u') : Inv R₀ j μ W u' :=
  ⟨e.core ▸ I.tidy.congr fun v m => by rw [(e.found v (I.found v m)).2], fun v m => (e.found v (I.found v (e.core ▸ m))).1, I.blind⟩
theorem left_mono (a : due R₀ k' ≤ due R₀ k) (b : q' ≤ q) : left R₀ Q q' k' ≤ left R₀ Q q k := by
  unfold left; gcongr
theorem left_new (a : due R₀ k' + 1 ≤ due R₀ k) (b : q' ≤ q) : left R₀ Q q' k' + Q / 2 ^ 256 ≤ left R₀ Q q k := by
  have : (due R₀ k' : ℝ≥0∞) + 1 ≤ due R₀ k := by exact_mod_cast a
  rw [left, left, add_right_comm, ← add_one_mul]; gcongr
theorem left_read : left R₀ Q q k + (2 * R₀ : ℕ) / 2 ^ 256 = left R₀ Q (q + 1) k := by
  rw [left, left, Nat.cast_add_one, add_one_mul, add_assoc]
/-- Both levels make the draw `p`, but for an event `B`. -/
theorem along (p : PMF γ) {V : Strings → Mach Γ R → ℝ≥0∞} (G : γ → Strings → ℝ≥0∞) {G' : γ → ℝ≥0∞} (B : Strings → ℝ≥0∞)
    (sim : ∀ ω T, Fit j Q q W u.table ω T → V ω (lower j u ω T) ≤ mean p (G · ω) + B ω) (rare : mean μ B ≤ ε)
    (next : ∀ r ∈ p.support, mean μ (G r) + ε ≤ G' r + L) : mean μ (fun ω => best j Q q W u ω (V ω)) ≤ mean p G' + L :=
  calc _ ≤ mean μ fun ω => mean p (G · ω) + B ω := mean_mono _ fun ω _ => iSup₂_le (sim ω)
    _ ≤ mean p (fun r => mean μ (G r)) + ε := by rw [mean_add, mean_comm]; gcongr
    _ ≤ _ := by rw [← mean_add_const, ← mean_add_const]; exact mean_mono _ next
theorem update_left {ι κ δ : Type} [DecidableEq ι] [DecidableEq (ι × κ)] (f : ι × κ → δ) (a : ι) (b : κ) (x : δ) :
    (fun a' => update f (a, b) x (a', b)) = update (fun a' => f (a', b)) a x := funext fun a' => by by_cases e : a' = a <;> simp [e]
theorem update_right {ι κ δ : Type} [DecidableEq κ] [DecidableEq (ι × κ)] (f : ι × κ → δ) (a : ι) (b : κ) (x : δ) :
    (fun b' => update f (a, b) x (a, b')) = update (fun b' => f (a, b')) b x := funext fun b' => by by_cases e : b' = b <;> simp [e]

section
variable {H : Host Γ σ} {h : σ}
theorem mean_read (z) (m : Mach Γ R) (F) : mean (lawWith H (m.read z) h) F =
    mean ((m.table z).elim z.law .pure) fun a => F ((a, m.write z a), h) := by
  unfold Mach.read
  rcases e : m.table z with _ | a
  · simp only [Option.elim_none, mean_lawWith_map, mean_lawWith_sample]; rfl
  · simp only [Option.elim_some, mean_lawWith_pure, mean_pure]
    simp only [Mach.write, ← e, update_eq_self]
theorem write_lower {z} (o : own j z) (a) : (lower j u ω T).write z a = lower j u ω (update T z (some a)) := by
  simp only [lower, Mach.write, update_mix _ _ o]
/-- A public call at a point of `j`. -/
theorem step_spot {z} (o : own j z) {F F' : (z.Ans × Mach Γ R) × σ → ℝ≥0∞} (N : Next R₀ j Q q F F') (I : Inv R₀ j μ W u) :
    mean μ (fun ω => best j Q (q + 1) W u ω fun m => mean (lawWith H (m.read z) h) F) ≤
      mean (lawWith H (u.read z) h) F' + left R₀ Q (q + 1) (core j u) := by
  rw [mean_read]
  refine along _ (fun a ω => best j Q q W (u.write z a) ω fun m => F ((a, m), h)) _ (fun ω T f => ?_) (I.blind.hit (j := j) I.tidy.few z) fun a _ => ?_
  · by_cases b : ∃ κ x, W κ = some x ∧ (x.at j (ω κ)).1 = z
    · rw [ind_pos b]; exact (mean_le_one _ N.one).trans le_add_self
    have free (κ x) (w : W κ = some x) : (x.at j (ω κ)).1 ≠ z := fun e => b ⟨κ, x, w, e⟩
    rw [mean_read, show (lower j u ω T).table z = T z from mix_own _ _ o, f.pub z o free]
    refine le_trans (mean_mono _ fun a _ => ?_) le_self_add
    rw [write_lower o, ← lower_write ω _ u o a]
    exact le_best (u := u.write z a) (f.read free _) fun m => F ((a, m), h)
  · rw [← left_read, ← add_assoc]
    exact add_le_add (N.le a _ h μ W ⟨I.tidy, fun v m => found_write (.inl o) a (I.found v m), I.blind⟩) le_rfl
variable {F F' : (β × Mach Γ R) × σ → ℝ≥0∞} (N : Next R₀ j Q q F F')
include N
/-- A run draws a new string and hides a value at it. -/
theorem step_new {V : Strings → Mach Γ R → ℝ≥0∞} (κ : Key) (pt : B32 → Ora₇ Γ.ρ) (l : PMF γ) (mk : γ → Mark Γ.ρ) (out : γ → β × Mach Γ R)
    (at' : ∀ g c, ((mk g).at j c).1 = pt c) (str' : ∀ c, str (pt c) = c) (new : W κ = none) (tab : ∀ g, (out g).2.table = u.table)
    (hV : ∀ ω T, V ω (lower j u ω T) ≤ mean (Common.unif B32) fun c =>
      if T (pt c) = none then mean l fun g => F (down j (update ω κ c) (put j T (mk g) c) (out g), h) else 1)
    (inv : ∀ g, Inv R₀ j (renew μ κ) (update W κ (some (mk g))) (out g).2) (l' : ∀ g, left R₀ Q q (core j (out g).2) + Q / 2 ^ 256 ≤ L) :
    mean μ (fun ω => best j Q (q + 1) W u ω (V ω)) ≤ mean l (fun g => F' (out g, h)) + L := by
  refine along _ (fun g ω => mean (Common.unif B32) fun c => best j Q q (update W κ (some (mk g))) (out g).2 (update ω κ c) fun m => F (((out g).1, m), h))
    (fun _ => Q / 2 ^ 256) (fun ω T f => ?_) (mean_const ..).le fun g _ => ?_
  · refine (hV ω T).trans (le_trans ?_ (add_le_add (mean_comm ..).le (f.hit pt str')))
    rw [← mean_add]
    refine mean_mono _ fun c _ => ?_
    split
    · next b => exact le_trans (mean_mono _ fun g _ => le_best (tab g ▸ f.make (at' g c ▸ b) new) fun m => F (((out g).1, m), h)) le_self_add
    · next b => rw [ind_pos b]; exact le_add_self
  · have := N.le (out g).1 _ h _ _ (inv g)
    simp only [renew, mean_bind, mean_map] at this
    rw [mean_comm]
    exact (add_le_add this le_rfl).trans ((add_assoc ..).trans_le (add_le_add le_rfl (l' g)))
/-- A run shows a string. -/
theorem step_show {κ x} (w : W κ = some x) (b : Blind μ W) {V : Mach Γ R → ℝ≥0∞} (out : B32 → β × Mach Γ R)
    (tab : ∀ c, (out c).2.table = put j u.table x c) (e : ∀ ω T, V (lower j u ω T) = F (down j ω T (out (ω κ)), h)) (le : q ≤ q')
    (inv : ∀ c, Inv R₀ j (μ.map (update · κ c)) (update W κ none) (out c).2) (l : ∀ c, left R₀ Q q (core j (out c).2) ≤ L) :
    mean μ (fun ω => best j Q q' W u ω V) ≤ mean (Common.unif B32) (fun c => F' (out c, h)) + L := by
  refine (mean_mono _ (g' := fun ω => best j Q q (update W κ none) (out (ω κ)).2 ω fun m => F (((out (ω κ)).1, m), h)) fun ω _ =>
    iSup₂_le fun T f => (e ω T).trans_le (by
      exact le_best (tab _ ▸ (f.mono le fun _ _ => rfl).show w) fun m => F (((out (ω κ)).1, m), h))).trans ?_
  rw [b κ (by simp [w]), ← mean_add_const]
  refine mean_mono _ fun c _ => le_trans (le_of_eq ?_) ((N.le (out c).1 _ h _ _ (inv c)).trans (add_le_add le_rfl (l c)))
  simp only [update_self, mean_map]
end

variable (test C j n Qr runs) in
/-- One call that comes in order. -/
def Step (y : Inner Γ) : Prop := ∀ (R : ℕ) (σ : Type) (H : Host Γ σ) (X : Fin R → Made Γ.ρ) Q q F F' u h μ W,
  Next (runs j) j Q q F F' → Inv (runs j) j μ W u → u.Allows C j n Qr runs y →
  mean μ (fun ω => best j Q (q + cost y) W u ω fun m => mean (lawWith H (machine test C j n Qr runs 1 X y m) h) F) ≤
    mean (lawWith H (machine test C j n Qr runs 2 X y u) h) F' + left (runs j) Q (q + cost y) (core j u)
theorem step_even (y) (e : Even j y) : Step test C j n Qr runs y := by
  intro R σ H X Q q F F' u h μ W N I a
  have lv := lawWith_leaves (h := H) (machine_keep (test := test) X y e a) h
  refine along _ (fun r ω => best j Q q W r.1.2 ω fun m => F ((r.1.1, m), r.2)) 0 (fun ω T f => ?_) (ε := 0) (mean_const ..).le fun r hr => ?_
  · rw [machine_lower ω T X y e a, mean_lawWith_map]
    refine le_trans (mean_mono _ fun r hr => ?_) le_self_add
    exact le_best (f.mono le_self_add (lv r hr).pub) fun m => F ((r.1.1, m), r.2)
  · rw [add_zero]
    refine (N.le _ _ _ μ W (I.keep (lv r hr))).trans (add_le_add le_rfl ?_)
    rw [(lv r hr).core]; exact left_mono le_rfl le_self_add
theorem step_read {z} (o : own j z) : Step test C j n Qr runs (.ora z) ∧ ∀ i run, Step test C j n Qr runs (.act i run (.ora z)) := by
  refine ⟨?_, fun i run => ?_⟩ <;> intro R σ H X Q q F F' u h μ W N I a <;>
    refine (mean_mono _ fun ω _ => iSup₂_le fun T f => ?_).trans ((step_spot (H := H) (h := h) o N I).trans_eq ?_)
  all_goals first
    | exact (congrArg (fun p => mean (lawWith H p h) F) ((machine_of test ((allows_lower ω T u _).2 a)).trans (id_map _))).trans_le
        (le_best f fun m => mean (lawWith H (m.read z) h) F)
    | exact congrArg (fun p => mean (lawWith H p h) F' + _) ((machine_of test a).trans (id_map _)).symm
theorem step_toss (run) : Step test C j n Qr runs (.act j run .toss) := by
  intro R σ H X Q q F F' u h μ W N I a
  have ck (d) : core j (u.after (.act j run .toss) d) = (core j u).toss run d := Core.ext (update_self ..) (update_right ..) rfl rfl rfl rfl
  refine (step_new (h := h) N ⟨run, false⟩ (.coin j) (Common.unif Dig) .inl (fun d => (d, u.after (.act j run .toss) d)) (fun _ _ => rfl)
    (fun _ => rfl) (I.tidy.unsent a.2.2 _) (fun _ => rfl) (fun ω T => ?_)
    (fun d => ⟨ck d ▸ I.tidy.toss a.2.2 a.2.1 d, I.found, I.blind.renew _ _⟩)
    fun d => ck d ▸ left_new (toss_due a.2.1 d) le_self_add).trans_eq (congrArg (· + _) ?_)
  · rw [machine_of test ((allows_lower ω T u _).2 a), answer, if_neg (by simp), mean_lawWith_map, mean_lawWith_sample_seq]
    refine mean_mono _ fun c _ => ?_
    have e : { (lower j u ω T).before j (.act j run .toss) with coin := update ((lower j u ω T).before j (.act j run .toss)).coin (j, run) c } =
        lower j u (update ω ⟨run, false⟩ c) T := by
      simp only [lower, Mach.before]; congr 1 <;> funext p
      · by_cases b : p = (j, run)
        · simp [b]
        · rw [update_of_ne b]; split
          · next e => rw [update_of_ne fun c => b (Prod.ext e (Key.mk.inj c).1)]
          · rfl
      · rw [update_of_ne (by simp)]
    rw [e, mean_read, show (lower j u (update ω ⟨run, false⟩ c) T).table (.coin j c) = T (.coin j c) from mix_own _ _ (z := .coin j c) rfl]
    split
    · next b => simp only [b, Option.elim_none, write_lower (z := .coin j c) rfl, after_lower]; rfl
    · exact mean_le_one _ fun _ => N.one _
  · rw [machine_of test a, answer, if_pos ⟨le_rfl, rfl⟩, mean_lawWith_map, mean_lawWith_map, mean_lawWith_sample]; rfl
theorem step_coin (run v) : Step test C j n Qr runs (.act j run (.coin v)) := by
  intro R σ H X Q q F F' u h μ W N I a
  let out (c : B32) : B32 × Mach Γ R := (c, (numbered j v c (u.write (.coin j c) (v j).digest)).after (.act j run (.coin v)) c)
  have ck (c) : core j (out c).2 = (core j u).coin run v := by
    simp only [out, numbered]; split <;> exact Core.ext rfl rfl (update_left ..) rfl rfl rfl
  have high : machine test C j n Qr runs 2 X (.act j run (.coin v)) u = out <$> sample (Common.unif B32) := by
    rw [machine_of test a, answer_coin]
    simp only [le_refl, if_true, numbering_eq (k := 2) (by decide)]; rfl
  rw [high, mean_lawWith_map, mean_lawWith_sample]
  refine step_show N (I.tidy.coin run _ a.2.1 a.2.2.1) I.blind out (fun c => ?_) (fun ω T => ?_) le_self_add
    (fun c => ⟨?_, fun v' m => ?_, I.blind.fix _ _⟩) fun c => ck c ▸ left_mono (coin_due a.2.2.2.1) le_self_add
  · simp only [out, numbered]; split <;> rfl
  · rw [machine_of test ((allows_lower ω T u _).2 a), answer_coin]
    simp only [Nat.reduceLeDiff, if_false, numbering_eq (k := 1) (by decide), LawfulMonad.pure_bind, map_pure, mean_lawWith_pure, out, down,
      ← after_lower, ← numbered_lower, lower_write ω T u (z := .coin j _) rfl]
    rw [show ((lower j u ω T).before j (.act j run (.coin v))).coin (j, run) = ω ⟨run, false⟩ from if_pos rfl]; rfl
  · rw [ck, show (out c).2.seed = u.seed by simp only [out, numbered]; split <;> rfl]
    exact I.tidy.coined a.2.2.2.1 (by rw [show (core j u).sent run = _ from a.2.1]; nofun) a.2.2.1
  · rw [ck] at m
    have f := found_write (j := j) (z := .coin j c) (.inl rfl) (v j).digest (I.found v' m)
    have ne : v' ≠ v := fun e => m (e ▸ I.tidy.free v a.2.2.2.1)
    simp only [out, numbered]; split
    · show FoundAt _ _ (update u.coins v _ v') _
      rw [update_of_ne ne]; exact f
    · exact f
theorem step_open (run t) : Step test C j n Qr runs (.act j run (.open t)) := by
  intro R σ H X Q q F F' u h μ W N I a
  let y : Inner Γ := .act j run (.open t)
  let out (c : B32) : B32 × Mach Γ R := (c, ((u.before j y).write (.pad (t.take 2) j c)
    ((t.step 3 j).digest, (t.step 3 j).hidden - image (u.seed (t.step 1)).2.2 (u.piece (j, run)))).after y c)
  have b : u.before j y = { u with echo := (u.before j y).echo } := by simp only [y, Mach.before, if_true]
  have ck (c) : core j (out c).2 = (core j u).show (t.step 1) := by
    simp only [out]; rw [b]; exact Core.ext rfl rfl rfl rfl (funext fun v => by simp [core, Mach.after, Core.show, y, Mach.write]) rfl
  have high : machine test C j n Qr runs 2 X y u = out <$> sample (Common.unif B32) := by
    rw [machine_of test a, answer, if_pos ⟨le_rfl, rfl⟩, Functor.map_map]
    simp only [out]; rw [b]
  rw [high, mean_lawWith_map, mean_lawWith_sample]
  refine step_show N (I.tidy.pad _ run _ _ a.2.1 a.2.2.2.2 a.2.2.1) I.blind out (fun c => ?_) (fun ω T => ?_) le_self_add
    (fun c => ⟨?_, fun v' m => ?_, I.blind.fix _ _⟩) fun c => ck c ▸ left_mono le_rfl le_self_add
  · simp only [out]; rw [b]; rfl
  · rw [machine_of test ((allows_lower ω T u _).2 a), answer, if_neg (by simp), before_lower]
    simp only [map_pure, mean_lawWith_pure, out, down, ← after_lower, lower_write ω T _ (z := .pad _ j _) rfl]
    rw [show (lower j (u.before j (.act j run (.open t))) ω T).op (j, run) = ω ⟨run, true⟩ from if_pos rfl]
  · rw [ck, show (out c).2.seed = u.seed by simp only [out]; rw [b]; rfl]
    exact I.tidy.show a.2.1 (by rw [show (core j u).made _ = _ from a.2.2.2.2]; nofun)
  · rw [ck] at m
    simp only [out]; rw [b]
    exact found_write (j := j) (u := { u with echo := (u.before j y).echo }) (z := .pad _ j c) (.inl rfl) _ (I.found v' m)
theorem step_hide (run t salt A) : Step test C j n Qr runs (.act j run (.hide t salt A)) := by
  intro R σ H X Q q F F' u h μ W N I a
  let y : Inner Γ := .act j run (.hide t salt A)
  let pre (m : Mach Γ R) : OnHash Γ (Option Pair × Mach Γ R) := front t salt A m >>= fun m => (·, m) <$> sample (samples.map (piece test))
  let rest (k : ℕ) (r : Option Pair × Mach Γ R) := (fun r : Option (Dig × Image) × Mach Γ R => (r.1, r.2.after y r.1)) <$>
    r.1.elim (pure (none, r.2)) (cover k j j run t A r.2)
  have split {k m} (hk : ¬ 3 ≤ k) (a : m.Allows C j n Qr runs y) : machine test C j n Qr runs k X y m = pre m >>= rest k := by
    rw [machine_of test a, answer_hide]
    simp only [if_neg hk, pre, rest, _root_.map_bind, LawfulMonad.bind_assoc, _root_.bind_map_left]; rfl
  have low (ω T) : pre (lower j u ω T) = down j ω T <$> pre u := by
    simp only [pre, front_lower, _root_.bind_map_left, _root_.map_bind, Functor.map_map]; rfl
  have lv := lawWith_leaves (h := H) (P := fun r => Keep j u r.2 ∧ Found r.2 (t.step 1) ∧ (¬ r.2.stop → (r.2.seed (t.step 1)).2.2 = A))
    (p := pre u) (leaves_bind (front_keep u salt A) fun m k => leaves_any _ fun _ => k) h
  rw [split (by decide) a, mean_lawWith_seq]
  refine along _ (fun r ω => best j Q (q + 1) W r.1.2 ω fun m => mean (lawWith H (rest 1 (r.1.1, m)) r.2) F) 0 (fun ω T f => ?_) (ε := 0)
    (mean_const ..).le fun ⟨⟨p, m⟩, h'⟩ hr => ?_
  · rw [split (by decide) ((allows_lower ω T u _).2 a), low, mean_lawWith_seq, mean_lawWith_map]
    refine le_trans (mean_mono _ fun r hr => ?_) le_self_add
    exact le_best (f.mono (Nat.add_le_add_left (show 1 ≤ 3 by decide) q) (lv r hr).1.pub) fun m => mean (lawWith H (rest 1 (r.1.1, m)) r.2) F
  obtain ⟨keep, found, same⟩ := lv _ hr
  have J := I.keep keep
  have o : (core j m).owner (t.step 1) = some run := keep.core ▸ a.2.1
  have free : (core j m).made (t.step 1) = none := keep.core ▸ a.2.2.2.1
  have fd {m' : Mach Γ R} {x p} (e : core j m' = (core j m).hide run (t.step 1) t x p) (f : ∀ v, Found m' v = Found m v) (v)
      (made : (core j m').made v ≠ none) : Found m' v := by
    rw [f]; by_cases c : v = t.step 1
    · exact c ▸ found
    · rw [e] at made; exact J.found v ((update_of_ne c ..).symm.trans_ne made)
  rw [add_zero, ← keep.core]
  rcases p with _ | p
  · have ck : core j (m.after y none) = (core j m).hide run (t.step 1) t none ((core j m).piece run) :=
      Core.ext rfl rfl rfl (update_left ..) rfl (update_eq_self ..).symm
    have tidy := J.tidy.hide o free t none ((core j m).piece run)
    rw [Option.map_none, ← J.tidy.unmade o free, update_eq_self] at tidy
    refine le_trans (mean_mono _ fun ω _ => iSup₂_le fun T f => ?_) ((N.le none _ h' μ W ⟨ck ▸ tidy, fd ck fun _ => rfl, J.blind⟩).trans
      (add_le_add (Eq.ge (mean_lawWith_pure ..)) (ck ▸ left_mono (le_self_add.trans (J.tidy.hide_due o free ..)) le_self_add)))
    exact (mean_lawWith_pure ..).trans_le (le_best (u := m.after y none) (f.mono le_self_add fun _ _ => rfl) fun m => F ((none, m), h'))
  by_cases s : m.stop
  · refine (mean_le _ fun ω _ => iSup₂_le fun T _ => mean_le _ fun r hr => (N.stop r ?_).le).trans zero_le
    refine lawWith_leaves (P := fun r => r.2.stop) (leaves_map (P := fun r => r.2.stop) ?_ fun _ s => (after_stop ..).mpr s) _ r hr
    rw [Option.elim_some, cover, if_neg (by simp)]
    exact fun op => leaves_map (read_stop (by exact s) (.pad t j op)) fun _ s => s
  let out (x : Dig × Image) : Option (Dig × Image) × Mach Γ R := (some x, Mach.after { m with piece := update m.piece (j, run) p } y (some x))
  have ck (x) : core j (out x).2 = (core j m).hide run (t.step 1) t (some x) p := Core.ext rfl rfl rfl (update_left ..) rfl (update_right ..)
  refine (step_new (h := h') N ⟨run, true⟩ (.pad t j) (Common.unif (Dig × Image)) (fun x => .inr (t, x.1, x.2 - image A p)) out (fun _ _ => rfl)
    (fun _ => rfl) (J.tidy.unmade o free) (fun _ => rfl) (fun ω T => ?_)
    (fun x => ⟨ck x ▸ same s ▸ J.tidy.hide o free t (some x) p, fd (ck x) fun _ => rfl, J.blind.renew _ _⟩)
    fun x => ck x ▸ left_new (J.tidy.hide_due o free ..) le_self_add).trans_eq (congrArg (· + _) ?_)
  · simp only [rest, Option.elim_some, cover]
    rw [if_neg (by simp), mean_lawWith_map, mean_lawWith_sample_seq]
    refine mean_mono _ fun c _ => ?_
    have e : { lower j m ω T with piece := update (lower j m ω T).piece (j, run) p, op := update (lower j m ω T).op (j, run) c } =
        lower j { m with piece := update m.piece (j, run) p } (update ω ⟨run, true⟩ c) T := by
      simp only [lower]; congr 1 <;> funext r
      · rw [update_of_ne (by simp)]
      · by_cases b : r = (j, run)
        · simp [b]
        · rw [update_of_ne b]; split
          · next e => rw [update_of_ne fun c => b (Prod.ext e (Key.mk.inj c).1)]
          · rfl
    rw [e, mean_lawWith_map, mean_read, show (lower j _ (update ω ⟨run, true⟩ c) T).table (.pad t j c) = T (.pad t j c) from
      mix_own _ _ (z := .pad t j c) rfl]
    split
    · next b =>
      rw [← unif_map_equiv ((Equiv.refl Dig).prodCongr (Equiv.addLeft (image A p))), mean_map]
      simp only [b, Option.elim_none, write_lower (z := .pad t j c) rfl, after_lower]
      refine le_of_eq (congrArg _ (funext fun x => ?_))
      simp only [out, down, put, Mark.at, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl, id, Equiv.coe_addLeft, add_sub_cancel_left]
    · exact mean_le_one _ fun _ => N.one _
  · simp only [rest, Option.elim_some, cover]
    rw [if_pos ⟨le_rfl, trivial⟩, mean_lawWith_map, mean_lawWith_map, mean_lawWith_sample]
theorem step (y) : Step test C j n Qr runs y := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact step_even _ trivial
  · by_cases o : own j z
    exacts [(step_read o).1, step_even _ o]
  · exact step_even _ trivial
  cases x with
  | ora z =>
    by_cases o : own j z
    exacts [(step_read o).2 i run, step_even _ o]
  | toss => by_cases e : i = j; exacts [e ▸ step_toss run, step_even _ e]
  | coin v => by_cases e : i = j; exacts [e ▸ step_coin run v, step_even _ e]
  | hide t salt A => by_cases e : i = j; exacts [e ▸ step_hide run t salt A, step_even _ e]
  | «open» t => by_cases e : i = j; exacts [e ▸ step_open run t, step_even _ e]
  | _ => exact step_even _ trivial

theorem run_le (H : Host Γ σ) (X : Fin R → Made Γ.ρ) {φ : (α × Mach Γ R) × σ → ℝ≥0∞} (f : Final φ)
    (same : ∀ a u ω T h, φ ((a, lower j u ω T), h) = φ ((a, u), h)) (D : Prog (Inner Γ) Inner.Ans α) (paid : Hybrid.Paid cost D q)
    (I : Inv (runs j) j μ W u) (h : σ) :
    mean μ (fun ω => best j Q q W u ω fun m => mean (lawWith H (D.serve (machine test C j n Qr runs 1 X) m) h) φ) ≤
      mean (lawWith H (D.serve (machine test C j n Qr runs 2 X) u) h) φ + left (runs j) Q q (core j u) := by
  induction D using Prog.induction_do generalizing q μ W u h with
  | hp a => exact mean_le _ fun ω _ => iSup₂_le fun T _ => by simp only [serve_pure, mean_lawWith_pure, same]; exact le_self_add
  | hs β l k ih =>
    simp only [serve_seq, serve_sample, _root_.bind_map_left, mean_lawWith_sample_seq]
    exact along l _ 0 (fun ω T f => (mean_mono _ fun b _ => le_best f fun m =>
      mean (lawWith H ((k b).serve (machine test C j n Qr runs 1 X) m) h) φ).trans le_self_add) (ε := 0) (mean_const ..).le
      fun b hb => (add_zero _).trans_le (ih b (paid b hb) I h)
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    by_cases a : u.Allows C j n Qr runs y
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' paid.1
      exact step y R σ H X Q q (fun r => mean (lawWith H ((k r.1.1).serve (machine test C j n Qr runs 1 X) r.1.2) r.2) φ)
        (fun r => mean (lawWith H ((k r.1.1).serve (machine test C j n Qr runs 2 X) r.1.2) r.2) φ) u h μ W
        ⟨fun r => mean_le_one _ f.one, fun r s => f.zero H X _ s _, fun a u h μ W I => ih a (Nat.add_sub_cancel q _ ▸ paid.2 a) I h⟩ I a
    · refine (mean_le _ fun ω _ => iSup₂_le fun T _ => mean_le _ fun r hr => (f.zero H X _ ?_ _).le).trans zero_le
      exact lawWith_leaves (machine_stop X y (.inr (mt (allows_lower ω T u y).1 a))) _ r hr
theorem _root_.Glaze.Game.RimeKeys.Plant.hides : Hides := by
  intro Γ test C j n Qr runs D Q _ _ paid
  rw [chance_eq, chance_eq]
  have e : (4 * runs j * Q / 2 ^ 256 : ℝ≥0∞).toReal = 4 * runs j * Q / 2 ^ 256 := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  beta_reduce
  rw [← e]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ final.one) (by finiteness) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun h _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun X _ => ?_
  have low : lower j ({} : Mach Γ (runs j)) 0 (fun _ => none) = {} := by
    simp only [lower]; congr 1
    · congr 1; funext z; exact ite_self _
    all_goals funext p; exact ite_self _
  have := run_le (test := test) (C := C) (j := j) (n := n) (Qr := Qr) (runs := runs) (Q := Q) (μ := .pure 0) (W := fun _ => none) (u := {}) (φ := ending j)
    (world₃ Γ).env.answer X final (fun _ _ _ _ _ => rfl) D paid
    ⟨⟨⟨Nat.zero_le _, by simp [core]⟩, nofun, fun _ _ => rfl, fun _ _ => id, fun _ w => (w rfl).elim, nofun, nofun, fun _ w => (w rfl).elim⟩,
      fun _ w => (w rfl).elim, fun _ w => (w rfl).elim⟩ h
  rw [mean_pure] at this
  refine ((low ▸ le_best (W := fun _ => none) (T := fun _ => none) ⟨nofun, fun _ _ _ => rfl, by simp⟩ _).trans this).trans (add_le_add le_rfl ?_)
  have : due (runs j) (core j ({} : Mach Γ (runs j))) = (2 * runs j : ℕ) := by simp [due, unmade, core]
  rw [left, this]
  simp only [div_eq_mul_inv]
  exact le_of_eq (by push_cast; ring)

end Glaze.Game.RimeKeys.Plant.Hiding
