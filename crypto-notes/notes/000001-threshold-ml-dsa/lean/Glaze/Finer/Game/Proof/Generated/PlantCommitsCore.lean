import Glaze.Finer.Game.Proof.Generated.PlantWrites
-- A copy of `Glaze.Game.Proof.Generated.PlantCommitsCore` for cells of 11 bits and more signers.
/-! # Uniform commitments: the strings that are still hidden -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Committing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Writing (Anew rare card_seed)
variable {ρ : Row} {Q q R₀ : ℕ}

/-! ## Points with a hidden string -/
/-- A point of the oracle for coins or for commitments, short of its last string. -/
abbrev Head (ρ : Row) := Party ρ × Option (Trail ρ × Part)
/-- The values at these points. -/
abbrev Spots (ρ : Row) := Head ρ × B32 → Option Dig
/-- The coin and the fresh string of a run. -/
inductive Key (ρ : Row) | coin (p : Party ρ × ℕ) | fresh (p : Party ρ × ℕ)
abbrev Strings (ρ : Row) := Key ρ → B32
def key : Head ρ → ℕ → Key ρ | (i, none), run => .coin (i, run) | (i, some _), run => .fresh (i, run)
/-- `W h run d` says that the string of the run waits at `h` under the digest `d`. -/
abbrev Waiting (ρ : Row) := Head ρ → ℕ → Dig → Prop
/-- The table `T` of level 1 holds the digests at the hidden strings `ω`, and the table `P` of level 2 elsewhere. -/
structure Fit (Q q : ℕ) (W : Waiting ρ) (P : Spots ρ) (ω : Strings ρ) (T : Spots ρ) : Prop where
  hid : ∀ h run d, W h run d → T (h, ω (key h run)) = some d
  pub : ∀ h c, (∀ run d, W h run d → ω (key h run) ≠ c) → T (h, c) = P (h, c)
  size : {p | T p ≠ none}.encard + q ≤ Q
/-- The strings that wait are uniform. -/
def Blind (μ : PMF (Strings ρ)) (W : Waiting ρ) : Prop := ∀ h run d, W h run d → Anew μ (Common.unif B32) (key h run)
section
variable {W W' : Waiting ρ} {P T : Spots ρ} {ω : Strings ρ} {μ : PMF (Strings ρ)} {h : Head ρ} {run : ℕ} {c : B32} {d : Dig} {j : Key ρ}
theorem size_update (f : Fit Q (q + 1) W P ω T) (p a) : {p' | update T p a p' ≠ none}.encard + q ≤ Q := by
  refine le_trans ?_ f.size
  rw [Nat.cast_add_one, add_comm (q : ℕ∞), ← add_assoc]
  gcongr
  refine (Set.encard_le_encard (t := insert p {p | T p ≠ none}) fun x hx => ?_).trans (Set.encard_insert_le ..)
  by_cases e : x = p
  · exact .inl e
  · exact .inr (by simpa [update_of_ne e] using hx)
theorem Fit.mono {q' : ℕ} (f : Fit Q q W P ω T) (l : q' ≤ q) : Fit Q q' W P ω T :=
  ⟨f.hid, f.pub, le_trans (add_le_add le_rfl (Nat.cast_le.2 l)) f.size⟩
theorem Fit.reset (f : Fit Q q W P ω T) (new : ∀ h r d, W h r d → key h r ≠ j) (b) : Fit Q q W P (update ω j b) T :=
  ⟨fun h r d w => by rw [update_of_ne (new h r d w)]; exact f.hid h r d w,
    fun h c a => f.pub h c fun r d w => by simpa only [update_of_ne (new h r d w)] using a r d w, f.size⟩
theorem Fit.read (f : Fit Q (q + 1) W P ω T) (free : ∀ r d, W h r d → ω (key h r) ≠ c) (a) :
    Fit Q q W (update P (h, c) a) ω (update T (h, c) a) := by
  refine ⟨fun h' r d w => ?_, fun h' c' a => ?_, size_update f ..⟩
  · rw [update_of_ne fun e => by cases e; exact free r d w rfl]; exact f.hid h' r d w
  · simp only [update_apply, f.pub h' c' a]
theorem Fit.make (f : Fit Q (q + 1) W P ω T) (free : T (h, c) = none) (new : ∀ h' r d, W h' r d → key h' r ≠ key h run)
    (e : ∀ h' r d', W' h' r d' ↔ W h' r d' ∨ h' = h ∧ r = run ∧ d' = d) :
    Fit Q q W' P (update ω (key h run) c) (update T (h, c) (some d)) := by
  refine ⟨fun h' r d' w => ?_, fun h' c' a => ?_, size_update f ..⟩
  · rcases (e ..).1 w with w | ⟨rfl, rfl, rfl⟩
    · have := f.hid h' r d' w
      rwa [update_of_ne (new h' r d' w), update_of_ne fun x => by simp [x, free] at this]
    · rw [update_self, update_self]
  · rw [update_of_ne fun x => by cases x; exact a run d ((e ..).2 (.inr ⟨rfl, rfl, rfl⟩)) (update_self ..)]
    exact f.pub h' c' fun r d' w => by simpa only [update_of_ne (new h' r d' w)] using a r d' ((e ..).2 (.inl w))
theorem Fit.show (f : Fit Q q W P ω T) (w : W h run d) (e : ∀ h' r d', W' h' r d' ↔ W h' r d' ∧ key h' r ≠ key h run)
    (one : ∀ h' r d', W h' r d' → key h' r = key h run → h' = h) : Fit Q q W' (update P (h, ω (key h run)) (some d)) ω T := by
  refine ⟨fun h' r d' w => f.hid h' r d' ((e ..).1 w).1, fun h' c' a => ?_, f.size⟩
  rw [update_apply]; split
  · next x => rw [x]; exact f.hid h run d w
  · next x => exact f.pub h' c' fun r d' w' y => a r d' ((e ..).2 ⟨w', fun z => x (by rw [← y, z, one h' r d' w' z])⟩) y
theorem Fit.hit (f : Fit Q q W P ω T) (h : Head ρ) : mean (Common.unif B32) (fun c => ind (T (h, c) ≠ none)) ≤ Q / 2 ^ 256 :=
  rare card_seed (S := {p | T p ≠ none}) (le_self_add.trans f.size) (f := fun c => (h, c)) fun _ _ e => (Prod.mk.inj e).2
theorem Blind.hit (b : Blind μ W) (few : {r | ∃ d, W h r d}.encard ≤ R₀) (c : B32) :
    mean μ (fun ω => ind (∃ r d, W h r d ∧ ω (key h r) = c)) ≤ R₀ / 2 ^ 256 := by
  have fin := Set.finite_of_encard_le_coe few
  have card : #fin.toFinset ≤ R₀ := by rw [fin.encard_eq_coe_toFinset_card] at few; exact_mod_cast few
  calc _ ≤ mean μ fun ω => ind (∃ r ∈ fin.toFinset, ω (key h r) = c) :=
        mean_ind_mono _ fun ω _ ⟨r, d, w, e⟩ => ⟨r, fin.mem_toFinset.2 ⟨d, w⟩, e⟩
    _ ≤ ∑ r ∈ fin.toFinset, mean μ fun ω => ind (ω (key h r) = c) := mean_ind_exists_le ..
    _ ≤ ∑ _r ∈ fin.toFinset, ((1 : ℕ) / 2 ^ 256 : ℝ≥0∞) := sum_le_sum fun r hr => by
        obtain ⟨d, w⟩ := fin.mem_toFinset.1 hr
        rw [b h r d w]
        simp only [update_self, mean_const]
        exact rare card_seed (S := {c}) (by simp) injective_id
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_one, ← mul_div_assoc, mul_one]; gcongr
theorem Blind.fix (b : Blind μ W) (e : ∀ h r d, W' h r d → W h r d ∧ key h r ≠ j) (c) : Blind (μ.map (update · j c)) W' :=
  fun h r d w => (b h r d (e h r d w).1).map (e h r d w).2 c
/-- The distribution with a new string at `j`. -/
def renew (μ : PMF (Strings ρ)) (j : Key ρ) : PMF (Strings ρ) := (Common.unif B32).bind fun c => μ.map (update · j c)
theorem Blind.renew (b : Blind μ W) (e : ∀ h r d, W' h r d → W h r d ∨ key h r = j) : Blind (renew μ j) W' := fun h r d w g => by
  by_cases x : key h r = j
  · simp only [Committing.renew, mean_bind, mean_map, x, update_idem, mean_const]
  · simp only [Committing.renew, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun c => (b h r d ((e h r d w).resolve_right x)).map x c g)
end

/-! ## What the machine notes -/
/-- The notes of the machine that tell which strings wait. -/
@[ext] structure Core (ρ : Row) where
  tosses : Party ρ → ℕ
  sent : Party ρ × ℕ → Option Dig
  owner : Entries ρ × Party ρ → Option ℕ
  opened : Entries ρ → Party ρ → Option (B32 × SeedList ρ)
  made : Entries ρ × Party ρ → Option (Trail ρ × Dig)
  shown : Entries ρ × Party ρ → Option Part
  part : Party ρ × ℕ → Part
  pub : Spots ρ
/-- A coin waits until its run opens it, and a fresh string until its commitment opens. -/
def Waits (C : Finset (Party ρ)) (k : Core ρ) : Waiting ρ
  | (i, none), run, d => i ∉ C ∧ k.sent (i, run) = some d ∧ ∀ v, k.owner (v, i) = some run → k.opened v i = none
  | (i, some (t, x)), run, d => i ∉ C ∧ k.owner (t.step 1, i) = some run ∧ k.made (t.step 1, i) = some (t, d) ∧
      k.shown (t.step 1, i) = none ∧ k.part (i, run) = x
structure Tidy (R₀ : ℕ) (k : Core ρ) : Prop where
  tosses : ∀ i, k.tosses i ≤ R₀ ∧ {run | k.sent (i, run) ≠ none}.encard ≤ k.tosses i
  owner : ∀ v i run, k.owner (v, i) = some run → k.sent (i, run) = some (v i).digest ∧ ∀ v', k.owner (v', i) = some run → v' = v
  free : ∀ v i, k.owner (v, i) = none → k.opened v i = none ∧ k.made (v, i) = none
  shown : ∀ p, k.made p = none → k.shown p = none
/-- The runs that have not committed. -/
def unmade (k : Core ρ) : Set (Party ρ × ℕ) := {p | k.sent p ≠ none ∧ ∀ v, k.owner (v, p.1) = some p.2 → k.made (v, p.1) = none}
/-- A bound on the strings that are still to be drawn. -/
def due (R₀ : ℕ) (k : Core ρ) : ℕ∞ := (2 * ∑ i, (R₀ - k.tosses i) : ℕ) + (unmade k).encard
variable {C : Finset (Party ρ)} {k : Core ρ} {i : Party ρ} {run : ℕ} {v : Entries ρ} {t : Trail ρ}
theorem Waits.honest {h r d} (w : Waits C k h r d) : h.1 ∉ C := by rcases h with ⟨i, _ | ⟨t, x⟩⟩ <;> exact w.1
theorem Waits.sent (g : Tidy R₀ k) {h r d} (w : Waits C k h r d) : k.sent (h.1, r) ≠ none := by
  rcases h with ⟨i, _ | ⟨t, x⟩⟩
  · simp [w.2.1]
  · simp [(g.owner _ _ _ w.2.1).1]
theorem Tidy.few (g : Tidy R₀ k) (h : Head ρ) : {r | ∃ d, Waits C k h r d}.encard ≤ R₀ :=
  (Set.encard_le_encard (t := {r | k.sent (h.1, r) ≠ none}) fun _ w => w.elim fun _ w => w.sent g).trans ((g.tosses h.1).2.trans (Nat.cast_le.2 (g.tosses h.1).1))

/-- A run starts. -/
def Core.toss (k : Core ρ) (i : Party ρ) (run : ℕ) (d : Dig) : Core ρ :=
  { k with tosses := update k.tosses i (k.tosses i + 1), sent := update k.sent (i, run) (some d), part := update k.part (i, run) 0 }
section
variable (g : Tidy R₀ k) (free : k.sent (i, run) = none)
include g free
theorem toss_new {h r d} (w : Waits C k h r d) : key h r ≠ .coin (i, run) ∧ key h r ≠ .fresh (i, run) := by
  have := w.sent g
  rcases h with ⟨l, _ | x⟩ <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;> cases e <;> exact this free
theorem toss_owner {v l r} (o : k.owner (v, l) = some r) : (l, r) ≠ (i, run) := fun e => by
  have := (g.owner v l r o).1; simp [e, free] at this
theorem toss_waits (hi : i ∉ C) (d h r d') : Waits C (k.toss i run d) h r d' ↔ Waits C k h r d' ∨ h = (i, none) ∧ r = run ∧ d' = d := by
  rcases h with ⟨l, _ | ⟨t, x⟩⟩
  · by_cases e : (l, r) = (i, run)
    · cases e
      simp only [Waits, Core.toss, update_self, free, reduceCtorEq, false_and, and_false, true_and, false_or, Option.some.injEq]
      exact ⟨fun w => w.2.1.symm, fun e => ⟨hi, e.symm, fun v o => (toss_owner g free o rfl).elim⟩⟩
    · simp only [Waits, Core.toss, update_of_ne e]
      exact ⟨.inl, fun w => w.resolve_right fun ⟨a, b, _⟩ => e (by cases a; rw [b])⟩
  · simp only [Waits, Core.toss, Prod.mk.injEq, reduceCtorEq, and_false, false_and, or_false]
    exact and_congr_right fun _ => and_congr_right fun o => by rw [update_of_ne (toss_owner g free o)]
theorem toss_tidy (lt : k.tosses i < R₀) (d) : Tidy R₀ (k.toss i run d) := by
  refine ⟨fun l => ?_, fun v l r o => ⟨?_, (g.owner v l r o).2⟩, g.free, g.shown⟩
  · show update k.tosses i (k.tosses i + 1) l ≤ R₀ ∧
      {r | update k.sent (i, run) (some d) (l, r) ≠ none}.encard ≤ update k.tosses i (k.tosses i + 1) l
    by_cases e : l = i
    · subst e; rw [update_self]
      refine ⟨lt, (Set.encard_le_encard (t := insert run {r | k.sent (l, r) ≠ none}) fun r hr => ?_).trans
        ((Set.encard_insert_le ..).trans (by rw [Nat.cast_succ]; gcongr; exact (g.tosses l).2))⟩
      by_cases e : r = run
      · exact .inl e
      · exact .inr (by simpa [update_of_ne, e] using hr)
    · simpa [update_of_ne, e] using g.tosses l
  · exact (update_of_ne (toss_owner g free o) ..).trans (g.owner v l r o).1
omit g free in
theorem toss_due (lt : k.tosses i < R₀) (d) : due R₀ (k.toss i run d) + 1 ≤ due R₀ k := by
  have a : ∑ l, (R₀ - (k.toss i run d).tosses l) + 1 = ∑ l, (R₀ - k.tosses l) := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
      sum_congr rfl fun l hl => show R₀ - (k.toss i run d).tosses l = R₀ - k.tosses l from congrArg _ (update_of_ne (ne_of_mem_erase hl) ..),
      show (k.toss i run d).tosses i = k.tosses i + 1 from update_self ..]
    omega
  have b : (unmade (k.toss i run d)).encard ≤ (unmade k).encard + 1 := by
    refine (Set.encard_le_encard (t := insert (i, run) (unmade k)) fun p hp => ?_).trans (Set.encard_insert_le ..)
    by_cases e : p = (i, run)
    · exact .inl e
    · exact .inr ⟨(update_of_ne e ..).symm.trans_ne hp.1, hp.2⟩
  rw [due, due, ← a]
  refine (add_le_add (add_le_add le_rfl b) le_rfl).trans (le_of_eq ?_)
  push_cast; ring
end

/-- A run takes a view. -/
def Core.deal (k : Core ρ) (i : Party ρ) (run : ℕ) (v : Entries ρ) : Core ρ := { k with owner := update k.owner (v, i) (some run) }
section
variable (g : Tidy R₀ k) (free : k.owner (v, i) = none)
include free
theorem deal_keep {v' l r} (o : k.owner (v', l) = some r) : (k.deal i run v).owner (v', l) = some r :=
  (update_of_ne (fun c => by simp [c, free] at o) ..).trans o
omit free in
theorem deal_back {v' l r} (o : (k.deal i run v).owner (v', l) = some r) : v' = v ∧ l = i ∧ r = run ∨ k.owner (v', l) = some r := by
  simp only [Core.deal, update_apply] at o; split at o
  · next c => cases c; cases o; exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr o
include g
theorem deal_waits : Waits C (k.deal i run v) = Waits C k := by
  funext h r d
  rcases h with ⟨l, _ | ⟨t, x⟩⟩
  · refine propext (and_congr_right fun _ => and_congr_right fun _ => ⟨fun a v' o => a v' (deal_keep free o), fun a v' o => ?_⟩)
    rcases deal_back o with ⟨rfl, rfl, rfl⟩ | o
    exacts [(g.free _ _ free).1, a v' o]
  · refine propext (and_congr_right fun _ => and_congr_left fun a => ⟨fun o => ?_, deal_keep free⟩)
    rcases deal_back o with ⟨e, rfl, rfl⟩ | o
    · have := a.1; simp [Core.deal, e, (g.free _ _ free).2] at this
    · exact o
theorem deal_tidy (sent : k.sent (i, run) = some (v i).digest) (new : ∀ v', k.owner (v', i) ≠ some run) : Tidy R₀ (k.deal i run v) := by
  refine ⟨g.tosses, fun v' l r o => ?_, fun v' l o => g.free v' l ?_, g.shown⟩
  · rcases deal_back o with ⟨rfl, rfl, rfl⟩ | o
    · exact ⟨sent, fun w e => (deal_back e).elim (·.1) fun e => (new w e).elim⟩
    · exact ⟨(g.owner v' l r o).1, fun w e => (deal_back e).elim (fun ⟨_, a, b⟩ => (new v' (a ▸ b ▸ o)).elim) ((g.owner v' l r o).2 w)⟩
  · rcases e : k.owner (v', l) with _ | r
    · rfl
    · simp [deal_keep free e] at o
omit g in
theorem deal_due : due R₀ (k.deal i run v) ≤ due R₀ k :=
  add_le_add le_rfl (Set.encard_le_encard fun _ hp => ⟨hp.1, fun v' o => hp.2 v' (deal_keep free o)⟩)
end

/-- A coin opens. -/
def Core.coin (k : Core ρ) (i : Party ρ) (v : Entries ρ) (c : B32) (s : SeedList ρ) : Core ρ :=
  { k with opened := update k.opened v (update (k.opened v) i (some (c, s))), pub := update k.pub ((i, none), c) (some (v i).digest) }
theorem coin_opened {c s v' l} : (k.coin i v c s).opened v' l = none ↔ k.opened v' l = none ∧ (v', l) ≠ (v, i) := by
  by_cases a : v' = v
  · subst a; by_cases b : l = i <;> simp [Core.coin, b]
  · simp [Core.coin, a]
section
variable (g : Tidy R₀ k) (own : k.owner (v, i) = some run)
include g own
theorem coin_wait (hi : i ∉ C) (shut : k.opened v i = none) : Waits C k (i, none) run (v i).digest :=
  ⟨hi, (g.owner _ _ _ own).1, fun v' o => (g.owner _ _ _ own).2 v' o ▸ shut⟩
theorem coin_waits (c s h r d) : Waits C (k.coin i v c s) h r d ↔ Waits C k h r d ∧ key h r ≠ key (i, none) run := by
  rcases h with ⟨l, _ | ⟨t, x⟩⟩
  · simp only [Waits, coin_opened, key, ne_eq, Key.coin.injEq, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun a => ⟨fun v' o => (a v' o).1, fun e => ?_⟩, fun a v' o => ⟨a.1 v' o, fun e => ?_⟩⟩
    · cases e; exact (a v own).2 rfl
    · cases e; exact a.2 (by rw [Option.some.inj (own.symm.trans o)])
  · exact ⟨fun w => ⟨w, nofun⟩, fun w => w.1⟩
theorem coin_tidy (c s) : Tidy R₀ (k.coin i v c s) :=
  ⟨g.tosses, g.owner, fun v' l o => ⟨coin_opened.2 ⟨(g.free v' l o).1, fun e => by cases e; simp [Core.coin, own] at o⟩, (g.free v' l o).2⟩, g.shown⟩
end
theorem coin_one {h : Head ρ} {r} (e : key h r = key (i, none) run) : h = (i, none) := by rcases h with ⟨l, _ | x⟩ <;> cases e; rfl

/-- A run commits. -/
def Core.commit (k : Core ρ) (i : Party ρ) (run : ℕ) (t : Trail ρ) (x : Part) (d : Dig) : Core ρ :=
  { k with made := update k.made (t.step 1, i) (some (t, d)), part := update k.part (i, run) x }
section
variable (g : Tidy R₀ k) (own : k.owner (t.step 1, i) = some run) (free : k.made (t.step 1, i) = none)
include g own free
theorem commit_new (x) {h r d} (w : Waits C k h r d) : key h r ≠ key (i, some (t, x)) run := by
  rcases h with ⟨l, _ | ⟨t', x'⟩⟩ <;> intro e <;> cases e
  have := w.2.2.1
  simp [(g.owner _ _ _ own).2 _ w.2.1, free] at this
theorem commit_waits (hi : i ∉ C) (x d h r d') :
    Waits C (k.commit i run t x d) h r d' ↔ Waits C k h r d' ∨ h = (i, some (t, x)) ∧ r = run ∧ d' = d := by
  rcases h with ⟨l, _ | ⟨t', x'⟩⟩
  · exact ⟨.inl, fun w => w.resolve_right fun a => nomatch a.1⟩
  by_cases e : (t'.step 1, l) = (t.step 1, i)
  · obtain ⟨e, rfl⟩ := Prod.mk.inj e
    simp only [Waits, Core.commit, e, update_self, own, free, g.shown _ free, reduceCtorEq, false_and, and_false, false_or,
      Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨fun ⟨_, a, ⟨b, c⟩, p⟩ => ?_, fun ⟨⟨a, b⟩, c, p⟩ => ?_⟩
    · subst a; exact ⟨⟨b.symm, by simpa using p.symm⟩, rfl, c.symm⟩
    · subst c; exact ⟨hi, rfl, ⟨a.symm, p.symm⟩, by simp [b]⟩
  · have ne (o : k.owner (t'.step 1, l) = some r) : (l, r) ≠ (i, run) := fun c => by
      cases c; exact e (by rw [(g.owner _ _ _ own).2 _ o])
    simp only [Waits, Core.commit, update_of_ne e]
    refine ⟨fun w => .inl (by rwa [update_of_ne (ne w.2.1)] at w), fun w => ?_⟩
    rcases w with w | ⟨a, -⟩
    · rwa [update_of_ne (ne w.2.1)]
    · cases a; exact (e rfl).elim
omit free in
theorem commit_tidy (x d) : Tidy R₀ (k.commit i run t x d) := by
  refine ⟨g.tosses, g.owner, fun v l o => ⟨(g.free v l o).1, (update_of_ne (fun e => ?_) ..).trans (g.free v l o).2⟩, fun p e => g.shown p ?_⟩
  · simp [Core.commit, e, own] at o
  · by_cases c : p = (t.step 1, i)
    · simp [Core.commit, c] at e
    · exact (update_of_ne c ..).symm.trans e
theorem commit_due (x d) : due R₀ (k.commit i run t x d) + 1 ≤ due R₀ k := by
  have mem : (i, run) ∈ unmade k := ⟨by simp [(g.owner _ _ _ own).1], fun v o => (g.owner _ _ _ own).2 v o ▸ free⟩
  rw [due, due, add_assoc, ← Set.encard_diff_singleton_add_one mem]
  refine add_le_add le_rfl (add_le_add (Set.encard_le_encard fun p hp => ⟨⟨hp.1, fun v o => ?_⟩, fun e => ?_⟩) le_rfl)
  · by_cases c : (v, p.1) = (t.step 1, i)
    · rwa [c]
    · exact (update_of_ne c ..).symm.trans (hp.2 v o)
  · cases e; simpa [Core.commit] using hp.2 _ own
end

/-- A commitment opens. -/
def Core.show (k : Core ρ) (i : Party ρ) (run : ℕ) (t : Trail ρ) (s : B32) : Core ρ :=
  { k with
    shown := update k.shown (t.step 1, i) (some (k.part (i, run)))
    pub := update k.pub ((i, some (t.take 4, k.part (i, run))), s) (some (t.step 5 i).digest) }
theorem step_take (t : Trail ρ) : Trail.step (t.take 4) 1 = t.step 1 := by cases t <;> rfl
section
variable (g : Tidy R₀ k) (own : k.owner (t.step 1, i) = some run) (made : k.made (t.step 1, i) = some (t.take 4, (t.step 5 i).digest))
include own made
theorem show_wait (hi : i ∉ C) (shut : k.shown (t.step 1, i) = none) :
    Waits C k (i, some (t.take 4, k.part (i, run))) run (t.step 5 i).digest := by
  simp only [Waits, step_take]; exact ⟨hi, own, made, shut, trivial⟩
include g
theorem show_one {h r d} (w : Waits C k h r d) (e : key h r = key (i, some (t.take 4, k.part (i, run))) run) :
    h = (i, some (t.take 4, k.part (i, run))) := by
  rcases h with ⟨l, _ | ⟨t', x'⟩⟩ <;> cases e
  have := w.2.2.1
  rw [(g.owner _ _ _ own).2 _ w.2.1, made] at this
  cases this; rw [w.2.2.2.2]
omit made in
theorem show_waits (s h r d) : Waits C (k.show i run t s) h r d ↔ Waits C k h r d ∧ key h r ≠ key (i, some (t.take 4, k.part (i, run))) run := by
  rcases h with ⟨l, _ | ⟨t', x'⟩⟩
  · exact ⟨fun w => ⟨w, nofun⟩, fun w => w.1⟩
  by_cases e : (t'.step 1, l) = (t.step 1, i)
  · obtain ⟨e, rfl⟩ := Prod.mk.inj e
    simp only [Waits, Core.show, e, update_self, reduceCtorEq, false_and, and_false, false_iff]
    exact fun w => w.2 (by rw [Option.some.inj (own.symm.trans w.1.2.1)]; rfl)
  · simp only [Waits, Core.show, update_of_ne e]
    exact ⟨fun w => ⟨w, fun c => by cases c; exact e (by rw [(g.owner _ _ _ own).2 _ w.2.1])⟩, fun w => w.1⟩
omit own in
theorem show_tidy (s) : Tidy R₀ (k.show i run t s) :=
  ⟨g.tosses, g.owner, g.free, fun p e => (update_of_ne (fun c => by simp [Core.show, c, made] at e) ..).trans (g.shown p e)⟩
end

end Glaze.Game.Generated.Plant.Committing
