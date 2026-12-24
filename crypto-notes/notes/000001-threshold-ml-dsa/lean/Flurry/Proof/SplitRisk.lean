import Flurry.Proof.BaseFrame
import Flurry.Proof.SplitKeys
import Flurry.Proof.Base.Plan
import Common.Dist
import Common.Prog
import Common.Tools.Mean
import Common.Tools.ChallengeSpectrum
import Common.MLDSA
import Common.Basic
import Common.Oracle
/-! # Split: the probability that two offers or tokens share a digest while the log is apart -/
noncomputable section
open Common
namespace Flurry.Cut
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α β : Type}

/-- An event with at most one point has probability 1/|Y| at most. -/
theorem mean_single {Y : Type} [Fintype Y] [Nonempty Y] (hY : (2 : ℝ≥0∞) ^ 384 ≤ Fintype.card Y) (E : Y → Prop)
    (h : ∀ a b, E a → E b → a = b) : mean (unif Y) (fun a => ind (E a)) ≤ 1 / 2 ^ 384 := by
  rw [mean_unif_ind]
  refine ENNReal.div_le_div ?_ hY
  exact_mod_cast card_le_one.2 fun a ha b hb => h a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
/-- The same for an event that names an entry of a list, with at most one point for each entry. -/
theorem mean_listed {Y D : Type} [Fintype Y] [Nonempty Y] (hY : (2 : ℝ≥0∞) ^ 384 ≤ Fintype.card Y) (l : List D)
    (E : D → Y → Prop) (h : ∀ d a b, E d a → E d b → a = b) {M : ℕ} (hM : l.length ≤ M) :
    mean (unif Y) (fun a => ind (∃ d ∈ l, E d a)) ≤ M / 2 ^ 384 := by
  have one : ∀ a, ind (∃ d ∈ l, E d a) ≤ ∑ d ∈ l.toFinset, ind (E d a) := fun a => by
    by_cases e : ∃ d ∈ l, E d a
    · obtain ⟨d, hd, e⟩ := e
      refine (ind_le_one _).trans (le_trans ?_
        (single_le_sum (f := fun d => ind (E d a)) (fun _ _ => zero_le) (List.mem_toFinset.2 hd)))
      simp [ind, e]
    · simp only [ind, e, if_false]; exact zero_le
  refine (mean_mono _ fun a _ => one a).trans ?_
  rw [mean_sum]
  refine (sum_le_sum fun d _ => mean_single hY (E d) (h d)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one_div]
  exact ENNReal.div_le_div_right (by exact_mod_cast (List.toFinset_card_le l).trans hM) _

/-- Each digest in fresh stands in the log with its opening, the pair keys are p and the run is not dead. -/
structure Sane (p : Party G → Party G → PairKey) (K : Mid G) : Prop where
  seen : ∀ d ∈ K.fresh, ∃ st sd, (.inl (.commit st sd), d) ∈ K.log
  pair : K.pair = p
  live : ¬ K.dead
def Twice (K : Mid G) : Prop := K.toKept.Apart ∧ ¬ K.fresh.Nodup
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (p : Party G → Party G → PairKey) (M : ℕ)
/-- The act adds at most n digests, and each makes Twice true with probability M/2^384 at most. -/
def Risk (n : ℕ) (α : Type) (q : MidAct G α) : Prop := ∀ s, Sane p s → s.fresh.length + n ≤ M →
  (∀ r ∈ (Common.fixed g (q.run s)).support, Sane p r.2 ∧ r.2.fresh.length ≤ s.fresh.length + n) ∧
  mean (Common.fixed g (q.run s)) (fun r => ind (Twice r.2)) ≤ ind (Twice s) + n * (M / 2 ^ 384)
theorem graded_risk : Graded (Risk g p M) := by
  refine ⟨fun _ o s hs _ => ⟨fun r hr => ?_, by simp⟩, fun _ _ q f a b hq hf s hs hM => ?_, fun _ q a b h l s hs hM => ?_⟩
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨hs, le_rfl⟩
  · obtain ⟨h1, h2⟩ := hq s hs (by omega)
    rw [act_run_bind, fx_bind]
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨⟨_ | x, s'⟩, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨(h1 _ ha).1, (h1 _ ha).2.trans (by omega)⟩
      · have := (h1 _ ha).2
        have := (hf x s' (h1 _ ha).1 (by dsimp only at this; omega)).1 r hr
        exact ⟨this.1, by have := this.2; dsimp only at *; omega⟩
    · rw [mean_bind, Nat.cast_add, add_mul, ← add_assoc]
      refine le_trans (mean_mono _ (g' := fun r => ind (Twice r.2) + b * (M / 2 ^ 384)) ?_) ?_
      · rintro ⟨_ | x, s'⟩ ha
        · simp
        · have := (h1 _ ha).2
          exact (hf x s' (h1 _ ha).1 (by dsimp only at this; omega)).2
      · rw [mean_add, mean_const]; exact add_le_add h2 le_rfl
  · obtain ⟨h1, h2⟩ := h s hs (by omega)
    exact ⟨fun r hr => ⟨(h1 r hr).1, (h1 r hr).2.trans (by omega)⟩, h2.trans (by gcongr)⟩
variable {g p M}
/-- The log grows, and fresh, the pair keys and dead stay. -/
def Quiet (s s' : Mid G) : Prop := s.log ⊆ s'.log ∧ s'.fresh = s.fresh ∧ s'.pair = s.pair ∧ s'.dead = s.dead
theorem Quiet.sane {s s' : Mid G} (h : Quiet s s') (hs : Sane p s) : Sane p s' :=
  ⟨fun d hd => by obtain ⟨st, sd, e⟩ := hs.seen d (h.2.1 ▸ hd); exact ⟨st, sd, h.1 e⟩, h.2.2.1.trans hs.pair,
    h.2.2.2 ▸ hs.live⟩
theorem Quiet.twice {s s' : Mid G} (h : Quiet s s') (ht : Twice s') : Twice s :=
  ⟨fun a ha b hb => ht.1 a (h.1 ha) b (h.1 hb), h.2.1 ▸ ht.2⟩
theorem Quiet.refl (s : Mid G) : Quiet s s := ⟨fun _ h => h, rfl, rfl, rfl⟩
theorem Quiet.note {s s' : Mid G} (h : Quiet s s') (e : (GIn G ⊕ Bytes) × Dig) : Quiet s { s' with log := e :: s'.log } :=
  ⟨fun _ ha => List.mem_cons_of_mem _ (h.1 ha), h.2⟩
theorem risk_quiet {q : MidAct G α} (h : ∀ s, ALeaves (Quiet s) q fun _ => Quiet s) : Risk g p M 0 α q := fun s hs _ =>
  have k := (h s).fixed g s (.refl s)
  ⟨fun r hr => ⟨(k r hr).sane hs, by rw [(k r hr).2.1]; exact le_rfl⟩,
    (mean_le _ fun r hr => ind_mono (k r hr).twice).trans le_self_add⟩
theorem risk_up (q : Prog (Bytes ⊕ Own G) (Plain G) α) : Risk g p M 0 α (up q) := risk_quiet fun _ => .up q fun _ _ h => h
theorem risk_get : Risk g p M 0 _ get := risk_quiet fun _ => .get fun _ h => h
theorem risk_key (m i j x) : Risk g p M 0 _ (withKey m i j x) := (graded_risk g p M).front risk_get fun _ => risk_up _
theorem risk_each {f : Party G → MidAct G α} (h : ∀ j, Risk g p M 0 _ (f j)) : Risk g p M 0 _ (each G.N f) :=
  (graded_risk g p M).each (k := 0) h
theorem risk_share (m κ k r w sum) : Risk g p M 0 _ (shareBy withKey m κ k r w sum) :=
  have hP := graded_risk g p M
  hP.front (risk_each fun _ => Graded.ite _ (risk_key _ _ _ _) (hP.pure _)) fun _ =>
    hP.front (risk_quiet fun _ => .modify _ fun _ h => h) fun _ => risk_key _ _ _ (.keep ..)
theorem risk_shut (m st x v) : Risk g p M 1 _ (shut m st x v) := fun s hs hM => by
  have run : Common.fixed g ((shut m st x v).run s) = (unif Seed).map fun sd =>
      let o : Dig × Cover := g (.inr (.g (.commit st sd)))
      (some (o.1, v + o.2), { s with
        log := (.inl (.commit st sd), o.1) :: s.log, fresh := o.1 :: s.fresh
        seed := update s.seed m.next sd, x := update s.x m.next x }) := by
    simp only [shut, act_run_bind, up_run, fx_bind, fx_map, fx_sample, own, fx_call, PMF.bind_map, PMF.pure_map,
      PMF.pure_bind, modify_run, fx_pure, act_run_pure, Function.comp_def]
    rfl
  rw [run]
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨sd, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨⟨fun d hd => ?_, hs.pair, hs.live⟩, le_rfl⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨st, sd, List.mem_cons_self⟩
    · obtain ⟨st', sd', e⟩ := hs.seen d hd; exact ⟨st', sd', List.mem_cons_of_mem _ e⟩
  · rw [mean_map, Nat.cast_one, one_mul]
    refine le_trans (mean_mono _ (g' := fun sd => ind (Twice s) +
      ind (∃ d ∈ s.fresh, s.toKept.Apart ∧ (.inl (.commit st sd), d) ∈ s.log)) fun sd _ => ?_) ?_
    · refine (ind_mono fun ht => ?_).trans (ind_or_le _ _)
      have ap : s.toKept.Apart := fun a ha b hb => ht.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      by_cases hn : s.fresh.Nodup
      · have hd := not_not.1 fun h => ht.2 (List.nodup_cons.2 ⟨h, hn⟩)
        obtain ⟨st', sd', e⟩ := hs.seen _ hd
        have := ht.1 _ List.mem_cons_self _ (List.mem_cons_of_mem _ e) rfl
        exact .inr ⟨_, hd, ap, by dsimp only at this; rw [this]; exact e⟩
      · exact .inl ⟨ap, hn⟩
    · rw [mean_add, mean_const]
      refine add_le_add le_rfl (mean_listed card_seed.ge s.fresh _ (fun d a b ha hb => ?_) (by omega))
      have := ha.1 _ ha.2 _ hb.2 rfl
      simpa using this
/-- Offer and Commit add one digest each, and no other part adds any. -/
theorem risk_parts (A : Mat) (m : Mem G) : Parts (Risk g p M) (logged A) ⟨0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0⟩ m := by
  have hP := graded_risk g p M
  refine ⟨fun x => ⟨risk_quiet fun s => (framed_H (fun _ _ _ h => h.note _) x).1,
      risk_quiet fun s => (framed_H (fun _ _ _ h => h.note _) x).2⟩,
    fun y => ⟨risk_quiet fun s => (framed_fips (fun _ _ _ h => h.note _) y).1,
      risk_quiet fun s => (framed_fips (fun _ _ _ h => h.note _) y).2⟩,
    fun grp i => hP.front (risk_up _) fun _ => hP.bind _ _ _ _ 1 0 (risk_shut _ _ _ _) fun _ =>
      hP.back (risk_each (f := fun j => withKey m i j (.deal grp i j _)) fun _ => risk_key _ _ _ (.deal ..)) _,
    fun _ _ => hP.back risk_get _, fun _ _ _ _ _ => risk_share _ _ _ _ _ _,
    fun _ _ _ _ _ _ => hP.front (risk_share _ _ _ _ _ _) fun _ => hP.front (hP.need _ _) fun _ => risk_up _,
    fun _ => hP.front (risk_up _) fun _ => risk_shut _ _ _ _, fun _ _ _ _ => hP.back risk_get _,
    fun _ _ _ _ _ _ _ => hP.front (risk_each fun _ => Graded.ite _ (risk_key _ _ _ _) (hP.pure _)) fun _ => hP.back risk_get _,
    fun _ _ _ => risk_key _ _ _ (.tag ..), fun _ _ _ _ => hP.back (risk_key _ _ _ (.tag ..)) _⟩
end Flurry.Cut
