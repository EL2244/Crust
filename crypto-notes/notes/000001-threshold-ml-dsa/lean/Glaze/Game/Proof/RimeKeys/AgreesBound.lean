import Glaze.Game.Proof.RimeKeys.AgreesDefs
import Glaze.Game.Proof.Generated.PlantAgreesBoundTools
/-! # Calls in order: the flag is seldom up -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant.Order (Risk anyOf_spec room_insert lv_map lv_all lv_mono)
variable {Γ : Setting} {R : ℕ}

/-! ## Digests in the table -/
def val : (z : Ora₇ Γ.ρ) → z.Ans → Option Dig | .coin .., a => some a | .pad .., a => some a.1 | _, _ => none
def weight : Ora₇ Γ.ρ → ℕ | .coin .. | .pad .. => 1 | _ => 0
def who : Ora₇ Γ.ρ → Option (Party Γ.ρ) | .coin l _ | .pad _ l _ => some l | _ => none
theorem digestAt_eq (T) (z : Ora₇ Γ.ρ) : digestAt T z = (T z).bind (val z) := by
  cases z <;> simp only [digestAt] <;> (cases T _ <;> rfl)
theorem digestAt_update {T} {z z' : Ora₇ Γ.ρ} {a d} (h : digestAt (update T z (some a)) z' = some d) :
    z' = z ∧ val z a = some d ∨ z' ≠ z ∧ digestAt T z' = some d := by
  rw [digestAt_eq] at h
  by_cases e : z' = z
  · subst e; rw [update_self] at h; exact .inl ⟨rfl, h⟩
  · rw [update_of_ne e, ← digestAt_eq] at h; exact .inr ⟨e, h⟩
theorem val_weight {z : Ora₇ Γ.ρ} {a d} (h : val z a = some d) : weight z = 1 := by cases z <;> first | rfl | cases h
/-- The digests that a fresh value must miss. -/
def used (m : Mach Γ R) (o : Option (Party Γ.ρ)) : Set Dig := {d | (∃ z, digestAt m.table z = some d) ∨
  ∃ l ∈ o, (∃ v, m.number v ≠ none ∧ d = (v l).digest) ∨ ∃ v e, m.echo v = some e ∧ d = (Trail.step e.1 3 l).digest}
variable (j : Party Γ.ρ) (Q : ℕ)
/-- The tables are sound, and `n` more digests fit into `Q`. -/
structure Fine (n : ℕ) (m : Mach Γ R) : Prop where
  sound : Sound j m
  sent : ∀ i run d, m.sent (i, run) = some d → ∃ c, m.table (.coin i c) = some d
  few : ∀ i, {run | m.sent (i, run) ≠ none}.encard ≤ m.tosses i
  room : ∀ o, (used m o).encard + n ≤ Q
variable {j Q} {n k : ℕ} {m m' : Mach Γ R} {i : Party Γ.ρ} {run : ℕ}
theorem Fine.same (h : Fine j Q n m) (le : k ≤ n) (e₁ : m'.table = m.table) (e₂ : m'.number = m.number)
    (e₄ : m'.coins = m.coins) (e₅ : m'.echo = m.echo) (e₆ : m'.sent = m.sent) (e₇ : m'.tosses = m.tosses) : Fine j Q k m' := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, fun o => le_trans ?_ (h.room o)⟩
  · rw [e₁]; exact h.sound.apart
  · rw [e₁, e₂, e₄]; exact h.sound.coins
  · rw [e₁, e₅]; exact h.sound.pads
  · rw [e₆]; exact h.sound.runs
  · rw [e₁, e₆]; exact h.sent
  · rw [e₆, e₇]; exact h.few
  · unfold used; rw [e₁, e₂, e₅]; gcongr

/-- A read finds its value, or draws one that misses the digests in use. -/
def Read (z : Ora₇ Γ.ρ) (m : Mach Γ R) (r : z.Ans × Mach Γ R) : Prop := m.table z = some r.1 ∧ r.2 = m ∨
  m.table z = none ∧ r.2 = { m with table := update m.table z (some r.1) } ∧ ∀ d ∈ val z r.1, d ∉ used m (who z)
theorem read_risk (z : Ora₇ Γ.ρ) (h : (used m (who z)).encard ≤ Q) : Risk (m.read z) (weight z * (Q / 2 ^ 512)) (Read z m) := by
  unfold Mach.read
  rcases e : m.table z with _ | a
  · refine Risk.map (Risk.sample ?_)
    have dig : mean (Common.unif Dig) (fun d => ind (d ∈ used m (who z))) ≤ ((1 : ℕ) : ℝ≥0∞) * (Q / 2 ^ 512) := by
      rw [Nat.cast_one, one_mul, ← card_Dig]; exact mean_unif_set _ Q h
    cases z with
    | coin =>
      exact (mean_mono _ fun d _ => ind_mono fun a => not_not.1 fun b => a (.inr ⟨e, rfl, fun d' hd => by cases hd; exact b⟩)).trans dig
    | pad t l op =>
      refine le_trans (b := mean (Common.unif (Dig × Image)) fun p => ind (p.1 ∈ used m (who (.pad t l op))))
        (mean_mono _ fun d _ => ind_mono fun a => not_not.1 fun b => a (.inr ⟨e, rfl, fun d' hd => by cases hd; exact b⟩)) ?_
      rw [mean_unif_prod]
      simp only [mean_const]
      exact dig
    | _ => exact mean_le _ fun d _ => by rw [ind_neg (not_not.2 (.inr ⟨e, rfl, fun d' hd => by cases hd⟩))]; exact zero_le
  · exact Risk.sure (.inl ⟨e, rfl⟩)
theorem Fine.read {z : Ora₇ Γ.ρ} {r} (h : Fine j Q (n + weight z) m) (a : Read z m r) : Fine j Q n r.2 := by
  obtain ⟨-, e⟩ | ⟨free, e, miss⟩ := a <;> rw [e]
  · exact h.same (Nat.le_add_right ..) rfl rfl rfl rfl rfl rfl
  have old {z' d} (a : digestAt m.table z' = some d) : val z r.1 ≠ some d := fun b => miss d b (.inl ⟨z', a⟩)
  refine ⟨⟨fun z₁ z₂ d a b => ?_, fun v l c num ne a => ?_, fun v e l op pad ec ne a b => ?_, h.sound.runs⟩, fun i run d a => ?_, h.few, fun o => ?_⟩
  · obtain ⟨e₁, a⟩ | ⟨e₁, a⟩ := digestAt_update a <;> obtain ⟨e₂, b⟩ | ⟨e₂, b⟩ := digestAt_update b
    exacts [e₁.trans e₂.symm, (old b a).elim, (old a b).elim, h.sound.apart _ _ d a b]
  · obtain ⟨e₁, a⟩ | ⟨-, a⟩ := digestAt_update (z' := .coin l c) a
    · exact (miss _ a (.inr ⟨l, e₁ ▸ rfl, .inl ⟨v, num, rfl⟩⟩)).elim
    · exact h.sound.coins v l c num ne a
  · have a' : update m.table z (some r.1) (.pad (e.1.take 2) l op) = some pad := a
    obtain ⟨e₁, c⟩ | ⟨e₁, -⟩ := digestAt_update (T := m.table) (z := z) (a := r.1) (z' := .pad (e.1.take 2) l op) (d := pad.1)
      (by simp only [digestAt, a', Option.map_some])
    · exact (miss _ c (.inr ⟨l, e₁ ▸ rfl, .inr ⟨v, e, ec, b⟩⟩)).elim
    · exact h.sound.pads v e l op pad ec ne (by rwa [update_of_ne e₁] at a') b
  · obtain ⟨c, hc⟩ := h.sent i run d a
    refine ⟨c, (update_of_ne (fun e => ?_) _ _).trans hc⟩
    rw [← e, hc] at free; cases free
  · rcases hv : val z r.1 with _ | t
    · refine le_trans ?_ (h.room o)
      gcongr
      · rintro d (⟨z', a⟩ | a)
        · obtain ⟨-, b⟩ | ⟨-, b⟩ := digestAt_update a
          exacts [by simp [hv] at b, .inl ⟨z', b⟩]
        · exact .inr a
      · exact Nat.le_add_right ..
    · refine room_insert (t := t) (val_weight hv ▸ h.room o) ?_
      rintro d (⟨z', a⟩ | a)
      · obtain ⟨-, b⟩ | ⟨-, b⟩ := digestAt_update a
        exacts [.inl (by rw [hv] at b; exact (Option.some.inj b).symm), .inr (.inl ⟨z', b⟩)]
      · exact .inr (.inr a)
theorem Fine.reads (z : Ora₇ Γ.ρ) (h : Fine j Q (n + weight z) m) :
    Risk (m.read z) (weight z * (Q / 2 ^ 512)) fun r => Fine j Q n r.2 :=
  (read_risk z (le_self_add.trans (h.room _))).mono le_rfl fun _ a => h.read a

/-! ## The notes -/
theorem Fine.still (h : Fine j Q n m) (le : k ≤ n) (s : Still m m') : Fine j Q k m' := by
  obtain ⟨⟨-, T, b, c, s, -, rfl⟩, e⟩ := s
  exact h.same le e rfl rfl rfl rfl rfl
/-- A view gets its number. -/
theorem Fine.number (h : Fine j Q (n + 1) m) (v c) : Fine j Q n (numberAt j v c m) := by
  unfold numberAt
  split
  · refine ⟨⟨h.sound.apart, fun v' l x num ne a => ?_, h.sound.pads, h.sound.runs⟩, h.sent, h.few, fun o => ?_⟩
    · dsimp only at num a ⊢
      by_cases e : v' = v
      · subst e
        obtain ⟨x', e, hx⟩ := anyOf_spec (P := fun c => m.table (.coin l c) = some (v' l).digest) ⟨x, a⟩
        rw [update_self, coinsOf, if_neg ne, e]
        cases h.sound.apart (.coin l x) (.coin l x') _ a hx; rfl
      · rw [update_of_ne e] at num ⊢; exact h.sound.coins v' l x num ne a
    · refine room_insert (t := o.elim 0 fun l => (v l).digest) (h.room o) ?_
      rintro d (a | ⟨l, rfl, ⟨v', num, rfl⟩ | a⟩)
      · exact .inr (.inl a)
      · by_cases e : v' = v
        · exact .inl (e ▸ rfl)
        · exact .inr (.inr ⟨l, rfl, .inl ⟨v', by rwa [← update_of_ne (f := m.number) e], rfl⟩⟩)
      · exact .inr (.inr ⟨l, rfl, .inr a⟩)
  · exact h.same (Nat.le_succ n) rfl rfl rfl rfl rfl rfl
/-- The opening of `j` fixes the other images. -/
theorem Fine.echo (h : Fine j Q (n + 1) m) (t) : Fine j Q n (m.before j (.act i run (.open t))) := by
  simp only [Mach.before]
  split
  swap; · exact h.same (Nat.le_succ n) rfl rfl rfl rfl rfl rfl
  have cases {v e} (a : update m.echo (t.step 1) (some (t, fun l => if l = j then 0 else imageOf m.table t l)) v = some e) :
      m.echo v = some e ∨ e = (t, fun l => if l = j then 0 else imageOf m.table t l) := by
    by_cases b : v = t.step 1
    · subst b; rw [update_self] at a; exact .inr (Option.some.inj a).symm
    · rw [update_of_ne b] at a; exact .inl a
  refine ⟨⟨h.sound.apart, h.sound.coins, fun v e l op pad ec ne a b => ?_, h.sound.runs⟩, h.sent, h.few, fun o => ?_⟩
  · obtain c | rfl := cases ec
    · exact h.sound.pads v e l op pad c ne a b
    · obtain ⟨x, e, hx, op', h'⟩ := anyOf_spec (P := fun pad : Dig × Image => pad.1 = (t.step 3 l).digest ∧
        ∃ op, m.table (.pad (t.take 2) l op) = some pad) ⟨pad, b, op, a⟩
      have a : m.table (.pad (t.take 2) l op) = some pad := a
      have := h.sound.apart (.pad (t.take 2) l op) (.pad (t.take 2) l op') (t.step 3 l).digest
        (by simp only [digestAt, a, Option.map_some]; exact congrArg some b) (by simp only [digestAt, h', Option.map_some]; exact congrArg some hx)
      cases this
      cases a.symm.trans h'
      simp only [if_neg ne, imageOf, e, Option.elim_some]
  · refine room_insert (t := o.elim 0 fun l => (t.step 3 l).digest) (h.room o) ?_
    rintro d (a | ⟨l, rfl, a | ⟨v, e, ec, rfl⟩⟩)
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨l, rfl, .inl a⟩)
    · obtain b | rfl := cases ec
      exacts [.inr (.inr ⟨l, rfl, .inr ⟨v, e, b, rfl⟩⟩), .inl rfl]
/-- The coins whose digests the party has sent. -/
def spent (m : Mach Γ R) (i : Party Γ.ρ) : Set B32 := {c | ∃ run d, m.sent (i, run) = some d ∧ m.table (.coin i c) = some d}
theorem Fine.spent (h : Fine j Q n m) : (spent m i).encard ≤ m.tosses i := by
  refine le_trans ?_ (h.few i)
  refine Set.encard_le_encard_of_injOn (f := fun c => if a : c ∈ Order.spent m i then a.choose else 0) (fun c a => ?_) fun c a c' a' e => ?_
  · obtain ⟨d, b, -⟩ := a.choose_spec
    simp only [dif_pos a, Set.mem_setOf_eq, b]; simp
  · simp only [dif_pos a, dif_pos a'] at e
    obtain ⟨d, b, f⟩ := a.choose_spec; obtain ⟨d', b', f'⟩ := a'.choose_spec
    rw [e, b'] at b; cases b
    cases h.sound.apart (.coin i c) (.coin i c') _ f f'; rfl
/-- A fresh coin has a digest that the party has not sent. -/
theorem Fine.toss (h : Fine j Q (n + 1) m) {c r} (fresh : c ∉ Order.spent m i) (a : Read (.coin i c) m r) :
    Fine j Q n (Mach.after r.2 (.act i run .toss) r.1) := by
  have g := Fine.read (z := .coin i c) h a
  have ⟨tab, new⟩ : r.2.table (.coin i c) = some r.1 ∧ ∀ run', r.2.sent (i, run') ≠ some r.1 := by
    obtain ⟨b, e⟩ | ⟨-, e, miss⟩ := a <;> rw [e]
    · exact ⟨b, fun run' f => fresh ⟨run', _, f, b⟩⟩
    · exact ⟨update_self (Ora₇.coin i c) _ m.table, fun run' f => let ⟨c', hc⟩ := h.sent i run' _ f; miss _ rfl (.inl ⟨.coin i c', hc⟩)⟩
  have cases {l run' d} (a : update r.2.sent (i, run) (some r.1) (l, run') = some d) :
      l = i ∧ run' = run ∧ d = r.1 ∨ r.2.sent (l, run') = some d := by
    by_cases e : (l, run') = (i, run)
    · rw [e, update_self] at a; cases e; exact .inl ⟨rfl, rfl, (Option.some.inj a).symm⟩
    · rw [update_of_ne e] at a; exact .inr a
  refine ⟨⟨g.sound.apart, g.sound.coins, g.sound.pads, fun l r₁ r₂ d a b => ?_⟩, fun l r₁ d a => ?_, fun l => ?_, g.room⟩
  · obtain ⟨e, e₁, e'⟩ | a := cases a <;> obtain ⟨f, f₁, f'⟩ | b := cases b
    exacts [e₁.trans f₁.symm, (new r₂ (e ▸ e' ▸ b)).elim, (new r₁ (f ▸ f' ▸ a)).elim, g.sound.runs l r₁ r₂ d a b]
  · obtain ⟨rfl, -, rfl⟩ | a := cases a
    exacts [⟨c, tab⟩, g.sent l r₁ d a]
  · show {run' | update r.2.sent (i, run) (some r.1) (l, run') ≠ none}.encard ≤ (update r.2.tosses i (r.2.tosses i + 1) l : ℕ)
    by_cases e : l = i
    · subst e; rw [update_self, Nat.cast_succ]
      refine ((Set.encard_le_encard fun run' a => ?_).trans (Set.encard_insert_le _ run)).trans (add_le_add_left (g.few l) 1)
      by_cases f : run' = run
      exacts [.inl f, .inr (by rwa [Set.mem_setOf_eq, update_of_ne (by simp [f])] at a)]
    · rw [update_of_ne e]
      refine (Set.encard_le_encard fun run' a => ?_).trans (g.few l)
      rwa [Set.mem_setOf_eq, update_of_ne (by simp [e])] at a

/-! ## The bound -/
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {N : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ} {X : Fin R → Made Γ.ρ}
/-- One call keeps the tables sound but for a small chance. -/
theorem plain_risk (eff : Effects test C j N Qr runs X) (y : Inner Γ) (e : Extra Γ) (h : m.stop ∨ Fine j Q (n + cost y) m) :
    Risk (plain test C j N Qr runs X y (m, e)) (cost y * ((∑ i, runs i : ℕ) / 2 ^ 256 + 2 * Q / 2 ^ 512))
      fun r => r.2.1.stop ∨ Fine j Q n r.2.1 := by
  by_cases stop : m.stop ∨ ¬ Fits C j N Qr runs m y
  · exact Risk.sure (lv_mono ((eff y m e).2 stop) fun _ a => .inl a)
  push Not at stop
  replace h := h.resolve_left stop.1
  have known (f : ∀ a m', Effect j y m a m' → Fine j Q n m') :
      Risk (plain test C j N Qr runs X y (m, e)) (cost y * ((∑ i, runs i : ℕ) / 2 ^ 256 + 2 * Q / 2 ^ 512))
        fun r => r.2.1.stop ∨ Fine j Q n r.2.1 :=
    Risk.sure (lv_mono ((eff y m e).1 stop.1 stop.2) fun _ a => .inr (f _ _ a.2))
  have le : n ≤ n + cost y := Nat.le_add_right ..
  have h₀ {k} (a : k ≤ cost y) : Fine j Q (n + k) (m.halt (¬ m.Allows C j N Qr runs y)) := h.same (by omega) rfl rfl rfl rfl rfl rfl
  have two : (Q : ℝ≥0∞) / 2 ^ 512 ≤ 2 * Q / 2 ^ 512 := by gcongr; rw [two_mul]; exact le_self_add
  have rate {k : ℕ} (a : k ≤ cost y) : (k : ℝ≥0∞) * (Q / 2 ^ 512) ≤ cost y * ((∑ i, runs i : ℕ) / 2 ^ 256 + 2 * Q / 2 ^ 512) := by
    gcongr; exact two.trans le_add_self
  have one (z : Ora₇ Γ.ρ) : weight z ≤ 1 := by cases z <;> simp [weight]
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact known fun _ _ a => h.still le a
  · exact Risk.map (Risk.map (((h₀ (one z)).reads z).mono (rate (one z)) fun _ a => .inr a))
  · refine known fun _ _ a => ?_
    cases c <;> cases x <;> first | exact h.still le a | (rw [a]; exact h.same le rfl rfl rfl rfl rfl rfl)
  cases x with
  | ora z => exact Risk.map (Risk.map (((h₀ (one z)).reads z).mono (rate (one z)) fun _ a => .inr a))
  | sign x => exact known fun _ _ a => by rw [a]; exact h.same le rfl rfl rfl rfl rfl rfl
  | check l x => exact known fun _ _ a => by rw [a.1]; exact h.same le rfl rfl rfl rfl rfl rfl
  | toss =>
    have g := h₀ (k := 1) le_rfl
    have lt : (m.halt (¬ m.Allows C j N Qr runs (.act i run .toss))).tosses i ≤ ∑ i, runs i :=
      stop.2.1.2.1.le.trans (single_le_sum (f := runs) (fun _ _ => Nat.zero_le _) (mem_univ i))
    refine Risk.map ?_
    simp only [Mach.before, reply]
    generalize m.halt (¬ m.Allows C j N Qr runs (.act i run .toss)) = m₀ at g lt
    have few : (spent m₀ i).encard ≤ (∑ i, runs i : ℕ) := g.spent.trans (by exact_mod_cast lt)
    refine (Risk.bind (P := (· ∉ spent m₀ i)) (e := (∑ i, runs i : ℕ) / 2 ^ 256) (e' := Q / 2 ^ 512) (Risk.sample ?_) fun c fresh => ?_).mono ?_
      fun _ a => a
    · have : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
        rw [show Fintype.card B32 = 256 ^ 32 by simp, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
      simpa only [not_not, this] using mean_unif_set (spent m₀ i) _ few
    · have g' : Fine j Q (n + 1) { m₀ with coin := update m₀.coin (i, run) c, op := update m₀.op (i, run) 0 } :=
        g.same le_rfl rfl rfl rfl rfl rfl rfl
      exact Risk.map ((read_risk (.coin i c) (le_self_add.trans (g'.room _))).mono (by simp [weight]) fun r a => .inr (g'.toss fresh a))
    · simp only [cost, Nat.cast_one, one_mul]; gcongr
  | coin v =>
    refine known fun c _ a => ?_
    have g : Fine j Q (n + 1) m := h.same (by simp only [cost]; omega) rfl rfl rfl rfl rfl rfl
    rw [a]; split
    exacts [(g.number v c).same le_rfl rfl rfl rfl rfl rfl rfl, g.same (Nat.le_succ n) rfl rfl rfl rfl rfl rfl]
  | hide t salt A =>
    have c : 1 ≤ cost (.act i run (.hide t salt A)) := by simp only [cost]; omega
    have g : Fine j Q (n + 1) (seeded (m.halt (¬ m.Allows C j N Qr runs (.act i run (.hide t salt A)))) (t.step 1) salt A) := by
      unfold seeded; split <;> exact (h₀ c).same le_rfl rfl rfl rfl rfl rfl rfl
    refine Risk.map ?_
    simp only [Mach.before, reply]
    generalize seeded _ _ _ _ = m₀ at g
    refine Risk.draw fun d _ => ?_
    rcases piece test d with _ | p
    · exact Risk.sure (Or.inr (g.same (Nat.le_succ n) rfl rfl rfl rfl rfl rfl))
    · refine Risk.draw fun op _ => Risk.map ((Fine.reads (m := { m₀ with piece := update m₀.piece (i, run) p, op := update m₀.op (i, run) op })
        (.pad t i op) (g.same le_rfl rfl rfl rfl rfl rfl rfl)).mono (rate c) fun r a => .inr (a.same le_rfl rfl rfl rfl rfl rfl rfl))
  | «open» t => exact known fun _ _ a => by rw [a.2]; exact (Fine.echo (i := i) (run := run) h t).same le_rfl rfl rfl rfl rfl rfl rfl
  | keep x =>
    refine known fun _ _ a => ?_
    obtain ⟨-, a⟩ | a := a <;> rw [a] <;> exact h.same le rfl rfl rfl rfl rfl rfl
  | load x => exact known fun _ _ ⟨_, a, e⟩ => by rw [e]; exact (h.still le a).same le_rfl rfl rfl rfl rfl rfl rfl
  | session x y =>
    refine known fun o _ ⟨_, a, e⟩ => ?_
    rw [e]; cases o <;> exact (h.still le a).same le_rfl rfl rfl rfl rfl rfl rfl
theorem watch_risk (eff : Effects test C j N Qr runs X) {α : Type} {D : Prog (Inner Γ) Inner.Ans α} (paid : Hybrid.Paid cost D n) (e : Extra Γ)
    (h : m.stop ∨ Fine j Q n m) :
    Risk (D.serve (watch test C j N Qr runs X) ((m, e), False)) (n * ((∑ i, runs i : ℕ) / 2 ^ 256 + 2 * Q / 2 ^ 512)) fun r => ¬ r.2.2 := by
  induction D generalizing n m e with
  | ret a => exact Risk.sure id
  | draw l f ih => exact Risk.draw fun b hb => ih b (paid b hb) e h
  | ask y f ih =>
    have le := paid.1
    refine (Risk.bind (P := fun r => ¬ r.2.2 ∧ (r.2.1.1.stop ∨ Fine j Q (n - cost y) r.2.1.1))
      (e' := (n - cost y : ℕ) * ((∑ i, runs i : ℕ) / 2 ^ 256 + 2 * Q / 2 ^ 512))
      (Risk.map ((plain_risk eff y e (by rwa [Nat.sub_add_cancel le])).mono le_rfl fun r a =>
        ⟨fun b => b.elim id fun b => b (a.imp_right (·.sound)), a⟩)) ?_).mono
      (le_of_eq (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le])) fun _ a => a
    rintro ⟨a, ⟨m', e'⟩, b⟩ ⟨down, fine⟩
    obtain rfl : b = False := eq_false down
    exact ih a (paid.2 a) e' fine
theorem fine_start : Fine j Q Q ({} : Mach Γ R) := by
  have none (z d) : digestAt ({} : Mach Γ R).table z ≠ some d := by rw [digestAt_eq]; exact nofun
  refine ⟨⟨fun z _ d a => (none z d a).elim, fun _ _ _ a => (a rfl).elim, fun _ _ _ _ _ => nofun, fun _ _ _ _ => nofun⟩, fun _ _ _ => nofun,
    fun i => by simp, fun o => ?_⟩
  have : used ({} : Mach Γ R) o = ∅ := Set.eq_empty_of_forall_notMem fun d a => by
    obtain ⟨z, a⟩ | ⟨l, -, ⟨v, a, -⟩ | ⟨v, e, a, -⟩⟩ := a
    exacts [none z d a, a rfl, nomatch a]
  simp [this]
/-- **The flag is seldom up.** -/
theorem seldom (eff : Effects test C j N Qr runs X) : Seldom test C j N Qr runs X := fun D Q h s paid => by
  simpa only [not_not] using watch_risk eff paid {} (.inr fine_start) _ h s

end Glaze.Game.RimeKeys.Plant.Order
