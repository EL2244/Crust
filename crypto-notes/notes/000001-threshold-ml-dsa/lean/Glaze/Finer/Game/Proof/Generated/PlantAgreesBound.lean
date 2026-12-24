import Glaze.Finer.Game.Proof.Generated.PlantAgreesBoundTools
-- A copy of `Glaze.Game.Proof.Generated.PlantAgreesBound` for cells of 11 bits and more signers.
/-! # Calls in order: the flag is seldom up -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {N : Numbers} {Qr R₀ Q n k : ℕ} {X : Fin R → Full Γ} {m m' : Mach Γ R}
  {i : Party Γ.ρ} {run : ℕ}

theorem Fine.still (h : Fine C Q n m) (le : k ≤ n) (s : Still m m') : Fine C Q k m' := by
  obtain ⟨⟨-, T, b, s, k, -, -, rfl⟩, e⟩ := s
  exact h.same le e rfl rfl rfl rfl rfl rfl
/-- A view gets its number. -/
theorem Fine.number (h : Fine C Q (n + 1) m) (v c) :
    Fine C Q n (numberAt C v { m with opened := update m.opened v (update (m.opened v) i (some c)) }) := by
  have back {v' l} (a : update m.opened v (update (m.opened v) i (some c)) v' l = none) : m.opened v' l = none := by
    by_cases e : v' = v
    · subst e; rw [update_self] at a
      by_cases e' : l = i
      · subst e'; rw [update_self] at a; cases a
      · rwa [update_of_ne e'] at a
    · rwa [update_of_ne e] at a
  unfold numberAt
  split
  · refine ⟨⟨h.sound.apart, fun v' l x num op a => ?_, h.sound.sums, h.sound.runs⟩, h.sent, h.few, fun o => ?_⟩
    · dsimp only at num op a ⊢
      by_cases e : v' = v
      · subst e
        obtain ⟨x', e, hx⟩ := anyOf_spec (P := fun c => m.table (.coin l c) = some (v' l).digest) ⟨x, a⟩
        rw [update_self, op, e]
        cases h.sound.apart (.coin l x) (.coin l x') _ a hx; rfl
      · rw [update_of_ne e] at num ⊢; exact h.sound.coins v' l x num (back op) a
    · refine room_insert (t := o.elim 0 fun l => (v l).digest) (h.room o) ?_
      rintro d (a | ⟨l, rfl, ⟨v', num, rfl⟩ | a⟩)
      · exact .inr (.inl a)
      · by_cases e : v' = v
        · exact .inl (e ▸ rfl)
        · exact .inr (.inr ⟨l, rfl, .inl ⟨v', by rwa [← update_of_ne (f := m.number) e], rfl⟩⟩)
      · exact .inr (.inr ⟨l, rfl, .inr a⟩)
  · refine ⟨⟨h.sound.apart, fun v' l x num op a => h.sound.coins v' l x num (back op) a, h.sound.sums, h.sound.runs⟩, h.sent, h.few,
      fun o => le_trans ?_ (h.room o)⟩
    exact add_le_add le_rfl (by norm_cast; omega)
/-- The first opening fixes the sum of the corrupt contributions. -/
theorem Fine.echo (h : Fine C Q (n + 1) m) (t) : Fine C Q n (m.before C (.act i run (.open t))) := by
  have cases {v e} (a : (m.before C (.act i run (.open t))).echo v = some e) : m.echo v = some e ∨ e = (t.take 5, ∑ l ∈ C,
      (anyOf fun x : Part × B32 => m.table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest).elim 0 (trim Γ.ρ ·.1)) := by
    dsimp only [Mach.before] at a
    by_cases b : v = t.step 1
    · subst b; rw [update_self] at a
      rcases c : m.echo (t.step 1) with _ | e'
      · rw [c] at a; exact .inr (Option.some.inj a).symm
      · rw [c] at a; exact .inl a
    · rw [update_of_ne b] at a; exact .inl a
  have five : Trail.step (t.take 5) 5 = t.step 5 := by simp [Trail.step, List.getD_eq_getElem?_getD]
  refine ⟨⟨h.sound.apart, h.sound.coins, fun v e p ec a => ?_, h.sound.runs⟩, h.sent, h.few, fun o => ?_⟩
  · obtain b | rfl := cases ec
    · exact h.sound.sums v e p b a
    · refine sum_congr rfl fun l hl => ?_
      have a := a l hl
      rw [five, List.take_take] at a
      obtain ⟨x, e, hx⟩ := anyOf_spec (P := fun x : Part × B32 => m.table (.commit l (t.take 4) x.1 x.2) = some (t.step 5 l).digest) ⟨p l, a⟩
      rw [e]
      have := h.sound.apart (.commit l (t.take 4) x.1 x.2) (.commit l (t.take 4) (p l).1 (p l).2) _ hx a
      simp only [Ora₅.commit.injEq, true_and] at this
      exact congrArg (trim Γ.ρ) this.1
  · refine room_insert (t := o.elim 0 fun l => (t.step 5 l).digest) (h.room o) ?_
    rintro d (a | ⟨l, rfl, a | ⟨v, e, ec, rfl⟩⟩)
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨l, rfl, .inl a⟩)
    · obtain b | rfl := cases ec
      exacts [.inr (.inr ⟨l, rfl, .inr ⟨v, e, b, rfl⟩⟩), .inl (five ▸ rfl)]
/-- The coins whose digests the party has sent. -/
def spent (m : Mach Γ R) (i : Party Γ.ρ) : Set B32 := {c | ∃ run d, m.sent (i, run) = some d ∧ m.table (.coin i c) = some d}
theorem Fine.spent (h : Fine C Q n m) : (spent m i).encard ≤ m.tosses i := by
  refine le_trans ?_ (h.few i)
  refine Set.encard_le_encard_of_injOn (f := fun c => if a : c ∈ Order.spent m i then a.choose else 0) (fun c a => ?_) fun c a c' a' e => ?_
  · obtain ⟨d, b, -⟩ := a.choose_spec
    simp only [dif_pos a, Set.mem_setOf_eq, b]; simp
  · simp only [dif_pos a, dif_pos a'] at e
    obtain ⟨d, b, f⟩ := a.choose_spec; obtain ⟨d', b', f'⟩ := a'.choose_spec
    rw [e, b'] at b; cases b
    cases h.sound.apart (.coin i c) (.coin i c') _ f f'; rfl
/-- A fresh coin has a digest that the party has not sent. -/
theorem Fine.toss (h : Fine C Q (n + 1) m) {c r} (fresh : c ∉ Order.spent m i) (a : Read (.coin i c) m r) (s k) :
    Fine C Q n (Mach.after { r.2 with secrets := s, keys := k } (.act i run .toss) r.1) := by
  have g := Fine.read (z := .coin i c) h a
  have ⟨tab, new⟩ : r.2.table (.coin i c) = some r.1 ∧ ∀ run', r.2.sent (i, run') ≠ some r.1 := by
    obtain ⟨b, e⟩ | ⟨-, e, miss⟩ := a <;> rw [e]
    · exact ⟨b, fun run' f => fresh ⟨run', _, f, b⟩⟩
    · exact ⟨update_self (Ora₅.coin i c) _ m.table, fun run' f => let ⟨c', hc⟩ := h.sent i run' _ f; miss _ rfl (.inl ⟨.coin i c', hc⟩)⟩
  have cases {l run' d} (a : update r.2.sent (i, run) (some r.1) (l, run') = some d) :
      l = i ∧ run' = run ∧ d = r.1 ∨ r.2.sent (l, run') = some d := by
    by_cases e : (l, run') = (i, run)
    · rw [e, update_self] at a; cases e; exact .inl ⟨rfl, rfl, (Option.some.inj a).symm⟩
    · rw [update_of_ne e] at a; exact .inr a
  refine ⟨⟨g.sound.apart, g.sound.coins, g.sound.sums, fun l r₁ r₂ d a b => ?_⟩, fun l r₁ d a => ?_, fun l => ?_, g.room⟩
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

theorem paid_ora (z : Ora₅ Γ.ρ) : Hybrid.Paid charge (ora₅ z) (weight z) := Hybrid.Paid.call le_rfl
theorem paid_ask (x : Ask₅ Γ) : Hybrid.Paid charge (ask₅ x) 0 := Hybrid.Paid.call le_rfl
theorem paid_digests (v s) : Hybrid.Paid charge (operate₅ test i run (.digests v) s) (2 ^ Γ.ρ.N) := by
  refine (paid_across (a := 0) fun U => ?_).next fun seeds => ?_
  · split; exacts [trivial, Hybrid.Paid.call le_rfl]
  split
  · refine Hybrid.Paid.map _ ((paid_across (a := 1) fun U => ?_).mono ?_)
    · cases seeds U; exacts [trivial, Hybrid.Paid.call le_rfl]
    · rw [mul_one]; exact (Fintype.card_subtype_le _).trans (by simp)
  · trivial
theorem paid_commit (t salt A s) : Hybrid.Paid charge (operate₅ test i run (.commit t salt A) s) 1 := by
  refine (paid_across (a := 0) fun U => ?_).next fun p => (paid_across (a := 0) fun G => ?_).next fun e =>
    (Hybrid.Paid.each fun l => paid_ora _).next fun pair => (Hybrid.Paid.sample _).next fun ψ =>
    (Hybrid.Paid.members fun l => paid_ask (.mask (t.step 1) l)).next fun r => (Hybrid.Paid.sample _).next fun fresh =>
    Hybrid.Paid.map _ (paid_ora (.commit i t _ fresh))
  · cases s.1.seeds U; exacts [trivial, paid_ora _]
  · split
    exacts [trivial, (paid_ora _).next fun _ => Hybrid.Paid.map _ (paid_ora (.noise ..))]
theorem Fine.byCode {v x} (hp : ∀ s, Hybrid.Paid charge (operate₅ test i run x s) k) (h : Fine C Q (n + k) m) :
    Risk (byCode test C 1 i run v x m) (k * (Q / 2 ^ 512)) fun r => Fine C Q n r.2 :=
  Risk.map ((h.code i v (hp _)).mono le_rfl fun _ a => a.same le_rfl rfl rfl rfl rfl rfl rfl rfl)

/-- One call keeps the tables sound but for a small chance. -/
theorem plain_risk (eff : Effects test C N Qr R₀ X) (y : Inner Γ) (h : m.stop ∨ Fine C Q (n + cost y) m) :
    Risk (plain test C N Qr R₀ X y m) (cost y * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512)) fun r => r.2.stop ∨ Fine C Q n r.2 := by
  by_cases stop : m.stop ∨ ¬ Fits C N Qr R₀ m y
  · exact Risk.sure (lv_mono ((eff y m).2 stop) fun _ a => .inl a)
  push Not at stop
  replace h := h.resolve_left stop.1
  have known (f : ∀ a m', Effect C y m a m' → Fine C Q n m') :
      Risk (plain test C N Qr R₀ X y m) (cost y * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512)) fun r => r.2.stop ∨ Fine C Q n r.2 :=
    Risk.sure (lv_mono ((eff y m).1 stop.1 stop.2) fun _ a => .inr (f _ _ a.2))
  have le : n ≤ n + cost y := Nat.le_add_right ..
  have h₀ {k} (a : k ≤ cost y) : Fine C Q (n + k) (m.halt (¬ m.Allows C N Qr R₀ y)) := h.same (by omega) rfl rfl rfl rfl rfl rfl rfl
  have two : (Q : ℝ≥0∞) / 2 ^ 512 ≤ 2 * Q / 2 ^ 512 := by gcongr; rw [two_mul]; exact le_self_add
  have rate {k : ℕ} (a : k ≤ cost y) : (k : ℝ≥0∞) * (Q / 2 ^ 512) ≤ cost y * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512) := by
    gcongr; exact two.trans le_add_self
  have one (z : Ora₅ Γ.ρ) : weight z ≤ 1 := by cases z <;> simp [weight]
  have pos (a : ℕ) : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact known fun _ _ a => h.still le a
  · exact Risk.map (((h₀ (one z)).reads z).mono (rate (one z)) fun _ a => .inr a)
  · refine known fun _ _ a => ?_
    cases c <;> cases x <;> first | exact h.still le a | (rw [a]; exact h.same le rfl rfl rfl rfl rfl rfl rfl)
  cases x with
  | ora z => exact Risk.map (((h₀ (one z)).reads z).mono (rate (one z)) fun _ a => .inr a)
  | sign x => exact known fun _ _ a => by rw [a]; exact h.same le rfl rfl rfl rfl rfl rfl rfl
  | check l x => exact known fun _ _ a => by rw [a.1]; exact h.same le rfl rfl rfl rfl rfl rfl rfl
  | toss =>
    have g := h₀ (k := 1) le_rfl
    generalize hm : m.halt (¬ m.Allows C N Qr R₀ (.act i run .toss)) = m₀ at g
    have few : (spent m₀ i).encard ≤ R₀ := g.spent.trans (by rw [← hm]; exact_mod_cast stop.2.1.2.1.le)
    have e (c) : low C 1 i (fun _ => {}) (.inl (.inr (.coin i c))) m₀ = m₀.read (.coin i c) := by simp [low]
    refine Risk.map (Risk.map ?_)
    show Risk (Prog.serve _ (operate₅ test i run .toss _) (Mach.before C _ _)) _ _
    simp only [operate₅, ora₅, serve_seq, serve_sample, bind_map_left, serve_map, serve_call, Mach.before, hm, e]
    refine (Risk.bind (P := (· ∉ spent m₀ i)) (e := R₀ / 2 ^ 256) (e' := Q / 2 ^ 512) (Risk.sample ?_) fun c fresh => Risk.map
      ((read_risk (.coin i c) (le_self_add.trans (g.room _))).mono (by simp [weight]) fun r a => .inr (g.toss fresh a _ _))).mono ?_ fun _ a => a
    · have : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by
        rw [show Fintype.card B32 = 256 ^ 32 by simp, Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
      simpa only [not_not, this] using mean_unif_set (spent m₀ i) R₀ few
    · simp only [cost, Nat.cast_one, one_mul]; gcongr
  | deal v =>
    exact known fun _ _ ⟨_, a, e⟩ => by rw [e]; exact (h.still le a).same le_rfl rfl rfl rfl rfl rfl rfl rfl
  | digests v =>
    refine Risk.map ((Fine.byCode (paid_digests v) (h₀ le_rfl)).mono (rate le_rfl) fun r a => .inr ?_)
    dsimp only [Mach.after]; split
    exacts [a, a.same le_rfl rfl rfl rfl rfl rfl rfl rfl]
  | coin v => exact known fun _ _ ⟨_, e⟩ => by rw [e]; exact (h.same (add_le_add_right (pos _) n) rfl rfl rfl rfl rfl rfl rfl).number v _
  | commit t salt A =>
    have c : 1 ≤ cost (.act i run (.commit t salt A)) := by have := pos Γ.ρ.N; simp only [cost]; omega
    refine Risk.map ((Fine.byCode (paid_commit t salt A) ?_).mono (rate c) fun r a => .inr (a.same le_rfl rfl rfl rfl rfl rfl rfl rfl))
    split <;> exact (h₀ c).same le_rfl rfl rfl rfl rfl rfl rfl rfl
  | «open» t => exact known fun _ _ e => by rw [e]; exact (Fine.echo (i := i) (run := run) h t).same le_rfl rfl rfl rfl rfl rfl rfl rfl
  | test x =>
    refine known fun _ _ e => ?_
    rw [e]; dsimp only [Mach.after]; split <;> exact h.same le rfl rfl rfl rfl rfl rfl rfl
  | load x => exact known fun _ _ ⟨_, e⟩ => by rw [e]; exact h.same le rfl rfl rfl rfl rfl rfl rfl
  | session x y =>
    refine known fun o _ ⟨_, a, e⟩ => ?_
    rw [e]; cases o <;> exact (h.still le a).same le_rfl rfl rfl rfl rfl rfl rfl rfl
theorem watch_risk (eff : Effects test C N Qr R₀ X) {α : Type} {D : Prog (Inner Γ) Inner.Ans α} (paid : Hybrid.Paid cost D n)
    (h : m.stop ∨ Fine C Q n m) :
    Risk (D.serve (watch test C N Qr R₀ X) (m, False)) (n * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512)) fun r => ¬ r.2.2 := by
  induction D generalizing n m with
  | ret a => exact Risk.sure id
  | draw l f ih => exact Risk.draw fun b hb => ih b (paid b hb) h
  | ask y f ih =>
    have le := paid.1
    refine (Risk.bind (P := fun r => ¬ r.2.2 ∧ (r.2.1.stop ∨ Fine C Q (n - cost y) r.2.1))
      (e' := (n - cost y : ℕ) * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512))
      (Risk.map ((plain_risk eff y (by rwa [Nat.sub_add_cancel le])).mono le_rfl fun r a =>
        ⟨fun b => b.elim id fun b => b (a.imp_right (·.sound)), a⟩)) ?_).mono (le_of_eq (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' le])) fun _ a => a
    rintro ⟨a, m', b⟩ ⟨down, fine⟩
    obtain rfl : b = False := eq_false down
    exact ih a (paid.2 a) fine
theorem fine_start : Fine C Q Q ({} : Mach Γ R) := by
  have none (z d) : digestAt ({} : Mach Γ R).table z ≠ some d := by rw [digestAt_eq]; exact nofun
  refine ⟨⟨fun z _ d a => (none z d a).elim, fun _ _ _ a => (a rfl).elim, fun _ _ _ => nofun, fun _ _ _ _ => nofun⟩, fun _ _ _ => nofun,
    fun i => by simp, fun o => ?_⟩
  have : used ({} : Mach Γ R) o = ∅ := Set.eq_empty_of_forall_notMem fun d a => by
    obtain ⟨z, a⟩ | ⟨l, -, ⟨v, a, -⟩ | ⟨v, e, a, -⟩⟩ := a
    exacts [none z d a, a rfl, nomatch a]
  simp [this]
/-- **The flag is seldom up.** -/
theorem seldom (eff : Effects test C N Qr R₀ X) : Seldom test C N Qr R₀ X := fun D Q h s paid => by
  simpa only [not_not] using watch_risk eff paid (.inr fine_start) _ h s

end Glaze.Game.Generated.Plant.Order
