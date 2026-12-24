import Refine.FrazilLarge.Proof.Joined.Plans.Parts
import Refine.FrazilLarge.Statement.Joined
/-! # The plans of batches -/
noncomputable section
namespace Refine.FrazilLarge.Plans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.LargeEngine Classical
open large_engine.base (Ring)
open large_engine.program (Program Plan Wire Shape To Lifted)
open Refine.LargeEngine.Build (Built May Call Extends withNode withWords withStep ruled word_val vec_val formCount formRound firstOf)
open Refine.Frazil.Joined.Depth (Tr)
open Refine.Frazil.Tables (slice vector)
open frazil.tables (Constants)
open frazil_large.profile (Profile)
open frazil_large.items (Order)
open Joined (Outs outsOf)
variable {α : Type} {c d : Program} {j : ℕ} {k : Constants} {p : Profile} {o : Order}

/-- The wire has this ring and count. -/
def Out (c : Program) (w : Wire) (x : Ring × ℕ) : Prop := ∃ s, Has c.plan w x.1 x.2 s
theorem Go.out {w x} (g : Go c d) (h : Out c w x) : Out d w x := h.imp fun _ => g.has
theorem outs {P w l} (g : Extends d.plan P) (h : List.Forall₂ (Out d) w l) : Outs P w l :=
  h.imp fun _ _ ⟨_, a⟩ => let b := has_ext g a; ⟨b.1, b.2.1, b.2.2.1⟩
theorem of_map {β : Type} {f : α → β} {x : Result α} {b : β} (h : f <$> x = ok b) : ∃ a, x = ok a ∧ f a = b := by
  replace h : (x >>= fun a => ok (f a)) = ok b := (map_eq_pure_bind f x).symm.trans h
  induction x using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

variable [W : Fact Words64]
theorem start {t} (h : LargeEngine.Valid t) (b : t.base.val < 2 ^ 63) : Program.new t = ok (Build.new t) ∧ St (Build.new t) 1 :=
  ⟨(Build.calls_holds W.out).1 t b, by simp [Build.new, h], 2, by omega, .new t 2 h le_rfl (by omega)⟩
omit W in
theorem St.onGroups (h : St c j) (hj : j < 262144) : St (Build.onGroups c) j :=
  let ⟨a, n, b, e⟩ := h; ⟨a, n, b, .call .onGroups e le_rfl (by omega)⟩
omit W in
theorem St.byValues (h : St c j) (hj : j < 262144) (e : c.plan.steps.val = []) : St (Build.byValues c) j :=
  let ⟨a, n, b, z⟩ := h; ⟨by simp [Build.byValues, a, e], n, b, .call .byValues z le_rfl (by omega)⟩
/-- finish takes a program that breaks no rule and has a place. -/
theorem ends {x : Script.Calls α} {R : Program → α → Prop} (h : Does x c j fun d a => d.plan.steps.val ≠ [] ∧ R d a) :
    ∃ a P d, Script.ends x c = ok (.Ok (a, P)) ∧ LargeEngine.Formed P ∧ P.terms = c.plan.terms ∧ Extends d.plan P ∧ R d a := by
  obtain ⟨⟨a, d⟩, e, ⟨r, n, -, b⟩, g, st, z⟩ := spec_imp_exists h
  obtain ⟨e1, e2⟩ := (Build.closes_holds W.out).2 d n b
  obtain ⟨P, hP⟩ : ∃ P, Build.finish d = some P := ⟨_, if_pos ⟨r, st⟩⟩
  obtain ⟨f, t, -⟩ := e2 P hP
  refine ⟨a, P, d, ?_, f, t.1.trans g.1, t, z⟩
  simp only [Script.ends, e, bind_tc_ok, e1, hP, Option.elim_some]

variable (hp : Seated p) (ht : c.plan.terms = p.terms) (h : St c j)
include hp ht h
theorem attempts (hk : frazil.tables.constants .Three = ok k) (ho : Bounded o) (ha : Attempts o) (hj : j + 5000 < 262144) :
    Does (Script.attempts k p o) c (j + 5000) fun d w => d.plan.steps.val ≠ [] ∧ List.Forall₂ (Out d) w [(.Small, setsOf p o * 2816 / foldOf p o),
      (.Small, 64 * setsOf p o * valuesOf p), (.Q, o.count.val * bundles p), (.Bit, o.count.val * (p.t.val + 1) * 32)] := by
  have v := hp.values
  have r := hp.sets_room o
  have cl := ho.count_le.2 ha.1
  have c0 := ha.2
  have s0 : 0 < setsOf p o := Nat.pos_of_ne_zero fun e => by rw [e] at r; omega
  have sl : setsOf p o ≤ 36 := by nlinarith
  have f := foldOf_cases p o
  have t := hp.turns_le
  have b := hp.bundles_le
  have z := hp.sizes
  unfold Script.attempts
  refine next (nonce h hk _ s0 sl f (by omega)) fun d1 x s1 g1 p1 => ?_
  refine next (given s1 (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d2 s s2 g2 p2 => ?_
  refine next (filled s2 (g2.has p1) (f.imp_right fun e => ⟨e, by rw [hp.sets_one (by omega), one_mul]⟩) (by omega)) fun d3 y s3 g3 p3 => ?_
  have e : (if foldOf p o = 1 then setsOf p o * 2816 / foldOf p o else 2816) = 256 * setsOf p o * 11 := by
    split
    · rename_i e; rw [e]; omega
    · rw [hp.sets_one ‹_›]
  have t3 : d3.plan.terms = p.terms := ((g1.trans g2).trans g3).terms.trans ht
  refine next (byValues s3 (u := 4) (by omega) (fine_star (e ▸ p3) (g3.has p2) (by simp) (.inr ⟨rfl, by simp⟩) (.inl rfl) (.inr rfl) (by omega)
    (Nat.dvd_mul_right ..) (.inl rfl)) (by simp) ⟨by simp, by omega⟩ (s := .OneLanes) (n := 64 * setsOf p o * valuesOf p) ?_ (by rw [Nat.mul_assoc]; omega) ?_)
    fun d4 u s4 g4 p4 => ?_
  · simp only [gives, lanes, valuesOf, t3]
    exact congrArg _ (Nat.div_eq_of_eq_mul_left (by norm_num) (by ring))
  · simp only [Script.star, Build.starSize, Option.map_some, Option.getD_some, word_val (n := 256) (by omega), word_val (n := 11) (by omega), Nat.mul_assoc]
    simp; omega
  refine next (source s4 (u := 6) (by omega) ?_ (Nat.mul_pos c0 (by omega)) (by nlinarith)) fun d5 μ s5 g5 p5 => ?_
  · simp only [LargeEngine.Admits, g4.terms, t3, word_val (n := turnsOf p) (by omega)]
    simp; omega
  refine next (source s5 (u := 15) (by omega) (by simp [LargeEngine.Admits]) (by positivity) (by nlinarith)) fun d6 y s6 g6 p6 => ret s6 (by omega) ?_
  exact ⟨(g5.trans g6).steps p4.2, .cons ⟨_, ((((g2.trans g3).trans g4).trans g5).trans g6).has p1⟩
    (.cons ⟨_, by simpa [heldIn, Widens] using (g5.trans g6).has p4.1⟩ (.cons ⟨_, g6.has p5⟩ (.cons ⟨_, p6⟩ .nil)))⟩
omit ht in
theorem load (hj : j + 50 < 262144) :
    Does (Script.load p) c (j + 50) fun d w => d.plan.steps.val ≠ [] ∧ List.Forall₂ (Out d) w [(.Small, 2816), (.Q, 1280)] := by
  have t := hp.turns_le
  unfold Script.load
  refine next (given h (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d1 ring s1 g1 p1 => ?_
  refine next (given s1 (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d2 key s2 g2 p2 => ?_
  refine next (given s2 (u := 1) (by omega) (by simp [LargeEngine.Admits]) (by omega) (by omega)) fun d3 picks s3 g3 p3 => ?_
  refine next (single s3 (u := 1) (ρ := .Small) (k := 704) (by omega) (.inl rfl) (by simpa using (g2.trans g3).has p1) trivial (s := .Equal) (n := 2816) rfl (by omega) (by omega))
    fun d4 equal s4 g4 p4 => ?_
  refine next (single s4 (u := 1) (ρ := .Q) (k := 1280) (by omega) (.inl rfl) (by simpa using (g3.trans g4).has p2) trivial (s := .Equal) (n := 1280) rfl (by omega) (by omega))
    fun d5 key s5 g5 p5 => ?_
  simp only [heldIn, Widens, reduceCtorEq, exists_false, or_self, if_false] at p4 p5
  refine next (pick s5 (u := 1) (k := 2816) (by omega) (g5.has p4.1) (.inr rfl) (fun a ha => ?_) (by simp) (by omega) (by omega)) fun d6 x s6 g6 p6 => ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range.1 hi
    dsimp only; omega
  refine next (turns s6 hp (((g4.trans g5).trans g6).has p3) (g6.has p5.1) le_rfl (by omega)) fun d7 y s7 g7 p7 => ret s7 (by omega) ?_
  exact ⟨p7.2, .cons ⟨_, g7.has p6⟩ (.cons ⟨_, p7.1⟩ .nil)⟩
theorem kits (hk : frazil.tables.constants .Three = ok k) (ho : Bounded o) (c0 : 1 ≤ o.count.val) (hj : j + 50000 < 262144) :
    Does (Script.kits k p o) c (j + 50000) fun d w => d.plan.steps.val ≠ [] ∧ List.Forall₂ (Out d) w
      [(.Wide, p.terms.slots.val * setsOf p o), (.Wide, o.count.val), (.Bit, 128 * setsOf p o * valuesOf p)] := by
  have v := hp.values
  have r := hp.sets_room o
  have cl := ho.count_le.1
  have s0 : 0 < setsOf p o := Nat.pos_of_ne_zero fun e => by rw [e] at r; omega
  have sl := hp.sets_le ho
  have z := hp.sizes
  unfold Script.kits
  refine next (number h hk s0 (by omega) (by omega)) fun d1 ⟨form, cell⟩ s1 g1 p1 => ?_
  dsimp only at p1 ⊢
  refine next (byValues s1 (u := 1) (by omega) p1.1.lanes (by simp) (by simp [LargeEngine.Takes]) (s := .OneLanes) (n := p.terms.slots.val * setsOf p o)
    (by simp only [gives, g1.terms, ht]) (Nat.mul_pos (by omega) s0) (by simp only [p1.2.2.1, Build.starSize, p1.2.1]; simp; nlinarith))
    fun d2 ρ s2 g2 p2 => ?_
  refine next (verdicts s2 hk s0 sl p1.2.2.2.1 (fun w hw => g2.has (p1.2.2.2.2 w hw)) (by omega)) ?_
  rintro d3 _ s3 g3 ⟨x, y, rfl, px, py⟩
  refine next (byValues s3 (u := 5) (by omega) (fine_star (k := 128 * setsOf p o) (by simpa using px) py (by simp) (.inr ⟨rfl, by simp⟩) (.inr ⟨rfl, by simp⟩)
    (.inl rfl) (by omega) (Nat.dvd_mul_right ..) (.inr (by omega))) (by simp) trivial (s := .OnePlain) (n := 128 * setsOf p o * valuesOf p) ?_
    (by rw [Nat.mul_assoc]; omega) ?_) fun d4 b s4 g4 p4 => ?_
  · simp only [gives, lanes, valuesOf, ((g1.trans g2).trans g3).terms, ht]
    congr 1; ring
  · simp only [Script.star, Build.starSize, Option.map_some, Option.getD_some, word_val (n := 128) (by omega), word_val (n := 1) (by omega), Nat.mul_assoc]
    simp; omega
  refine next (source s4 (u := 1) (by omega) (by simp [LargeEngine.Admits]) c0 (by omega)) fun d5 u s5 g5 p5 => ret s5 (by omega) ?_
  exact ⟨g5.steps p4.2, .cons ⟨_, by simpa [heldIn, Widens] using ((g3.trans g4).trans g5).has p2.1⟩
    (.cons ⟨_, p5⟩ (.cons ⟨_, by simpa [heldIn, Widens] using g5.has p4.1⟩ .nil))⟩
omit ht h in
/-- The engine takes the plan of an order, and its outputs have the sizes of the order. -/
theorem layout (hk : frazil.tables.constants .Three = ok k) (ho : Bounded o) (hl : Loads o → p.absent) :
    ∃ w P, Script.layout k p o = ok (.Ok (w, P)) ∧ Joined.Laid p P w (outsOf p o) := by
  have z := hp.sizes
  obtain ⟨e0, s0⟩ := start hp.valid (by omega)
  obtain ⟨c1, e1, s1, t1, n1⟩ : ∃ c1, (if p.groups ∧ Attempts o then Program.on_groups (Build.new p.terms) else pure (Build.new p.terms)) = ok c1 ∧
      St c1 1 ∧ c1.plan.terms = p.terms ∧ c1.plan.steps.val = [] := by
    split
    exacts [⟨_, ((Build.calls_holds W.out).2 _).1, s0.onGroups (by omega), rfl, rfl⟩, ⟨_, rfl, s0, rfl, rfl⟩]
  obtain ⟨c2, e2, s2, t2⟩ : ∃ c2, (if p.terms.slots.val = 1 then Program.by_values c1 else pure c1) = ok c2 ∧ St c2 1 ∧ c2.plan.terms = p.terms := by
    split
    exacts [⟨_, ((Build.calls_holds W.out).2 _).2.1, s1.byValues (by omega) n1, t1⟩, ⟨_, rfl, s1, t1⟩]
  have e : Script.layout k p o = Script.ends (if o.kits then Script.kits k p o else if Loads o then Script.load p else Script.attempts k p o) c2 := by
    rw [Script.layout, if_pos ⟨ho, hl⟩, e0, bind_tc_ok, e1, bind_tc_ok, e2, bind_tc_ok]
  have : Does (if o.kits then Script.kits k p o else if Loads o then Script.load p else Script.attempts k p o) c2 50001 fun d w =>
      d.plan.steps.val ≠ [] ∧ List.Forall₂ (Out d) w (outsOf p o) := by
    unfold outsOf
    rcases ho.cases with a | a | a
    · simp only [a.1, Bool.false_eq_true, if_false, if_neg (show ¬ Loads o from fun b => by have := a.2; have := b.2.1; omega)]
      exact weak (attempts hp t2 s2 hk ho a (by omega)) (by omega) fun _ _ _ q => q
    · simp only [a.1, Bool.false_eq_true, if_false, if_pos a]
      exact weak (load hp s2 (by omega)) (by omega) fun _ _ _ q => q
    · simp only [a.1, if_true]
      exact kits hp t2 s2 hk ho a.2.1 (by omega)
  obtain ⟨w, P, d, e', f, t, g, r⟩ := ends this
  exact ⟨w, P, e.trans e', f, t.trans t2, outs g r⟩

end Refine.FrazilLarge.Plans
