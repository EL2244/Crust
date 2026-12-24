import Pingo.Seeds.Proof.Lock
import Pingo.Seeds.Proof.Rows

/-! # What the simulator of keys reads, and the stop at a key -/
noncomputable section
namespace Pingo.Seeds.Proof
open Finset Function Classical Common Pingo Pingo.Seeds Lock
open scoped ENNReal

theorem publicOnly : PublicOnly := by
  intro W F T f _ _ π s s' w b e₁ e₂ e₃ e₄ e₅
  simp only [simulate, ← e₁, ← e₂, ← e₃, ← propext e₄]
  by_cases c : s.keeper ∈ s.corrupt
  · rw [e₅ c]
  · simp only [if_neg c]

theorem readsLate : ReadsLate := by
  intro W F T f _ _ π v x b h
  have twice : (b.blur v).blur v = b.blur v := by
    simp only [Book.blur, Book.mk.injEq, and_true]
    funext w
    by_cases c : w = v <;> simp [c, Function.comp_def]
  have non : ∀ w, (b.blur v).scene w = none ↔ b.scene w = none := fun w => by
    by_cases c : w = v <;> simp [Book.blur, c]
  have e : (b.blur v).parts = b.parts := rfl
  have ek : (b.blur v).keys = b.keys := rfl
  have nb : ∀ w j a, ((b.blur v).noted w j a).blur v = (b.noted w j a).blur v := fun w j a => by
    have := congrArg Book.scene twice
    simp only [Book.blur, Book.noted, Book.mk.injEq, and_true] at this ⊢
    exact this
  have kb : ∀ w a, ((b.blur v).keyed w a).blur v = (b.keyed w a).blur v := fun w a => by
    have := congrArg Book.scene twice
    simp only [Book.blur, Book.keyed, Book.mk.injEq, and_true] at this ⊢
    exact this
  have nkb : ∀ w x j a, (((b.blur v).keyed w x).noted w j a).blur v = ((b.keyed w x).noted w j a).blur v :=
    fun w x j a => by
      have := congrArg Book.scene twice
      simp only [Book.blur, Book.keyed, Book.noted, Book.mk.injEq, and_true] at this ⊢
      exact this
  cases x with
  | name w s =>
    simp only [simulate, PMF.pure_map, non]
    by_cases k : b.scene w = none
    · simp only [if_pos k]
      congr 2
      simp only [Book.blur, Book.mk.injEq, and_true]
      funext w'
      by_cases c : w' = w <;> by_cases d : w' = v <;> simp_all [Function.comp_def, update_apply]
    · simp only [if_neg k, twice]
  | part w j =>
    cases hp : b.scene w with
    | none => simp only [simulate, hp, (non w).2 hp, Option.elim_none, PMF.pure_map, twice]
    | some p =>
      by_cases c : w = v
      · subst c
        obtain ⟨l, m, n, o⟩ := h j p rfl hp
        have c : ¬ ∀ l ∈ p.honest, l ≠ j → b.parts w l ≠ none := fun c => c l m n o
        simp only [simulate, hp, show (b.blur w).scene w = some ⟨p.honest, 0, False⟩ by simp [Book.blur, hp],
          Option.elim_some, e, if_neg c]
        split_ifs
        · simp only [PMF.map_comp, Function.comp_def, nb]
        · simp only [PMF.pure_map, twice]
      · have d : (b.blur v).draw w = b.draw w := rfl
        have r : (b.blur v).earlier w = b.earlier w := rfl
        simp only [simulate, hp, show (b.blur v).scene w = some p by simp [Book.blur, hp, c], Option.elim_some, e, d, r]
        split_ifs <;> simp only [PMF.map_comp, Function.comp_def, nb, nkb, PMF.pure_map, twice]
  | key w =>
    have d : (b.blur v).draw w = b.draw w := rfl
    simp only [simulate, non, d]
    split_ifs
    · simp only [PMF.pure_map, twice]
    · simp only [PMF.map_comp, Function.comp_def, kb]
  | test w x => simp only [simulate, PMF.pure_map, twice, ek]

variable {W F α : Type} {T f : ℕ} [Field F] {π : Places T F}

/-- Behind the simulator, a key of an honest keeper is in the book only after its release. -/
structure Watched (r : Record W π f) (b : Book W T F) : Prop where
  scene : ∀ w, b.scene w = (r.scene w).map fun s => ⟨s.corruptᶜ, s.term, s.delta = 0⟩
  parts : ∀ w l, b.parts w l ≠ none → l ∈ r.sent w
  keys : ∀ w, r.Guards w → b.keys w = none

variable {r : Record W π f} {b : Book W T F}

lemma Watched.sent (h : Watched r b) {r' : Record W π f} (e : r'.scene = r.scene) (sub : ∀ w, r.sent w ⊆ r'.sent w) :
    Watched r' b :=
  ⟨e ▸ h.scene, fun w l m => sub w (h.parts w l m), fun w ⟨s, a, c, d⟩ =>
    h.keys w ⟨s, e ▸ a, c, fun q => d ⟨q.1, q.2.trans (sub w)⟩⟩⟩

lemma Watched.noted (h : Watched r b) {w : W} {j : Fin T} (hj : j ∈ r.sent w) (a : F) : Watched r (b.noted w j a) :=
  ⟨h.scene, fun w' l m => by
    rw [noted_parts] at m
    split_ifs at m with c
    · exact c.1 ▸ c.2 ▸ hj
    · exact h.parts w' l m, h.keys⟩

lemma Watched.step [Fintype F] (x : Call W π f) (h : Watched r b) :
    ∀ u ∈ (under simulate watch x ((r, False), b)).support, Watched u.2.1.1 u.2.2 ∧ u.2.1.2 = False := by
  intro u hu
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  cases x with
  | key w =>
    rw [(PMF.mem_support_pure_iff _ _).1 hz]
    exact ⟨h, rfl⟩
  | test w x =>
    simp only [watch, lawWith, simulate, PMF.pure_bind, PMF.mem_support_pure_iff] at hz
    rw [hz]
    refine ⟨h, eq_false ?_⟩
    rintro (c | ⟨c, g⟩)
    · exact c
    · simp [h.keys w g] at c
  | name w s =>
    simp only [watch, lawWith, simulate, PMF.pure_bind, PMF.mem_support_pure_iff, Lock.step,
      show b.scene w = none ↔ r.scene w = none by simp [h.scene]] at hz
    rw [hz]
    refine ⟨?_, rfl⟩
    by_cases c : r.scene w = none
    swap
    · simpa only [if_neg c] using h
    simp only [if_pos c]
    refine ⟨fun w' => ?_, h.parts, fun w' ⟨s', a, k, d⟩ => ?_⟩
    · by_cases q : w' = w <;> simp [q, h.scene]
    · by_cases q : w' = w
      · subst q
        obtain rfl : s = s' := by simpa using a
        simp [k]
      · simp only [update_of_ne q] at a ⊢
        exact h.keys w' ⟨s', a, k, d⟩
  | part w j =>
    simp only [watch, lawWith, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨?_, rfl⟩
    cases hs : r.scene w with
    | none =>
      simp only [simulate, h.scene, hs, Option.map_none, Option.elim_none, PMF.mem_support_pure_iff] at hy
      simpa only [hy, Lock.step, hs, Option.elim_none] using h
    | some s =>
      obtain ⟨r', e, h', hj⟩ : ∃ r' : Record W π f, (Lock.step 0 r (.part w j)).2 = r' ∧ Watched r' b ∧ r'.scene w = some s ∧
          (j ∉ s.corrupt → j ∈ r'.sent w) := by
        simp only [Lock.step, hs, Option.elim_some]
        split_ifs with c
        · exact ⟨sentBy r w j, rfl, h.sent rfl fun w' l m => mem_sentBy.2 (.inl m), hs, fun _ => mem_sentBy.2 (.inr ⟨rfl, rfl⟩)⟩
        · exact ⟨r, rfl, h, hs, fun k => by_contra fun q => c ⟨k, q⟩⟩
      simp only [e]
      simp only [simulate, h.scene, hs, Option.map_some, Option.elim_some] at hy
      split_ifs at hy with c₁ c₂ c₃
      · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        refine Watched.noted (b := b.keyed w x) ⟨h'.scene, h'.parts, fun w' g => ?_⟩ (hj.2 (mem_compl.1 c₁.1)) _
        rw [keyed_keys, if_neg, h'.keys w' g]
        rintro rfl
        obtain ⟨s', a, -, d⟩ := g
        obtain rfl := Option.some.inj (hj.1.symm.trans a)
        refine d ⟨c₃, fun l m => ?_⟩
        by_cases q : l = j
        · exact q ▸ hj.2 (mem_compl.1 c₁.1)
        · exact h'.parts w' l (c₂ l m q)
      · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        exact h'.noted (hj.2 (mem_compl.1 c₁.1)) _
      · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
        exact h'.noted (hj.2 (mem_compl.1 c₁.1)) _
      · rwa [(PMF.mem_support_pure_iff _ _).1 hy]

lemma watch_calls {o : Call W π f → Bool} (x : Call W π f) (u : Record W π f × Prop) :
    Law.Calls o (watch x u) ((o x).toNat * 1) := by
  cases x with
  | key w => trivial
  | _ => exact ⟨(mul_one _).ge, fun _ => trivial⟩

theorem stop : Stop := by
  intro W F B α T f _ _ _ _ _ π fe δ γ A n m hT hδ hγ hn hm
  have h := near W F B _ T f π fe δ γ ((·.2.2) <$> A.serve watch (⟨fun _ => none, fun _ => ∅⟩, False)) _ _ hT hδ hγ
    (Law.calls_map.2 (calls_serve watch_calls hn _)) (Law.calls_map.2 (calls_serve watch_calls hm _))
  have z : (simulated W π f).law ((·.2.2) <$> A.serve watch (⟨fun _ => none, fun _ => ∅⟩, False)) True = 0 := by
    rw [Env.law_true]
    simp only [simulated, mean_pure, mean_lawWith_map, mean_lawWith_serve]
    refine (mean_ind_eq_zero _ _).2 fun u hu => ?_
    have := lawWith_inv (Inv := fun u : (Record W π f × Prop) × Book W T F => Watched u.1.1 u.2 ∧ u.1.2 = False)
      (fun x ⟨⟨r, g⟩, b⟩ ⟨a, e⟩ => by
        obtain rfl : g = False := e
        exact a.step x) A ⟨⟨fun _ => rfl, fun _ _ c => absurd rfl c, fun _ _ => rfl⟩, rfl⟩ u hu
    rw [this.2]
    exact id
  have e := (abs_le.1 ((abs_apply_sub_le _ _ True).trans h)).2
  rw [z, ENNReal.toReal_zero, sub_zero, mul_one, mul_one] at e
  exact e

end Pingo.Seeds.Proof
