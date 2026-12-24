import Sylvanite.Proof.Math.Quantum.SearchLaw
/-! Bad points and collisions in the quantum random-oracle model. -/
open ENNReal Function
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy (Pr_mono Pr_or Pr_false)
variable {Q V : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α : Type} {rel : Q → Prop} {s : ℕ} {m : ℝ≥0∞}

/-- For an event that new entries preserve, only the chance of reaching it matters. -/
theorem cap_of_mono {Bad : Part R → Prop} {c : Q}
    (mono : ∀ p u, p c = none → Bad p → Bad (update p c (some u)))
    (h : ∀ p : Part R, Small rel s p → p c = none → ¬ Bad p →
      Pr (unif R c) (fun u => Bad (update p c (some u))) ≤ m) :
    Cap (fun p => ¬ Bad p) rel s c m := fun p hs hc => by
  by_cases hb : Bad p
  · exact (pr_eq_zero fun u _ => by simp [hb, mono p u hc hb]).le.trans zero_le
  · exact (Pr_mono _ fun u _ hu => by simpa [hb] using hu).trans (h p hs hc hb)

theorem pr_exists_finset {β : Type} (p : PMF α) (F : Finset β) (E : β → α → Prop) {ε : ℝ≥0∞}
    (h : ∀ x ∈ F, Pr p (E x) ≤ ε) : Pr p (fun a => ∃ x ∈ F, E x a) ≤ F.card * ε := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [Pr_false]
  | insert x F hx ih =>
    calc _ ≤ Pr p (fun a => E x a ∨ ∃ y ∈ F, E y a) := Pr_mono p fun a _ => by simp
      _ ≤ ε + F.card * ε := (Pr_or ..).trans
          (add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy])))
      _ = _ := by simp [Finset.card_insert_of_notMem hx, add_mul, add_comm]

theorem update_some {p : Part R} {c q : Q} {u r} (hc : p c = none) (h : p q = some r) :
    update p c (some u) q = some r := by
  rw [update_of_ne (by rintro rfl; simp [hc] at h), h]

/-! ### Bad points -/

/-- Some entry is a bad point. -/
def Hit (bad : ∀ q, R q → Prop) (p : Part R) : Prop := ∃ q r, p q = some r ∧ bad q r

variable {bad : ∀ q, R q → Prop}

theorem dep_hit (hr : ∀ q r, bad q r → rel q) : Dep (fun p => ¬ Hit bad p) rel := fun c hc p o =>
  not_congr (exists_congr fun q => exists_congr fun r => and_congr_left fun h => by
    rw [update_of_ne (by rintro rfl; exact hc (hr _ _ h))])

theorem cap_hit {c : Q} (h : Pr (unif R c) (bad c) ≤ m) : Cap (fun p => ¬ Hit bad p) rel s c m :=
  cap_of_mono (fun _ _ hc ⟨q, r, a, b⟩ => ⟨q, r, update_some hc a, b⟩) fun p _ _ hb =>
    (Pr_mono _ fun u _ ⟨q, r, a, b⟩ => by
      by_cases e : q = c
      · subst e; simp only [update_self, Option.some.injEq] at a; exact a ▸ b
      · exact absurd ⟨q, r, update_of_ne e (some u) p ▸ a, b⟩ hb).trans h

/-- A program with `T` queries names a bad point with probability at most `8 (T + 1)² m`. -/
theorem hit_output (h : ∀ q, Pr (unif R q) (bad q) ≤ m) {c : Prog R M Q R Q} {T : ℕ}
    (hT : c.Cost (weight 1 fun _ => 1) T) :
    Pr ((Final.qrom R M).run (c >>= fun q => liftR ((⟨q, ·⟩ : R q → Σ q, R q) <$> ask q)))
      (fun e => bad e.1 e.2) ≤ 8 * ((T + 1 : ℕ) : ℝ≥0∞) ^ 2 * m := by
  refine (congrArg (Pr · _) (qrom_run _)).trans_le ?_
  refine search_prog (rel := fun _ => True) (dep_hit fun _ _ _ => trivial) (t := 0)
    (fun q _ => cap_hit (h q)) (by simpa using hT) (fun q => ?_) (by simp) (by simp [Hit])
    fun q L _ o ho e p hp => not_not.2 ?_
  · simpa using (Cost.ask (w := fun _ => 1) q).map _
  · simp only [run_map, run_ask, PMF.mem_support_map_iff] at ho
    obtain ⟨o', h', rfl⟩ := ho
    exact ⟨_, _, hp _ _ (ro_get _ h'), e⟩

/-! ### Collisions -/

/-- Two entries have the same value under `f`. -/
def Coll (f : ∀ q, R q → Option V) (p : Part R) : Prop :=
  ∃ q q' r r' v, q ≠ q' ∧ p q = some r ∧ p q' = some r' ∧ f q r = some v ∧ f q' r' = some v

variable {f : ∀ q, R q → Option V} {κ : ℝ≥0∞}

theorem dep_coll (hr : ∀ q r, f q r ≠ none → rel q) : Dep (fun p => ¬ Coll f p) rel := by
  intro c hc p o
  have : ∀ q r v, f q r = some v → update p c o q = p q := fun q r v h =>
    update_of_ne (by rintro rfl; exact hc (hr _ r (by simp [h]))) _ _
  refine not_congr ⟨?_, ?_⟩ <;> rintro ⟨q, q', r, r', v, n, a, b, e, e'⟩
  · exact ⟨q, q', r, r', v, n, this _ _ _ e ▸ a, this _ _ _ e' ▸ b, e, e'⟩
  · exact ⟨q, q', r, r', v, n, (this _ _ _ e).trans a, (this _ _ _ e').trans b, e, e'⟩

theorem Coll.mono {p : Part R} {c u} (hc : p c = none) : Coll f p → Coll f (update p c (some u))
  | ⟨q, q', r, r', v, n, a, b, e⟩ => ⟨q, q', r, r', v, n, update_some hc a, update_some hc b, e⟩

/-- A new collision repeats the value of an old entry. -/
theorem Coll.new {p : Part R} {c u} (hb : ¬ Coll f p) (h : Coll f (update p c (some u))) :
    ∃ q r v, p q = some r ∧ f q r = some v ∧ f c u = some v := by
  obtain ⟨q, q', r, r', v, n, a, b, e, e'⟩ := h
  by_cases h₁ : q = c
  · subst h₁
    rw [update_of_ne n.symm] at b
    simp only [update_self, Option.some.injEq] at a
    exact ⟨q', r', v, b, e', a ▸ e⟩
  rw [update_of_ne h₁] at a
  by_cases h₂ : q' = c
  · subst h₂
    simp only [update_self, Option.some.injEq] at b
    exact ⟨q, r, v, a, e, b ▸ e'⟩
  · exact absurd ⟨q, q', r, r', v, n, a, update_of_ne h₂ (some u) p ▸ b, e, e'⟩ hb

theorem pr_repeat (hr : ∀ q r, f q r ≠ none → rel q) {c : Q}
    (hκ : ∀ v, Pr (unif R c) (f c · = some v) ≤ κ) {p : Part R} (hs : Small rel s p) :
    Pr (unif R c) (fun u => ∃ q r v, p q = some r ∧ f q r = some v ∧ f c u = some v) ≤ s * κ := by
  obtain ⟨F, h1, h2⟩ := hs
  refine (Pr_mono _ (F := fun u => ∃ q ∈ F, ∃ v, (p q).bind (f q) = some v ∧ f c u = some v)
    fun u _ ⟨q, r, v, a, b, e⟩ => ⟨q, h2 q (hr q r (by simp [b])) (by simp [a]), v, by simp [a, b], e⟩).trans
    ((pr_exists_finset _ F _ (ε := κ) fun q _ => ?_).trans (by gcongr))
  cases e : (p q).bind (f q) with
  | none => simp
  | some v => simpa using hκ v

theorem cap_coll (hr : ∀ q r, f q r ≠ none → rel q) {c : Q}
    (hκ : ∀ v, Pr (unif R c) (f c · = some v) ≤ κ) :
    Cap (fun p => ¬ Coll f p) rel s c (s * κ) :=
  cap_of_mono (fun _ _ => Coll.mono) fun _ hs _ hb =>
    (Pr_mono _ fun _ _ => Coll.new hb).trans (pr_repeat hr hκ hs)

theorem readAll_get (l : List Q) (L : Log Q R) :
    ∀ o ∈ ((readAll ask l).run (ro (unif R)) L).support, ∀ q ∈ l, o.2.get q = some (o.1 q) := by
  induction l generalizing L with
  | nil => simp
  | cons x l ih =>
    intro o ho q hq
    simp only [readAll, run_bind, run_ask, PMF.mem_support_bind_iff] at ho
    obtain ⟨o₁, h₁, o₂, h₂, h₃⟩ := ho
    obtain rfl : o = (update o₂.1 x o₁.1, o₂.2) := (PMF.mem_support_pure_iff _ _).1 h₃
    by_cases e : q = x
    · subst e; simpa using run_ro_le _ _ _ _ h₂ _ _ (ro_get _ h₁)
    · simpa [update_of_ne e] using ih _ _ h₂ q (by simpa [e] using hq)

theorem cost_readAll (l : List Q) : (readAll ask l : Comp Q R _).QBound l.length := by
  induction l with
  | nil => exact .pure _ _
  | cons x l ih =>
    exact (Cost.ask (w := fun _ => 1) x).bind' (fun _ => ih.bind (m := 0) fun _ => .pure _ _)
      (by simp [add_comm])

open Classical in
/-- A program with `T` queries names a list whose first `n` inputs hold a collision: at most
`8 (T + n)³ κ`. -/
theorem coll_list (hκ : ∀ q v, Pr (unif R q) (f q · = some v) ≤ κ)
    (hr : ∀ q r, f q r ≠ none → rel q) {c : Prog R M Q R (List Q)} {T : ℕ}
    (hc : c.Cost (weight 1 fun q => if rel q then 1 else 0) T) (n : ℕ) {L : Log Q R}
    (hL : ∀ e ∈ L, ¬ rel e.1) :
    Pr (Sylvanite.out (unif R) (den ask (c >>= fun l =>
        liftR ((l.take n, ·) <$> readAll ask (l.take n)))) L)
      (fun o => ∃ q ∈ o.1, ∃ q' ∈ o.1, q ≠ q' ∧ f q (o.2 q) ≠ none ∧ f q (o.2 q) = f q' (o.2 q'))
      ≤ 8 * ((T + n : ℕ) : ℝ≥0∞) ^ 3 * κ := by
  refine le_of_le_of_eq (search_prog (dep_coll hr) (t := 0) (fun q _ => cap_coll hr (hκ q)) hc
    (n := n) (fun l => ?_) (by simpa [List.filter_eq_nil_iff] using hL) ?_ ?_) ?_
  · exact (((cost_readAll _).mono (List.length_take_le ..)).mono_weight
      fun _ => by split_ifs <;> simp).map _
  · rintro ⟨q, -, r, -, v, -, a, -, e, -⟩
    exact hL _ (Log.mem_of_get a) (hr q r (by simp [e]))
  · rintro l L' - o ho ⟨q, a, q', a', ne, b, b'⟩ p hp
    rw [not_not]
    simp only [run_map, PMF.mem_support_map_iff] at ho
    obtain ⟨o', h', rfl⟩ := ho
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 b
    exact ⟨q, q', _, _, v, ne, hp _ _ (readAll_get _ _ _ h' q a),
      hp _ _ (readAll_get _ _ _ h' q' a'), hv, b' ▸ hv⟩
  · rw [zero_add]; ring

end Sylvanite.Quantum
