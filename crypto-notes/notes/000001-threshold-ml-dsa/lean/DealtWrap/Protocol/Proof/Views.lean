import DealtWrap.Protocol.Proof.Model
import DealtWrap.Protocol.Proof.Algebra
/-! # Tools for the single steps -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function
open SealedScalar (Moves costs_one)
open scoped ENNReal
set_option synthInstance.maxSize 4096

/-! ## One part of a uniform value -/
section Lens
variable {H B Y : Type} [Fintype H] [Nonempty H] [Fintype B] [Nonempty B] (get : H → B) (put : H → B → H)
/-- A part of a uniform value may be drawn again. -/
theorem mean_redraw (back : ∀ h b, put (put h b) (get h) = h) (got : ∀ h b, get (put h b) = b) (φ : H → ℝ≥0∞) :
    mean (unif H) φ = mean (unif B) fun b => mean (unif H) fun h => φ (put h b) := by
  let e : B × H → B × H := fun x => (get x.2, put x.2 x.1)
  have inv : Involutive e := fun x => by simp only [e, back, got]
  have := mean_unif_equiv inv.toPerm fun x : B × H => φ x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa [e] using this.symm
/-- A value that is one to one in a uniform part meets a given value with chance at most one over the size of the part. -/
theorem mean_meets (back : ∀ h b, put (put h b) (get h) = h) (got : ∀ h b, get (put h b) = b) (f : H → Y)
    (inj : ∀ h, Injective fun b => f (put h b)) (y : Y) : mean (unif H) (fun h => ind (f h = y)) ≤ (Fintype.card B : ℝ≥0∞)⁻¹ := by
  rw [mean_redraw get put back got, mean_comm]
  refine mean_le _ fun h _ => (mean_unif_set {b | f (put h b) = y} 1 ?_).trans (by simp)
  rw [Nat.cast_one, Set.encard_le_one_iff]
  exact fun a b ha hb => inj h (ha.trans hb.symm)
end Lens
theorem mean_update {ι B : Type} [Fintype ι] [Fintype B] [Nonempty B] (i : ι) (φ : (ι → B) → ℝ≥0∞) :
    mean (unif (ι → B)) φ = mean (unif B) fun b => mean (unif (ι → B)) fun V => φ (update V i b) :=
  mean_redraw (· i) (update · i) (fun _ _ => by simp) (fun _ _ => by simp) φ
theorem mean_bijective {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] {f : A → B} (h : Bijective f)
    (φ : B → ℝ≥0∞) : mean (unif B) φ = mean (unif A) fun a => φ (f a) := by
  rw [← unif_map_equiv (Equiv.ofBijective f h), mean_map]; rfl

variable {S : Setting} (g : Ctx S)
theorem mean_reals (j : Ideal S) (φ : Real S → ℝ≥0∞) : mean (j.reals g) φ = mean (unif (Hid S)) fun h => φ (j.real g h) :=
  mean_map ..
/-- The hidden values with those of one attempt, or of one set, replaced. -/
def Hid.putTry (h : Hid S) (a : Slot S) (x : TryHid S) : Hid S := (h.1, update h.2 a x)
def Hid.putSet (h : Hid S) (n : SetNo S) (x : SetHid S) : Hid S := (update h.1 n x, h.2)
theorem mean_putTry (a : Slot S) (φ : Hid S → ℝ≥0∞) :
    mean (unif (Hid S)) φ = mean (unif (TryHid S)) fun x => mean (unif (Hid S)) fun h => φ (h.putTry a x) :=
  mean_redraw (fun h : Hid S => h.2 a) (fun h => h.putTry a) (fun _ _ => by simp only [Hid.putTry, update_idem, update_eq_self])
    (fun _ _ => by simp only [Hid.putTry, update_self]) φ
theorem mean_putSet (n : SetNo S) (φ : Hid S → ℝ≥0∞) :
    mean (unif (Hid S)) φ = mean (unif (SetHid S)) fun x => mean (unif (Hid S)) fun h => φ (h.putSet n x) :=
  mean_redraw (fun h : Hid S => h.1 n) (fun h => h.putSet n) (fun _ _ => by simp only [Hid.putSet, update_idem, update_eq_self])
    (fun _ _ => by simp only [Hid.putSet, update_self]) φ

/-! ## Public code -/
/-- The state with another table. -/
abbrev Ideal.withTable (j : Ideal S) (T : Table S) : Ideal S := ({ j.1 with table := T }, j.2)
variable {β : Type}
theorem real_public (p : Prog (Oracle S) Oracle.Answer β) (u : Real S) :
    lawWith realRead p u = (lawWith tab p u.2).map fun r => (r.1, u.1, r.2) := by
  induction p generalizing u with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask z k ih => simp only [lawWith, realRead, PMF.map_bind, PMF.bind_map, ih]; rfl
theorem ideal_public (p : Prog (Oracle S) Oracle.Answer β) (j : Ideal S) :
    lawWith idealRead p j = (lawWith tab p j.1.table).map fun r => (r.1, j.withTable r.2) := by
  induction p generalizing j with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask z k ih => simp only [lawWith, idealRead, PMF.map_bind, PMF.bind_map, ih]; rfl
theorem tab_none {z : Oracle S} {T : Table S} (h : T z = none) : tab z T = z.law.map fun v => (v, update T z (some v)) := by
  simp only [tab, Env.random, h]
theorem tab_some {z : Oracle S} {T : Table S} {v} (h : T z = some v) : tab z T = .pure (v, T) := by
  simp only [tab, Env.random, h]
theorem low_look (a) (z : Oracle S) (T : Table S) (h) :
    lawWith (low g a) (look z T) h = (tab z T).map (·, h) := by
  rcases e : T z with _ | v
  · rw [tab_none e]; simp only [look, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [tab_some e]; simp only [look, e, lawWith_pure, PMF.pure_map]
theorem low_query (a) (x : form.Ask) (h) : lawWith (low g a) (query x : Code Empty (fun _ => Unit) _) h = low g a (.inr x) h :=
  lawWith_call ..
/-- **Public code with at most `k` calls**, on both sides. -/
theorem Reads.run (rd : Reads) (good : g.Good) {N k n : ℕ} {p : Prog (Oracle S) Oracle.Answer β} (hp : Law.Calls (fun _ => true) p k)
    {j : Ideal S} (i : Inv g N (n + k) j) {F : β × Real S → ℝ≥0∞} {F' : β × Table S → ℝ≥0∞} (one : ∀ r, F r ≤ 1)
    (H : ∀ r ∈ (lawWith tab p j.1.table).support, Inv g N n (j.withTable r.2) →
      mean ((j.withTable r.2).reals g) (fun u => F (r.1, u)) ≤ F' r + Ψ (j.withTable r.2)) :
    mean (j.reals g) (fun u => mean (lawWith tab p u.2) fun r => F (r.1, u.1, r.2)) ≤
      mean (lawWith tab p j.1.table) F' + Ψ j + k * δ S N := by
  have := (Moves.run (Inv.mono (g := g) (N := N)) (fun z => rd S g N z good) (costs_one hp)).on i
    (F' := fun r => F' (r.1, r.2.1.table)) one fun r hr => by
      rw [ideal_public, PMF.mem_support_map_iff] at hr
      obtain ⟨y, hy, rfl⟩ := hr
      exact H y hy
  simpa only [real_public, ideal_public, mean_map] using this
/-- A read returns what the table holds afterwards, and keeps all entries. -/
theorem tab_holds {z : Oracle S} {T : Table S} {r} (hr : r ∈ (tab z T).support) : r.2 z = some r.1 := by
  rcases h : T z with _ | w
  · rw [tab_none h] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact update_self z (some w) T
  · rw [tab_some h] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact h
theorem tab_grows {z : Oracle S} {T : Table S} {r} (hr : r ∈ (tab z T).support) (z' v) (e : T z' = some v) : r.2 z' = some v := by
  rcases h : T z with _ | w
  · rw [tab_none h] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact (update_of_ne (fun c : z' = z => by subst c; cases e.symm.trans h) ..).trans e
  · rw [tab_some h] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact e
theorem run_grows (p : Prog (Oracle S) Oracle.Answer β) {T : Table S} {r} (hr : r ∈ (lawWith tab p T).support) (z' v)
    (e : T z' = some v) : r.2 z' = some v :=
  lawWith_inv (h := tab) (Inv := fun T : Table S => T z' = some v) (fun _ _ i _ h => tab_grows h _ _ i) p e r hr

variable {g} {N n : ℕ} {j : Ideal S}
/-- A call that both sides answer alike with no change of state. -/
theorem idle {c : ℕ} {F : β × Real S → ℝ≥0∞} {F' : β × Ideal S → ℝ≥0∞} (i : Inv g N (n + c) j)
    (H : ∀ r j', Inv g N n j' → mean (j'.reals g) (fun s => F (r, s)) ≤ F' (r, j') + Ψ j') (r : β) :
    mean (j.reals g) (fun s => F (r, s)) ≤ F' (r, j) + Ψ j + c * δ S N :=
  (H r j (i.mono _ _ _ (Nat.le_add_right ..))).trans le_self_add
/-- A call of the oracle is a read. -/
theorem answers_oracle (rd : Reads) (z : Oracle S) : Answers (.oracle z) := fun g N good => by
  have e : realHost g (.oracle z) = realRead z := by
    funext u; simp only [realHost, under, answer, lawWith_map, lawWith_call, PMF.map_comp, realRead]; rfl
  have e' : idealHost g (.oracle z) = idealRead z := by
    funext u; simp only [idealHost, under, simulate, lawWith_map, low_look, PMF.map_comp, idealRead]; rfl
  rw [e, e']; exact rd S g N z good
end DealtWrap.Protocol
