import Common.Tools.Coupled
import Common.Tools.OracleTable
import Common.Hops.Proof.Eval
/-! # Tools for coupling two runs on tables of random oracles

Exact couplings (`Coupled` with factor 1 and no error) along binds and whole runs, until the right side goes bad; how a
table of oracles drawn as they are read grows; programs whose reads are all in the table; and reads of fresh, distinct
points as independent draws. -/
noncomputable section
namespace Freshet.Dealing.RealLazy
open Common Classical Function
open scoped ENNReal

section Couplings
variable {Q α β α' β' σ τ : Type} {R : Q → Type}
/-- An exact coupling: factor 1 and no error. -/
abbrev Cp (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := Coupled Rel 1 0 p p'
variable {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β}
theorem Cp.imp (c : Cp Rel p p') (h : ∀ a b, Rel a b → Rel' a b) : Cp Rel' p p' := Coupled.mono c h le_rfl le_rfl
theorem Cp.bind {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} (c : Cp Rel p p')
    (c₂ : ∀ a b, Rel a b → Cp Rel₂ (f a) (f' b)) : Cp Rel₂ (p.bind f) (p'.bind f') := by
  simpa using Coupled.bind c c₂
theorem Cp.trans {γ : Type} {q : PMF γ} {Rel₂ : β → γ → Prop} (c : Cp Rel p p') (c₂ : Cp Rel₂ p' q) :
    Cp (fun a z => ∃ b, Rel a b ∧ Rel₂ b z) p q := by
  simpa using Coupled.trans c c₂
/-- Facts on the support of the right side join the relation. -/
theorem Cp.and_right (c : Cp Rel p p') {I : β → Prop} (h : ∀ b ∈ p'.support, I b) :
    Cp (fun a b => Rel a b ∧ I b) p p' := fun F F' h1 hF => by
  have := c F (fun b => if I b then F' b else ⊤) h1 fun a b r => by
    by_cases i : I b
    · simpa [i] using hF a b ⟨r, i⟩
    · simp [i]
  rwa [mean_congr p' (g' := F') fun b hb => by simp [h b hb]] at this
/-- Facts on the support of the left side join the relation. -/
theorem Cp.and_left (c : Cp Rel p p') {I : α → Prop} (h : ∀ a ∈ p.support, I a) :
    Cp (fun a b => Rel a b ∧ I a) p p' := fun F F' h1 hF => by
  have := c (fun a => if I a then F a else 0) F' (fun a => by split_ifs; exacts [h1 a, zero_le_one]) fun a b r => by
    by_cases i : I a
    · simpa [i] using hF a b ⟨r, i⟩
    · simp [i]
  rwa [mean_congr p (g' := F) fun a ha => by simp [h a ha]] at this
/-- A step of the right side alone. -/
theorem Cp.right {q : PMF β'} {f : β' → PMF β} (h : ∀ b ∈ q.support, Cp Rel p (f b)) : Cp Rel p (q.bind f) :=
  fun F F' h1 hF => by
    rw [one_mul, add_zero, mean_bind]
    exact le_mean _ fun b hb => by simpa using h b hb F F' h1 hF
/-- A step of the left side alone. -/
theorem Cp.left {q : PMF α'} {f : α' → PMF α} (h : ∀ a ∈ q.support, Cp Rel (f a) p') : Cp Rel (q.bind f) p' :=
  fun F F' h1 hF => by
    rw [mean_bind]
    exact mean_le _ fun a ha => h a ha F F' h1 hF
/-- A point mass on the left. -/
theorem Cp.pure_left {a : α} (h : ∀ b ∈ p'.support, Rel a b) : Cp Rel (PMF.pure a) p' := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_pure]
  exact le_mean _ fun b hb => hF a b (h b hb)
/-- Two images of one distribution. -/
theorem Cp.maps {γ : Type} (μ : PMF γ) {f : γ → α} {g : γ → β} (h : ∀ c ∈ μ.support, Rel (f c) (g c)) :
    Cp Rel (μ.map f) (μ.map g) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_map, mean_map]
  exact mean_mono _ fun c hc => hF _ _ (h c hc)
theorem Cp.map_left {f : α' → α} {q : PMF α'} (c : Cp (fun a b => Rel (f a) b) q p') : Cp Rel (q.map f) p' := by
  have := Coupled.map (g := id) (Rel := Rel) c
  rwa [PMF.map_id] at this
theorem Cp.map_right {g : β' → β} {q : PMF β'} (c : Cp (fun a b => Rel a (g b)) p q) : Cp Rel p (q.map g) := by
  have := Coupled.map (f := id) (Rel := Rel) c
  rwa [PMF.map_id] at this
/-- A bind where the right side may have gone bad, which the rest of the right side keeps. -/
theorem Cp.bind_bad {B : β → Prop} {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop}
    (c : Cp (fun a b => B b ∨ Rel a b) p p') (c₂ : ∀ a b, Rel a b → Cp Rel₂ (f a) (f' b))
    (hB : ∀ b, B b → ∀ b' ∈ (f' b).support, ∀ a', Rel₂ a' b') : Cp Rel₂ (p.bind f) (p'.bind f') :=
  c.bind fun a b r => r.elim (fun hb => Coupled.of_forall _ (hB b hb)) (c₂ a b)

/-- **Two hosts along a run, until the right state is bad**, for a program that makes no call that `o` marks. -/
theorem run_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    {Bad : τ → Prop} {o : Q → Bool}
    (step : ∀ x s t, o x = false → Inv s t →
      Cp (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} {t : τ}
    (hs : Inv s t) : Cp (fun r r' => Bad r'.2 ∨ (r.1 = r'.1 ∧ Inv r.2 r'.2)) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (Or.inr ⟨rfl, hs⟩)
  | draw l k ih => exact Cp.bind (Coupled.refl l) fun b b' e => by subst e; exact ih b (hp b) hs
  | ask x k ih =>
    have ho : o x = false := by have := hp.1; cases hx : o x <;> simp_all
    refine Cp.bind_bad (step x s t ho hs) (fun r r' e => ?_) fun r' hb y hy _ =>
      Or.inl (lawWith_inv (Inv := Bad) stays _ hb y hy)
    obtain ⟨e1, e2⟩ := e
    have := ih r.1 (by simpa using hp.2 r.1) e2
    rwa [e1] at this ⊢
end Couplings

section Tables
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}
/-- The table `T'` holds every value of `T`. -/
def Grows (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grows.refl (T : Tab V) : Grows T T := fun _ _ h => h
theorem Grows.trans {T T' T'' : Tab V} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z v e => h' z v (h z v e)
theorem Grows.update {T : Tab V} {z : Z} (h : T z = none) (v : V z) : Grows T (update T z (some v)) := fun y w e => by
  by_cases hy : y = z
  · subst hy; rw [h] at e; cases e
  · rwa [update_of_ne hy]
theorem grows_ro {z : Z} {T : Tab V} {r : V z × Tab V} (hr : r ∈ (ro ν z T).support) : Grows T r.2 := by
  obtain ⟨e, h⟩ := mem_ro ν hr
  intro y w hy
  rw [e]
  by_cases hz : y = z
  · subst hz; rw [update_self, h w hy]
  · rwa [update_of_ne hz]
/-- A table drawn as it is read only grows. -/
theorem grows_run (p : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) p T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun _ _ h _ hr => h.trans (grows_ro hr)) p (Grows.refl T)
/-- A program leaves the table alone at the points that it does not call. -/
theorem keeps_run {o : Z → Bool} {p : Prog Z V α} (hp : p.Calls o 0) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, ∀ z, o z = true → r.2 z = T z := by
  induction p generalizing T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact fun _ _ => rfl
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) T r hb
  | ask x k ih =>
    intro r hr z hz
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have ho : o x = false := by have := hp.1; cases hx : o x <;> simp_all
    rw [ih y.1 (by simpa using hp.2 y.1) y.2 r hb z hz, (mem_ro ν hy).1, update_of_ne]
    rintro rfl; simp [ho] at hz
/-- **Two tables that agree where a program reads** give one result, and still agree there. -/
theorem shared_run {o : Z → Bool} {p : Prog Z V α} (hp : p.Calls o 0) {T T' : Tab V}
    (h : ∀ z, o z = false → T z = T' z) :
    Cp (fun r r' => r.1 = r'.1 ∧ (∀ z, o z = false → r.2 z = r'.2 z) ∧ (Grows T r.2 ∧ ∀ z, o z = true → r.2 z = T z) ∧
      (Grows T' r'.2 ∧ ∀ z, o z = true → r'.2 z = T' z)) (lawWith (ro ν) p T) (lawWith (ro ν) p T') := by
  have c := run_bad (h := ro ν) (h' := ro ν) (Inv := fun T T' : Tab V => ∀ z, o z = false → T z = T' z)
    (Bad := fun _ => False) (o := o) (fun x s t hx hst => by
      rcases hs : s x with _ | v
      · rw [ro_none ν hs, ro_none ν ((hst x hx).symm.trans hs)]
        refine Cp.maps _ fun v _ => Or.inr ⟨rfl, fun z hz => ?_⟩
        by_cases e : z = x
        · subst e; simp
        · simpa [update_of_ne e] using hst z hz
      · rw [ro_some ν hs, ro_some ν ((hst x hx).symm.trans hs)]
        exact Coupled.pure (Or.inr ⟨rfl, hst⟩)) (fun _ _ h => h.elim) hp h
  refine ((c.and_left fun r hr => And.intro (grows_run p T r hr) (keeps_run hp T r hr)).and_right
    fun r hr => And.intro (grows_run p T' r hr) (keeps_run hp T' r hr)).imp fun r r' e => ?_
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  exact ⟨(e1.resolve_left id).1, (e1.resolve_left id).2, e2, e3⟩

/-- Every read of the program is in the table `T`, and the result is `a`. -/
def Knows (ν : (z : Z) → PMF (V z)) (T : Tab V) (p : Prog Z V α) (a : α) : Prop := lawWith (ro ν) p T = .pure (a, T)
variable {T : Tab V}
theorem Knows.pure (a : α) : Knows ν T (pure a) a := rfl
theorem Knows.pure' {a b : α} (e : a = b) : Knows ν T (Pure.pure a) b := e ▸ rfl
theorem Knows.call {z : Z} {v : V z} (h : T z = some v) : Knows ν T (call z) v := by
  unfold Knows; rw [lawWith_call, ro_some ν h]
theorem Knows.seq {p : Prog Z V α} {a : α} (h : Knows ν T p a) (f : α → Prog Z V β) :
    lawWith (ro ν) (p >>= f) T = lawWith (ro ν) (f a) T := by
  rw [lawWith_seq, h, PMF.pure_bind]
theorem Knows.bind {p : Prog Z V α} {a : α} {f : α → Prog Z V β} {b : β} (h : Knows ν T p a) (h' : Knows ν T (f a) b) :
    Knows ν T (p >>= f) b := (h.seq f).trans h'
theorem Knows.map {p : Prog Z V α} {a : α} (f : α → β) (h : Knows ν T p a) : Knows ν T (f <$> p) (f a) :=
  h.bind (f := fun a => Pure.pure (f a)) (Knows.pure _)
theorem Knows.each {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} (h : ∀ i, Knows ν T (f i) (v i)) :
    Knows ν T (each n f) v := by
  induction n with
  | zero => exact Knows.pure' (funext fun i => i.elim0)
  | succ n ih =>
    exact (h 0).bind ((ih (f := fun i => f i.succ) (v := fun i => v i.succ) fun i => h i.succ).bind
      (Knows.pure' (Fin.cons_self_tail v)))

/-- A program that draws nothing returns its value at any oracle that extends the last table. -/
theorem eval_of_mem {p : Prog Z V α} (hp : NoDraw p) {T : Tab V} {r : α × Tab V} (hr : r ∈ (lawWith (ro ν) p T).support)
    (g : (z : Z) → V z) (hg : ∀ z v, r.2 z = some v → g z = v) : r.1 = Hop.eval g p := by
  induction p generalizing T with
  | ret a => rw [mem_lawWith_pure.1 hr]; rfl
  | draw l k _ => exact hp.elim
  | ask x k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have e : g x = y.1 := hg x y.1 (grows_run _ _ r hb x y.1 (by rw [(mem_ro ν hy).1, update_self]))
    rw [Hop.eval_ask, e]
    exact ih y.1 (hp y.1) hb

/-- **Reads of fresh, distinct points are independent draws.** Step `b` reads the point `z b` if `P b` holds, and touches
nothing otherwise. -/
theorem fresh_each {n : ℕ} (P : Fin n → Prop) (z : Fin n → Z) (e : (b : Fin n) → β → V (z b)) (μ : Fin n → PMF β)
    (q : Fin n → Prog Z V β)
    (hq : ∀ b T, (P b → T (z b) = none) →
      lawWith (ro ν) (q b) T = (μ b).map fun v => (v, if P b then update T (z b) (some (e b v)) else T))
    (inj : ∀ b b', P b → P b' → z b = z b' → b = b') (T : Tab V) (fresh : ∀ b, P b → T (z b) = none) :
    ∃ F : (Fin n → β) → Tab V, lawWith (ro ν) (each n q) T = (each n μ).map (fun v => (v, F v)) ∧
      ∀ v, (∀ b, P b → F v (z b) = some (e b (v b))) ∧ ∀ y, (∀ b, P b → y ≠ z b) → F v y = T y := by
  induction n generalizing T with
  | zero => exact ⟨fun _ => T, (PMF.pure_map (fun v => (v, T)) Fin.elim0).symm, fun v => ⟨fun b => b.elim0, fun _ _ => rfl⟩⟩
  | succ n ih =>
    let T1 : β → Tab V := fun v => if P 0 then update T (z 0) (some (e 0 v)) else T
    have T1_ne : ∀ v y, (P 0 → y ≠ z 0) → T1 v y = T y := fun v y hy => by
      by_cases h0 : P 0
      · simp only [T1, if_pos h0, update_of_ne (hy h0)]
      · simp only [T1, if_neg h0]
    have step := fun v => ih (fun b => P b.succ) (fun b => z b.succ) (fun b => e b.succ) (fun b => μ b.succ)
      (fun b => q b.succ) (fun b => hq b.succ) (fun b b' h h' e => Fin.succ_injective _ (inj _ _ h h' e)) (T1 v)
      (fun b hb => by
        rw [T1_ne v _ fun h0 e => Fin.succ_ne_zero b (inj _ _ hb h0 e)]; exact fresh _ hb)
    choose F hF using step
    refine ⟨fun v => F (v 0) (Fin.tail v), ?_, fun v => ⟨fun b hb => ?_, fun y hy => ?_⟩⟩
    · rw [each_succ, lawWith_seq, hq 0 T (fresh 0), PMF.bind_map, each_succ]
      show _ = PMF.map _ (PMF.bind _ _)
      rw [PMF.map_bind]
      congr 1; funext v
      show lawWith (ro ν) (each n (fun i => q i.succ) >>= fun w => pure (Fin.cons v w : Fin (n + 1) → β)) (T1 v) = PMF.map _ (PMF.bind _ _)
      rw [lawWith_seq, (hF v).1, PMF.bind_map, PMF.map_bind]
      congr 1; funext w
      show PMF.pure _ = PMF.map _ (PMF.pure _)
      rw [PMF.pure_map]; rfl
    · refine Fin.cases (motive := fun b => P b → F (v 0) (Fin.tail v) (z b) = some (e b (v b))) (fun h0 => ?_)
        (fun b hb => ((hF (v 0)).2 (Fin.tail v)).1 b hb) b hb
      rw [((hF (v 0)).2 (Fin.tail v)).2 _ fun b hb e => Fin.succ_ne_zero b (inj _ _ hb h0 e.symm)]
      simp only [T1, if_pos h0, update_self]
    · show F (v 0) (Fin.tail v) y = T y
      rw [((hF (v 0)).2 (Fin.tail v)).2 y fun b hb => hy _ hb, T1_ne _ _ (hy 0)]
end Tables
end Freshet.Dealing.RealLazy
