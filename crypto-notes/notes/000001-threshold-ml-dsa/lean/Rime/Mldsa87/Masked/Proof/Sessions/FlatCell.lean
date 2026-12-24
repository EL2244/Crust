import Rime.Mldsa87.Masked.Proof.Sessions.EvenSplit
open Common Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type} {ν : (z : Low ρ W) → PMF z.Ans}

theorem avoid_keeps {z₀ : Low ρ W} {p : L ρ W α} (h : Law.Calls (· = z₀) p 0) {T : Tb ρ W} :
    ∀ r ∈ (lazyT ν p T).support, r.2 z₀ = T z₀ := by
  induction p generalizing T with
  | ret a => intro r hr; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; rw [hr]
  | draw q k ih => intro r hr; obtain ⟨b, hb, x⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) r x
  | ask z k ih =>
    have hz : z ≠ z₀ := by simpa using h.1
    have hk (v) : Law.Calls (· = z₀) (k v) 0 := by simpa using h.2 v
    intro r hr
    cases e : T z with
    | some v => rw [lazyT_ask_some k e] at hr; exact ih v (hk v) r hr
    | none =>
      rw [lazyT_ask_none k e] at hr
      obtain ⟨v, -, x⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      rw [ih v (hk v) r x, update_of_ne hz.symm]
theorem avoid_update {z₀ : Low ρ W} {p : L ρ W α} (h : Law.Calls (· = z₀) p 0) (T : Tb ρ W) (u : Option z₀.Ans) :
    lazyT ν p (update T z₀ u) = (lazyT ν p T).map fun r => (r.1, update r.2 z₀ u) := by
  induction p generalizing T with
  | ret a => simp [lazyT_ret, PMF.pure_map]
  | draw q k ih => rw [lazyT_draw, lazyT_draw, PMF.map_bind]; exact bind_congr_on fun b hb => ih b (h b hb) T
  | ask z k ih =>
    have hz : z ≠ z₀ := by simpa using h.1
    have hk (v) : Law.Calls (· = z₀) (k v) 0 := by simpa using h.2 v
    cases e : T z with
    | some v => rw [lazyT_ask_some k e, lazyT_ask_some k ((update_of_ne hz ..).trans e), ih v (hk v)]
    | none =>
      rw [lazyT_ask_none k e, lazyT_ask_none k ((update_of_ne hz ..).trans e), PMF.map_bind]
      exact congrArg _ (funext fun v => by rw [update_comm hz.symm, ih v (hk v)])
theorem lazyT_each {n : ℕ} (f : Fin (n + 1) → L ρ W α) (T : Tb ρ W) : lazyT ν (each (n + 1) f) T =
    (lazyT ν (f 0) T).bind fun r => (lazyT ν (each n fun j => f j.succ) r.2).map fun y => (Fin.cons r.1 y.1, y.2) := by
  rw [each, lazyT_bind]; exact congrArg _ (funext fun r => lazyT_map ..)
abbrev At (ρ : Row) := Fin ρ.n × Fin ρ.n × Dig
abbrev cell (x : At ρ) : Low ρ W := .mk x.1 x.2.1 x.2.2
def readCell (x : At ρ) : L ρ W (Vec 7 Fq) := call (Low.mk x.1 x.2.1 x.2.2)
def Tb.at (T : Tb ρ W) (x : At ρ) : Option (Vec 7 Fq) := T (.mk x.1 x.2.1 x.2.2)
def Tb.set (T : Tb ρ W) (x : At ρ) (u : Vec 7 Fq) : Tb ρ W := update T (.mk x.1 x.2.1 x.2.2) (some u)
theorem draw_last {n : ℕ} (f : Fin n → L ρ W (Vec 7 Fq)) (j₀ : Fin n) (x : At ρ) (e : f j₀ = readCell x)
    (h : ∀ j ≠ j₀, Law.Calls (· = cell x) (f j) 0) (T : Tb ρ W) (hT : T.at x = none) :
    lazyT (Low.law true) (each n f) T = (lazyT (Low.law true) (each n (update f j₀ (pure 0))) T).bind fun r =>
      (unif (Vec 7 Fq)).map fun u => (update r.1 j₀ u, Tb.set r.2 x u) := by
  induction n generalizing T with
  | zero => exact j₀.elim0
  | succ n ih =>
    rw [lazyT_each, lazyT_each]
    cases j₀ using Fin.cases with
    | zero =>
      have a : Law.Calls (· = cell x) (each n fun j => f j.succ) 0 :=
        Law.calls_mono (calls_each (n := 0) fun j => h _ (Fin.succ_ne_zero j)) (by omega)
      simp only [e, update_self, update_of_ne (Fin.succ_ne_zero _), lazyT_pure, PMF.pure_bind, PMF.bind_map]
      rw [readCell, call, lazyT_ask_none _ (show T (Low.mk x.1 x.2.1 x.2.2) = none from hT), PMF.bind_bind]
      simp only [lazyT_ret, PMF.pure_bind]
      refine .trans (congrArg _ (funext fun u => congrArg _ (avoid_update a T (some u)))) ?_
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Fin.update_cons_zero]
      exact PMF.bind_comm ..
    | succ m =>
      rw [update_of_ne (Fin.succ_ne_zero m).symm, PMF.bind_bind]
      refine bind_congr_on fun r hr => ?_
      have t : (fun j : Fin n => update f m.succ (pure 0) j.succ) = update (fun j => f j.succ) m (pure 0) :=
        funext fun j => by simp only [update_apply, Fin.succ_inj]
      rw [ih (fun j => f j.succ) m e (fun j hj => h _ fun c => hj (Fin.succ_injective _ c)) r.2
        ((avoid_keeps (h 0 (Fin.succ_ne_zero m).symm) r hr).trans hT), t, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun y => by simp only [PMF.map_comp, Function.comp_def, Fin.cons_update])
theorem each_cells {n : ℕ} (f : Fin n → L ρ W (Vec 7 Fq)) (c : Fin n → Prop) (e : Fin n → At ρ)
    (h : ∀ j, (c j ∧ f j = readCell (e j)) ∨ (¬ c j ∧ f j = pure 0)) (T : Tb ρ W) : ∀ r ∈ (lazyT ν (each n f) T).support,
    (∀ j, c j → Tb.at r.2 (e j) = some (r.1 j)) ∧ (∀ j, ¬ c j → r.1 j = 0) ∧ ∀ z, r.2 z ≠ T z → ∃ j, c j ∧ z = cell (e j) := by
  induction n generalizing T with
  | zero =>
    intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun z x => (x rfl).elim⟩
  | succ n ih =>
    intro r hr; rw [lazyT_each] at hr
    obtain ⟨r₀, h₀, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨a, b, d⟩ := ih (fun j => f j.succ) (fun j => c j.succ) (fun j => e j.succ) (fun j => h _) r₀.2 y hy
    have z₀ : (c 0 → Tb.at r₀.2 (e 0) = some r₀.1) ∧ (¬ c 0 → r₀.1 = 0) ∧ ∀ z, r₀.2 z ≠ T z → c 0 ∧ z = cell (e 0) := by
      obtain ⟨p, q⟩ | ⟨p, q⟩ := h 0 <;> rw [q] at h₀
      · refine ⟨fun _ => ?_, fun x => (x p).elim, fun z x => ⟨p, by_contra fun n => x ?_⟩⟩
        · obtain ⟨v, T₁, e₁, -, x⟩ := path_ask h₀
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 x; exact e₁
        · exact avoid_keeps (calls_call _ (by simpa using fun x => n x.symm)) r₀ h₀
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h₀
        exact ⟨fun x => (p x).elim, fun _ => rfl, fun z x => (x rfl).elim⟩
    refine ⟨fun j => Fin.cases (fun x => grows _ _ y hy _ _ (z₀.1 x)) a j, fun j => Fin.cases z₀.2.1 b j, fun z x => ?_⟩
    by_cases s : y.2 z = r₀.2 z
    · exact ⟨0, z₀.2.2 z fun t => x (s.trans t)⟩
    · obtain ⟨j, t⟩ := d z s; exact ⟨j.succ, t⟩

def pairAt (i j : Fin ρ.n) (lab : Dig) : At ρ := (min i j, max i j, lab)
theorem pairAt_comm (i j : Fin ρ.n) (lab : Dig) : pairAt i j lab = pairAt j i lab := by rw [pairAt, min_comm, max_comm]; rfl
def sgn (i j : Fin ρ.n) (m : Vec 7 Fq) : Vec 7 Fq := if i < j then m else -m
def strip (T : Tb ρ W) : Tb ρ W := fun z => if isMk z then none else T z
abbrev Labels (ρ : Row) := Dig × Fin ρ.K → Option (Dig × Finset (Fin ρ.n))
structure Tie (T : Tb ρ W) (σ : Sent ρ) (Λ : Labels ρ) : Prop where
  sum : ∀ a i z v, σ a i = some (z, v) → ∃ lab H, Λ a = some (lab, H) ∧ i ∈ H ∧
    (∀ j ∈ H.erase i, (T.at (pairAt i j lab)).isSome) ∧ z = v + ∑ j ∈ H.erase i, sgn i j ((T.at (pairAt i j lab)).getD 0)
  owner : ∀ x, (T.at x).isSome → ∃ a H, Λ a = some (x.2.2, H) ∧ ((σ a x.1).isSome ∨ (σ a x.2.1).isSome)
structure Fit (σ : Sent ρ) (Λ : Labels ρ) (i : Fin ρ.n) (a : Dig × Fin ρ.K) (lab : Dig) (H : Finset (Fin ρ.n)) : Prop where
  (new : σ a i = none) (mem : i ∈ H) (one : ∀ a' H', Λ a' = some (lab, H') → a' = a)
  (same : ∀ lab' H', Λ a = some (lab', H') → lab' = lab ∧ H' = H)
variable {T T' : Tb ρ W} {σ : Sent ρ} {Λ : Labels ρ} {i : Fin ρ.n} {a : Dig × Fin ρ.K} {lab : Dig} {H : Finset (Fin ρ.n)}
theorem Tie.step (t : Tie T σ Λ) (f : Fit σ Λ i a lab H) (x : Common.Ext T T') (new : ∀ y, T'.at y ≠ T.at y → ∃ j, y = pairAt i j lab)
    (all : ∀ j ∈ H.erase i, (T'.at (pairAt i j lab)).isSome) (v : Vec 7 Fq) :
    Tie T' (update σ a (update (σ a) i (some (v + ∑ j ∈ H.erase i, sgn i j ((T'.at (pairAt i j lab)).getD 0), v))))
      (update Λ a (some (lab, H))) := by
  have keep {y} (h : (T.at y).isSome) : T'.at y = T.at y := by
    obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 h; exact (x (.mk y.1 y.2.1 y.2.2) u e).trans e.symm
  have lam {a' y} (h : Λ a' = some y) : update Λ a (some (lab, H)) a' = some y := by
    by_cases e : a' = a
    · subst e; obtain ⟨rfl, rfl⟩ := f.same y.1 y.2 h; exact update_self ..
    · rw [update_of_ne e, h]
  have more {s a' j} (h : (σ a' j).isSome) : (update σ a (update (σ a) i (some s)) a' j).isSome := by
    by_cases e : a' = a
    · subst e; rw [update_self, update_apply]; split_ifs; exacts [rfl, h]
    · rwa [update_of_ne e]
  refine ⟨fun a' i' z' v' h => ?_, fun y h => ?_⟩
  · by_cases e : a' = a ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e
      rw [update_self, update_self] at h; cases h
      exact ⟨lab, H, update_self .., f.mem, all, rfl⟩
    · have h' : σ a' i' = some (z', v') := by
        by_cases e' : a' = a
        · subst e'; rwa [update_self, update_of_ne fun c => e ⟨rfl, c⟩] at h
        · rwa [update_of_ne e'] at h
      obtain ⟨l, H', p, q, r, s⟩ := t.sum a' i' z' v' h'
      exact ⟨l, H', lam p, q, fun j hj => by rw [keep (r j hj)]; exact r j hj,
        s.trans (congrArg _ (sum_congr rfl fun j hj => by rw [keep (r j hj)]))⟩
  · by_cases e : T'.at y = T.at y
    · obtain ⟨a', H', p, q⟩ := t.owner y (e ▸ h); exact ⟨a', H', lam p, q.imp more more⟩
    · obtain ⟨j, rfl⟩ := new y e
      refine ⟨a, H, update_self .., ?_⟩
      simp only [pairAt, update_self]
      rcases le_total i j with l | l
      · left; rw [min_eq_left l, update_self]; rfl
      · right; rw [max_eq_left l, update_self]; rfl
theorem Tie.unread (t : Tie T σ Λ) (f : Fit σ Λ i a lab H) {j} (h : σ a j = none) : T.at (pairAt i j lab) = none := by
  by_contra c
  obtain ⟨a', H', p, q⟩ := t.owner _ (Option.isSome_iff_ne_none.2 c)
  obtain rfl := f.one a' H' p
  simp only [pairAt] at q
  rcases le_total i j with l | l
  · simp [min_eq_left l, max_eq_right l, h, f.new] at q
  · simp [min_eq_right l, max_eq_left l, h, f.new] at q
theorem cancel (m : Fin ρ.n → Fin ρ.n → Vec 7 Fq) (c : ∀ i j, m i j = m j i) (H : Finset (Fin ρ.n)) :
    ∑ i ∈ H, ∑ j ∈ H.erase i, sgn i j (m i j) = 0 := by
  have e (i) : ∑ j ∈ H.erase i, sgn i j (m i j) = ∑ j ∈ H, ((if i < j then m i j else 0) - if j < i then m j i else 0) := by
    rw [← sum_erase (a := i) H (by simp)]
    exact sum_congr rfl fun j hj => by
      rcases lt_or_gt_of_ne (mem_erase.1 hj).1 with l | l <;> simp [sgn, l, l.not_gt, c i j]
  simp only [e, sum_sub_distrib]
  rw [sum_comm (f := fun i j => if j < i then m j i else 0), sub_self]
theorem Tie.last (t : Tie T σ Λ) (f : Fit σ Λ i a lab H) (h : ∀ j ∈ H.erase i, (σ a j).isSome) (v : Vec 7 Fq) :
    (∀ j ∈ H.erase i, (T.at (pairAt i j lab)).isSome) ∧ v + ∑ j ∈ H.erase i, sgn i j ((T.at (pairAt i j lab)).getD 0) =
      v - ∑ j ∈ H.erase i, (σ a j).elim 0 fun y => y.1 - y.2 := by
  have e (j) (hj : j ∈ H.erase i) : (T.at (pairAt i j lab)).isSome ∧ ((σ a j).elim 0 fun y => y.1 - y.2) =
      ∑ l ∈ H.erase j, sgn j l ((T.at (pairAt j l lab)).getD 0) := by
    obtain ⟨⟨z, u⟩, e⟩ := Option.isSome_iff_exists.1 (h j hj)
    obtain ⟨l, H', p, -, r, s⟩ := t.sum a j z u e
    obtain ⟨rfl, rfl⟩ := f.same l H' p
    exact ⟨pairAt_comm i j l ▸ r i (mem_erase.2 ⟨(mem_erase.1 hj).1.symm, f.mem⟩), by rw [e, s]; simp⟩
  refine ⟨fun j hj => (e j hj).1, ?_⟩
  have := cancel (fun i j => (T.at (pairAt i j lab)).getD 0) (fun i j => by rw [pairAt_comm]) H
  rw [← add_sum_erase H _ f.mem] at this
  rw [sum_congr rfl fun j hj => (e j hj).2, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg]
end Rime.Mldsa87.MaskedForm.Share.Mk
