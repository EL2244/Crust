import AllLive.Proof.Sessions.InvUse
import Common.Tools.Mean
/-! # The masks of one response: one unread mask makes it uniform, and else the masks cancel -/
noncomputable section
namespace AllLive.Proof.Mk
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal

/-! ## Reading cells -/
section Cells
variable {X Y : Type} [Fintype Y] [Nonempty Y] [Zero Y] {n : ℕ} (c : Fin n → Prop) (e : Fin n → X)
def readAll : Prog X (fun _ => Y) (Fin n → Y) := each n fun j => if c j then call (e j) else pure 0
theorem readAll_succ (c : Fin (n + 1) → Prop) (e : Fin (n + 1) → X) : (readAll c e : Prog X (fun _ => Y) _) =
    (if c 0 then call (e 0) else pure 0) >>= fun a => (Fin.cons a ·) <$> readAll (fun j => c j.succ) fun j => e j.succ := rfl
theorem read_support (T : Tab fun _ : X => Y) : ∀ r ∈ (lazyT (fun _ => unif Y) (readAll c e) T).support,
    (∀ j, c j → r.2 (e j) = some (r.1 j)) ∧ (∀ j, ¬ c j → r.1 j = 0) ∧ ∀ z, r.2 z ≠ T z → ∃ j, c j ∧ z = e j := by
  induction n generalizing T with
  | zero =>
    intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun z x => (x rfl).elim⟩
  | succ n ih =>
    intro r hr; rw [readAll_succ, lazyT_bind] at hr
    obtain ⟨r₀, h₀, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [lazyT_map] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    obtain ⟨a, b, d⟩ := ih (fun j => c j.succ) (fun j => e j.succ) r₀.2 y hy
    have z₀ : (c 0 → r₀.2 (e 0) = some r₀.1) ∧ (¬ c 0 → r₀.1 = 0) ∧ ∀ z, r₀.2 z ≠ T z → c 0 ∧ z = e 0 := by
      split_ifs at h₀ with p
      · refine ⟨fun _ => ?_, fun x => (x p).elim, fun z x => ⟨p, by_contra fun n => x ?_⟩⟩
        · obtain ⟨v, T₁, e₁, -, x⟩ := path_ask h₀
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 x; exact e₁
        · cases q : T (e 0) with
          | some v => rw [call, lazyT_ask_some _ q] at h₀; rw [(PMF.mem_support_pure_iff _ _).1 h₀]
          | none =>
            rw [call, lazyT_ask_none _ q] at h₀
            obtain ⟨v, -, x⟩ := (PMF.mem_support_bind_iff _ _ _).1 h₀
            rw [(PMF.mem_support_pure_iff _ _).1 x]; exact update_of_ne n ..
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 h₀
        exact ⟨fun x => (p x).elim, fun _ => rfl, fun z x => (x rfl).elim⟩
    refine ⟨fun j => Fin.cases (fun x => grows _ _ y hy _ _ (z₀.1 x)) a j, fun j => Fin.cases z₀.2.1 b j, fun z x => ?_⟩
    by_cases s : y.2 z = r₀.2 z
    · exact ⟨0, z₀.2.2 z fun t => x (s.trans t)⟩
    · obtain ⟨j, t⟩ := d z s; exact ⟨j.succ, t⟩
/-- The values read: what the table holds, or new uniform values. -/
theorem read_law (inj : ∀ j j', c j → c j' → e j = e j' → j = j') (T : Tab fun _ : X => Y) :
    lazy (fun _ => unif Y) (readAll c e) T = (each n fun _ => unif Y).map fun u j => if c j then (T (e j)).getD (u j) else 0 := by
  induction n generalizing T with
  | zero => exact (congrArg PMF.pure (funext fun j => j.elim0)).trans (PMF.pure_map _ _).symm
  | succ n ih =>
    have ih' := ih (fun j => c j.succ) (fun j => e j.succ) fun j j' a b q => Fin.succ_injective _ (inj _ _ a b q)
    have rest (a : Y) (T' : Tab fun _ : X => Y) (same : ∀ j : Fin n, c j.succ → T' (e j.succ) = T (e j.succ)) (u : Y)
        (ha : a = if c 0 then (T (e 0)).getD u else 0) :
        lazy (fun _ => unif Y) ((Fin.cons a ·) <$> readAll (fun j => c j.succ) fun j => e j.succ) T' =
          ((each n fun _ => unif Y).bind fun v => PMF.pure (Fin.cons u v : Fin (n + 1) → Y)).map
            fun u j => if c j then (T (e j)).getD (u j) else 0 := by
      rw [lazy_map, ih', PMF.map_comp, PMF.map_bind]
      refine congrArg _ (funext fun v => ?_)
      rw [PMF.pure_map]
      refine congrArg PMF.pure (funext fun j => ?_)
      cases j using Fin.cases with
      | zero => exact ha
      | succ j => simp only [Function.comp_apply, Fin.cons_succ]; split_ifs with p; exacts [by rw [same j p], rfl]
    have E (p : PMF Y) : each (n + 1) (fun _ => p) = p.bind fun u => (each n fun _ => p).bind fun v => PMF.pure (Fin.cons u v) := rfl
    rw [E, PMF.map_bind, readAll_succ]
    split_ifs with p
    · cases q : T (e 0) with
      | some v =>
        rw [show ∀ f : Y → Prog X (fun _ => Y) (Fin (n + 1) → Y), lazy (fun _ => unif Y) (call (e 0) >>= f) T =
          lazy (fun _ => unif Y) (f v) T from fun f => by show lazy _ (.ask _ _) _ = _; rw [lazy, q]; rfl]
        exact (PMF.bind_const _ _).symm.trans (congrArg _ (funext fun u => rest v T (fun _ _ => rfl) u (by simp [p, q])))
      | none =>
        rw [show ∀ f : Y → Prog X (fun _ => Y) (Fin (n + 1) → Y), lazy (fun _ => unif Y) (call (e 0) >>= f) T =
          (unif Y).bind fun u => lazy (fun _ => unif Y) (f u) (update T (e 0) (some u)) from fun f => by
            show lazy _ (.ask _ _) _ = _; rw [lazy, q]; rfl]
        exact congrArg _ (funext fun u => rest u _ (fun j h => update_of_ne (fun x => Fin.succ_ne_zero j (inj _ _ h p x)) ..) u
          (by simp [p, q]))
    · exact (PMF.bind_const _ _).symm.trans (congrArg _ (funext fun u => rest 0 T (fun _ _ => rfl) u (by simp [p])))
end Cells

/-! ## Responses and cells -/
variable {G : Setting}
abbrev At (G : Setting) := G.Party × G.Party × Dig × Fin G.r.K
abbrev Tb (G : Setting) := Tab fun _ : At G => Vec 5 Fq
abbrev Sent (G : Setting) := Dig × Fin G.r.K → G.Party → Option (Vec 5 Fq × Vec 5 Fq)
def pairAt (i j : G.Party) (lb : Dig) (k : Fin G.r.K) : At G := (min i j, max i j, lb, k)
theorem pairAt_comm (i j : G.Party) (lb k) : pairAt i j lb k = pairAt j i lb k := by rw [pairAt, min_comm, max_comm]; rfl
theorem pairAt_inj {i j j' : G.Party} {lb k} (h : pairAt i j lb k = pairAt i j' lb k) : j = j' := by
  simp only [pairAt, Prod.mk.injEq, and_true] at h
  rcases le_total i j with a | a <;> rcases le_total i j' with b | b <;> simp_all
def sgn (i j : G.Party) (m : Vec 5 Fq) : Vec 5 Fq := if i < j then m else -m
/-- Each response that left is its part `v` plus the masks of its label, and each read mask belongs to such a response. -/
structure Tie (Lab : Dig → Dig → Prop) (T : Tb G) (σ : Sent G) : Prop where
  sum : ∀ a k i z v, σ (a, k) i = some (z, v) → i ∉ G.C ∧ ∃ lb, Lab a lb ∧
    (∀ j ∈ G.Cᶜ.erase i, (T (pairAt i j lb k)).isSome) ∧ z = v + ∑ j ∈ G.Cᶜ.erase i, sgn i j ((T (pairAt i j lb k)).getD 0)
  owner : ∀ x, (T x).isSome → ∃ a, Lab a x.2.2.1 ∧ ((σ (a, x.2.2.2) x.1).isSome ∨ (σ (a, x.2.2.2) x.2.1).isSome)
/-- The session has this label, and the label this session alone. -/
structure Fit (Lab : Dig → Dig → Prop) (a lb : Dig) : Prop where
  (lab : Lab a lb) (one : ∀ a', Lab a' lb → a' = a) (same : ∀ lb', Lab a lb' → lb' = lb)
variable {Lab Lab' : Dig → Dig → Prop} {T T' : Tb G} {σ : Sent G} {i : G.Party} {a lb : Dig} {k : Fin G.r.K}
theorem Tie.mono (t : Tie Lab T σ) (h : ∀ a lb, Lab a lb → Lab' a lb) : Tie Lab' T σ :=
  ⟨fun a k i z v x => (t.sum a k i z v x).imp_right fun ⟨lb, p, q⟩ => ⟨lb, h _ _ p, q⟩,
    fun x y => (t.owner x y).imp fun _ p => ⟨h _ _ p.1, p.2⟩⟩
def put (σ : Sent G) (a : Dig) (k : Fin G.r.K) (i : G.Party) (y : Vec 5 Fq × Vec 5 Fq) : Sent G :=
  update σ (a, k) (update (σ (a, k)) i (some y))
theorem Tie.step (t : Tie Lab T σ) (f : Fit Lab a lb) (hi : i ∉ G.C) (x : Ext T T') (new : ∀ y, T' y ≠ T y → ∃ j, y = pairAt i j lb k)
    (all : ∀ j ∈ G.Cᶜ.erase i, (T' (pairAt i j lb k)).isSome) (v : Vec 5 Fq) :
    Tie Lab T' (put σ a k i (v + ∑ j ∈ G.Cᶜ.erase i, sgn i j ((T' (pairAt i j lb k)).getD 0), v)) := by
  have keep {y} (h : (T y).isSome) : T' y = T y := by
    obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 h; exact (x y u e).trans e.symm
  have more {s a' j} (h : (σ a' j).isSome) : (put σ a k i s a' j).isSome := by
    unfold put
    by_cases e : a' = (a, k)
    · subst e; rw [update_self, update_apply]; split_ifs; exacts [rfl, h]
    · rwa [update_of_ne e]
  refine ⟨fun a' k' i' z' v' h => ?_, fun y h => ?_⟩
  · by_cases e : (a', k') = (a, k) ∧ i' = i
    · obtain ⟨⟨⟩, rfl⟩ := e
      rw [put, update_self, update_self] at h; cases h
      exact ⟨hi, lb, f.lab, all, rfl⟩
    · have h' : σ (a', k') i' = some (z', v') := by
        by_cases e' : (a', k') = (a, k)
        · rw [put, e', update_self, update_of_ne fun c => e ⟨e', c⟩] at h; rwa [e']
        · rwa [put, update_of_ne e'] at h
      obtain ⟨q, l, p, r, s⟩ := t.sum a' k' i' z' v' h'
      exact ⟨q, l, p, fun j hj => by rw [keep (r j hj)]; exact r j hj,
        s.trans (congrArg _ (sum_congr rfl fun j hj => by rw [keep (r j hj)]))⟩
  · by_cases e : T' y = T y
    · obtain ⟨a', p, q⟩ := t.owner y (e ▸ h); exact ⟨a', p, q.imp more more⟩
    · obtain ⟨j, rfl⟩ := new y e
      refine ⟨a, f.lab, ?_⟩
      simp only [pairAt, put, update_self]
      rcases le_total i j with l | l
      · left; rw [min_eq_left l, update_self]; rfl
      · right; rw [max_eq_left l, update_self]; rfl
theorem Tie.unread (t : Tie Lab T σ) (f : Fit Lab a lb) (new : σ (a, k) i = none) {j} (h : σ (a, k) j = none) :
    T (pairAt i j lb k) = none := by
  by_contra c
  obtain ⟨a', p, q⟩ := t.owner _ (Option.isSome_iff_ne_none.2 c)
  obtain rfl := f.one a' p
  simp only [pairAt] at q
  rcases le_total i j with l | l
  · simp [min_eq_left l, max_eq_right l, h, new] at q
  · simp [min_eq_right l, max_eq_left l, h, new] at q
theorem cancel (m : G.Party → G.Party → Vec 5 Fq) (c : ∀ i j, m i j = m j i) (H : Finset G.Party) :
    ∑ i ∈ H, ∑ j ∈ H.erase i, sgn i j (m i j) = 0 := by
  have e (i) : ∑ j ∈ H.erase i, sgn i j (m i j) = ∑ j ∈ H, ((if i < j then m i j else 0) - if j < i then m j i else 0) := by
    rw [← sum_erase (a := i) H (by simp)]
    exact sum_congr rfl fun j hj => by
      rcases lt_or_gt_of_ne (mem_erase.1 hj).1 with l | l <;> simp [sgn, l, l.not_gt, c i j]
  simp only [e, sum_sub_distrib]
  rw [sum_comm (f := fun i j => if j < i then m j i else 0), sub_self]
theorem Tie.last (t : Tie Lab T σ) (f : Fit Lab a lb) (hi : i ∉ G.C) (h : ∀ j ∈ G.Cᶜ.erase i, (σ (a, k) j).isSome) (v : Vec 5 Fq) :
    (∀ j ∈ G.Cᶜ.erase i, (T (pairAt i j lb k)).isSome) ∧ v + ∑ j ∈ G.Cᶜ.erase i, sgn i j ((T (pairAt i j lb k)).getD 0) =
      v - ∑ j ∈ G.Cᶜ.erase i, (σ (a, k) j).elim 0 fun y => y.1 - y.2 := by
  have e (j) (hj : j ∈ G.Cᶜ.erase i) : (T (pairAt i j lb k)).isSome ∧ ((σ (a, k) j).elim 0 fun y => y.1 - y.2) =
      ∑ l ∈ G.Cᶜ.erase j, sgn j l ((T (pairAt j l lb k)).getD 0) := by
    obtain ⟨⟨z, u⟩, e⟩ := Option.isSome_iff_exists.1 (h j hj)
    obtain ⟨-, l, p, r, s⟩ := t.sum a k j z u e
    obtain rfl := f.same l p
    exact ⟨pairAt_comm i j l k ▸ r i (mem_erase.2 ⟨(mem_erase.1 hj).1.symm, mem_compl.2 hi⟩), by rw [e, s]; simp⟩
  refine ⟨fun j hj => (e j hj).1, ?_⟩
  have := cancel (fun i j => (T (pairAt i j lb k)).getD 0) (fun i j => by rw [pairAt_comm]) G.Cᶜ
  rw [← add_sum_erase _ _ (mem_compl.2 hi)] at this
  rw [sum_congr rfl fun j hj => (e j hj).2, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg]
theorem avg_shift (i j : G.Party) (c : Vec 5 Fq) (F : Vec 5 Fq → ℝ≥0∞) : mean (unif _) (fun u => F (c + sgn i j u)) = mean (unif _) F :=
  (mean_unif_equiv ((if i < j then .refl _ else .neg _ : Vec 5 Fq ≃ Vec 5 Fq).trans (.addLeft c)) F).symm.trans
    (by congr 1; funext u; simp only [sgn]; split_ifs <;> rfl) |>.symm
end AllLive.Proof.Mk
