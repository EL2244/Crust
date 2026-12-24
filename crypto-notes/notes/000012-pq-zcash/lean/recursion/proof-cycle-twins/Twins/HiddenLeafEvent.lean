import Twins.SimulatorMarks
/-! The hidden-leaf event: a call meets a hidden leaf only with its salt. -/
open Classical Finset
namespace LazyTwins
theorem get_none_iff {C V} {D : Log C V} {c} : get D c = none ↔ c ∉ D.map (·.1) := by
  induction D with
  | nil => simp [get]
  | cons p D ih => by_cases e : p.1 = c <;> simp [get, e, ih, Ne.symm, eq_comm (a := c)]
theorem get_of_nodup {C V} {D : Log C V} {c v} (n : (D.map (·.1)).Nodup) (m : (c, v) ∈ D) : get D c = some v := by
  cases e : get D c with
  | none => exact (get_none e v m).elim
  | some w => cases List.inj_on_of_nodup_map n m (get_mem e) rfl; rfl
theorem avg_comm {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg fun b => avg fun a => f a b := by
  simp only [avg, ← sum_div]; rw [sum_comm, div_right_comm]
theorem avg_le {A : Type} [Fintype A] [Nonempty A] {f : A → ℝ} {x} (h : ∀ a, f a ≤ x) : avg f ≤ x :=
  (avg_mono h).trans_eq (avg_const x)
theorem avg_ind {A : Type} [Fintype A] (E : A → Prop) {i : DecidablePred E} :
    avg (fun a => if E a then (1 : ℝ) else 0) = dens E := by rw [dens_eq, avg]; congr!
theorem perm_filter {A B} [DecidableEq A] {l : List (A × B)} (n : (l.map (·.1)).Nodup) {e} (m : e ∈ l) :
    l.Perm (e :: l.filter (·.1 ≠ e.1)) :=
  (List.perm_ext_iff_of_nodup (.of_map _ n) (List.nodup_cons.2 ⟨by simp, (List.Nodup.of_map _ n).filter _⟩)).2 fun a => by
    by_cases h : a.1 = e.1
    · simpa [h] using ⟨fun x => List.inj_on_of_nodup_map n x m h, fun x => x ▸ m⟩
    · simpa [h] using fun x : a = e => (h (x ▸ rfl)).elim
variable {T : Ty} {Sl X : Type} {N A : ℕ} [Fintype Sl] [Nonempty Sl] {ix : T.C → X} {τ : ℕ → X} {η : ℝ}
abbrev Hf (T : Ty) (Sl : Type) (N : ℕ) := List (Fin N × (Sl → T.C) × T.V)
def full (Pd : Log T.C T.V) (hf : Hf T Sl N) (ω : Fin N → Sl) : Log T.C T.V :=
  hf.map (fun e => (e.2.1 (ω e.1), e.2.2)) ++ Pd
def Ok (Pd : Log T.C T.V) (hf : Hf T Sl N) (ω : Fin N → Sl) : Prop := ((full Pd hf ω).map (·.1)).Nodup
def tags (ix : T.C → X) (τ : ℕ → X) (Pd : Log T.C T.V) (hf : Hf T Sl N) : List X :=
  hf.map (τ ·.1) ++ Pd.map (ix ·.1)
noncomputable def Wt (τ : ℕ → X) (Fx : Log (Fin N) Sl) (tg : List X) : ℝ :=
  ∑ i, if get Fx i = none then (tg.count (τ i) : ℝ) else 0
structure Iv (ix : T.C → X) (τ : ℕ → X) (η : ℝ) (n : ℕ) (Pd : Log T.C T.V) (hf : Hf T Sl N)
    (Fx : Log (Fin N) Sl) : Prop where
  pd : (Pd.map (·.1)).Nodup
  nd : (hf.map (·.1)).Nodup
  el : ∀ e ∈ hf, e.1 < n ∧ (∀ c, dens (e.2.1 · = c) ≤ η) ∧ ∀ y, ix (e.2.1 y) = τ e.1
  fx : ∀ i : Fin N, get Fx i = none ↔ n ≤ i ∨ i ∈ hf.map (·.1)
variable {n : ℕ} {Pd : Log T.C T.V} {hf : Hf T Sl N} {Fx : Log (Fin N) Sl}
omit [Fintype Sl] [Nonempty Sl] in
theorem Wt_nonneg {tg} : 0 ≤ Wt τ Fx tg := sum_nonneg fun _ _ => by split_ifs <;> positivity
omit [Fintype Sl] [Nonempty Sl] in
theorem Wt_new (hA : ∀ x, (univ.filter fun i : Fin N => τ i = x).card ≤ A) {x tg tg'} (p : tg'.Perm (x :: tg)) :
    Wt τ Fx tg' ≤ Wt τ Fx tg + A := by
  refine le_trans ?_ (add_le_add le_rfl (show (∑ i : Fin N, if τ i = x then (1 : ℝ) else 0) ≤ A by simpa using hA x))
  rw [Wt, Wt, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [p.count_eq, List.count_cons]
  by_cases a : get Fx i = none <;> by_cases b : τ i = x <;> simp [a, b, eq_comm (a := x)]
omit [Fintype Sl] [Nonempty Sl] in
theorem full_peel (nd : (hf.map (·.1)).Nodup) {e} (m : e ∈ hf) {ω y} (h : ω e.1 = y) :
    (full ((e.2.1 y, e.2.2) :: Pd) (hf.filter (·.1 ≠ e.1)) ω).Perm (full Pd hf ω) := by
  subst h
  have := ((perm_filter nd m).map fun e => (e.2.1 (ω e.1), e.2.2)).append_right Pd
  exact List.perm_middle.trans this.symm
omit [Fintype Sl] [Nonempty Sl] in
theorem ok_peel (nd : (hf.map (·.1)).Nodup) {e} (m : e ∈ hf) {ω y} (h : ω e.1 = y) :
    Ok ((e.2.1 y, e.2.2) :: Pd) (hf.filter (·.1 ≠ e.1)) ω = Ok Pd hf ω := propext ((full_peel nd m h).map _).nodup_iff
/-- drawing the salt of a hidden leaf -/
theorem peel (η0 : 0 ≤ η) (I : Iv ix τ η n Pd hf Fx) {e} (m : e ∈ hf) {g : (Fin N → Sl) → ℝ} (g1 : ∀ ω, g ω ≤ 1)
    {z : ℝ} (z0 : 0 ≤ z) (h : ∀ y, Iv ix τ η n ((e.2.1 y, e.2.2) :: Pd) (hf.filter (·.1 ≠ e.1)) ((e.1, y) :: Fx) →
      avg (fun ω => g (ov ((e.1, y) :: Fx) ω)) ≤
        η * Wt τ ((e.1, y) :: Fx) (tags ix τ ((e.2.1 y, e.2.2) :: Pd) (hf.filter (·.1 ≠ e.1))) + z) :
    avg (fun ω => g (ov Fx ω)) ≤ η * Wt τ Fx (tags ix τ Pd hf) + z := by
  obtain ⟨e1, e2, e3⟩ := I.el e m
  have f0 := (I.fx e.1).2 (.inr (List.mem_map_of_mem m))
  have w : ∀ y, Wt τ ((e.1, y) :: Fx) (tags ix τ ((e.2.1 y, e.2.2) :: Pd) (hf.filter (·.1 ≠ e.1))) =
      Wt τ Fx (tags ix τ Pd hf) - (tags ix τ Pd hf).count (τ e.1) := fun y => by
    have p : (tags ix τ ((e.2.1 y, e.2.2) :: Pd) (hf.filter (·.1 ≠ e.1))).Perm (tags ix τ Pd hf) := by
      simp only [tags, List.map_cons, e3]
      exact List.perm_middle.trans (((perm_filter I.nd m).map (τ ·.1)).append_right _).symm
    rw [eq_sub_iff_add_eq, ← Fintype.sum_ite_eq e.1 fun i => ((tags ix τ Pd hf).count (τ i) : ℝ), Wt, Wt,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases a : e.1 = i
    · subst a; simp [get, f0]
    · rw [p.count_eq]; simp [get, a]
  have d : dens (fun y => ∃ p ∈ Pd, e.2.1 y = p.1) ≤ η * (tags ix τ Pd hf).count (τ e.1) := by
    refine (dens_list Pd _ (fun p => η * if ix p.1 = τ e.1 then 1 else 0) fun p _ => ?_).trans ?_
    · split_ifs with a
      exacts [by simpa using e2 p.1, (dens_false fun y (x : e.2.1 y = p.1) => a (x ▸ e3 y)).trans_le (by simp)]
    · rw [List.sum_map_mul_left, tags, List.count_append]; gcongr
      refine le_trans (le_of_eq ?_) (Nat.cast_le.2 (Nat.le_add_left _ _))
      clear I w h
      induction Pd with
      | nil => simp
      | cons p Pd ih => simp [List.count_cons, ih, add_comm]
  rw [show avg (fun ω => g (ov Fx ω)) = avg fun y => avg fun ω => g (ov ((e.1, y) :: Fx) ω) by convert avg_step f0 g]
  refine (avg_mono (g := fun y => (if ∃ p ∈ Pd, e.2.1 y = p.1 then 1 else 0) + (η * (Wt τ Fx (tags ix τ Pd hf) -
    (tags ix τ Pd hf).count (τ e.1)) + z)) fun y => ?_).trans (by rw [avg_add, avg_const, avg_ind]; linarith)
  rw [← w y]
  split_ifs with a
  · exact (avg_le fun _ => g1 _).trans (le_add_of_nonneg_right (add_nonneg (mul_nonneg η0 Wt_nonneg) z0))
  rw [zero_add]
  refine h y ⟨List.nodup_cons.2 ⟨fun x => a ((List.mem_map.1 x).imp fun p x => ⟨x.1, x.2.symm⟩), I.pd⟩,
    I.nd.sublist (List.filter_sublist.map _), fun e x => I.el e (List.mem_of_mem_filter x), fun i => ?_⟩
  by_cases a : e.1 = i
  · subst a; simpa [get] using e1
  · simp [get, a, I.fx, Ne.symm a]
theorem clash (η0 : 0 ≤ η) (I : Iv ix τ η n Pd hf Fx) :
    avg (fun ω => if Ok Pd hf (ov Fx ω) then (0 : ℝ) else 1) ≤ η * Wt τ Fx (tags ix τ Pd hf) + 0 := by
  induction h : hf.length generalizing Pd hf Fx with
  | zero =>
    cases List.length_eq_zero_iff.1 h
    exact avg_le fun ω => by rw [if_pos (by simpa [Ok, full] using I.pd), add_zero]; exact mul_nonneg η0 Wt_nonneg
  | succ k ih =>
    obtain ⟨e, m⟩ := List.exists_mem_of_length_pos (l := hf) (by omega)
    refine peel η0 I m (g := fun ω => if Ok Pd hf ω then 0 else 1) (fun _ => by split_ifs <;> norm_num) le_rfl
      fun y J => le_trans (avg_mono fun ω => le_of_eq ?_) (ih J ?_)
    · rw [ok_peel I.nd m (by simp [ov, get])]
    · have := (perm_filter I.nd m).length_eq; simp only [List.length_cons] at this; omega
namespace Sys
variable {S : Sys T} [Fintype T.V] [Nonempty T.V]
def Rel (b : Pb T) (Pd : L T) (hf : Hf T Sl N) (ω : Fin N → Sl) (s : St T N) : Prop :=
  s.pb = b ∧ s.hs = hf.map (fun e => (e.1, e.2.1 (ω e.1))) ∧ ¬ s.bad ∧ s.D.Perm (full Pd hf ω)
/-- the chance of the hidden-leaf event -/
noncomputable def bLeaf (S : Sys T) (ω : Fin N → Sl) (G : SG T Sl N) (s : St T N) : ℝ :=
  ex (fun r _ => if ∃ s ∈ r, St.bad s then 1 else 0) (S.play ω G s) s.D
omit [Fintype Sl] [Nonempty Sl] in
theorem bLeaf_one {ω} {G : SG T Sl N} {s} {p : Prop} : (if p then S.bLeaf ω G s else 1) ≤ 1 := by
  split_ifs; exacts [ex_le fun _ _ _ => by split_ifs <;> norm_num, le_rfl]
theorem bLeaf_ind (η0 : 0 ≤ η) (hA : ∀ x, (univ.filter fun i : Fin N => τ i = x).card ≤ A) (G : SG T Sl N)
    {b : Pb T} {l q} {s : (Fin N → Sl) → St T N} (I : Iv ix τ η b.n Pd hf Fx) (w : S.Salted η G l q)
    (t : G.Tagged ix τ b.n) (hl : l ⊆ Pd.map (·.1)) (r : ∀ ω, Ok Pd hf (ov Fx ω) → Rel b Pd hf (ov Fx ω) (s (ov Fx ω))) :
    avg (fun ω => if Ok Pd hf (ov Fx ω) then S.bLeaf (ov Fx ω) G (s (ov Fx ω)) else 1) ≤
      η * Wt τ Fx (tags ix τ Pd hf) + η * A * q := by
  have fin : ∀ {G : SG T Sl N} {b : Pb T} {Pd hf Fx} {q : ℕ} {s : (Fin N → Sl) → St T N}, Iv ix τ η b.n Pd hf Fx →
      (∀ ω, Ok Pd hf (ov Fx ω) → Rel b Pd hf (ov Fx ω) (s (ov Fx ω))) → (∀ ω s, s.pb = b → S.play ω G s = .ret s) →
      avg (fun ω => if Ok Pd hf (ov Fx ω) then S.bLeaf (ov Fx ω) G (s (ov Fx ω)) else 1) ≤
        η * Wt τ Fx (tags ix τ Pd hf) + η * A * q := fun I r e =>
    (avg_mono fun ω => by
      split_ifs with o
      exacts [by simp [bLeaf, e _ _ (r ω o).1, ex, (r ω o).2.2.1], le_rfl]).trans ((clash η0 I).trans (by gcongr; positivity))
  -- a new entry at the cell c ω
  have new : ∀ {G : SG T Sl N} {b : Pb T} {Pd hf Fx} {q : ℕ} {s : (Fin N → Sl) → St T N} (c : (Fin N → Sl) → T.C)
      (k : T.V → SG T Sl N) (s' : T.V → (Fin N → Sl) → St T N) (Pd' : T.V → L T) (hf' : T.V → Hf T Sl N) (x : X),
      0 < q → (∀ ω, Ok Pd hf (ov Fx ω) → Rel b Pd hf (ov Fx ω) (s (ov Fx ω))) →
      (∀ v ω, (full (Pd' v) (hf' v) ω).Perm ((c ω, v) :: full Pd hf ω)) →
      (∀ v, (tags ix τ (Pd' v) (hf' v)).Perm (x :: tags ix τ Pd hf)) →
      (∀ ω, (s ω).pb = b → S.play ω G (s ω) = .call (c ω) fun v => S.play ω (k v) (s' v ω)) →
      (∀ v ω, (s' v ω).D = put (s ω).D (c ω) v) →
      (∀ v, (∀ ω, Ok (Pd' v) (hf' v) (ov Fx ω) → Rel b Pd hf (ov Fx ω) (s (ov Fx ω)) ∧ c (ov Fx ω) ∉
          (full Pd hf (ov Fx ω)).map (·.1) ∧ get (s (ov Fx ω)).D (c (ov Fx ω)) = none ∧
          (s' v (ov Fx ω)).D.Perm (full (Pd' v) (hf' v) (ov Fx ω))) →
        avg (fun ω => if Ok (Pd' v) (hf' v) (ov Fx ω) then S.bLeaf (ov Fx ω) (k v) (s' v (ov Fx ω)) else 1) ≤
          η * Wt τ Fx (tags ix τ (Pd' v) (hf' v)) + η * A * (q - 1 : ℕ)) →
      avg (fun ω => if Ok Pd hf (ov Fx ω) then S.bLeaf (ov Fx ω) G (s (ov Fx ω)) else 1) ≤
        η * Wt τ Fx (tags ix τ Pd hf) + η * A * q := by
    intro G b Pd hf Fx q s c k s' Pd' hf' x q0 r p1 p2 e1 e2 ih
    have o : ∀ v ω, Ok (Pd' v) (hf' v) ω ↔ c ω ∉ (full Pd hf ω).map (·.1) ∧ Ok Pd hf ω := fun v ω => by
      rw [Ok, ((p1 v ω).map _).nodup_iff, List.map_cons, List.nodup_cons]; rfl
    have g : ∀ ω, c (ov Fx ω) ∉ (full Pd hf (ov Fx ω)).map (·.1) ∧ Ok Pd hf (ov Fx ω) →
        get (s (ov Fx ω)).D (c (ov Fx ω)) = none := fun ω a =>
      get_none_iff.2 fun y => a.1 (((r ω a.2).2.2.2.map _).subset y)
    refine (avg_mono (g := fun ω => avg fun v => if Ok (Pd' v) (hf' v) (ov Fx ω) then
      S.bLeaf (ov Fx ω) (k v) (s' v (ov Fx ω)) else 1) fun ω => ?_).trans ((avg_comm _).trans_le (avg_le fun v =>
      (ih v fun ω a => ?_).trans ?_))
    · simp only [o]
      by_cases a : c (ov Fx ω) ∉ (full Pd hf (ov Fx ω)).map (·.1) ∧ Ok Pd hf (ov Fx ω)
      · simp only [a, not_false_eq_true, and_self, ite_true, bLeaf, e1 _ (r ω a.2).1, ex_new (g ω a), e2, put, g ω a, avg,
          le_refl]
      · simp only [if_neg a, avg_const]; exact bLeaf_one
    · rw [o] at a
      refine ⟨r ω a.2, a.1, g ω a, ?_⟩
      rw [e2, put, if_pos (g ω a)]
      exact ((r ω a.2).2.2.2.cons _).trans (p1 v _).symm
    · have := mul_le_mul_of_nonneg_left (Wt_new (Fx := Fx) hA (p2 v)) η0
      rw [Nat.cast_pred q0]; linarith
  have nh : ∀ {b : Pb T} {Pd hf ω s c}, Rel (Sl := Sl) (N := N) b Pd hf ω s → (∃ i, (i, c) ∈ s.hs) →
      c ∈ (hf.map fun e => (e.2.1 (ω e.1), e.2.2)).map (·.1) := fun r ⟨i, m⟩ => by
    rw [r.2.1] at m
    obtain ⟨e, a, b⟩ := List.mem_map.1 m
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem a, (Prod.mk.inj b).2⟩
  induction G generalizing b l q s Pd hf Fx with
  | stop => exact fin I r fun _ _ _ => rfl
  | ask a k ih =>
    exact ih (b := { b with rq := a :: b.rq }) (s := fun ω => sask (s ω) a) I w t hl fun ω o =>
      ⟨by rw [← (r ω o).1]; rfl, (r ω o).2⟩
  | call c k ih =>
    by_cases m : c ∈ Pd.map (·.1)
    · obtain ⟨⟨c, v⟩, m', rfl⟩ := List.mem_map.1 m
      obtain ⟨l', q', w', hl', hq⟩ : ∃ l' q', S.Salted η (k v) l' q' ∧ l' ⊆ Pd.map (·.1) ∧ q' ≤ q := by
        unfold Salted at w; split_ifs at w
        exacts [⟨_, _, w v, hl, le_rfl⟩, ⟨_, _, w.2 v, List.cons_subset.2 ⟨m, hl⟩, Nat.sub_le _ _⟩]
      have g : ∀ ω, Ok Pd hf (ov Fx ω) → get (s (ov Fx ω)).D c = some v := fun ω o => get_of_nodup
        (((r ω o).2.2.2.map _).nodup_iff.2 o) ((r ω o).2.2.2.symm.subset (List.mem_append_right _ m'))
      refine (avg_mono fun ω => ?_).trans ((ih v (b := S.pcall b c v) (s := fun ω => S.scall (s ω) c v) I w' (t v) hl'
        fun ω o => ⟨by rw [← (r ω o).1]; rfl, (r ω o).2.1, fun x => x.elim (r ω o).2.2.1 fun x => ?_, ?_⟩).trans
        (by gcongr))
      · split_ifs with o
        exacts [by simp [bLeaf, play, ex_old (g ω o), scall, put, g ω o], le_rfl]
      · have o' := o
        rw [Ok, full, List.map_append] at o'
        exact List.disjoint_of_nodup_append o' (nh (r ω o) x) m
      · simpa [scall, put, g ω o] using (r ω o).2.2.2
    · unfold Salted at w; rw [if_neg fun x => m (hl x)] at w
      refine new (fun _ => c) k (fun v ω => S.scall (s ω) c v) (fun v => (c, v) :: Pd) (fun _ => hf) (ix c) w.1 r
        (fun _ _ => List.perm_middle) (fun _ => List.perm_middle) (fun _ _ => rfl) (fun _ _ => rfl) fun v r' =>
        ih v (b := S.pcall b c v) (s := fun ω => S.scall (s ω) c v) ⟨List.nodup_cons.2 ⟨m, I.pd⟩, I.nd, I.el, I.fx⟩
          (w.2 v) (t v) (List.cons_subset_cons _ hl) fun ω o => ?_
      obtain ⟨a, x, -, y⟩ := r' ω o
      exact ⟨by rw [← a.1]; rfl, a.2.1, fun z => z.elim a.2.2.1 fun z => x (by
        rw [full, List.map_append]; exact List.mem_append_left _ (nh a z)), y⟩
  | hide f k ih =>
    by_cases h : b.n < N
    swap
    · exact fin I r fun _ _ e => by subst e; simp only [play, h, dite_false]
    refine new (fun ω => f (ω ⟨_, h⟩)) k (fun v ω => shide (s ω) ⟨_, h⟩ (f (ω ⟨_, h⟩)) v) (fun _ => Pd)
      (fun v => (⟨_, h⟩, f, v) :: hf) (τ b.n) w.2.2.1 r (fun _ _ => .rfl) (fun _ => .rfl)
      (fun ω e => by subst e; simp only [play, h, dite_true]) (fun _ _ => rfl) fun v r' =>
      ih v (b := { b with n := b.n + 1 }) (s := fun ω => shide (s ω) ⟨_, h⟩ (f (ω ⟨_, h⟩)) v)
        ⟨I.pd, List.nodup_cons.2 ⟨fun x => ?_, I.nd⟩, fun e x => ?_, fun i => ?_⟩ (w.2.2.2 v) (t.2 v) hl fun ω o => ?_
    · obtain ⟨e, x, y⟩ := List.mem_map.1 x
      have := (I.el e x).1; rw [y] at this; exact lt_irrefl _ this
    · rcases List.mem_cons.1 x with rfl | x
      exacts [⟨Nat.lt_succ_self _, w.2.1, t.1⟩, (I.el e x).imp_left Nat.lt_succ_of_lt]
    · rw [I.fx, List.map_cons, List.mem_cons, ← or_assoc, Fin.ext_iff]
      exact or_congr_left (by simp only; omega)
    · obtain ⟨a, -, x, y⟩ := r' ω o
      exact ⟨by simp only [shide, a.1], by simp only [shide, a.2.1, List.map_cons], fun z => z.elim a.2.2.1 (· x), y⟩
  | shw i k ih =>
    by_cases h : b.lo ≤ i ∧ i < b.n
    swap
    · exact fin I r fun _ _ e => by subst e; simp only [play, h, ite_false]
    have pl : ∀ ω (s : St T N), s.pb = b → S.bLeaf ω (.shw i k) s = S.bLeaf ω (k (ω i)) (sshw s i) := fun ω s e => by
      subst e; simp only [bLeaf, play, h, and_self, ite_true]; rfl
    have fl : ∀ {Pd ω s}, Rel b Pd hf ω s → (sshw s i).hs = (hf.filter (·.1 ≠ i)).map fun e => (e.1, e.2.1 (ω e.1)) :=
      fun a => by simp only [sshw, a.2.1, List.filter_map]; rfl
    cases g : get Fx i with
    | some y =>
      have e : hf.filter (·.1 ≠ i) = hf := List.filter_eq_self.2 fun e m => decide_eq_true fun x => by
        rw [(I.fx i).2 (.inr (x ▸ List.mem_map_of_mem m))] at g; cases g
      refine (avg_mono fun ω => ?_).trans (ih y (s := fun ω => sshw (s ω) i) I (w y) (t y) hl fun ω o =>
        ⟨(r ω o).1, e ▸ fl (r ω o), (r ω o).2.2⟩)
      split_ifs with o
      exacts [by rw [pl _ _ (r ω o).1]; simp [ov, g], le_rfl]
    | none =>
      obtain ⟨e, m, rfl⟩ := List.mem_map.1 (((I.fx i).1 g).resolve_left (by omega))
      refine peel η0 I m (g := fun ω => if Ok Pd hf ω then S.bLeaf ω (.shw e.1 k) (s ω) else 1) (fun _ => bLeaf_one)
        (by positivity) fun y J => ?_
      have u : ∀ ω, ov ((e.1, y) :: Fx) ω = ov Fx (ov ((e.1, y) :: Fx) ω) := fun ω => funext fun j => by
        by_cases x : e.1 = j
        · subst x; simp [ov, g]
        · cases z : get Fx j <;> simp [ov, get, x, z]
      have y' : ∀ ω, ov ((e.1, y) :: Fx) ω e.1 = y := fun ω => by simp [ov, get]
      have p := fun ω => full_peel (Pd := Pd) I.nd m (y' ω)
      have r' : ∀ ω, Ok Pd hf (ov ((e.1, y) :: Fx) ω) →
          Rel b Pd hf (ov ((e.1, y) :: Fx) ω) (s (ov ((e.1, y) :: Fx) ω)) := fun ω => by rw [u ω]; exact r _
      refine (avg_mono fun ω => ?_).trans (ih y (s := fun ω => sshw (s ω) e.1) J (w y) (t y)
        (List.subset_cons_of_subset _ hl) fun ω o => ?_)
      · rw [ok_peel I.nd m (y' ω)]
        split_ifs with o
        exacts [by rw [pl _ _ (r' ω o).1, y'], le_rfl]
      · have a := r' ω (((p ω).map _).nodup_iff.1 o)
        exact ⟨a.1, fl a, a.2.2.1, a.2.2.2.trans (p ω).symm⟩
/-- **Hidden leaves.** With at most A salts for each index, the hidden-leaf event has chance at most A (set-up + q) η. -/
theorem bLeaf_le (η0 : 0 ≤ η) (hA : ∀ x, (univ.filter fun i : Fin N => τ i = x).card ≤ A) {G : SG T Sl N} {D0 : L T}
    {q} (d : (D0.map (·.1)).Nodup) (w : S.Salted η G (D0.map (·.1)) q) (t : G.Tagged ix τ 0) :
    avg (fun ω => S.bLeaf ω G (st0 D0)) ≤ A * (D0.length + q) * η := by
  have o : ∀ ω : Fin N → Sl, Ok D0 [] ω := fun _ => d
  have := bLeaf_ind (Fx := []) (hf := []) (b := (st0 D0 : St T N).pb) (s := fun _ => st0 D0) η0 hA G
    ⟨d, .nil, by simp, by simp [get, st0]⟩ w t (fun _ => id) fun _ _ => ⟨rfl, rfl, id, .rfl⟩
  simp only [o, ite_true, ov_nil] at this
  have h : ∀ tg : List X, Wt τ ([] : Log (Fin N) Sl) tg ≤ tg.length * A := fun tg => by
    induction tg with
    | nil => simp [Wt]
    | cons x tg ih => have := Wt_new (Fx := ([] : Log (Fin N) Sl)) hA (.refl (x :: tg)); simp; linarith
  have := mul_le_mul_of_nonneg_left (h (tags ix τ D0 ([] : Hf T Sl N))) η0
  simp only [tags, List.map_nil, List.nil_append, List.length_map] at *
  linarith
end Sys
end LazyTwins
