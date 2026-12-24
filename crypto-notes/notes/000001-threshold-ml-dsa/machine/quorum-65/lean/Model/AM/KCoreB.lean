import Model.AM.KCoreA
set_option linter.unusedSectionVars false
namespace E2E.AD.MK
open Lean.Grind MM MM.Pg Fields Classical E2E.PE
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

variable {R : Par} {i : Id} (h : R.Ok) (h' : (R.addC i).Ok) [Plain R] (hk : R.kind ≠ .reshare) {t : RunSt} {c0 : List Common}

structure FormL (R : Par) (T : (Val → FP) → FP) : Prop where
  loc : LocP R.f (R.f + R.f) T
  reads : ∀ s s', (∀ v, InP R v → s v = s' v) → T s = T s'
include h in
theorem forms_l (s : Struct R t c0) {r : Nat} (hr : r ≤ R.k + 6) :
    (forms R (c0.take r)).length ≤ 2 ^ 22 ∧ ∀ T ∈ forms R (c0.take r), FormL R T := by
  have g := prg h s
  have len : (c0.take r).length = r := by rw [List.length_take, s.len]; omega
  have s2 : R.M2 = 329 := by unfold Par.M2; rfl
  have fl : ∀ (L : List Nat) (G : Nat → Nat → (Val → FP) → FP), (L.flatMap fun e => tab 12 (G e)).length = 12 * L.length := fun L G => by
    induction L with
    | nil => rfl
    | cons e L ih => rw [List.flatMap_cons, List.length_append, ih]; simp [tab]; omega
  unfold forms; rw [len]
  split
  · exact ⟨Nat.zero_le _, nofun⟩
  split
  · rw [round_take h]
    have hl : r - 1 < (R.rounds c0).length := by
      have := congrArg List.length g.lens; rw [List.length_map] at this; have := k_plain R; omega
    have em : (R.rounds c0).getD (r - 1) [] ∈ R.rounds c0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem _
    refine ⟨?_, fun T hT => ?_⟩
    · rw [List.length_map]
      exact lens_bound _ (g.lens ▸ List.mem_map_of_mem em)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hT
      have ef : e ∈ (R.rounds c0).flatten := List.mem_flatten.2 ⟨_, em, he⟩
      have ev : ∀ s : Val → FP, (mapR (R.plc (c0.take r)) e.rel).eval s = e.rel.eval fun p => s (R.plc c0 p) := fun s => by
        rw [mapR_eval]
        by_cases r2 : 2 ≤ r
        · rw [plc_take r2]
        · exact Rel.eval_congr _ fun p hp => by rw [g.first e (by rwa [show r - 1 = 0 by omega] at he) p hp]
      exact ⟨Rel.locP _ _, fun s s' z => by rw [ev, ev]; exact Rel.eval_congr _ fun p hp => z _ (g.low (g.reads e ef p hp)).in⟩
  split
  · rw [take_take_k (by omega), coinAt_take (by omega)]
    refine ⟨by rw [fl]; simp only [Par.pts1, tab, List.length_append, List.length_map, List.length_range]; omega, fun T hT => ?_⟩
    obtain ⟨e, he, hT⟩ := List.mem_flatMap.1 hT
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hT
    have hk : k < XP.dim := dimP ▸ List.mem_range.1 hk
    exact ⟨((chkOf R c0).locP R.f hk).2.1 e, fun s s' z => by rw [(agree_in g z).1.term1]⟩
  split
  · rw [take_take_k (by omega), coinAt_take (by omega), coinAt_take (by omega)]
    refine ⟨by rw [fl]; simp only [Par.pts2, tab, List.length_cons, List.length_map, List.length_range]; omega, fun T hT => ?_⟩
    obtain ⟨e, he, hT⟩ := List.mem_flatMap.1 hT
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hT
    have hk : k < XP.dim := dimP ▸ List.mem_range.1 hk
    exact ⟨((chkOf R c0).locP R.f hk).2.2.1 e, fun s s' z => by rw [(agree_in g z).1.term2 (layout_ok h)]⟩
  · exact ⟨Nat.zero_le _, nofun⟩

include h h' in
theorem sum_zero' {ω : Om} (g : ∀ v, InP R v → Cons ptP R.f (rcvH R v) fun j => shAtP R ω t j v) (D : Val → FP) (σ : Bool)
    {T : (Val → FP) → FP} (F : FormL R T) : lsum (R.hon R.D) (fun j => R.wt ptP j *
      (T (shAtP R ω t j) - T fun v => shAtP R ω t j v + dm (InP R) D (mu R i σ) v (ptP j))) = 0 := by
  have hP := (lt_P_q (Nat.le_refl 256)).1
  have ex : ∀ v, ∃ p : FP → FP, IsPoly (R.f + 1) p ∧ (InP R v → ∀ j ∈ R.hon R.D, shAtP R ω t j v = p (ptP j)) := fun v => by
    by_cases c : InP R v
    · obtain ⟨p, a, b⟩ := g v c
      exact ⟨p, a, fun _ j hj => b j ((rcvH_facts h hP v).2.2 hj)⟩
    · exact ⟨fun _ => 0, IsPoly.zero _, fun y => absurd y c⟩
  let Q : Val → FP → FP := fun v => choose (ex v)
  let Q' : Val → FP → FP := fun v x => Q v x + dm (InP R) D (mu R i σ) v x
  have q1 : ∀ v, IsPoly (R.f + 1) (Q v) := fun v => (choose_spec (ex v)).1
  have q0' : (fun v => Q' v 0) = fun v => Q v 0 := funext fun v => by
    simp only [Q', dm, mu_zero hP]; split <;> grind
  have := interp_poly (distinct_sub h hP (D_nodup h) (D_sub h)) ((F.loc Q q1).sub (F.loc Q' fun v => (q1 v).add (dm_poly h h' _ _ _ v)))
    (by have := D_len h; omega) 0
  rw [q0'] at this
  unfold Par.hon
  rw [lsum_filter, lsum_congr (g := fun i => lag ptP R.D i 0 * (T (fun v => Q v (ptP i)) - T fun v => Q' v (ptP i)))]
  · exact this.trans (by grind)
  · intro j hj
    by_cases c : R.C j = true
    · have e : (fun v => Q' v (ptP j)) = fun v => Q v (ptP j) := funext fun v => by
        have := dm_cor (i := i) (InP R) D σ v (mem_cOld h (D_sub h hj) c)
        simp only [Q']; grind
      rw [e]; simp only [c, Bool.not_true, Bool.false_eq_true, if_false]; grind
    · have c' : R.C j = false := by simpa using c
      have m : j ∈ R.hon R.D := mem_hon.2 ⟨hj, c'⟩
      simp only [c', Bool.not_false, if_true, Par.wt, hj]
      rw [F.reads _ (fun v => Q v (ptP j)) fun v hv => (choose_spec (ex v)).2 hv j m,
        F.reads (fun v => shAtP R ω t j v + _) (fun v => Q' v (ptP j)) fun v hv => by
          rw [(choose_spec (ex v)).2 hv j m]]

include h in
theorem ent_move' (S : Struct R t c0) {D s s' : Val → FP} {Q u u' : Val → Fq} (T : LSame R c0 D Q) {j : Id}
    {c : FP} {d : Fq} (eo : ∀ n, n < R.nP + 12 → s' (.inr n) = s (.inr n) + D (.inr n) * c)
    (ew : j ∈ R.D → ∀ v, InP R v → s' v = s v + D v * c)
    (qo : ∀ n, n < R.nq + 32 → u' (.inr n) = u (.inr n) + Q (.inr n) * d)
    (qw : j ∈ R.D → ∀ n, n < 32 → u' (.inl n) = u (.inl n) + Q (.inl n) * d)
    {r : Nat} (hr : r ≤ R.k + 6) : entOf R j (c0.take r) s' u' = entOf R j (c0.take r) s u := by
  have g := prg h S
  have len : (c0.take r).length = r := by rw [List.length_take, S.len]; omega
  have L := fun k hk => (chkOf R c0).locP 1 (k := k) hk
  have z : ∀ x y : FP, x + y * c = x + (y - 0) * c := fun x y => by grind
  have ew' : j ∈ R.D → ∀ v, InP R v → s' v = s v + (D v - (fun _ => 0) v) * c := fun a v b => (ew a v b).trans (z _ _)
  have el : j ∈ R.D → ∀ e, e ≤ 2 → coords XP (R.layout.elt e s') = coords XP (R.layout.elt e s) := fun hi e he => by
    rw [(agree_in g (ew' hi)).2 e]
    exact coords_move (G := (chkOf R c0).L.elt e) (fun k hk => (L k hk).1 e) (T.coins e he) c
  unfold entOf; rw [len]
  split
  · rw [gate_eq (by omega), gate_eq (by omega)]
    have e1 : coords XP ((chkOf R c0).co s') = coords XP ((chkOf R c0).co s) := by
      rw [co_in (s' := fun v => s v + (D v - (fun _ => 0) v) * c) fun n hn => (eo n hn).trans (z _ _)]
      exact coords_move (fun k hk => (L k hk).2.2.2.2.2.2.2) T.co c
    have e2 : combQ R c0 u' = combQ R c0 u := by
      have zq : ∀ x y : Fq, x + y * d = x + (y - 0) * d := fun x y => by grind
      have : combQ R c0 u' = combQ R c0 fun v => u v + (Q v - (fun _ => 0) v) * d :=
        comb_congr _ _ _ _ _ (fun k hk => (qo _ (by have : k < 32 := dimQ ▸ hk; omega)).trans (zq _ _))
          fun t ht => (qo _ (by omega)).trans (zq _ _)
      have y := T.comb
      rw [this]; unfold combQ at y ⊢; rw [comb_move, y]; grind
    rw [e1, e2]
    split
    · rename_i hi
      have A := same_in h g (ew' hi)
      rw [A.x, A.y, A.z, A.cw, coords_move (fun k hk => (L k hk).2.2.2.1) T.x c,
        coords_move (fun k hk => (L k hk).2.2.2.2.1) T.y c, coords_move (fun k hk => (L k hk).2.2.2.2.2.1) T.z c,
        coords_move (fun k hk => (L k hk).2.2.2.2.2.2.1) T.cw c]
    · rfl
  split
  · rfl
  rename_i hi
  have hi : j ∈ R.D := byContradiction hi
  rw [el hi 0 (by omega), el hi 1 (by omega), el hi 2 (by omega)]
  have : tab 32 (fun k => u' (.inl k)) = tab 32 fun k => u (.inl k) := List.map_congr_left fun k hk => by
    have hk := List.mem_range.1 hk
    rw [qw hi k hk, T.coinq k]; grind
  rw [this]

end E2E.AD.MK
