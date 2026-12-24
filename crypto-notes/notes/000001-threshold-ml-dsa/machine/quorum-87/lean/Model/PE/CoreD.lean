import Model.PE.CoreC
set_option linter.unusedSectionVars false
namespace E2E.PE
open Lean.Grind MM MM.Pg Fields Classical
attribute [local irreducible] keygen keygenShape Par.rounds Par.log Par.nsm Par.nP Par.nq Par.M2 Par.k

variable {R : Par} (h : R.Ok) [Plain R] (hk : R.kind ≠ .reshare) {t : RunSt} {c0 : List Common}

theorem coords_smul (w : FP) (e : EP) : coords XP (XP.emb w * e) = tab 12 fun k => w * XP.coord e k := by
  unfold coords tab; rw [dimP]
  exact List.map_congr_left fun k hk => XP.coord_smul w e k (dimP ▸ List.mem_range.1 hk)
theorem send_sum (v : View) (i : Id) (tr : List Reply) : (R.sendKB v i tr).sum = if i ∈ R.D then
    ⟨addPad v.s.p (.show (tr.length + 2)) R.D i ((forms R (tr.map (·.com))).map fun T => R.wt ptP i * T (R.shP v i tr)), []⟩
    else .nil := by
  have := k_range (R := R)
  unfold Par.sendKB forms Par.reveal
  simp only [List.length_map]
  by_cases d : i ∈ R.D <;> simp only [d, if_true, if_false, _root_.not_true, not_false_eq_true]
  · by_cases r0 : tr.length = 0
    · simp only [r0, if_true]; rfl
    · by_cases r5 : tr.length = R.k + 5
      · simp only [r5, show ¬ R.k + 5 = 0 by omega, show ¬ R.k + 5 < R.k by omega, show ¬ R.k + 5 = R.k + 1 by omega,
          show ¬ R.k + 5 = R.k + 3 by omega, if_true, if_false]; rfl
      · simp only [r0, r5, if_false]
        by_cases r1 : tr.length < R.k
        · simp only [r1, if_true, List.map_map]; rfl
        · simp only [r1, if_false]
          by_cases a1 : tr.length = R.k + 1
          · simp only [a1, show ¬ R.k + 1 = R.k by omega, if_true, if_false, coords_smul, List.map_flatMap, tab, List.map_map]; rfl
          · by_cases a3 : tr.length = R.k + 3
            · simp only [a3, show ¬ R.k + 3 = R.k by omega, show ¬ R.k + 3 = R.k + 1 by omega, show ¬ R.k + 3 = R.k + 2 by omega,
                if_true, if_false, coords_smul, List.map_flatMap, tab, List.map_map]; rfl
            · simp only [a1, a3, if_false]; repeat' split
              all_goals rfl
  · repeat' split
    all_goals rfl
noncomputable def entOf (R : Par) (i : Id) (cs : List Common) (s : Val → FP) (u : Val → Fq) : Vec :=
  if cs.length = R.k + 5 then R.gate i cs s u else if i ∉ R.D then .nil
  else if cs.length = R.k then ⟨coords XP (R.layout.elt 0 s), tab 32 fun k => u (.inl k)⟩
  else if cs.length = R.k + 2 then ⟨coords XP (R.layout.elt 1 s), []⟩
  else if cs.length = R.k + 4 then ⟨coords XP (R.layout.elt 2 s), []⟩ else .nil
theorem send_ent (v : View) (i : Id) (tr : List Reply) :
    (R.sendKB v i tr).ent = entOf R i (tr.map (·.com)) (R.shP v i tr) (R.shQ v i tr) := by
  have := k_range (R := R)
  unfold Par.sendKB entOf
  simp only [List.length_map]
  repeat' split
  all_goals first | rfl | omega
theorem send_deal (v : View) (i : Id) (tr : List Reply) :
    (R.sendKB v i tr).plain = (if tr.length = 0 then (R.dealMsg v i).plain else fun _ => .nil) ∧
    (R.sendKB v i tr).kept = if tr.length = 0 then (R.dealMsg v i).kept else fun _ => .nil := by
  unfold Par.sendKB
  simp only []
  repeat' split
  all_goals exact ⟨rfl, rfl⟩
theorem addPad_ext {F : Type} [Field F] {st st' : Amt F} {l : Lab} {G : List Id} {i : Id} {β : Type} (L : List β) {g g' : β → F}
    (e : ∀ n x, L[n]? = some x → g' x + padAt st' l G i n = g x + padAt st l G i n) :
    addPad st' l G i (L.map g') = addPad st l G i (L.map g) := by
  unfold addPad
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  have hn : n < L.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  exact e n _ (List.getElem?_eq_getElem hn)

theorem getD_take {cs : List Common} {r n : Nat} (hn : n < r) : (cs.take r).getD n .nil = cs.getD n .nil := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hn]
theorem coinAt_take {r n : Nat} (hn : n < r) : R.coinAt (c0.take r) n = R.coinAt c0 n := by unfold Par.coinAt; rw [getD_take hn]
theorem take_take_k {r : Nat} (hr : R.k ≤ r) : (c0.take r).take R.k = c0.take R.k := by rw [List.take_take, Nat.min_eq_left hr]
structure FormOk (R : Par) (a a' : Val → FP) (T : (Val → FP) → FP) : Prop where
  loc : LocP R.f (R.f + R.f) T
  reads : ∀ s s', (∀ v, InP R v → s v = s' v) → T s = T s'
  same : T a = T a'
include h in
theorem forms_ok (s : Struct R t c0) {a a' : Val → FP} (x : TrueOn R c0 a) (x' : TrueOn R c0 a') (S : (chkOf R c0).Same a a')
    {r : Nat} (hr : r ≤ R.k + 6) : (forms R (c0.take r)).length ≤ 2 ^ 22 ∧ ∀ T ∈ forms R (c0.take r), FormOk R a a' T := by
  have g := prg h s
  have len : (c0.take r).length = r := by rw [List.length_take, s.len]; omega
  have s2 : R.M2 = 338 := by unfold Par.M2; rfl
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
      obtain ⟨j, hj⟩ := List.getElem?_of_mem ef
      exact ⟨Rel.locP _ _, fun s s' z => by rw [ev, ev]; exact Rel.eval_congr _ fun p hp => z _ (g.low (g.reads e ef p hp)).in,
        by rw [ev, ev, x j e hj, x' j e hj]⟩
  split
  · rename_i r1
    rw [take_take_k (by omega), coinAt_take (by omega)]
    refine ⟨by rw [fl]; simp only [Par.pts1, tab, List.length_append, List.length_map, List.length_range]; omega, fun T hT => ?_⟩
    obtain ⟨e, he, hT⟩ := List.mem_flatMap.1 hT
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hT
    have hk : k < XP.dim := dimP ▸ List.mem_range.1 hk
    have he : 0 < e ∧ e < 2 * 972 - 1 := by
      simp only [Par.pts1, tab, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> omega
    exact ⟨((chkOf R c0).locP R.f hk).2.1 e, fun s s' z => by rw [(agree_in g z).1.term1],
      congrArg (XP.coord · k) (S.sum2 e he.1 he.2)⟩
  split
  · rename_i r1
    rw [take_take_k (by omega), coinAt_take (by omega), coinAt_take (by omega)]
    refine ⟨by rw [fl]; simp only [Par.pts2, tab, List.length_cons, List.length_map, List.length_range]; omega, fun T hT => ?_⟩
    obtain ⟨e, he, hT⟩ := List.mem_flatMap.1 hT
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hT
    have hk : k < XP.dim := dimP ▸ List.mem_range.1 hk
    have he : e ≠ 1 ∧ e ≤ 2 * R.M2 := by
      simp only [Par.pts2, tab, List.mem_cons, List.mem_map, List.mem_range] at he
      rcases he with rfl | ⟨j, _, rfl⟩ <;> omega
    exact ⟨((chkOf R c0).locP R.f hk).2.2.1 e, fun s s' z => by rw [(agree_in g z).1.term2 (layout_ok h)],
      congrArg (XP.coord · k) (S.sum4 e he.1 he.2)⟩
  · exact ⟨Nat.zero_le _, nofun⟩

include h in
theorem sum_zero {ω : Om} (g : Good R ω t c0) {a' : Val → FP} (z : ∀ v, ¬ InP R v → a' v = 0) {T : (Val → FP) → FP}
    (F : FormOk R (secP R ω t) a' T) : lsum (R.hon R.D) (fun i => R.wt ptP i *
      (T (shAtP R ω t i) - T fun v => shAtP R ω t i v + dl R (InP R) (secP R ω t) a' v (ptP i))) = 0 := by
  have hP := (lt_P_q (Nat.le_refl 256)).1
  have ex : ∀ v, ∃ p : FP → FP, IsPoly (R.f + 1) p ∧ (InP R v → ∀ j ∈ R.hon R.D, shAtP R ω t j v = p (ptP j)) ∧
      p 0 = secP R ω t v := fun v => by
    by_cases c : InP R v
    · obtain ⟨p, a, b, d⟩ := g.fitP h c
      exact ⟨p, a, fun _ j hj => b j ((rcvH_facts h hP v).2.2 hj), d⟩
    · exact ⟨fun _ => 0, IsPoly.zero _, fun y => absurd y c, (if_neg c).symm⟩
  let Q : Val → FP → FP := fun v => choose (ex v)
  let Q' : Val → FP → FP := fun v x => Q v x + dl R (InP R) (secP R ω t) a' v x
  have q1 : ∀ v, IsPoly (R.f + 1) (Q v) := fun v => (choose_spec (ex v)).1
  have d1 : ∀ v, IsPoly (R.f + 1) (dl R (InP R) (secP R ω t) a' v) := fun v => by
    unfold dl; split
    · exact ((ell_isPoly _ _).smul _).mono (by have := h.S_cor; omega)
    · exact IsPoly.zero _
  have q0 : (fun v => Q v 0) = secP R ω t := funext fun v => (choose_spec (ex v)).2.2
  have q0' : (fun v => Q' v 0) = a' := funext fun v => by
    have := congrFun q0 v
    simp only [Q', dl] at this ⊢; split
    · rw [cOld_ne hP]; grind
    · rename_i c; rw [this, z v c, secP, if_neg c]; grind
  have := interp_poly (distinct_sub h hP (D_nodup h) (D_sub h)) ((F.loc Q q1).sub (F.loc Q' fun v => (q1 v).add (d1 v)))
    (by have := D_len h; omega) 0
  rw [q0, q0', F.same] at this
  unfold Par.hon
  rw [lsum_filter, lsum_congr (g := fun i => lag ptP R.D i 0 * (T (fun v => Q v (ptP i)) - T fun v => Q' v (ptP i)))]
  · exact this.trans (by grind)
  · intro i hi
    by_cases c : R.C i = true
    · have e : (fun v => Q' v (ptP i)) = fun v => Q v (ptP i) := funext fun v => by
        simp only [Q', dl, ell_pt _ (mem_cOld h (D_sub h hi) c)]; split <;> grind
      rw [e]; simp only [c, Bool.not_true, Bool.false_eq_true, if_false]; grind
    · have c' : R.C i = false := by simpa using c
      have m : i ∈ R.hon R.D := mem_hon.2 ⟨hi, c'⟩
      simp only [c', Bool.not_false, if_true, Par.wt, hi]
      rw [F.reads _ (fun v => Q v (ptP i)) fun v hv => (choose_spec (ex v)).2.1 hv i m,
        F.reads (fun v => shAtP R ω t i v + _) (fun v => Q' v (ptP i)) fun v hv => by
          rw [(choose_spec (ex v)).2.1 hv i m]]

end E2E.PE
