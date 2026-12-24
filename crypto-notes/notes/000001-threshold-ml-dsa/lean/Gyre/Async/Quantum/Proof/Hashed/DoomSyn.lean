import Gyre.Async.Quantum.Proof.Hashed.DoomPlan
import Gyre.Async.Quantum.Proof.Hashed.KeepBase
set_option linter.unusedSectionVars false
namespace Gyre.Async.Hashed.Doom.Syn
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Dealing
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {c c' : Ctx K A P} {s : Sid P A} {tag : Stmts P A → ℕ}

theorem countedAt_map {ψ : Header P A → Header P A} (hψ : Function.Injective ψ) (hb : ∀ H, (ψ H).b = H.b) {i b : ℕ}
    {D : Stmts P A} {φ : Stmt P A → Stmt P A} (hφ : ∀ st, (φ st).on i = (st.on i).map fun y => { y with hd := ψ y.hd }) :
    countedAt .none s b (D.map fun z => (z.1, φ z.2)) i = (countedAt .none s b D i).map ψ := by
  have good (st H) : (φ st).goodOn i (ψ H) = st.goodOn i H := by
    simp only [Stmt.goodOn, hφ]
    cases st.on i <;> simp [hψ.eq_iff]
  have done (st H) : (φ st).doneOn i (ψ H) = st.doneOn i H := by
    simp only [Stmt.doneOn, hφ]
    cases st.on i <;> simp [hψ.eq_iff]
  have e1 : ((D.map fun z => (z.1, φ z.2)).filterMap fun z => z.2.on i).map (·.hd) =
      ((D.filterMap fun z => z.2.on i).map (·.hd)).map ψ := by
    simp only [List.filterMap_map, Function.comp_def, hφ, List.map_filterMap, Option.map_map]
  unfold countedAt
  rw [e1, List.find?_map]
  congr 2
  funext H
  simp only [Function.comp_def, hb, Faults.none, Bool.false_or, Bool.false_and, if_false, Bool.false_eq_true, sayers,
    List.any_map, good, done]
theorem countedAt_syn {b i : ℕ} (hi : 1 ≤ i) (D : Stmts P A) :
    countedAt .none s b (synSts c tag s b D) i = (countedAt .none s b D i).map (synHd c s i) := by
  let ψ (y : Header P A) := (countedAt .none s b D i).elim y fun H => Equiv.swap H (synHd c s i H) y
  have e : countedAt .none s b (synSts c tag s b D) i = (countedAt .none s b D i).map ψ := by
    refine countedAt_map (ψ := ψ) (φ := fun st => { st with
      count := tag D
      about := st.about.mapIdx fun n o => o.map fun y =>
        { y with hd := (countedAt .none s b D (n + 1)).elim y.hd fun H => Equiv.swap H (synHd c s (n + 1) H) y.hd } })
      ?_ (fun y => ?_) fun st => ?_
    · unfold ψ
      cases countedAt .none s b D i with
      | none => exact fun _ _ e => e
      | some H => exact (Equiv.swap H _).injective
    · unfold ψ
      cases countedAt .none s b D i with
      | none => rfl
      | some H =>
        simp only [Option.elim, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · rw [h1]; rfl
        · rw [h2]; rfl
        · rfl
    · simp only [Stmt.on, List.getElem?_mapIdx, show i - 1 + 1 = i by omega, ψ]
      cases st.about[i - 1]? with
      | none => rfl
      | some o => cases o <;> rfl
  rw [e]
  unfold ψ
  cases countedAt .none s b D i with
  | none => rfl
  | some H => exact congrArg some (Equiv.swap_apply_left ..)
theorem counted_syn (b : ℕ) (D : Stmts P A) :
    counted .none s b (synSts c tag s b D) = (counted .none s b D).map fun d => (d.1, synHd c s d.1 d.2) := by
  simp only [counted, List.map_filterMap]
  refine List.filterMap_congr fun i hi => ?_
  rw [countedAt_syn (members_bounds hi).1]
  cases countedAt .none s b D i <;> rfl
theorem countedAll_syn (Ds : List (Stmts P A)) : countedAll .none s (synAll c tag s Ds) =
    (countedAll .none s Ds).map (List.map fun d => (d.1, synHd c s d.1 d.2)) :=
  List.ext_getElem (by simp [countedAll, synAll]) fun n _ _ => by simp [countedAll, synAll, counted_syn]
theorem countedAll_get (Ds : List (Stmts P A)) (b : ℕ) :
    (countedAll .none s Ds).getD b [] = counted .none s (b + 1) (Ds.getD b []) := by
  simp only [countedAll, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  cases Ds[b]? with
  | none => simp [counted, countedAt]
  | some D => simp
theorem shapes_take (Ds : List (Stmts P A)) (k : ℕ) : c.shapes .none s (Ds.take k) = (c.shapes .none s Ds).take k :=
  List.ext_getElem (by simp [shapes]) fun n _ _ => by simp [shapes]
theorem lookup_snd {β γ : Type} (g : ℕ → β → γ) (i : ℕ) :
    ∀ D : List (ℕ × β), (D.map fun d => (d.1, g d.1 d.2)).lookup i = (D.lookup i).map (g i)
  | [] => rfl
  | d :: D => by
    simp only [List.map_cons, List.lookup]
    cases e : i == d.1
    · exact lookup_snd g i D
    · rw [beq_iff_eq.1 e]; rfl
theorem wire_map (h1 : c'.circ = c.circ) (h2 : c'.I = c.I) (g : ℕ → Header P A → Header P A) (ys) (Ds : List (List (ℕ × Header P A)))
    (pt : ℕ → Header P A → Val → A) : c'.wire .none s ys (Ds.map (List.map fun d => (d.1, g d.1 d.2))) pt =
      c.wire .none s ys Ds fun i H => pt i (g i H) := by
  have hg : ∀ n, (Ds.map (List.map fun d : ℕ × Header P A => (d.1, g d.1 d.2))).getD n [] =
      (Ds.getD n []).map fun d => (d.1, g d.1 d.2) := fun n => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases Ds[n]? <;> rfl
  have ha : c'.rowVal .none s ys (Ds.map (List.map fun d => (d.1, g d.1 d.2))) pt =
      c.rowVal .none s ys Ds fun i H => pt i (g i H) := by
    funext b r k
    simp only [rowVal, hg, yieldOf, eta, List.length_map, List.map_map, Function.comp_def, h1]
  funext w
  cases w with
  | a b r k => rw [Values.wire_a, Values.wire_a, ha]
  | key k => simp only [wire, hg, lookup_snd, ← List.map_take, List.map_map, Function.comp_def, Option.map_map, h2]
  | pk k ps => simp only [wire, ha, List.length_map, h1]

variable {n : ℕ} {pt : ℕ → ℕ → ℕ → Val → A} {w : ℕ → A} {i : ℕ} {H : Header P A}
theorem root_syn {l} (hl : l ∈ s.members) : rootOf (synHd c s i H) l = c.mkRoot s i H.prev (synHd c s i H).N l
    (.replicate (s.f + 1) 0) (.replicate (c.itemVals s i H.prev (synHd c s i H).N l).length 0) := by
  have hb := members_bounds hl
  simp [rootOf, synHd, Sid.positions, List.getD_eq_getElem?_getD, List.getElem?_append_left, show l - 1 < s.n by omega,
    show 1 + (l - 1) = l by omega]
theorem getD_zero (m k : ℕ) : (List.replicate m (0 : A)).getD k 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl
theorem eval_zero (m f x : ℕ) : c.evalAt f (.replicate m 0) x = 0 := by
  rw [evalAt, interp_congr c.I (v' := fun _ => 0) fun y _ => getD_zero .., interp_zero]
theorem pass_syn (hm : s.f < s.m) (hi : i ∈ s.members) {l} (hl : l ∈ s.members) (hli : l ≠ i) :
    (syn c n pt w).pass s i (synHd c s i H) l (.replicate (s.f + 1) 0)
      (.replicate (c.itemVals s i H.prev (synHd c s i H).N l).length 0) = true := by
  have nd : (s.members.erase i).Nodup := members_nodup.erase i
  have item : (syn c n pt w).itemAt s i H.prev (synHd c s i H).N l
      (.replicate (c.itemVals s i H.prev (synHd c s i H).N l).length 0) = fun _ => 0 := funext fun v => by
    simp only [itemAt, getD_zero, ite_self]
  have tot : (syn c n pt w).totalAt s i (synHd c s i H) l = some (.replicate (s.f + 1) 0) := by
    have e : (synHd c s i H).roots.getD s.n [] = s.members.map fun l => totLeaf s H.b i l (.replicate (s.f + 1) 0) := by
      simp [synHd, Sid.positions]
    unfold totalAt
    split_ifs
    · rfl
    · rw [e, List.getElem?_map, List.getElem?_idxOf hl]
      simp [totLeaf, Header.b, synHd]
  have score (xs : List A) : (syn c n pt w).score s i (synHd c s i H) xs = 0 := by simp [Ctx.score, syn, weighted]
  have shown k (hk : k < 4) : (synHd c s i H).shown.getD k [] = .replicate (s.f + 1) 0 := by
    rcases k with _ | _ | _ | _ | k
    any_goals rfl
    omega
  unfold Ctx.pass Ctx.totalOk Ctx.agree
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, nOk, tot, score, Option.any_some]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, by rw [shown 3 (by omega), List.length_replicate]⟩, ?_, ?_⟩, hli, hl, List.length_replicate, List.length_replicate⟩,
    ⟨memberSet_spec.2 ⟨nd.sublist (List.take_sublist ..), fun j hj => List.mem_of_mem_erase (List.mem_of_mem_take hj)⟩, ?_,
      fun e => ?_⟩⟩, root_syn hl⟩, fun k hk => ?_⟩, by simp [synHd, List.replicate_succ]⟩
  · exact congrArg some ((congrArg _ item).trans (Slices.total_zero ..)).symm
  · rw [root_syn hl]
    simp [mkRoot, Sid.m, Header.b, synHd]
  · rw [shown 3 (by omega), eval_zero, add_zero]
  · show ((s.members.erase i).take s.f).length = s.f
    rw [List.length_take, List.length_erase_of_mem hi]
    exact min_eq_left (by change s.f ≤ s.m - 1; omega)
  · exact members_nodup.not_mem_erase (List.mem_of_mem_take e)
  · rw [shown k (by omega)]
    exact ⟨List.length_replicate, (eval_zero ..).trans (by simp [syn, Form.ev])⟩
theorem head_of_pass (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) {l : ℕ}
    {key item : List A} (hp : c.pass s i H l key item = true) :
    c.boundKey s H l = key ∧ c.itemFrom s i H l (Ctx.headLeaves s H l) = item := by
  obtain ⟨-, -, hkey, hitem, hroot⟩ := pass_spec hp
  have hhl : Ctx.headLeaves s H l = (s.members.take (s.f + 1)).map
      (c.mkLeaf s i H.prev H.N l key item) := by
    have hsz := sized hr
    rw [Ctx.headLeaves, hroot, Ctx.mkRoot, List.map_take,
      List.take_append_of_le_length (by rw [List.length_map]; change s.f + 1 ≤ s.m; omega)]
  have hsz := sized hr
  refine rebuild_of_leaves hr hkey hitem ?_ (fun lf hlf => ?_) ?_ fun lf hlf => ?_
  · rw [hhl, List.map_map]
    exact (List.map_id'' (fun _ => rfl) _).symm ▸ members_nodup.sublist (List.take_sublist _ _)
  · rw [hhl] at hlf
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hlf
    exact List.mem_of_mem_take hh
  · rw [hhl, List.length_map, List.length_take]
    exact min_eq_left (by change s.f + 1 ≤ s.m; omega)
  · rw [hhl] at hlf
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hlf
    exact ⟨rfl, rfl⟩
theorem bound_syn (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members) {l} (hl : l ∈ s.members) (hli : l ≠ i) :
    l ∈ (syn c n pt w).passers s i (synHd c s i H) ∧ ∀ v, (syn c n pt w).boundPt s i (synHd c s i H) l v = pt H.b i l v := by
  have hp := pass_syn (c := c) (n := n) (pt := pt) (w := w) (H := H) (by have := sized hr; omega) hi hl hli
  obtain ⟨hk, hit⟩ := head_of_pass (c := syn c n pt w) hr hm hp
  refine ⟨List.mem_filter.2 ⟨hl, ?_⟩, fun v => ?_⟩
  · unfold Ctx.boundKey at hk
    unfold Ctx.rebuilds
    rw [hk, hit]
    exact hp
  · rw [boundPt, hk, hit]
    simp only [ptFrom, itemAt, getD_zero, ite_self, add_zero]
    rfl
theorem true_syn (hr : c.committeeOk s.committee = true) (hm : s.t ≤ s.m) (hi : i ∈ s.members) (v : Val)
    (hp : IsPoly K s.f fun l => pt H.b i l v) (x : ℕ) : (syn c n pt w).truePt s x i (synHd c s i H) v = pt H.b i x v := by
  have hs := sized hr
  have len : s.m - 1 ≤ ((syn c n pt w).passers s i (synHd c s i H)).length := by
    have := (List.subperm_of_subset (members_nodup.erase i) fun l hl =>
      (bound_syn (n := n) (pt := pt) (w := w) (H := H) hr hm hi (List.mem_of_mem_erase hl)
        (members_nodup.mem_erase_iff.1 hl).1).1).length_le
    rwa [List.length_erase_of_mem hi] at this
  rw [truePt, interp_congr _ (v' := fun l => pt H.b i l v) fun l hl =>
    (bound_syn hr hm hi (passer_spec (List.mem_of_mem_take hl)).1 (passer_spec (List.mem_of_mem_take hl)).2).2 v]
  refine interp_of_isPoly c.I ((passers_nodup _).sublist (List.take_sublist ..))
    (fun l hl => le_N hr (members_bounds (passer_spec (List.mem_of_mem_take hl)).1).2) hp ?_ x
  rw [List.length_take]
  omega
theorem twin_of (O : Opn P A) [Keep.Inj O] {c₀ : Ctx K A P} (hk : Kin c₀ c) {Ds : List (Stmts P A)}
    (hr : c₀.committeeOk s.committee = true) (hm : s.t ≤ s.m) (ht : ∀ X, c.dealTag (O.sts X) = tag X)
    (hp : ∀ b i v, IsPoly K s.f fun l => pt b i l v)
    (ha : ∀ b, ∀ d ∈ counted .none s (b + 1) (Ds.getD b []), ∀ v ∈ c.layout s ((c.shapes .none s (Ds.map O.sts)).take b), ∀ x,
      c.truePt s x d.1 (O.hd d.2) v = pt (b + 1) d.1 x v) :
    Twin c (syn c₀ (tag []) pt w) s (Ds.map O.sts) (synAll c₀ tag s Ds) := by
  have sh (Xs : List (Stmts P A)) : (syn c₀ (tag []) pt w).shapes .none s (synAll c₀ tag s Xs) = c.shapes .none s (Xs.map O.sts) :=
    List.ext_getElem (by simp [shapes, synAll]) fun n _ _ => by
      simp only [shapes, synAll, List.getElem_map, List.getElem_zipIdx, List.getElem_mapIdx, Nat.zero_add, shape, counted_syn,
        Keep.counted_sts, yieldOf, eta, List.length_map, ht, Keep.sts_length]
      congr 1
      · simp only [synSts, List.length_map]
      · generalize Xs[n]'_ = X
        cases X <;> rfl
  have h1 : (syn c₀ (tag []) pt w).circ = c.circ := by rw [hk]; rfl
  have h2 : (syn c₀ (tag []) pt w).I = c.I := by rw [hk]; rfl
  refine ⟨by rw [hk]; rfl, sh Ds, fun k x ms acks vals => ?_⟩
  have e : (synAll c₀ tag s Ds).take k = synAll c₀ tag s (Ds.take k) :=
    List.ext_getElem (by simp [synAll]) fun n _ _ => by simp [synAll]
  simp only [wires, e, ← List.map_take, sh, countedAll_syn, Keep.countedAll_sts]
  rw [wire_map h1 h2 (synHd c₀ s), wire_map (c := c) rfl rfl fun _ => O.hd]
  refine Values.wire_congr fun b d hd v hv => ?_
  rw [countedAll_get] at hd
  have hb : b < k := by
    by_contra hb
    rw [List.getD_eq_default _ _ (by rw [List.length_take]; omega)] at hd
    simp [counted, countedAt] at hd
  have e2 : (Ds.take k).getD b [] = Ds.getD b [] := by simp [List.getD_eq_getElem?_getD, hb]
  rw [e2] at hd
  rw [List.map_take, shapes_take, List.take_take, min_eq_left hb.le] at hv
  obtain ⟨hi, hc⟩ := counted_mem hd
  rw [ha b d hd v hv, true_syn hr hm hi v (hp _ _ _), (countedAt_spec hc).1]
end Gyre.Async.Hashed.Doom.Syn
