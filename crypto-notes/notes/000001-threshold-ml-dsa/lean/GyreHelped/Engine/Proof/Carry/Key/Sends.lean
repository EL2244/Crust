import GyreHelped.Engine.Proof.Carry.Key.Real
/-! # The honest parties of key generation send the same on both tables

Phase by phase of a helper's view in the cell: batch 1 by Hides, the coin's list since its sharings stay, the test of form since
the blind absorbs the keys' change, the sealed lists by the planting's gap, batch 2 by `HidesProducts`, and the last messages to the
holders by the masks (`Ctx.cellSends`). What a helper keeps at its last echo moves by `Z_{C'}` times the gap (`Ctx.last`). -/
noncomputable section
namespace GyreHelped.Engine.KeyLink
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

theorem baseAt_add (sl : Key.Slots L) (A : Mat) (s Δ : Vec 5 Fq) (z : Fq) :
    sl.baseAt A (s + z • Δ) = sl.baseAt A s + z • sl.baseAt A Δ := by
  funext i c
  simp only [Key.Slots.baseAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => by ring)
theorem heldValues_add {N ℓ d : ℕ} {o o' g : Key.Held Fq N ℓ d} {z : Fq} (h1 : o.s1 = o'.s1 + z • g.s1)
    (h2 : o.sigma = o'.sigma + z • g.sigma) (v : ℕ) : heldValues o v = heldValues o' v + z * heldValues g v := by
  unfold heldValues
  split_ifs
  · rw [h1]; rfl
  · rw [h2, Key.flat_add]
    unfold Key.flat
    split_ifs <;> simp
theorem sends_of_node {κ : ℕ} {α : Type} {c : Plan κ Fq α} {W : List (Input κ)} (cv : ℕ → ℕ → Fq)
    (h : ∀ v k, c.run W ≠ .show v k) (h' : ∀ v k, c.run W ≠ .list v k) (h'' : ∀ v k, c.run W ≠ .sealed v k) :
    Hide.sends c cv W = [] := by
  unfold Hide.sends
  split
  · exact absurd ‹_› (h _ _)
  · exact absurd ‹_› (h' _ _)
  · exact absurd ‹_› (h'' _ _)
  · rfl

namespace Ctx
variable {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {π : State p L} {r : Run p} {U₁ : List (Input 1)}
  {pc : List Fq[X]} {δ : Ext Fq} {pf pr pt : List Fq[X]} {e₁ : Key.Tape} {eK : Fin p.N → Fin L.ℓ → Fin sl.d → Fq}
  {k : Gyre.Circuit.KeyDraw} {ω₂ ω₁ : Table p L} (C : Ctx H E sl π r U₁ pc δ pf pr pt e₁ eK k ω₂ ω₁)
include C

theorem stop_both {b : Fin p.M} {W : List (Input 1)} {ω ω' : Table p L} (h : (cellPlan E sl ω π r b).run W = .stop) :
    (cellPlan E sl ω' π r b).run W = .stop := by
  have e := cellPlan_run_skel E sl ω π r b W
  rw [h] at e
  exact Plan.map_eq_stop ((cellPlan_run_skel E sl ω' π r b W).trans e.symm)

/-- Batch 2's inputs on the game's table are the simulator's moved. -/
theorem inputs {b : Fin p.M} (hb : b ∉ p.Ch) (A : Mat) :
    (cellForms sl ω₁ π r b).key = (twoInputs sl π r (U₁ ++ [.echoed]) A ω₂).1 b + zAt p b • eK ∧
    sl.baseAt A (cellOne sl π r (U₁ ++ [.echoed]) ω₁ b).s1 = (twoInputs sl π r (U₁ ++ [.echoed]) A ω₂).2 b +
      zAt p b • sl.baseAt A (oneGap (U₁ ++ [.echoed]) e₁).s1 :=
  ⟨(C.moved.held b hb).1, by
    simp only [twoInputs]
    rw [← baseAt_add, C.one hb]⟩

/-- Away from the sealed lists, an honest helper sends the same on both tables. -/
theorem sends {b : Fin p.M} {y : Proc p 1} {W : List (Input 1)} (hb : b ∉ p.Ch) (hy : π.keyProc (.inl b) r = some y)
    (hW : W <+: y.view) (hn : ¬ ∃ v k, (cellPlan E sl ω₁ π r b).run W = .sealed v k) :
    Hide.sends (cellPlan E sl ω₁ π r b) (cellCover sl ω₁ π r b) W = Hide.sends (cellPlan E sl ω₂ π r b) (cellCover sl ω₂ π r b) W := by
  by_cases hs : (cellPlan E sl ω₁ π r b).run W = .stop
  · simp only [Hide.sends, hs, C.stop_both (ω' := ω₂) hs]
  rcases C.shape.phase E sl hb hy hW with hp | hp
  swap
  · exact absurd (Plan.map_eq_stop ((cellPlan_run_skel E sl ω₁ π r b W).trans hp)) hs
  cases hp with
  | start => rw [sends_of_node, sends_of_node] <;> intro v k <;> simp only [cellPlan, Plan.run, List.foldl_nil, ne_eq,
      reduceCtorEq, not_false_eq_true]
  | dealt => rw [sends_of_node, sends_of_node] <;> intro v k <;> simp only [cellPlan, Key.plan, Plan.run, List.foldl, Plan.after,
      ne_eq, reduceCtorEq, not_false_eq_true]
  | one U hU =>
    have key : ∀ ω, Hide.sends (cellPlan E sl ω π r b) (cellCover sl ω π r b) (.dealt :: .taken :: U) =
        Hide.sends (cellBatch1 sl ω π r b) (fun i => cellCover sl ω π r b (1 + i)) U := fun ω => by
      have hl := not_last_before (cellBatch1_run (sl := sl) C.shape ω b) hU
      refine (sends_prefix (P := [.dealt, .taken]) (cellPlan_run_head E sl ω π r b U) (fun v k h => batch_show_take h) _).trans ?_
      exact sends_bind (Plan.run_bind_of_ne_stop _ _ _ hl.2.1) hl.1 _
    rw [key, key]
    exact (C.sends_one hb (hU.trans (List.prefix_append _ _))).symm
  | coins =>
    obtain ⟨k₁, e₁⟩ := (rest_nil : ∃ k, _ = _).imp fun _ => (cellPlan_rest (E := E) (sl := sl) C.shape ω₁ b []).trans
    obtain ⟨k₂, e₂⟩ := (rest_nil : ∃ k, _ = _).imp fun _ => (cellPlan_rest (E := E) (sl := sl) C.shape ω₂ b []).trans
    simp only [Hide.sends, e₁, e₂]
    rw [C.one hb]
  | toss =>
    have key : ∀ ω, Hide.sends (cellPlan E sl ω π r b) (cellCover sl ω π r b) (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc])) =
        [] := fun ω => by
      unfold Hide.sends
      rw [cellPlan_rest C.shape]
      rcases rest_toss with e | ⟨_, _, e⟩ <;> rw [e]
    rw [key, key]
  | coinEcho =>
    have key : ∀ ω, Hide.sends (cellPlan E sl ω π r b) (cellCover sl ω π r b)
        (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ])) = [] := fun ω => by
      unfold Hide.sends
      rw [cellPlan_rest C.shape]
      rcases rest_coinEcho with e | ⟨_, e⟩ <;> rw [e]
    rw [key, key]
  | form =>
    obtain ⟨-, -, h1, h2⟩ := C.moved.held b hb
    have hs' : (cellPlan E sl ω₂ π r b).run (.dealt :: .taken :: (U₁ ++ [.echoed, .listed pc, .coin δ, .echoed])) ≠ .stop :=
      fun h => hs (C.stop_both h)
    rw [cellPlan_rest C.shape] at hs hs'
    obtain ⟨k₁, e₁⟩ := rest_form hs
    obtain ⟨k₂, e₂⟩ := rest_form hs'
    unfold Hide.sends
    rw [cellPlan_rest C.shape, cellPlan_rest C.shape, e₁, e₂, h1,
      List.flatMap_congr (g := fun l => (List.ofFn ((cellForms sl ω₂ π r b).levelComb l δ)).map (·, l + p.h - 1))
        fun l hl => by rw [h2 l hl]]
  | rho pf' =>
    rw [cellPlan_rest C.shape] at hs hn
    rcases rest_cases hs with ⟨h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩, -⟩ | ⟨_, _, _, -, _, h⟩ | ⟨_, _, _, _, -, _, h⟩
    iterate 5 exact absurd (congrArg List.length h) (by simp only [List.length_cons, List.length_nil]; omega)
    exacts [absurd ⟨_, _, h⟩ hn, absurd ⟨_, _, h⟩ hn]
  | tee pf' pr' =>
    rw [cellPlan_rest C.shape] at hs hn
    rcases rest_cases hs with ⟨h | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩, -⟩ | ⟨_, _, _, -, _, h⟩ | ⟨_, _, _, _, -, _, h⟩
    iterate 5 exact absurd (congrArg List.length h) (by simp only [List.length_cons, List.length_nil]; omega)
    exacts [absurd ⟨_, _, h⟩ hn, absurd ⟨_, _, h⟩ hn]
  | two U hU =>
    have e : twoPre U₁ pc δ pf pr pt ++ U = .dealt :: .taken :: (U₁ ++ .echoed :: .listed pc :: .coin δ :: .echoed :: .listed pf ::
        .sealed pr :: .sealed pt :: U) := by simp [twoPre]
    have hc : TwoBegins p pc pf pr pt := by
      by_contra h
      rw [e, cellPlan_rest C.shape, rest_two, if_neg h] at hs
      exact hs rfl
    have key : ∀ ω, Hide.sends (cellPlan E sl ω π r b) (cellCover sl ω π r b) (twoPre U₁ pc δ pf pr pt ++ U) =
        Hide.sends (batchTwo sl b (cellForms sl ω π r b).key (sl.baseAt (E (Key.rhoOf (Key.atZero 32 pr)))
          (cellOne sl π r (U₁ ++ [.echoed]) ω b).s1) (cellTape sl ω π r b 3) (cellTape sl ω π r b 4))
          (fun i => cellCover sl ω π r b (3 + i)) U := fun ω => by
      have hr := (congrArg (cellPlan E sl ω π r b).run e).trans ((cellPlan_rest C.shape ω b _).trans
        ((rest_two sl E b _ _ _ _ pc δ pf pr pt U).trans (if_pos hc)))
      rw [sends_prefix hr (fun v k h => batch_show_take h), sends_bind_last, C.shape.takesIn_twoPre]
    have h2 := C.moved.sends₂ b hb U hU
    rw [← (C.inputs hb (E (Key.rhoOf (Key.atZero 32 pr)))).1, ← (C.inputs hb (E (Key.rhoOf (Key.atZero 32 pr)))).2] at h2
    simp only [twoInputs] at h2
    rw [key, key, h2]

/-- Read at 0 on the simulator's table, batch 1's results are the drawn ones less the gap. -/
theorem own (f : Key.Out1 Fq → Fq) {v : Fq} (hv : through (p.J (p.h + 1)) 0 (fun b => f (cellOne sl π r (U₁ ++ [.echoed]) ω₁ b)) = v)
    (hf : ∀ b ∉ p.Ch, f (cellOne sl π r (U₁ ++ [.echoed]) ω₁ b) =
      f (cellOne sl π r (U₁ ++ [.echoed]) ω₂ b) + zAt p b • f (oneGap (U₁ ++ [.echoed]) e₁)) :
    through (p.J (p.h + 1)) 0 (fun b => ((batch1Out ω₂ π b r).map f).getD 0) = v - f (oneGap (U₁ ++ [.echoed]) e₁) := by
  rw [← hv, Key.through_zeroOn C.ok fun b hb => hf b (mem_J_honest hb), add_sub_cancel_right]
  exact Key.through_congr _ _ fun b hb => by rw [C.batch1Out_eq ω₂ (mem_J_honest hb)]; rfl

/-- At a sealed list the values differ by the planting's gap. -/
theorem sealed {b : Fin p.M} {y : Proc p 1} {W : List (Input 1)} {v v' : List (Fq × ℕ)} {k₁ k₂} (hb : b ∉ p.Ch)
    (hy : π.keyProc (.inl b) r = some y) (hW : W <+: y.view) (h : (cellPlan E sl ω₁ π r b).run W = .sealed v k₁)
    (h' : (cellPlan E sl ω₂ π r b).run W = .sealed v' k₂) :
    v.map (·.1) = (v'.map (·.1)).zipWith (fun a g => a + zAt p b * g)
      (plantGap ((k.2.2, E k.2.2), image (E k.2.2) k.key) ω₂ π r (sealedIn W)) := by
  have s0 := sealedIn_one C.shape
  have o1 := fun i => C.own (·.s1 i) (C.atZero.1 i) fun b hb => by rw [C.one hb]; rfl
  have o2 := fun i => C.own (·.s2 i) (C.atZero.2.1 i) fun b hb => by rw [C.one hb]; rfl
  have o3 := fun i => C.own (·.rho i) (C.atZero.2.2 i) fun b hb => by rw [C.one hb]; rfl
  have hk := cellPlan_run_skel E sl ω₁ π r b W
  rw [h] at hk
  obtain ⟨-, U, o, pc', δ', pf', ho, hW'⟩ := keySkel_sealed E sl hk.symm
  obtain ⟨y', R, hy', hv⟩ := C.shape.views b hb
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  obtain ⟨o₀, ho₀⟩ := C.shape.pass
  have hU : ∀ {R'}, W = .dealt :: .taken :: (U ++ .echoed :: R') → U = U₁ := fun {R'} e =>
    last_unique (V := U₁ ++ .echoed :: .listed pc :: .coin δ :: R) (by
      rw [e, hv] at hW
      exact (List.prefix_append _ _).trans (by simpa using hW)) (List.prefix_append _ _) (echo_of_pass ho) (echo_of_pass ho₀)
  rcases hW' with ⟨e, -⟩ | ⟨pr', e, -⟩
  · obtain rfl := hU e
    subst e
    rw [cellPlan_rest C.shape] at h h'
    rcases rest_cases (by rw [h]; simp) with ⟨-, n⟩ | ⟨_, _, _, -, _, n⟩ | ⟨_, _, _, _, n, -⟩
    · exact absurd h (n _ _)
    swap
    · simp at n
    rcases rest_cases (by rw [h']; simp) with ⟨-, n'⟩ | ⟨_, _, _, -, _, n'⟩ | ⟨_, _, _, _, n', -⟩
    · exact absurd h' (n' _ _)
    swap
    · simp at n'
    rw [(Plan.sealed.inj (h.symm.trans n)).1, (Plan.sealed.inj (h'.symm.trans n')).1, List.map_map, List.map_map,
      show sealedIn (.dealt :: .taken :: (U ++ [.echoed, .listed pc', .coin δ', .echoed, .listed pf'])) = 0 by
        simpa [sealedIn] using s0, C.one hb]
    simp only [plantGap, if_true, o3, sub_sub_cancel, Function.comp_def, List.map_id']
    exact (Key.plantMoves (zAt p b) _ _ 0 0 0 0 0).1
  · obtain rfl := hU e
    subst e
    have hpc : pc' = pc ∧ δ' = δ := by
      rw [hv] at hW
      have := hW
      simp only [List.cons_prefix_cons, true_and, List.prefix_append_right_inj, Input.listed.injEq, Input.coin.injEq] at this
      exact ⟨this.1, this.2.1⟩
    obtain ⟨rfl, rfl⟩ := hpc
    have hρ := C.rho hb hy hW
    rw [cellPlan_rest C.shape] at h h'
    rcases rest_cases (by rw [h]; simp) with ⟨-, n⟩ | ⟨_, _, _, n, -⟩ | ⟨_, _, _, _, n0, _, n⟩
    · exact absurd h (n _ _)
    · simp at n
    rcases rest_cases (by rw [h']; simp) with ⟨-, n'⟩ | ⟨_, _, _, n', -⟩ | ⟨_, _, _, _, n0', _, n'⟩
    · exact absurd h' (n' _ _)
    · simp at n'
    simp only [List.cons.injEq, Input.sealed.injEq, and_true] at n0 n0'
    rw [← n0.2.2.2.2, hρ] at n
    rw [← n0'.2.2.2.2, hρ] at n'
    rw [(Plan.sealed.inj (h.symm.trans n)).1, (Plan.sealed.inj (h'.symm.trans n')).1, List.map_map, List.map_map,
      show sealedIn (.dealt :: .taken :: (U ++ [.echoed, .listed pc', .coin δ', .echoed, .listed pf', .sealed pr'])) = 1 by
        simpa [sealedIn] using s0, C.one hb]
    simp only [plantGap, if_neg one_ne_zero, o1, o2, Function.comp_def, List.map_id']
    refine (Key.plantMoves (zAt p b) 0 0 (E k.2.2) _ _ _ _).2.trans (congrArg _ (congrArg _ (funext fun i => ?_)))
    rw [show (fun i => modq k.key.1 i - (oneGap (U ++ [.echoed]) e₁).s1 i) = modq k.key.1 - (oneGap (U ++ [.echoed]) e₁).s1 from rfl,
      app_sub]
    simp only [Common.image, Pi.add_apply, Pi.sub_apply]
    ring

/-- What an honest helper keeps at its last echo: on the game's table, the simulator's moved by `Z_{C'}` times the gaps, with the
levels of the forms, the drawn seed and its `t`. -/
theorem last {b : Fin p.M} (hb : b ∉ p.Ch) {o o' : KeyOut p L sl} (h : Kept sl E π r ω₁ b o) (h' : Kept sl E π r ω₂ b o') :
    o.s1 = o'.s1 + zAt p b • (oneGap (U₁ ++ [.echoed]) e₁).s1 ∧
    o.sigma = o'.sigma + zAt p b • sigmaGap sl (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK
      (twoInputs sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) ω₂) ∧
    o.levels = (cellForms sl ω₁ π r b).keyAt ∧ o'.levels = (cellForms sl ω₂ π r b).keyAt ∧
    (o.rho, o.t) = (k.2.2, image (E k.2.2) k.key) := by
  obtain ⟨y, W, hy, hW, e⟩ := h
  obtain ⟨y', W', hy', hW', e'⟩ := h'
  obtain rfl := Option.some.inj (hy'.symm.trans hy)
  have s := cellPlan_run_skel E sl ω₁ π r b W
  have s' := cellPlan_run_skel E sl ω₂ π r b W'
  rw [e] at s
  rw [e'] at s'
  obtain rfl := last_unique hW hW' s.symm s'.symm
  obtain ⟨U, x, rfl, hx, rfl⟩ := last_form C.shape hb hy hW e
  obtain ⟨U', x', hU, hx', rfl⟩ := last_form C.shape hb hy hW e'
  obtain rfl := List.append_cancel_left hU
  obtain ⟨hcap, hxx⟩ := batchTwo_pass sl hx hx'
  have hpre : twoPre U₁ pc δ pf pr pt <+: y'.view := (List.prefix_append _ _).trans hW
  refine ⟨by rw [C.one hb], ?_, rfl, rfl, Prod.ext (C.rho hb hy (pf' := pf) (List.IsPrefix.trans ⟨[.sealed pt], by simp [twoPre]⟩ hpre))
    (C.tee hb hy hpre)⟩
  funext i j c
  simp only [Key.sigmaOf, sigmaGap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have hlt : Key.prodPlace sl.d i s c < p.N * 256 * sl.d := by
    have h1 : i.val * 256 + s.val + 1 ≤ p.N * 256 := by have := i.2; have := s.2; omega
    have := Nat.mul_le_mul_right sl.d h1
    have := c.2
    unfold Key.prodPlace; rw [Nat.succ_mul] at *; omega
  have := hxx i s c
  rw [C.moved.tape₃ hcap b hb _ hlt] at this
  linear_combination sl.weight j s * this
theorem last_values {b : Fin p.M} (hb : b ∉ p.Ch) {o o' : KeyOut p L sl} (h : Kept sl E π r ω₁ b o) (h' : Kept sl E π r ω₂ b o')
    (v : ℕ) : heldValues o v = heldValues o' v + zAt p b * keptGap sl (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) e₁ eK
      (twoInputs sl π r (U₁ ++ [.echoed]) (E (Key.rhoOf (Key.atZero 32 pr))) ω₂) v := by
  unfold keptGap
  exact heldValues_add (g := ⟨_, _, 0, fun _ => 0, 0⟩) (C.last hb h h').1 (C.last hb h h').2.1 v

/-- **The honest parties of key generation send the same on both tables.** -/
theorem cellSends : CellSends E sl ((k.2.2, E k.2.2), image (E k.2.2) k.key) π r ω₁ ω₂ := by
  refine ⟨fun b y W hb hy hW hn => C.sends hb hy hW hn, fun b y W v k₁ v' k₂ hb hy hW h h' => ?_, C.moved.forms,
    fun x j i hx _ hj h1 h5 => C.moved.deals x j i hx hj h1 h5, fun b y W o o' _ hb hy hW h h' x hx hp => ?_⟩
  · refine (C.sealed hb hy hW h h').trans (congrArg _ (congrArg _ (congrArg List.length (congrArg (List.filter · W) ?_))))
    funext i
    cases i <;> rfl
  obtain ⟨m1, m2, -⟩ := C.moved.masks x b hx hp hb
  unfold Proc.toHolders
  rw [hp]
  refine congrArg₂ List.cons ?_ ?_
  · exact List.map_congr_left fun v hv => m1 _ _ (fun v _ => C.last_values hb ⟨y, W, hy, hW, h⟩ ⟨y, W, hy, hW, h'⟩ v) v
      (List.mem_range.1 hv)
  · exact List.map_congr_left fun j _ => m2 j
end Ctx
end GyreHelped.Engine.KeyLink
