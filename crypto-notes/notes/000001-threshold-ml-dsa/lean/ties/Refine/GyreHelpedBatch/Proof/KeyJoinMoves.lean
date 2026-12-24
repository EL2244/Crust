import Refine.GyreHelpedBatch.Proof.KeyJoinAgree
import Refine.GyreHelpedBatch.Proof.KeygenRead
/-! # The replies outside the batches as moves of the model -/
noncomputable section
namespace Refine.GyreHelpedBatch.KeyJoin
open Rust Classical Finset Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)
open gyre_helped.wire (Abort)
set_option maxRecDepth 100000

section Moves
variable {p : Setup} {α : Type} {mk : Marks p 1} {j : Fin p.M} {P : Plan 1 Fq α}
theorem steps_trans {s s' s'' out out'} (h : PlanSteps mk j P s out s') (h' : PlanSteps mk j P s' out' s'') : PlanSteps mk j P s (out ++ out') s'' := by
  induction h with
  | none => exact h'
  | more mv h1 _ ih => rw [List.append_assoc]; exact .more mv h1 (ih h')
theorem step_one {x said s' out c} (mv : Move p lock) (n : P.run x.view = c)
    (h : stepPlan (Q := Empty) (R := fun _ => Unit) mk j 0 (fun _ _ _ => []) c mv x said = pure (out, s')) : PlanSteps mk j P (x, said) out s' := by
  have := PlanSteps.more (mk := mk) (j := j) (P := P) (s := (x, said)) mv (by rw [n, h]; exact fun h => h rfl) (.none s')
  rwa [List.append_nil] at this
end Moves

variable {O : Oracles} {w : Member} {j : Fin w.c.M} {Ch Cs runs procs groups len}
  {echo : List (Input 1) → Said (w.c.setup Ch Cs runs procs groups len)} {mark : List (Input 1) → List Fq → Said (w.c.setup Ch Cs runs procs groups len)}
  {coin} {y y' : Party w.c} {x : Proc (w.c.setup Ch Cs runs procs groups len) 1} {said : Log (w.c.setup Ch Cs runs procs groups len)} {b r : Bytes}
theorem rest_eq (s : Still y y') : y'.rest O w j 0 = y.rest O w j 0 := by
  unfold Party.rest Party.forms Party.stream
  rw [drawn_eq s.runKey s.one, s.runKey, s.got]
theorem at_view {N} (hv : x.view = y.view) (n : y.node O w j = N) : (y.rest O w j 0).run x.view = N := by rw [hv]; exact n
theorem macs_length (s d body) : (y.macs O w s d body).length = 32 * w.c.M := by
  unfold Party.macs
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => 32) fun a _ => by split_ifs; exacts [List.length_replicate, List.length_ofFn]]
  simp [mul_comm]
theorem steps_hear (hv : x.view = y.view) (hl : x.halted = false) (e : y.hear O w j b = .ok y')
    (h1 : ∀ k, y.node O w j = .echo k → ∀ a ∉ Ch, (a, echo x.view) ∈ said) (h2 : ∀ v k L τ, y.node O w j = .sealed v k →
      readDelivery (fun _ => v.length) b = some (L, τ) → ∀ a ∉ Ch, (a, mark x.view (L a)) ∈ said) :
    ∃ x', x'.view = y'.view ∧ x'.halted = false ∧
      PlanSteps { echo := echo, sealOf := some mark, coin := coin } j (y.rest O w j 0) (x, said) [] (x', said) := by
  have ne : ¬ x.halted = true := by simp [hl]
  rcases hears e with ⟨v, k, L, n, rd, own, fit, rfl⟩ | ⟨k, d, n, rfl⟩ | ⟨v, k, L, τ, n, rd, own, fit, rfl⟩
  · have ho : Opens (p := w.c.setup Ch Cs runs procs groups len) j v L := ⟨readLists_length rd, own, fit⟩
    exact ⟨{ x with view := x.view ++ [.listed (polysOf w.c.M v.length L)] }, congrArg (· ++ _) hv, hl,
      step_one (.lists (.inr 0) L) (at_view hv n) (by refine (if_neg ne).trans ?_; dsimp only; rw [if_pos ho])⟩
  · exact ⟨{ x with view := x.view ++ [.echoed] }, congrArg (· ++ _) hv, hl,
      step_one (.pass (.inr 0)) (at_view hv n) (by refine (if_neg ne).trans ?_; dsimp only; rw [if_pos (h1 k n)])⟩
  · have z : (v.map (·.1)).zip (v.map (·.2)) = v := by rw [List.zip_map']; exact List.map_id _
    have ho : Opens (p := w.c.setup Ch Cs runs procs groups len) j ((v.map (·.1)).zip (v.map (·.2))) L := by
      rw [z]; exact ⟨fun a => by
        obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 rd
        exact (congrArg (fun u => (u.1 a).length) e).symm.trans (z.2 a).1, own, fit⟩
    exact ⟨{ x with view := x.view ++ [.sealed (polysOf w.c.M v.length L)] },
      by unfold sealedAs; dsimp only; split_ifs <;> exact congrArg (· ++ _) hv, hl,
      step_one (.sealed (.inr 0) L) (at_view hv n) (by refine (if_neg ne).trans ?_; dsimp only; rw [if_pos ⟨ho, h2 v k L τ n rd⟩])⟩
theorem steps_toss (hv : x.view = y.view) (hl : x.halted = false) : ∃ x', x'.view = (y.toss O w j).view ∧ x'.halted = false ∧
    PlanSteps { echo := echo, sealOf := some mark, coin := coin } j (y.rest O w j 0) (x, said) [] (x', said) := by
  rcases tosses (O := O) (j := j) y with ⟨t, k, c, n, e⟩ | e <;> rw [e]
  · refine ⟨{ x with view := x.view ++ [.coin c] }, congrArg (· ++ _) hv, hl, .more (out := []) (.toss (.inr 0)) ?_ (.none _)⟩
    rw [at_view hv n]
    unfold stepPlan
    dsimp only
    rw [if_neg (by simp [hl])]
    exact fun h => h c rfl
  · exact ⟨x, hv, hl, .none _⟩
theorem steps_speak (hv : x.view = y.view) (hl : x.halted = false) (hp : y.phase = .middle) (e : y.speak O w j = .ok (r, y')) :
    y'.view = y.view ∧ y'.rest O w j 0 = y.rest O w j 0 ∧ ∃ out, (if y'.phase = .middle then Bears w.c.M r out else out = []) ∧
      PlanSteps { echo := echo, sealOf := some mark, coin := coin } j (y.rest O w j 0) (x, said) out (x, match y'.node O w j with
        | .echo _ => (j, echo x.view) :: said
        | .sealed v _ => (j, mark x.view (v.map (·.1))) :: said
        | _ => said) := by
  have ne : ¬ x.halted = true := by simp [hl]
  rcases speaks e with ⟨v, k, n, rfl, rfl⟩ | ⟨k, n, rfl, rfl⟩ | ⟨v, k, n, -, rfl, rfl⟩ | ⟨a, c, k, n, rfl⟩ <;> refine ⟨rfl, rfl, ?_⟩
  · rw [n]; exact ⟨_, by rw [if_pos hp]; exact .inl ⟨_, rfl, rfl⟩, step_one (.send (.inr 0)) (at_view hv n) (if_neg ne)⟩
  · rw [n]; exact ⟨_, by rw [if_pos hp]; exact .inr ⟨_, _, .inr ⟨rfl, rfl⟩, macs_length .., rfl⟩, step_one (.echo (.inr 0)) (at_view hv n) (if_neg ne)⟩
  · rw [n]; exact ⟨_, by rw [if_pos hp]; exact .inr ⟨_, _, .inl rfl, macs_length .., rfl⟩, step_one (.send (.inr 0)) (at_view hv n) (if_neg ne)⟩
  · have e (u) : Party.node O w { y with phase := .products, two := u } j = .deal a c k := n
    rw [e]; exact ⟨[], by rw [if_neg (by simp)], .none _⟩
theorem movesBetween_holds : MovesBetween := by
  intro O K w j Ch Cs runs procs groups len hj p echo mark coin y x said b r y' hv hl e hp hs
  have t := turn (O := O) hj K y b
  rw [e] at t
  cases t with
  | drawn _ _ _ _ _ _ s =>
    obtain ⟨a, c, out, d, f⟩ := steps_speak (echo := echo) (mark := mark) (coin := coin) (said := said) (x := x) (by exact hv) hl rfl s
    rw [← c] at f
    exact ⟨x, out, hv.trans a.symm, hl, d, f⟩
  | middle _ y₁ _ hm h s =>
    obtain ⟨x₁, v₁, l₁, m₁⟩ := steps_hear (coin := coin) hv hl h (hs hm).1 (hs hm).2
    obtain ⟨x₂, v₂, l₂, m₂⟩ := steps_toss (O := O) (j := j) (echo := echo) (mark := mark) (coin := coin) (said := said) v₁ l₁
    have s1 := hear_still h
    have s2 := (toss_still (O := O) (j := j) y₁).1
    obtain ⟨a, c, out, d, f⟩ := steps_speak (echo := echo) (mark := mark) (coin := coin) (said := said) v₂ l₂ (s2.1.trans (s1.1.trans hm)) s
    rw [← rest_eq s1] at m₁
    rw [← rest_eq s2] at m₁ m₂
    have all := steps_trans m₁ (steps_trans m₂ f)
    rw [← c] at all
    exact ⟨x₂, out, v₂.trans a.symm, l₂, d, all⟩
  | early _ _ _ _ _ h => rcases h with h | h | h <;> simp [h] at hp
  | deals _ _ h | one _ h | two _ h | finish h | ends h => simp [h] at hp

theorem formSent_congr {M : ℕ} (l n : ℕ) (S self v v') (st st' : Fin M → ℕ → Fq) (hv : ∀ c < n, v c = v' c)
    (h : ∀ b, ∀ x ∈ Deal.formPlaces [l] n, st b x = st' b x) (b) : Deal.formSent [l] S self n v st b = Deal.formSent [l] S self n v' st' b := by
  have poly (c) (hc : c < n) (f) (hf : f ∈ Deal.forms [l]) : Deal.formPoly S v st c f = Deal.formPoly S v' st' c f := by
    have e (b) : st b (Deal.place f.use c) = st' b (Deal.place f.use c) :=
      h b _ (mem_union_left _ (mem_image.2 ⟨(c, f), mem_product.2 ⟨mem_range.2 hc, List.mem_toFinset.2 hf⟩, rfl⟩))
    cases f <;> simp only [Deal.Form.use] at e <;> simp only [Deal.formPoly, Deal.sharePoly, Deal.levelPoly, hv c hc, e]
  unfold Deal.formSent
  refine if_congr Iff.rfl rfl ?_
  rw [List.flatMap_congr fun c hc => List.map_congr_left fun f hf => by rw [poly c (List.mem_range.1 hc) f hf]]
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  rw [List.getElem_mapIdx, List.getElem_mapIdx, h b _ (mem_union_right _ (mem_image_of_mem _ (mem_range.2 ?_)))]
  simpa [List.length_flatMap, Deal.forms] using h1
theorem sendsForms_holds : SendsForms := by
  intro O w Ch Cs runs procs groups len p ω x y hr hv hs
  have bd := w.bounds
  have same (b : Fin w.c.M) : formsSent slots ω x b = y.sent O w w.me (w.values O) b := by
    have e : formSeedsOf x.party = w.c.seeds w.me ∧ x.party.helper = w.c.helper w.me ∧ dealtCount slots x.party = w.c.count w.me := by
      revert hr
      rcases x.party with a | i <;> intro hr <;> rw [← hr]
      · refine ⟨by rw [Committee.seeds, if_pos a.2]; rfl, ((helper_iff ..).2 rfl).symm, ?_⟩
        have := a.2
        unfold Committee.count Committee.IsHolder dealtCount
        rw [if_pos a.2]
        cases h : w.c.shared <;> simp [p, h] <;> omega
      · refine ⟨by rw [Committee.seeds, if_neg (by omega), Nat.add_sub_cancel_left]; rfl, by rw [Committee.helper, dif_neg (by omega)]; rfl, ?_⟩
        rw [Committee.count, if_pos (.inr (by omega)), if_neg (by omega)]; rfl
    unfold formsSent Party.sent
    rw [← e.1, ← e.2.1, ← e.2.2]
    exact formSent_congr _ _ _ _ _ _ _ _ hv hs b
  unfold Party.deal
  congr 1
  rw [funext same, ← List.flatMap_map (fun p => ((w.c.helper p).map (y.sent O w w.me (w.values O))).getD []) wire]
  congr 1
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_append, Committee.helper]
  simp only [List.length_map, List.length_finRange]
  split_ifs <;> simp

/-- The weights at one value, as a linear map. -/
def weighAt (N v : ℕ) : (ℕ → Fq) →ₗ[Fq] Fq where
  toFun f := weigh N f v
  map_add' f g := by
    unfold weigh Key.flat Key.sigmaOf
    split_ifs <;> simp [sum_add_distrib, mul_add]
  map_smul' c f := by
    unfold weigh Key.flat Key.sigmaOf
    split_ifs <;> simp [mul_sum, mul_left_comm]
theorem weigh_sub (N v : ℕ) (f g : ℕ → Fq) : weigh N (fun n => f n - g n) v = weigh N f v - weigh N g v := map_sub (weighAt N v) f g
theorem weigh_add (N v : ℕ) (f g : ℕ → Fq) : weigh N (fun n => f n + g n) v = weigh N f v + weigh N g v := map_add (weighAt N v) f g
theorem weigh_congr {N : ℕ} {f g : ℕ → Fq} (h : ∀ n < 5 * 256 + N * 256 * 11, f n = g n) (v : ℕ) : weigh N f v = weigh N g v := by
  unfold weigh
  split_ifs with c
  · exact h v (by omega)
  · congr 2
    funext i p d
    have := i.2
    have := p.2
    have := d.2
    exact h _ (by nlinarith)
theorem weigh_through {N : ℕ} {ι : Type} [Fintype ι] (E : (ι → Fq) →ₗ[Fq] Fq) (g : ι → ℕ → Fq) (v : ℕ) :
    weigh N (fun n => E (g · n)) v = E fun i => weigh N (g i) v := by
  have e : (fun n => E (g · n)) = ∑ i, E (fun k => if i = k then 1 else 0) • g i := funext fun n => by
    rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm ..
  rw [e, LinearMap.pi_apply_eq_sum_univ E]
  refine (map_sum (weighAt N v) _ _).trans (sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  exact mul_comm ..
theorem weigh_mask {N : ℕ} (S : Finset (Fin N)) (st st' : Fin N → ℕ → Fq) (v : ℕ) (t : Fq)
    (h : ∀ i, st' i (Deal.place .mask v) = weigh N (fun n => st i (Deal.place .mask n)) v) :
    (Deal.maskPoly S st' v).eval t = weigh N (fun n => (Deal.maskPoly S st n).eval t) v := by
  have := weigh_through (N := N) (leval t ∘ₗ Lagrange.interpolate S helperPt) (fun i n => st i (Deal.place .mask n)) v
  rw [Deal.maskPoly, funext h]
  exact this.symm
theorem weighList_map {N n : ℕ} (hn : n = 5 * 256 + N * 256 * 11) (f : ℕ → Fq) : weighList N ((List.range n).map f) = (List.range n).map (weigh N f) := by
  unfold weighList
  rw [List.length_map, List.length_range]
  exact List.map_congr_left fun v _ => weigh_congr (fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simpa [hn] using hk), List.getElem_map, List.getElem_range]) v
/-- The result of the plan is the image of what the helper keeps. -/
theorem held_weigh {O K raw} {w : Member} {l} {j : Fin w.c.M} {o} (hj : j.val = w.me) (hp : (w.after O K raw l).phase = .final)
    (h : (w.after O K raw l).Planned O w j o) : heldValues o = weigh w.c.N (w.after O K raw l).kept := by
  obtain ⟨o', e, -, -, -, sh⟩ := is_plan O K raw w l j hj (.inl hp)
  obtain rfl : o' = o := Plan.pass.inj (Plan.echo.inj (e.symm.trans h))
  have s := sh ⟨0, by have := w.valid.1; omega⟩
  generalize w.after O K raw l = y at s ⊢
  simp only [HolderKey.share, Party.holderKey] at s
  replace s := Prod.mk.inj s
  funext v
  unfold heldValues weigh
  split_ifs with c
  · exact (congrFun s.1 ⟨v, c⟩).symm
  · refine congrArg (Key.flat · (v - 5 * 256)) (funext fun a => funext fun k => ?_)
    have := (congrFun (congrFun s.2 a) k).symm.trans (share_eq y.kept _ (fun _ _ _ => rfl) a k)
    rw [slots_elt, slots_elt] at this
    exact coordinates.symm.injective this
theorem sendsLast_holds : SendsLast := by
  intro O K raw w l Ch Cs runs procs groups len p ω x j o y hj hx sh hp ho hs
  refine ⟨y.macs O w 2 (ofFn y.kid) (keyImage y.rho y.t), fun i => y.mac O w w.me (w.c.M + i) 3 (ofFn y.kid) (y.handBody w _ _), _, _, macs_length .., fun _ => List.length_ofFn,
    ?_, by unfold Party.last; rw [sh]; rfl⟩
  unfold Proc.toHolders
  rw [hx, held_weigh hj hp ho]
  dsimp only
  rw [hj]
  refine congrArg₂ List.cons ?_ (List.map_congr_left fun i _ => ?_)
  · rw [weighList_map (n := w.c.handed) rfl]
    refine List.map_congr_left fun v hv => ?_
    unfold Deal.masked
    rw [weigh_sub, weigh_mask _ _ _ v 0 fun i => hs i .mask (by simp) v (List.mem_range.1 hv)]
  · unfold Deal.maskSent
    split_ifs
    · rfl
    · rw [weighList_map (n := w.c.handed) rfl]
      refine List.map_congr_left fun v hv => ?_
      rw [weigh_add, weigh_mask _ _ _ v _ fun i => hs i .mask (by simp) v (List.mem_range.1 hv), hs i .maskPad (by simp) v (List.mem_range.1 hv)]
theorem weightsApart_holds : WeightsApart := fun N x x' h => by
  funext i a c
  let f (σ : Fin 256 → Fq) (k : Fin 256) : Fq := ∑ a : Fin 256, Fips204.Ntt.root a ^ (k : ℕ) • σ a
  have pair (σ : Fin 256 → Fq) (c : Fin 256 → Fq) : ∑ k, c k • f σ k = ∑ b, Fips204.Ntt.ntt c b • σ b := by
    simp only [f, Fips204.Ntt.ntt, smul_sum, sum_smul, mul_smul]
    exact sum_comm
  have e : f (fun p => x i p c) = f (fun p => x' i p c) := funext fun k => congrFun (congrFun (congrFun h i) k) c
  have := pair (fun p => x i p c) (Fips204.Ntt.intt (Pi.single a 1))
  rw [e, pair, Fips204.Ntt.ntt_intt] at this
  simpa [Pi.single_apply] using this.symm
end Refine.GyreHelpedBatch.KeyJoin
