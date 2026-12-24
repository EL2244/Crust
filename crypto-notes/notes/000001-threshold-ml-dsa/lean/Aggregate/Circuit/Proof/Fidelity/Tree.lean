import Aggregate.Circuit.Proof.Fidelity.LinkAlg
import Aggregate.Circuit.Proof.Fidelity.TreeRounds
open Aggregate.Iop.Fidelity.Walk

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.Tree

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K}

theorem times_succ (n : ℕ) (ss : List (Step K)) : times (n + 1) ss = ss ++ times n ss := by
  simp [times, List.range_succ_eq_map, List.flatMap_map]

theorem Ag.mono {n n' : ℕ} {p : ℕ → E} {q : Pt R} (h : Ag φ σ n p q) (e : n' ≤ n) : Ag φ σ n' p q :=
  fun k hk => h k (by omega)

theorem ag_pv (n : ℕ) (q : Pt R) : Ag φ σ n (pv φ σ q) q := fun _ _ => rfl

theorem Ag.put {n k : ℕ} {p : ℕ → E} {q : Pt R} (h : Ag φ σ n p q) (v : Lc R) :
    Ag φ σ n (Function.update p k (Walk.val φ σ v)) (Tree.put q k v) := fun i hi => by
  by_cases e : i = k <;> simp [Tree.put, e, h i hi]

theorem Ag.shift {nr np a : ℕ} {p y : ℕ → E} {q z : Pt R} (h : Ag φ σ (nr + np) p q)
    (hy : Ag φ σ a y z) : Ag φ σ (nr + (np + a)) (Trees.shiftIn nr a p y) (shiftIn nr a q z) :=
  fun k hk => by
    simp only [Trees.shiftIn, shiftIn]; split_ifs
    · exact h k (by omega)
    · exact hy _ (by omega)
    · exact h _ (by omega)

theorem t_closed {α} {p : T R α} {Φ} (hp : SpecT X σ p Φ) : SpecT X σ (closed X.O p) Φ := by
  refine monoT (bindT hp fun a => bindT (liftT spec_flush) fun _ => pureT a) ?_
  rintro - m _ _ ⟨a, m₁, h, _, _, ⟨-, rfl⟩, rfl, rfl⟩
  exact h

theorem coords_lt {nr np : ℕ} (h : 3 ≤ nr) : ∀ k ∈ layerCoords nr np, k < nr + np := by
  intro k hk
  simp only [layerCoords, List.mem_append, List.mem_map, List.mem_reverse, List.mem_range,
    List.mem_cons, List.not_mem_nil] at hk
  rcases hk with (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | rfl | rfl | rfl | ⟨⟨⟩⟩ <;> omega

theorem coords_len {nr np : ℕ} (h : 3 ≤ nr) : (layerCoords nr np).length = nr + np := by
  simp [layerCoords]; omega

variable [Fintype E]

theorem leads_over {round : Lc R → Lc R → T R (Lc R × Lc R)} {t ss} (h : RoundOk X φ σ round t ss)
    (N : ℕ) (ks : List ℕ) (hk : ∀ k ∈ ks, k < N) (st : Lc R × Pt R) :
    Leads X σ (along X.O round ks st) (St φ σ N st) (Trees.overCoords t ks) (times ks.length ss)
      (St φ σ N) := by
  induction ks generalizing st with
  | nil =>
    refine monoT (pureT st) ?_
    rintro - m _ _ ⟨rfl, rfl⟩ i hi
    exact ⟨i, runs_ret rfl, hi⟩
  | cons k ks ih =>
    refine monoT (bindT (liftT spec_flush) fun _ => bindT (h (st.2 k) st.1) fun o =>
      ih (fun j hj => hk j (List.mem_cons_of_mem _ hj)) (o.1, put st.2 k o.2)) ?_
    rintro - m r m' ⟨_, _, ⟨-, rfl⟩, o, m₁, h1, h2⟩ i hi
    obtain ⟨s, hs, ho⟩ := h2 (Walk.val φ σ o.1, Function.update i.2 k (Walk.val φ σ o.2)) ⟨rfl, hi.2.put _⟩
    refine ⟨s, ?_, ho⟩
    rw [List.length_cons, times_succ, Trees.overCoords, hi.1, hi.2 k (hk k List.mem_cons_self)]
    exact runs_bind h1 hs

variable (H : Steps X σ)
include H

theorem over_plain (ks : List ℕ) (st : Lc R × Pt R) :
    SpecT X σ (along X.O (fun _ => plainRound X.O) ks st) fun m o m' =>
      Runs X (Trees.overCoords (fun _ => Trees.plainRound) ks (sv φ σ st))
        (times ks.length (roundS X φ 2 pair)) m (sv φ σ o) m' := by
  induction ks generalizing st with
  | nil =>
    refine monoT (pureT st) ?_
    rintro - m _ _ ⟨rfl, rfl⟩
    exact runs_ret rfl
  | cons k ks ih =>
    refine monoT (bindT (liftT spec_flush) fun _ => bindT (ok_plain (φ := φ) H (st.2 k) st.1) fun o =>
      ih (o.1, put st.2 k o.2)) ?_
    rintro - m r m' ⟨_, _, ⟨-, rfl⟩, o, m₁, h1, h2⟩
    rw [List.length_cons, times_succ, Trees.overCoords]
    refine runs_bind h1 ?_
    simpa only [sv, pv_put] using h2

theorem t_plainRounds (n : ℕ) (c : Lc R) : SpecT X σ (plainRounds X.O n c) fun m o m' =>
    Runs X (Trees.plainRounds n (Walk.val φ σ c)) (times n (roundS X φ 2 pair)) m (sv φ σ o) m' :=
  t_closed (monoT (over_plain H (List.range n) (c, fun _ => [])) fun _ _ _ _ h => by
    simpa only [sv, pv_nil, List.length_range, Trees.plainRounds] using h)

theorem leads_eqRoundsD (d n N : ℕ) (st : Lc R × Pt R) (h : n ≤ N) :
    Leads X σ (eqRoundsD X.O d n st) (St φ σ N st)
      (Trees.overCoords (Trees.eqRound d) (List.range n)) (times n (roundS X φ d (vec d)))
      (St φ σ N) := by
  have := leads_over (ok_eqD (φ := φ) H d false) N (List.range n)
    (fun k hk => by have := List.mem_range.1 hk; omega) st
  rw [List.length_range] at this
  exact t_closed this

theorem layer_four {nr : ℕ} (np : ℕ) (h : 3 ≤ nr) (st : Lc R × Pt R) :
    SpecT X σ (layer X.O nr np 2 st) fun m o m' => ∀ i, St φ σ (nr + np) st i → ∃ s m₁ v m₂ y,
      Runs X (Trees.overCoords (Trees.eqRound 4) (Trees.layerCoords nr np) i)
        (times (nr + np) (roundS X φ 4 (vec 4))) m s m₁ ∧
      v.length = 4 ∧ Reads X σ m₁ v m₂ ∧ y.length = 2 ∧ Draws X σ m₂ y m' ∧
      (let c := vec 4 (pv φ σ (ofList v)); let z := point (vec 2 (pv φ σ (ofList y)))
        c 0 * c 1 * c 2 * c 3 = s.1 ∧ St φ σ (nr + (np + 2)) o
          (∑ j : Fin 4, eqv 2 z j * c j, Trees.shiftIn nr 2 s.2 z)) := by
  have := leads_over (ok_eqD (φ := φ) H 4 true) (nr + np) _ (coords_lt h) st
  rw [coords_len h] at this
  refine monoT (bindT this fun o => bindT (liftT spec_flush) fun _ =>
    bindT (t_quadEnd (φ := φ) H o.1) fun e => pureT (e.1, shiftIn nr 2 o.2 (ofList e.2))) ?_
  rintro - m _ _ ⟨o, m₁, h1, _, _, ⟨-, rfl⟩, e, m₃, ⟨v, m₂, hv, hr, hy, hd, hp, hs⟩, rfl, rfl⟩ i hi
  obtain ⟨s, h2, h3⟩ := h1 i hi
  refine ⟨s, _, v, m₂, e.2, h2, hv, hr, hy, hd, hp.trans h3.1.symm, ?_⟩
  rw [point_vec hy]
  exact ⟨hs, h3.2.shift (ag_pv _ _)⟩

theorem leads_layer {nr : ℕ} (np a : ℕ) (h : 3 ≤ nr) (ha : a = 1 ∨ a = 2) (st : Lc R × Pt R) :
    Leads X σ (layer X.O nr np a st) (St φ σ (nr + np) st) (Trees.layer nr np a) (layerS X φ nr np a)
      (St φ σ (nr + (np + a))) := by
  rcases ha with rfl | rfl
  · have := leads_over (ok_eq2 (φ := φ) H) (nr + np) _ (coords_lt h) st
    rw [coords_len h] at this
    refine monoT (bindT this fun o => bindT (liftT spec_flush) fun _ =>
      bindT (ok_end2 (φ := φ) H o.1) fun e => pureT (e.1, shiftIn nr 1 o.2 fun _ => e.2)) ?_
    rintro - m _ _ ⟨o, m₁, h1, _, _, ⟨-, rfl⟩, e, m₃, he, rfl, rfl⟩ i hi
    obtain ⟨s, h2, h3⟩ := h1 i hi
    rw [← h3.1] at he
    exact ⟨_, runs_bind h2 (runs_map he rfl), rfl, h3.2.shift (a := 1) (z := fun _ => e.2) fun _ _ => rfl⟩
  · refine monoT (layer_four (φ := φ) H np h st) fun _ m o m' h1 i hi => ?_
    obtain ⟨s, m₁, v, m₂, y, h2, hv, hr, hy, hd, hp, ho⟩ := h1 i hi
    exact ⟨_, runs_bind h2 (runs_map (hr.runs hv (hd.runs hy (chk hp (runs_ret rfl)))) rfl), ho⟩

theorem leads_layers {nr : ℕ} (h : 3 ≤ nr) (as : List ℕ) (ha : ∀ a ∈ as, a = 1 ∨ a = 2) (np : ℕ)
    (st : Lc R × Pt R) : Leads X σ (layersFrom X.O nr as np st) (St φ σ (nr + np) st)
      (Trees.layersFrom nr as np) (layersS X φ nr as np) (St φ σ (nr + (np + as.sum))) := by
  induction as generalizing np st with
  | nil =>
    refine monoT (pureT st) ?_
    rintro - m _ _ ⟨rfl, rfl⟩ i hi
    exact ⟨i, runs_ret rfl, hi⟩
  | cons a as ih =>
    refine monoT (bindT (leads_layer (φ := φ) H np a h (ha a List.mem_cons_self) st) fun o =>
      ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (np + a) o) ?_
    rintro - m r m' ⟨o, m₁, h1, h2⟩ i hi
    obtain ⟨s, h3, h4⟩ := h1 i hi
    obtain ⟨t, h5, h6⟩ := h2 s h4
    exact ⟨t, runs_bind h3 h5, by rwa [List.sum_cons, ← add_assoc np]⟩

omit H [Fintype E] in
theorem layers_mem (h : ℕ) : ∀ a ∈ layers h, a = 1 ∨ a = 2 := fun a ha => by
  simp only [layers, List.mem_append, List.mem_replicate] at ha; omega

omit H [Fintype E] in
theorem layers_sum (h : ℕ) : (layers h).sum = h := by simp [layers]; omega

theorem leads_dense (nr np h : ℕ) (st : Lc R × Pt R) (hn : 3 ≤ nr) :
    Leads X σ (dense X.O nr np h st) (St φ σ (nr + np) st) (Trees.dense nr np h) (denseS X φ nr np h)
      (St φ σ (nr + np + h)) := by
  have := leads_layers (φ := φ) H hn (layers h) (layers_mem h) np st
  rw [layers_sum, ← add_assoc] at this
  exact t_closed this

omit H [Fintype E] in
theorem layersFrom_snoc (nr : ℕ) (as : List ℕ) (a np : ℕ) (st : Lc R × Pt R) :
    layersFrom X.O nr (as ++ [a]) np st =
      layersFrom X.O nr as np st >>= fun o => layer X.O nr (np + as.sum) a o := by
  induction as generalizing np st with
  | nil => simp [layersFrom]
  | cons b as ih => simp [layersFrom, ih, add_assoc]

theorem t_denseWith (C : Type) [Fintype C] [Nonempty C] (later : List ℕ) (dec : List K → C)
    (nr np h : ℕ) (st : Lc R × Pt R) (hn : 3 ≤ nr) (hh : 2 ≤ h) :
    SpecT X σ (dense X.O nr np h st) fun m o m' =>
      ∀ i, St φ σ (nr + np) st i → ∃ s, St φ σ (nr + np + h) o s ∧
        Runs X (Trees.denseWith C nr np h i) (denseWithS X φ later dec nr np h) m
          (s, dec (ahead X later m')) m' := by
  have e : layers h = layers (h - 2) ++ [2] := by
    rw [layers, layers, show h / 2 = (h - 2) / 2 + 1 by omega, show h % 2 = (h - 2) % 2 by omega,
      List.replicate_succ', List.append_assoc]
  refine t_closed ?_
  rw [e, layersFrom_snoc, layers_sum]
  have h0 := leads_layers (φ := φ) H hn (layers (h - 2)) (layers_mem _) np st
  rw [layers_sum] at h0
  refine monoT (bindT h0 fun o => layer_four (φ := φ) H (np + (h - 2)) hn o) ?_
  rintro - m r m' ⟨o, m₁, h1, h2⟩ i hi
  obtain ⟨s, h3, h4⟩ := h1 i hi
  obtain ⟨t, m₂, v, m₃, y, h5, hv, hr, hy, hd, hp, ho⟩ := h2 s h4
  refine ⟨_, by rwa [show nr + np + h = nr + (np + (h - 2) + 2) by omega], ?_⟩
  rw [denseWithS, List.append_assoc]
  exact runs_bind h3 (runs_bind h5 (hr.runs hv (hd.runsLater hy (chk hp (runs_ret rfl)))))

omit H [Fintype E] in
theorem v_botRows (rb : Pt R) (x : List (Lc R)) (mu claim : Lc R) :
    Spec X σ (botRows X.O rb x mu claim) fun _ =>
      let f : Fin 4 → E := fun b => 1 + Walk.val φ σ (rb b) + Walk.val φ σ (rb b) * Walk.val φ σ (x.getD b [])
      Walk.val φ σ mu * (f 0 * f 1 + f 2 * f 3) = Walk.val φ σ claim + f 0 * f 1 := by
  refine (bindM (spec_seq _ _ (List.range 4) fun b _ =>
      v_mulAdd (φ := φ) (rb b) (x.getD b []) (compl X.O (rb b))) fun f =>
    bindM (v_mul (φ := φ) (f.getD 0 []) (f.getD 1 [])) fun a =>
    bindM (v_mul (φ := φ) (f.getD 2 []) (f.getD 3 [])) fun b =>
    v_assertMul (φ := φ) mu (add X.O a b) (add X.O claim a)).mono ?_
  rintro _ h1 ⟨f, hf, a, ha, b, hb, h⟩
  rcases hf with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | _⟩⟩⟩⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ, e0, e1, e2, e3, val_compl h1] at ha hb
  rw [val_add, val_add, ha, hb] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  linear_combination h

theorem leads_bot (nr w : ℕ) (st : Lc R × Pt R) (hn : 3 ≤ nr) (hw : 2 ≤ w) :
    Leads X σ (bot X.O nr w st) (St φ σ (nr + 4 + w) st) (Trees.bot nr w) (botS X φ nr w)
      (Bt φ σ nr w) := by
  have ho := fun s => leads_over (ok_diff (φ := φ) H) (nr + w + 4) (List.range (nr + w + 4))
    (fun k hk => List.mem_range.1 hk) s
  simp only [List.length_range] at ho
  refine monoT (bindT (t_plainRounds (φ := φ) H (w + 8) (compl X.O st.1)) fun o =>
    bindT (t_readE H) fun dv => bindT (t_readE H) fun mv =>
    bindT (liftT (v_assertMul (φ := φ) mv dv o.1)) fun _ =>
    bindT (liftT (v_prod (φ := φ) ((List.range 4).map fun b => compl X.O (o.2 b)))) fun e0 =>
    bindT (ho _) fun a => bindT (liftT spec_flush) fun _ => bindT (ok_end2 (φ := φ) H a.1) fun e =>
    bindT (t_closed (ho (e.1, a.2))) fun c => bindT (t_readEs H 4) fun x =>
    bindT (liftT (v_botRows (φ := φ) o.2 x e.2 c.1)) fun _ => bindT (t_chals H 2) fun nu =>
    bindT (liftT (Link.v_mle4 (φ := φ) x nu)) fun value => pureT _) ?_
  rintro h1 m _ _ ⟨o, m₁, r1, dv, m₂, r2, mv, m₃, r3, _, _, ⟨hm, rfl⟩, e0, _, ⟨he0, rfl⟩, a, m₄, r4,
    _, _, ⟨-, rfl⟩, e, m₅, r5, c, m₆, r6, x, m₇, ⟨hx, r7⟩, _, _, ⟨hb, rfl⟩, nu, m₈, ⟨hnu, r8⟩,
    value, _, ⟨hv, rfl⟩, rfl, rfl⟩ i hi
  obtain ⟨a', s4, t4⟩ := r4 (Walk.val φ σ mv + ∏ b ∈ range 4, (1 + pv φ σ o.2 b), fun j =>
      if j < nr - 3 then i.2 (3 + j) else if j < nr + w - 5 then pv φ σ o.2 (5 + (2 + (j - (nr - 3))))
      else if j < nr + w - 5 + 4 then (if j - (nr + w - 5) < 3 then pv φ σ o.2 (w + 5 + (j - (nr + w - 5)))
        else pv φ σ o.2 4)
      else if j < nr + w - 5 + 6 then pv φ σ o.2 (5 + (j - (nr + w - 5 + 4)))
      else i.2 (j - (nr + w - 5 + 6))) ⟨by
    simp [val_add, he0, List.range_succ, prod_range_succ, val_compl h1, pv, mul_assoc], fun j hj => by
    dsimp only; split_ifs
    · exact hi.2 _ (by omega)
    all_goals first | rfl | exact hi.2 _ (by omega)⟩
  obtain ⟨c', s6, t6⟩ := r6 (Walk.val φ σ e.1, a'.2) ⟨rfl, t4.2⟩
  rw [val_compl h1, add_comm (1 : E), ← hi.1] at r1
  rw [← t4.1] at r5
  refine ⟨_, runs_bind r1 ((r2.append r3).runs rfl (chk hm (runs_bind s4 (runs_bind r5 (runs_bind s6
    (r7.runs hx (chk (by rw [t6.1]; exact hb) (r8.runs hnu (runs_ret rfl))))))))), ?_⟩
  rw [point_vec hnu]
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, (hv hx hnu).symm, fun _ _ => rfl,
    fun t ht => hi.2 _ (by omega), fun t ht => ?_, rfl⟩ <;> dsimp only <;> split_ifs <;>
    first | rfl | exact t6.2 _ (by omega)

theorem leads_tree4 (nr np w : ℕ) (st : Lc R × Pt R) (hn : 3 ≤ nr) (hw : 2 ≤ w) (hp : np ≤ w + 4) :
    Leads X σ (tree4 X.O nr np w st) (St φ σ (nr + np) st) (Trees.tree4 nr np w)
      (tree4S X φ nr np w) (Bt φ σ nr w) := by
  refine monoT (bindT (leads_dense (φ := φ) H nr np (w + 4 - np) st hn) fun l =>
    leads_bot (φ := φ) H nr w l hn hw) ?_
  rintro - m r m' ⟨l, m₁, h1, h2⟩ i hi
  obtain ⟨s, h3, h4⟩ := h1 i hi
  obtain ⟨t, h5, h6⟩ := h2 s (by rwa [show nr + 4 + w = nr + np + (w + 4 - np) by omega])
  exact ⟨t, runs_bind h3 h5, h6⟩

theorem forced : Forced X φ σ where
  plainRound c := monoT (ok_plain (φ := φ) H [] c) fun _ _ _ _ h _ e => ⟨_, e ▸ h, rfl⟩
  polyRound d c hd := monoT (ok_poly (φ := φ) H d hd c) fun _ _ _ _ h _ e => ⟨_, e ▸ h, rfl⟩
  plainRounds n c := monoT (t_plainRounds (φ := φ) H n c) fun _ _ _ _ h _ e => ⟨_, e ▸ h, rfl⟩
  eqRoundsD := leads_eqRoundsD H
  dense := leads_dense H
  denseWith := t_denseWith H
  bot := leads_bot H
  tree4 := leads_tree4 H

end Aggregate.Iop.Fidelity.Tree
