import Graupel.Adaptive.Keys.Proof.Staged
/-! # After influenced keys: gate values that are entered at once, against values that are loaded before their first use -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
open Graupel.Falls.Gate (edgeOf)
open scoped ENNReal
variable {Q α β τ : Type} {R : Q → Type} {E : Evaluator}

/-! ## The gate -/
namespace Gate
variable (v : Values) (s : Falls.Gate.State)
/-- The state with all given values entered. -/
def full : Falls.Gate.State := { s with value := fun e => (s.value e).or (v e) }
/-- The value at e is not given, or it is entered. -/
def In (e : Falls.Gate.Edge) : Prop := (s.value e).or (v e) = s.value e
/-- The values for the key of each message that waits are entered. -/
def Ready : Prop := ∀ d i P m, s.star d i = some (P, m) → ∀ k ∈ P, In v s (edgeOf d i k)
/-- The messages that wait are the same, and values that are entered stay so. -/
def More (s' : Falls.Gate.State) : Prop := s'.star = s.star ∧ ∀ e, In v s e → In v s' e
variable {v s}
theorem Ready.more {s'} (r : Ready v s) (m : More v s s') : Ready v s' := fun d i P x e k u => m.2 _ (r d i P x (m.1 ▸ e) k u)
theorem in_update {e x e'} (h : In v s e') : In v { s with value := update s.value e (some x) } e' := by
  unfold In at *; dsimp only
  by_cases c : e' = e
  · subst c; rw [update_self]; rfl
  · rw [update_of_ne c]; exact h
theorem sum_full {d i} {P : Finset Party} (h : ∀ k ∈ P, In v s (edgeOf d i k)) : (full v s).sum d i P = s.sum d i P := by
  unfold Falls.Gate.State.sum
  refine congrArg _ (List.filterMap_congr fun j _ => ?_)
  split_ifs with c; exacts [h j c, rfl]
theorem edge_full {e} (h : In v s e) (r : Ready v s) : (full v s).edge e = (s.edge e).map (fun a => (a.1, full v a.2)) ∧
    ∀ a ∈ (s.edge e).support, More v s a.2 := by
  have e0 : (full v s).value e = s.value e := h
  unfold Falls.Gate.State.edge
  rw [e0]
  cases s.value e with
  | some x => exact ⟨Eq.symm (PMF.pure_map ..), fun a u => by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨rfl, fun _ => id⟩⟩
  | none =>
    have up (x) : ({ full v s with value := update (full v s).value e (some x) } : Falls.Gate.State) =
        full v { s with value := update s.value e (some x) } := by
      unfold full; dsimp only; congr 1; funext y
      by_cases c : y = e
      · subst c; rw [update_self, update_self]; rfl
      · rw [update_of_ne c, update_of_ne c]
    refine ⟨((congrArg (PMF.map · _) (funext fun x => ?_)).trans (PMF.map_comp ..).symm), fun a u => ?_⟩
    · dsimp only [comp]
      rw [up, show (full v s).star = s.star from rfl]
      cases q : s.star e.2.1 e.2.2 with
      | none => rfl
      | some y =>
        obtain ⟨P, m⟩ := y
        have all := r _ _ _ _ q
        have c : (∃ j, (full v s).Closes e P j) ↔ ∃ j, s.Closes e P j := exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ =>
          forall₂_congr fun k u => by rw [show (full v s).value _ = s.value _ from all k (mem_of_mem_erase (mem_of_mem_erase u))]
        dsimp only
        rw [sum_full fun k u => in_update (all k (mem_of_mem_erase u))]
        by_cases b : ∃ j, s.Closes e P j
        · rw [if_pos b, if_pos (c.2 b), show update (full v s).value e (some x) = _ from congrArg (·.value) (up x)]; rfl
        · rw [if_neg b, if_neg (mt c.1 b)]
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
      dsimp only
      split
      · split_ifs <;> exact ⟨rfl, fun _ => in_update⟩
      · exact ⟨rfl, fun _ => in_update⟩
theorem edges_full (e : Party → Falls.Gate.Edge) : ∀ (l : List Party) {s}, (∀ j ∈ l, In v s (e j)) → Ready v s →
    Falls.Gate.State.edges e l (full v s) = (Falls.Gate.State.edges e l s).map (fun a => (a.1, full v a.2)) ∧
    ∀ a ∈ (Falls.Gate.State.edges e l s).support, More v s a.2
  | [], s, _, _ => ⟨Eq.symm (PMF.pure_map ..), fun a u => by
      obtain rfl := (PMF.mem_support_pure_iff ..).1 u; exact ⟨rfl, fun _ => id⟩⟩
  | j :: l, s, h, r => by
    obtain ⟨a1, a2⟩ := edge_full (h j List.mem_cons_self) r
    have next (a) (u : a ∈ (s.edge (e j)).support) :=
      edges_full e l (fun k m => (a2 a u).2 _ (h k (List.mem_cons_of_mem _ m))) (r.more (a2 a u))
    refine ⟨?_, fun a u => ?_⟩
    · simp only [Falls.Gate.State.edges]
      rw [a1, PMF.bind_map, PMF.map_bind]
      refine PMF.ext fun y => tsum_congr fun a => ?_
      by_cases u : a ∈ (s.edge (e j)).support
      swap; · rw [(PMF.apply_eq_zero_iff ..).2 u, zero_mul, zero_mul]
      dsimp only [comp]
      rw [(next a u).1, PMF.map_comp, PMF.map_comp]; rfl
    · obtain ⟨b, u', w'⟩ := (PMF.mem_support_bind_iff ..).1 u
      clear u; rename' u' => u
      obtain ⟨c, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 w'
      exact ⟨((next b u).2 c w).1.trans (a2 b u).1, fun y q => ((next b u).2 c w).2 y ((a2 b u).2 y q)⟩
end Gate

/-! ## One host on both sides -/
variable {H : (x : Q) → τ → PMF (R x × τ)}
theorem sim_refl (t : τ) (p : Prog Q R α) : (simJudge H H).J (t, t) p p fun a b w => a = b ∧ w.1 = w.2 :=
  fun _ _ l => avg_le_avg fun a _ => l a a ⟨rfl, rfl⟩
theorem sim_sample (t : τ) (d : PMF β) (f : β → α) {post} (h : ∀ b ∈ d.support, post (f b) b (t, t)) :
    (simJudge H H).J (t, t) (sample (d.map f)) (sample d) post := fun F F' l => by
  have e {γ : Type} (d : PMF γ) : lawWith H (sample d) t = d.map (·, t) := rfl
  rw [e, e, avg_map, avg_map, avg_map]
  exact avg_le_avg fun b u => l _ _ (h b u)
theorem sim_now {t t' : τ} {p : Prog Q R β} {b} (e : lawWith H p t' = .pure (b, t')) {α' β' : Type} {q : Prog Q R α'} {f : β → Prog Q R β'} {post}
    (h : (simJudge H H).J (t, t') q (f b) post) : (simJudge H H).J (t, t') q (p >>= f) post := fun F F' l => by
  have := h F F' l
  dsimp only at this ⊢
  rwa [lawWith_seq, e, PMF.pure_bind]
attribute [local irreducible] each in
open Gate in
theorem send_full {v s} {cell : Falls.Gate.Cell → Prog Q R Opener} {d i} {P : Finset Party} {I} (t : τ)
    (h : ∀ k ∈ P, In v s (edgeOf d i k) ∧ In v s (edgeOf d k i)) (r : Ready v s) :
    (simJudge H H).J (t, t) ((full v s).send cell d i P I) (s.send cell d i P I)
      fun a b w => a = (b.1, full v b.2) ∧ Ready v b.2 ∧ w.1 = w.2 := by
  let j := simJudge H H
  have c : (∃ k ∈ P.erase i, (full v s).value (edgeOf d i k) = none) ↔ ∃ k ∈ P.erase i, s.value (edgeOf d i k) = none :=
    exists_congr fun k => and_congr_right fun u => by rw [show (full v s).value _ = s.value _ from (h k (mem_of_mem_erase u)).1]
  let mid (a b : ByAttempt Opener × Falls.Gate.State) (w : τ × τ) := a = (b.1, full v b.2) ∧ Ready v b.2 ∧ b.2.value = s.value ∧ w.1 = w.2
  have tail (a b w) (u : mid a b w) : j.J w
      ((fun t => ((a.1, t.1), t.2)) <$> sample (Falls.Gate.State.edges (fun k => edgeOf d k i) (P.erase i).sort a.2))
      ((fun t => ((b.1, t.1), t.2)) <$> sample (Falls.Gate.State.edges (fun k => edgeOf d k i) (P.erase i).sort b.2))
      fun a b w => a = (b.1, full v b.2) ∧ Ready v b.2 ∧ w.1 = w.2 := by
    obtain ⟨m, s'⟩ := b; obtain ⟨t, _⟩ := w; obtain ⟨rfl, r', e, ⟨⟩⟩ := u
    obtain ⟨a1, a2⟩ := edges_full (v := v) (fun k => edgeOf d k i) (P.erase i).sort (s := s') (fun k u => by
      have := (h k (mem_of_mem_erase ((mem_sort _).1 u))).2
      unfold In at *; rw [show s'.value = s.value from e]; exact this) r'
    dsimp only
    rw [a1]
    exact j.map (sim_sample t _ _ (post := fun a b w => a = (b.1, full v b.2) ∧ Ready v b.2 ∧ w.1 = w.2)
      fun b u => ⟨rfl, r'.more (a2 b u), rfl⟩) fun _ _ _ u => ⟨by rw [u.1], u.2⟩
  unfold Falls.Gate.State.send
  dsimp only
  by_cases b : ∃ k ∈ P.erase i, s.value (edgeOf d i k) = none
  · rw [if_pos b, if_pos (c.2 b)]
    refine j.bind (mid := mid) (j.map (sim_refl t _) ?_) tail
    rintro u _ w ⟨rfl, e⟩
    refine ⟨rfl, fun d' i' P' m q k u => ?_, rfl, e⟩
    dsimp only at q
    by_cases a : d' = d ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := a
      rw [update_self, update_self] at q; cases q; exact (h k u).1
    · refine r d' i' P' m (Eq.trans ?_ q) k u
      by_cases a' : d' = d
      · subst a'; rw [update_self, update_of_ne fun e => a ⟨rfl, e⟩]
      · rw [update_of_ne a']
  · rw [if_neg b, if_neg (mt c.1 b), sum_full fun k u => (h k (mem_of_mem_erase u)).1]
    refine j.bind (mid := mid) (j.map (sim_refl t _) ?_) tail
    rintro u _ w ⟨rfl, e⟩
    exact ⟨rfl, r, rfl, e⟩

/-! ## The two codes -/
variable (g : (z : Table') → z.Ans) (K : Picked) {own : (z : Wide.Cell) → z.Ans} (prf : ∀ k x, own (.prf k x) = g (.prf k x))
  (L : (x : Sums.Call) → τ → PMF (x.Reply × τ))
open Gate in
include prf in
theorem law_loading (s : Store E) (e t) : ∃ γ, lawWith (Up.beside own L) (load K s e) t = .pure ({ s with gate := γ }, t) ∧
    full (valuesOf g K) γ = full (valuesOf g K) s.gate ∧ More (valuesOf g K) s.gate γ ∧ In (valuesOf g K) γ e := by
  unfold load
  split
  · rename_i key a b
    have v : valuesOf g K e = some (g (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2))) := by rw [valuesOf, a]; rfl
    refine ⟨_, (lawWith_map ..).trans ((congrArg _ (lawWith_call ..)).trans (PMF.pure_map ..)), ?_, ⟨rfl, fun _ => in_update⟩, ?_⟩
    · unfold full; dsimp only; congr 1; funext y
      by_cases c : y = e
      · subst c; rw [update_self, b, v, prf]; rfl
      · rw [update_of_ne c]
    · unfold In; dsimp only; rw [update_self]; rfl
  · rename_i no
    refine ⟨s.gate, rfl, rfl, ⟨rfl, fun _ => id⟩, ?_⟩
    unfold In valuesOf
    cases a : K e.1 <;> cases b : s.gate.value e <;> first | rfl | exact (no _ a b).elim
open Gate in
include prf in
theorem law_loads (t) : ∀ (l : List Falls.Gate.Edge) (s : Store E), ∃ γ,
    lawWith (Up.beside own L) (l.foldlM (load K) s) t = .pure ({ s with gate := γ }, t) ∧
    full (valuesOf g K) γ = full (valuesOf g K) s.gate ∧ More (valuesOf g K) s.gate γ ∧ ∀ e ∈ l, In (valuesOf g K) γ e
  | [], s => ⟨s.gate, rfl, rfl, ⟨rfl, fun _ => id⟩, nofun⟩
  | e :: l, s => by
    obtain ⟨γ, a1, a2, a3, a4⟩ := law_loading g K prf L s e t
    obtain ⟨γ', b1, b2, b3, b4⟩ := law_loads t l { s with gate := γ }
    refine ⟨γ', by rw [List.foldlM_cons, lawWith_seq, a1, PMF.pure_bind, b1], b2.trans a2, ⟨b3.1.trans a3.1, fun y u => b3.2 y (a3.2 y u)⟩,
      List.forall_mem_cons.2 ⟨b3.2 e a4, b4⟩⟩
/-- The left store holds all given values, and the right one those that were loaded. -/
def Late (v : Gate.Values) (s s' : Store E) (w : τ × τ) : Prop :=
  s = { s' with gate := Gate.full v s'.gate } ∧ Gate.Ready v s'.gate ∧ w.1 = w.2
attribute [local irreducible] each in
include prf in
theorem late_follows (P : Setting E) : Follows (simJudge (Up.beside own L) (Up.beside own L)) (imitating P) (picking K P)
    (fun _ _ => Late (valuesOf g K)) .zero := by
  let j := simJudge (Up.beside own L) (Up.beside own L)
  have still {α : Type} {s s' : Store E} {p : Wide.Below α} : j.Still (fun _ => Late (valuesOf g K) s s') 0 p p := by
    rintro _ ⟨t, _⟩ ⟨a, b, ⟨⟩⟩
    exact j.mono (sim_refl t p) fun _ _ _ u => ⟨u.1, a, b, u.2⟩
  have moves {α : Type} {v} {p : Store E → Wide.Below (α × Store E)}
      (h : ∀ s γ, p { s with gate := γ } = (fun r => (r.1, { r.2 with gate := γ })) <$> p s) :
      Wide.Moves j (fun _ _ => Late (valuesOf g K)) v 0 p p := by
    rintro _ _ s ⟨t, _⟩ ⟨rfl, b, ⟨⟩⟩
    have u := j.map (f := fun r => (r.1, { r.2 with gate := Gate.full (valuesOf g K) s.gate })) (f' := fun r => (r.1, { r.2 with gate := s.gate }))
      (sim_refl t (p s)) (post := fun a b w => a.1 = b.1 ∧ Late (valuesOf g K) a.2 b.2 w) (by rintro a _ w ⟨rfl, u⟩; exact ⟨rfl, rfl, b, u⟩)
    rwa [← h, ← h] at u
  have goes {v} {p : Store E → Wide.Below (Store E)} (h : ∀ s γ, p { s with gate := γ } = (fun r => { r with gate := γ }) <$> p s) :
      Goes j (fun _ _ => Late (valuesOf g K)) v 0 p p := by
    rintro _ _ s ⟨t, _⟩ ⟨rfl, b, ⟨⟩⟩
    have u := j.map (f := fun r => { r with gate := Gate.full (valuesOf g K) s.gate }) (f' := fun r => { r with gate := s.gate })
      (sim_refl t (p s)) (post := Late (valuesOf g K)) (by rintro a _ w ⟨rfl, u⟩; exact ⟨rfl, b, u⟩)
    rwa [← h, ← h] at u
  have send (m x i) (s : Store E) (γ) : Store.send P { s with gate := γ } m x i =
      (fun r => (r.1, { r.2 with gate := γ })) <$> s.send P m x i := by
    unfold Store.send; dsimp only
    split_ifs <;> exact Eq.symm ((_root_.map_bind ..).trans (bind_congr fun _ => Functor.map_map ..))
  refine {
    less := fun _ _ _ _ _ _ _ => id, low := le_rfl, low' := le_rfl, up := fun _ _ _ _ => still
    commit := ?_, gate := ?_, other := fun _ _ _ _ _ _ => still, look := fun _ _ _ _ => still
    coin := fun m tid l pieces => moves fun s γ => ?_
    edge := fun _ _ _ _ _ => moves fun _ _ => Eq.symm (Functor.map_map ..)
    value := ?_
    lot := fun _ _ _ _ _ => moves fun _ _ => Eq.symm (Functor.map_map ..)
    fix := fun _ _ _ => moves fun _ _ => Eq.symm (Functor.map_map ..)
    bare := fun _ _ _ _ _ => moves fun _ _ => Eq.symm ((_root_.map_bind ..).trans (bind_congr fun _ => Functor.map_map ..))
    «unseal» := fun _ _ _ => moves fun _ _ => Eq.symm ((_root_.map_bind ..).trans (bind_congr fun _ => Functor.map_map ..))
    test := fun _ _ _ _ => moves fun _ _ => Eq.symm (Functor.map_map ..)
    settle := fun _ _ _ => goes fun s γ => by simp only [imitating, Store.settle, _root_.map_bind, map_pure]; rfl
    free := ?_, emit := ?_
    tell := fun _ _ => moves fun s γ =>
      (congrArg _ (send ..)).trans ((Functor.map_map ..).trans (Eq.symm (by exact Functor.map_map ..)))
    close := fun _ _ _ _ => moves fun s γ => ?_
    mark := fun _ _ => moves fun _ _ => Eq.symm (Functor.map_map ..)
    sync := fun _ _ _ => goes fun s γ => by
      simp only [imitating, Store.sync]
      split_ifs <;> exact Eq.symm ((_root_.map_bind ..).trans (bind_congr fun _ => Functor.map_map ..))
    finish := fun _ _ k _ _ w r => still k w r, grow := fun _ _ _ _ _ _ => id, frees := rfl }
  · rintro _ _ s' st o k w ⟨rfl, r⟩; exact still k w ⟨rfl, r⟩
  · simp only [imitating, Store.coin, _root_.map_bind]
    refine bind_congr ?_
    rintro (_ | _ | _)
    exacts [Eq.symm (Functor.map_map ..), rfl, Eq.symm (Functor.map_map ..)]
  · rintro _ _ s' d i κ a k w ⟨rfl, r⟩; exact still k w ⟨rfl, r⟩
  · rintro _ e _ _ s ⟨t, _⟩ ⟨rfl, b, ⟨⟩⟩
    obtain ⟨γ, a1, a2, a3, a4⟩ := law_loading g K prf L s e t
    obtain ⟨b1, b2⟩ := Gate.edge_full a4 (b.more a3)
    refine sim_now a1 ?_
    simp only [imitating]
    rw [← a2, b1]
    exact j.map (sim_sample t _ _ (post := fun a b w => a = (b.1, Gate.full _ b.2) ∧ Gate.Ready _ b.2 ∧ w.1 = w.2)
      fun c u => ⟨rfl, (b.more a3).more (b2 c u), rfl⟩) fun _ _ _ u => ⟨by rw [u.1], by rw [u.1], u.2⟩
  · rintro _ d i a o _ _ s w ⟨rfl, b, e⟩
    exact j.ret ⟨rfl, b, e⟩
  · rintro _ i x W _ _ s ⟨t, _⟩ ⟨rfl, b, ⟨⟩⟩
    obtain ⟨γ, a1, a2, a3, a4⟩ := law_loads g K prf L t
      (W.t.signers.sort.flatMap fun k => [edgeOf (W.view P) i k, edgeOf (W.view P) k i]) s
    refine sim_now a1 ?_
    simp only [imitating]
    rw [← a2]
    refine j.map (send_full t (fun k u => ?_) (b.more a3)) fun _ _ _ u => ⟨by rw [u.1], by rw [u.1], u.2⟩
    exact ⟨a4 _ (List.mem_flatMap.2 ⟨k, (mem_sort _).2 u, by simp⟩), a4 _ (List.mem_flatMap.2 ⟨k, (mem_sort _).2 u, by simp⟩)⟩
  · refine (congrArg (· >>= _) (send ..)).trans ((bind_map_left ..).trans (Eq.symm ((_root_.map_bind ..).trans (bind_congr fun z => Eq.symm ?_))))
    exact (congrArg (· >>= _) (send ..)).trans ((bind_map_left ..).trans (Eq.symm (_root_.map_bind ..)))
end Graupel.Adaptive.After
