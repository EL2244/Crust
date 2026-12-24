import Refine.SeedEngine.Proof.Full.Closed.Dealer
/-! # The link under two moduli -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Closed
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc most Within card Makes addNode addShown addStep addLine told bare knows one upto word_val vec_val snoc_val vec_nil
  need_refused le_most most_le afterOf ownersOf opening roundsOf)
variable [M : Mode] {c d : Program} {n : ℕ}

/-- The rules on a plan with a link. -/
structure Tied (c : Program) : Prop where
  ok : LinkOk c.plan
  flow : ∀ l ∈ c.plan.link, let r := l.after.val; let P := c.plan
    (step P (coinPlace P 0)).round.val = r + 1 ∧ (step P (coinPlace P 1)).round.val = r + 3 ∧
    (∀ i < P.ties.val.length, ∀ w ∈ sides P i, Stays c w r) ∧ ∀ d ∈ dealers P, Dealt c r d
  dealt : ((dealers c.plan).map (·.owner)).Nodup ∧ (∀ x ∈ c.plan.numbers.val, ∃ d ∈ dealers c.plan, d.owner = x.owner) ∧
    ∀ d ∈ dealers c.plan, ∀ l, l ∈ nats d.numbers.val ↔ l < c.plan.numbers.val.length ∧ (numbersAt c.plan l).owner = d.owner
theorem Grown.tiesOk (e : Grown c d) (h : Firm c n) (t : TiesOk c.plan) : TiesOk d.plan := fun i hi => by
  rw [e.same.1] at hi
  obtain ⟨-, a, b, k⟩ := e.holds.tie h hi
  rw [a, b, k]
  exact ⟨(t i hi).1, fun w hw => let y := (t i hi).2 w hw; ⟨y.1.trans_le e.wider.nodes, by rw [e.node y.1]; exact y.2⟩⟩
theorem Grown.numbersOk (e : Grown c d) (h : Firm c n) {x} (t : NumbersOk c.plan x) : NumbersOk d.plan x := by
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := t
  refine ⟨x1, x2, x3, fun b hb => e.wider.isWire (x4 b hb), x5, ?_⟩
  generalize x.factors = y at *
  cases y <;> simp only at x6 ⊢
  · obtain ⟨a, -, b, k⟩ := e.holds.tie h x6.1
    exact ⟨a, x6.2.1, b ▸ x6.2.2.1, k ▸ x6.2.2.2⟩
  · rw [e.same.2.2]; exact x6
theorem Tied.mono (h : Firm c n) (g : Core c) (e : Grown c d) (hl : d.plan.link = c.plan.link) (t : Tied c) : Tied d := by
  have e1 : dealers d.plan = dealers c.plan := by rw [dealers, hl]; rfl
  have e2 : coinPlace d.plan = coinPlace c.plan := by funext i; rw [coinPlace, hl]; rfl
  have e3 : numbersAt d.plan = numbersAt c.plan := by funext l; rw [numbersAt, e.same.2.1]; rfl
  obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1 t.ok.link.1
  refine ⟨⟨⟨hl ▸ t.ok.link.1, fun i hi => e2 ▸ e.isPlace (t.ok.link.2 i hi)⟩, by rw [e1, e.same.1, e.same.2.1]; exact t.ok.lengths,
    e.tiesOk h t.ok.ties, fun x hx => e.numbersOk h (t.ok.numbers x (e.same.2.1 ▸ hx)),
    fun x hx => (((t.flow l hl').2.2.2 x (e1 ▸ hx)).mono g e).ok⟩, fun k hk => ?_, by rw [e1, e3, e.same.2.1]; exact t.dealt⟩
  obtain ⟨f1, f2, f3, f4⟩ := t.flow k (hl ▸ hk)
  dsimp only
  rw [e1, e2, (e.step (t.ok.link.2 0 (by omega)).1).2, (e.step (t.ok.link.2 1 (by omega)).1).2, e.same.1]
  exact ⟨f1, f2, fun i hi w hw => (f3 i hi w ((e.holds.tie h hi).2.1 ▸ hw)).mono g e, fun x hx => (f4 x hx).mono g e⟩

theorem pairs_filter {F : ℕ → List ℕ} {j : ℕ} : ∀ {O : List ℕ}, O.Nodup →
    ((O.flatMap fun i => (F i).map fun m => (i, m)).filter (·.1 = j)).map (·.2) = if j ∈ O then F j else []
  | [], _ => rfl
  | i :: O, h => by
    rw [List.flatMap_cons, List.filter_append, List.map_append, pairs_filter (List.nodup_cons.1 h).2, List.filter_map]
    by_cases e : i = j
    · subst e; simp [(List.nodup_cons.1 h).1, Function.comp_def]
    · simp [e, Ne.symm e, Function.comp_def]
theorem sum_fibers {α : Type} (L : List α) (g : α → ℕ) (J : List ℕ) (hJ : J.Nodup) :
    (J.map fun j => (L.filter fun x => g x = j).length).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have e : (J.map fun j => ((x :: L).filter fun x => g x = j).length) =
        J.map fun j => (L.filter fun x => g x = j).length + if j = g x then 1 else 0 :=
      List.map_congr_left fun j _ => by
        by_cases h : g x = j
        · simp [h]
        · simp [h, Ne.symm h]
    have c1 : (J.map fun j => if j = g x then 1 else 0).sum ≤ 1 := by
      rw [show (J.map fun j => if j = g x then 1 else 0).sum = J.count (g x) by
        clear e ih hJ
        induction J with
        | nil => rfl
        | cons a J ih => rw [List.map_cons, List.sum_cons, ih, List.count_cons]; by_cases h : a = g x <;> simp [h, Nat.add_comm]]
      exact List.nodup_iff_count_le_one.1 hJ _
    rw [e, List.sum_map_add, List.length_cons]
    omega
theorem side_mem {P : Plan} {i w : ℕ} (hi : i < P.ties.val.length) (hw : w ∈ sides P i) : ∃ t ∈ P.ties.val, ∃ v ∈ t.val, v.val = w := by
  rw [← Proof.sides_eq hi] at hw
  obtain ⟨v, hv, e⟩ := List.mem_map.1 hw
  exact ⟨_, List.getElem_mem hi, v, hv, e⟩
theorem after_facts (h : Firm c n) : (∀ i < c.plan.ties.val.length, ∀ w ∈ sides c.plan i, (node c.plan w).ready.val ≤ afterOf c.plan) ∧
    (∀ x ∈ c.plan.numbers.val, ∀ b ∈ x.bits.val, (node c.plan b.1.val).ready.val ≤ afterOf c.plan) ∧ 1 ≤ afterOf c.plan ∧
    afterOf c.plan ≤ n + 1 := by
  unfold afterOf
  refine ⟨fun i hi w hw => ?_, fun x hx b hb => ?_, (Nat.le_max_left _ _).trans (Nat.le_max_left _ _), ?_⟩
  · obtain ⟨t, ht, v, hv, rfl⟩ := side_mem hi hw
    exact le_trans (le_most (List.mem_map.2 ⟨v, List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, hv⟩), rfl⟩)) (Nat.le_max_right _ _)
  · exact le_trans (le_most (List.mem_map.2 ⟨b.1, List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨b, hb, rfl⟩⟩), rfl⟩))
      (Nat.le_max_right _ _)
  · refine max_le (max_le (by omega) (h.factors.1.trans (Nat.le_succ _))) (most_le fun x hx => ?_)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    refine (h.wire ?_).2.2.1.trans (Nat.le_succ _)
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact (h.ties i hi).2 _ (by rw [← Proof.sides_eq hi]; exact List.mem_map_of_mem hw)
    · obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
      exact (h.numbers y hy).2.2 b hb
theorem link_eq (c : Program) : link c =
    let after := afterOf c.plan
    let a := ((ownersOf c.plan).flatMap fun j => ([0, 1].filter (Deals c.plan j)).map fun m => (j, m)).mapM (m := Makes)
      (fun x => firstSums x.1 x.2) c
    let b := coin after a.2
    let s := a.1.mapM (m := Makes) (secondSums after) b.2
    let e := coin (after + 2) s.2
    let d := (ownersOf c.plan).mapM (m := Makes) (dealer after s.1) e.2
    retag d.2 d.2.slot d.2.plan.own_wires d.2.plan.weighed (some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩) d.2.plan.folds d.2.refused := rfl

theorem link_spec (h : Good c n) (hn : n ≤ 2 ^ 31) (nb : NoBlind c) (hs : c.slot.val = 0) : let c' := link c
    Good c' (n + 2 ^ 20) ∧ Grown c c' ∧ (c'.slot = c.slot ∧ c'.plan.own_wires = c.plan.own_wires ∧ c'.plan.folds = c.plan.folds) ∧ NoBlind c' ∧
      c'.plan.link.map (·.after.val) = some (afterOf c.plan) ∧
      (c'.refused = false → c.plan.numbers.val ≠ [] → Tied c' ∧ afterOf c.plan + 4 ≤ reach c') := by
  obtain ⟨r1, r2, a1, a2⟩ := after_facts h.1
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have o2 : ∀ j ∈ ownersOf c.plan, j < 32 ∧ ∃ x ∈ c.plan.numbers.val, x.owner.val % 32 = j := fun j hj => by simpa [ownersOf] using hj
  have o3 : (ownersOf c.plan).Nodup := List.nodup_range.filter _
  have slot : ∀ {d m}, Atom c d m → d.slot.val = 0 := fun e => by rw [e.still.1]; exact hs
  have pf := fun j => pairs_filter (F := fun j => [0, 1].filter (Deals c.plan j)) (j := j) o3
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after at *
  generalize hp : ((ownersOf c.plan).flatMap fun j => ([0, 1].filter (Deals c.plan j)).map fun m => (j, m)) = pairs at *
  have p1 : pairs.length ≤ 64 := by
    rw [← hp, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 2 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simpa using List.length_filter_le _ [0, 1]
  have p2 : ∀ x ∈ pairs, x.1 < 32 ∧ x.2 < 2 := fun x hx => by
    rw [← hp] at hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have := List.mem_of_mem_filter hk
    exact ⟨(o2 j hj).1, by simp at this; omega⟩
  obtain ⟨A, nbA, RA, QA⟩ := loop_atoms (fun x : ℕ × ℕ => firstSums x.1 x.2) 270 (n + 64 + 17280) NoBlind (fun x y => (y.1, y.2.1) = x)
    (fun _ y d => Nu y d) c (n + 64) (fun _ _ _ _ g e => Nu.mono g e) pairs (fun x hx d m _ _ e nb =>
      let y := nu_atom e.good (by omega) (p2 x hx).1 x.2 nb (slot e); ⟨y.1, y.2.1, Prod.ext y.2.2.1.1 y.2.2.1.2, y.2.2.2⟩) c (n + 64) le_rfl
    (by omega) (.refl (h.mono (by omega) (by omega))) nb
  generalize pairs.mapM (m := Makes) (fun x => firstSums x.1 x.2) c = a at *
  replace A := A.mono (m := n + 17344) (by omega) (by omega)
  obtain ⟨B, nbB, pB, qB⟩ := coin_atom A.good (m := n + 17360) (by omega) (after := after) (slot A) (by omega) (by omega)
  generalize coin after a.2 = b at *
  have eB := A.trans B
  have l1 : a.1.length ≤ 64 := RA.length_eq ▸ p1
  have j1 : ∀ x ∈ a.1, x.1 < 32 ∧ x.2.1 < 2 := fun x hx => let ⟨_, hj, e⟩ := forall₂_right RA hx; p2 _ (e ▸ hj)
  obtain ⟨S, nbS, RS, QS⟩ := loop_atoms (secondSums after) 670 (n + 17360 + 42880) NoBlind (fun x y => (y.1, y.2.modulus.val) = (x.1, x.2.1))
    (fun x y d => Summed d after x.1 y.2) b.2 (n + 17360) (fun _ _ _ _ g e => Summed.mono g e) a.1
    (fun x hx d m _ _ e nb => by
      have y := sums_atom e.good (by omega) (after := after) (by omega) (j1 x hx).1 (j1 x hx).2 nb (slot (eB.trans e)) fun ok => by
        have e' := B.trans e
        obtain ⟨j, -, hj⟩ := forall₂_right (QA (e'.ok ok)) hx
        exact Nu.mono (A.core (e'.ok ok)) e'.grown hj
      exact ⟨y.1, y.2.1, Prod.ext y.2.2.1.1 y.2.2.1.2, y.2.2.2⟩)
    b.2 (n + 17360) le_rfl (by omega) (.refl B.good) (nbB nbA)
  generalize a.1.mapM (m := Makes) (secondSums after) b.2 = s at *
  replace S := S.mono (m := n + 60240) (by omega) (by omega)
  have eS := eB.trans S
  obtain ⟨E, nbE, pE, qE⟩ := coin_atom S.good (m := n + 60256) (by omega) (after := after + 2) (slot eS) (by omega) (by omega)
  generalize coin (after + 2) s.2 = e at *
  have eE := eS.trans E
  have l2 : s.1.length ≤ 64 := RS.length_eq ▸ l1
  have m1 : s.1.map (fun y => (y.1, y.2.modulus.val)) = pairs := by
    rw [forall₂_map RS, forall₂_map (f := id) RA, List.map_id]
  have m2 (j) (hj : j ∈ ownersOf c.plan) : (sumsOf s.1 j).map (·.modulus.val) = [0, 1].filter (Deals c.plan j) := by
    have := pf j
    rw [if_pos hj, ← m1, List.filter_map, List.map_map] at this
    rw [sumsOf, List.map_map]; exact this
  have ow : ∀ {d}, Grown c d → ownOf d.plan = ownOf c.plan := fun e => by funext j; rw [ownOf, e.same.2.1]; rfl
  have ow2 : ∀ l < c.plan.numbers.val.length, l ∈ ownOf c.plan (c.plan.numbers.val[l]!).owner.val := fun l hl => by simp [ownOf, hl]
  have ow3 (ok : c.refused = false) {x} (hx : x ∈ c.plan.numbers.val) :
      ∃ l ∈ ownOf c.plan (x.owner.val % 32), c.plan.numbers.val[l]! = x := by
    obtain ⟨l, hl, e⟩ := List.getElem_of_mem hx
    have e : c.plan.numbers.val[l]! = x := by rw [getElem!_pos c.plan.numbers.val l hl, e]
    exact ⟨l, by rw [Nat.mod_eq_of_lt ((h.2 ok).2.1.numbers _ hx).1, ← e]; exact ow2 l hl, e⟩
  obtain ⟨D, nbD, RD, QD⟩ := loop_atoms (dealer after s.1) 20000 (n + 60256 + 640000) NoBlind
    (fun j y => nats y.numbers.val = ownOf c.plan j ∧ y.owner = word j) (fun _ y d => Dealt d after y) e.2 (n + 60256)
    (fun _ _ _ _ g e => Dealt.mono g e) (ownersOf c.plan) (fun j hj d m _ _ e' nb => by
      have ec := (eE.trans e').grown
      have := dealer_atom e'.good (by omega) (after := after) (j := j) (all := s.1) (by omega) (by omega) (o2 _ hj).1 l2 nb
        (by rw [ec.same.2.1]; exact h.1.sums.2.2.2.trans hn) (fun ok => ?_) (fun x hx b hb => ?_) a1 (fun ok => ?_) fun ok t ht => ?_
      · rwa [ow ec] at this
      · obtain ⟨-, x, hx, rfl⟩ := o2 _ hj
        obtain ⟨l, hl, -⟩ := ow3 (ec.refused ok) hx
        rw [ow ec]
        exact List.ne_nil_of_mem hl
      · rw [ec.same.2.1] at hx
        rw [ec.node ((h.1.numbers x hx).2.2 b hb)]
        exact r2 x hx b hb
      · rw [m2 j hj, ow ec, ec.same.2.1]
        refine List.filter_congr fun k _ => decide_eq_decide.2 ⟨fun ⟨x, hx, y1, y2⟩ => ?_, fun ⟨l, hl, y⟩ => ?_⟩
        · obtain ⟨l, hl, y⟩ := ow3 (ec.refused ok) hx
          exact ⟨l, y1 ▸ hl, y ▸ y2⟩
        · obtain ⟨-, z1, z2⟩ := own_mem hl
          exact ⟨_, z1, by rw [z2, Nat.mod_eq_of_lt (o2 j hj).1], y⟩
      · have e2 := E.trans e'
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
        obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
        obtain ⟨x, -, hx⟩ := forall₂_right (forall₂_both RS (QS (e2.ok ok))) y1
        have : x.1 = j := (congrArg Prod.fst hx.1).symm.trans (of_decide_eq_true y2)
        exact Summed.mono (S.core (e2.ok ok)) e2.grown (this ▸ hx.2))
    e.2 (n + 60256) le_rfl (by omega) (.refl E.good) (nbE nbS)
  generalize (ownersOf c.plan).mapM (m := Makes) (dealer after s.1) e.2 = d at *
  replace D := D.mono (m := n + 2 ^ 20) (by omega) (by omega)
  have eD := eE.trans D
  have l3 : d.1.length ≤ 32 := RD.length_eq ▸ o1
  obtain ⟨I, G⟩ := retag_spec D.good d.2.plan.own_wires d.2.plan.weighed (some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩) (.inl rfl)
    D.good.1.lengths.2.2.2.2.1 id
  have ea : (word after).val = after := word_val (by omega)
  refine ⟨I, eD.grown.trans G, ⟨eD.still.1, eD.still.2.1, eD.still.2.2.2.2⟩, nbD, congrArg some ea, fun ok' hne => ?_⟩
  replace ok' : d.2.refused = false := ok'
  have hl : (retag d.2 d.2.slot d.2.plan.own_wires d.2.plan.weighed (some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩) d.2.plan.folds
    d.2.refused).plan.link = some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩ := rfl
  generalize retag _ _ _ _ _ _ _ = z at *
  have ez := eD.grown.trans G
  have ok0 := eD.ok ok'
  obtain ⟨g0, r0, -⟩ := h.2 ok0
  have ed : dealers z.plan = d.1 := by rw [dealers, hl]; exact vec_val (by omega)
  have DD : ∀ y ∈ dealers z.plan, Dealt z after y := fun y hy => by
    obtain ⟨_, -, q⟩ := forall₂_right (QD ok') (ed ▸ hy)
    exact q.mono (D.core ok') G
  have c0 : coinPlace z.plan 0 = b.1.val := by rw [coinPlace, hl]; rfl
  have c1 : coinPlace z.plan 1 = e.1.val := by rw [coinPlace, hl]; rfl
  have eBz := (S.trans (E.trans D)).grown.trans G
  have eEz := D.grown.trans G
  have sm := h.1.small
  have T0 : TiesOk c.plan := fun t ht => ⟨by have := (h.1.ties t ht).1; unfold cap; omega,
    fun w hw => ⟨(h.1.ties t ht).2 w hw, ((r0.ties t ht).2 w hw).2⟩⟩
  have find : ∀ l < c.plan.numbers.val.length, ∃ y ∈ dealers z.plan, l ∈ nats y.numbers.val ∧ y.owner = (c.plan.numbers.val[l]!).owner := fun l hl => by
    have hx := mem_get hl
    have h32 := (r0.numbers _ hx).1
    have : (c.plan.numbers.val[l]!).owner.val ∈ ownersOf c.plan := by
      simp only [ownersOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨h32, _, hx, Nat.mod_eq_of_lt h32⟩
    obtain ⟨y, hy, ry⟩ := forall₂_left RD this
    exact ⟨y, ed ▸ hy, by rw [ry.1]; exact ow2 l hl, by rw [ry.2, Build.word_of_val]⟩
  have hN := h.1.numbers_le
  have sumN : ((dealers z.plan).map (·.numbers.val.length)).sum ≤ c.plan.numbers.val.length := by
    rw [ed, forall₂_map (f := fun x => (ownOf c.plan x).length) (RD.imp fun _ _ r => by rw [← r.1, nats, List.length_map])]
    simpa [ownOf] using sum_fibers (List.range c.plan.numbers.val.length) (fun l => (c.plan.numbers.val[l]!).owner.val) _ o3
  refine ⟨⟨⟨⟨by rw [hl]; rfl, fun i hi => ?_⟩, ⟨by rw [ed, cap]; omega, by rw [ez.same.2.1, cap]; omega,
    by rw [ez.same.1, cap]; have := h.1.lengths.2.2.1; omega, by rw [cap]; omega⟩, ez.tiesOk h.1 T0, fun x hx => ?_, fun y hy => (DD y hy).ok⟩,
    fun l hl' => ?_, ?_, fun x hx => ?_, fun y hy l => ?_⟩, ?_⟩
  · interval_cases i
    · exact c0 ▸ eBz.isPlace pB
    · exact c1 ▸ eEz.isPlace pE
  · rw [ez.same.2.1] at hx
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, ly, -⟩ := find l hl
    obtain ⟨-, -, f3, f4, f5⟩ := r0.numbers _ hx
    have b1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨l, ly, rfl⟩ :
      (numbersAt z.plan l).count.val ∈ (nats y.numbers.val).map fun l => (numbersAt z.plan l).count.val)
    have b2 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨_, hx, rfl⟩ :
      16 * c.plan.numbers.val[l].bits.val.length + 1 ∈ c.plan.numbers.val.map fun x => 16 * x.bits.val.length + 1)
    have b3 := h.1.sums.2.2.2
    rw [numbersAt, ez.same.2.1, getElem!_pos c.plan.numbers.val l hl] at b1
    exact ez.numbersOk h.1 ⟨(h.1.numbers _ hx).1, b1.trans (DD y hy).ok.numbers.2.2.2, by rw [cap]; omega, fun b hb => (f3 b hb).2.1, f4, f5⟩
  · obtain rfl := Option.some.inj (hl.symm.trans hl')
    dsimp only
    rw [ea, c0, c1, (eBz.step pB.1).2, (eEz.step pE.1).2]
    refine ⟨qB, qE, fun i hi w hw => ?_, DD⟩
    rw [ez.same.1] at hi
    rw [(ez.holds.tie h.1 hi).2.1] at hw
    exact (Stays.of g0 (nb ok0) ((r0.ties i hi).2 w hw).1 (r1 i hi w hw)).mono g0 ez
  · rw [ed, forall₂_map (f := word) (RD.imp fun _ _ r => r.2)]
    refine o3.map_on fun i hi j hj e => ?_
    have h1 := (o2 i hi).1
    have h2 := (o2 j hj).1
    rw [← word_val (n := i) (by omega), e, word_val (by omega)]
  · rw [ez.same.2.1] at hx
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, -, e⟩ := find l hl
    exact ⟨y, hy, by rw [e, getElem!_pos c.plan.numbers.val l hl]⟩
  · obtain ⟨x, hx, r⟩ := forall₂_right RD (ed ▸ hy)
    have h1 := (o2 _ hx).1
    rw [r.1, r.2, numbersAt, ez.same.2.1]
    simp only [ownOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨Build.word_eq, fun e => by rw [e, word_val (by omega)]⟩
  · obtain ⟨y, hy, -⟩ := find 0 (List.length_pos_of_ne_nil hne)
    have q := DD y hy
    rw [← q.flow.2.2.2.2.2.2]
    exact round_le_reach (mem_get q.ok.list.1) fun v => by
      show (step z.plan _).kind ≠ _
      rw [q.ok.list.2.1]; nofun

end Refine.SeedEngine.Batch.Full.Closed
