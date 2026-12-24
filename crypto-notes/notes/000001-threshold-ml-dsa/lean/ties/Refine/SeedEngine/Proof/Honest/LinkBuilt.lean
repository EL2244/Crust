import Refine.SeedEngine.Statement.LinkBuilt
import Refine.SeedEngine.Proof.Program.Closed
import Refine.SeedEngine.Proof.Honest.PlacedBase
/-! # The builder gives each row of the link a wire of its own -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n : ℕ}

theorem node_wires (x : Node) (h : wires c + 1 < 2 ^ 32) : wires (addNode x c).2 = wires c + 1 := by
  show (snoc c.plan.nodes x).val.length = _
  rw [snoc_val x h, List.length_append, List.length_singleton]
theorem drawn_wires (u y r k z) (h : wires c + 1 < 2 ^ 32) : wires (drawn u y r k z c).2 = wires c + 1 := by
  unfold drawn drawnAs
  exact node_wires _ h
theorem given_wires (r k t U) (h : wires c + 1 < 2 ^ 32) : wires (given r k t U c).2 = wires c + 1 ∧ (given r k t U c).1.val = wires c :=
  ⟨node_wires (c := need c _) _ h, word_val (n := wires c) (by omega)⟩
theorem shown_wires (r k t b) : wires (addShown r k t b c).2 = wires c := rfl
theorem step_wires (s) : wires (addStep s c).2 = wires c := rfl
theorem told_wires (s) : wires (told s c).2 = wires c := rfl
theorem masked_wires (s y U) (h : wires c + 2 < 2 ^ 32) : wires (masked s y U c).2 = wires c + 2 := by
  have a := drawn_wires (c := c) .Mask y s.ring s.count false (by omega)
  simp only [masked, run_bind, run_pure, step_wires, newNode]
  rw [node_wires _ (by rw [shown_wires, a]; omega), shown_wires, a]
theorem input_wires (j r k t) (h : wires c + 2 < 2 ^ 32) : wires (input j r k t c).2 = wires c + 2 := masked_wires (c := need c _) _ _ _ h
theorem nu_wires (j) (h : wires c + 3 < 2 ^ 32) : wires (nuOf j c).2 = wires c + 3 := by
  have a : wires (source (.Known (word j) 0#u32) .Residue 9#usize c).2 = wires c + 1 := drawn_wires (c := need c _) _ _ _ _ _ (by show wires c + 1 < _; omega)
  simp only [nuOf, run_bind, run_pure]
  rw [input_wires _ _ _ _ (by omega), a]
theorem sums_wires (r x) (h : wires c + 2 < 2 ^ 32) : wires (sumsOf r x c).2 = wires c + 2 := by
  simp only [sumsOf, run_bind, run_pure]
  rw [input_wires _ _ _ _ (by rwa [told_wires]), told_wires]
theorem opened_wires (f U r k) : wires (opened f U r k c).2 = wires c := rfl
theorem coin_wires (r) (h : wires c + 1 < 2 ^ 32) : wires (coin r c).2 = wires c + 1 := by
  simp only [coin, opened_wires, source]
  exact drawn_wires (c := need c _) _ _ _ _ _ h
theorem dealer_wires (r j s) (h : wires c + 6 < 2 ^ 32) : let x := dealer r j s c
    wires x.2 = wires c + 6 ∧ [x.1.left.val, x.1.right.val, x.1.claims.val, x.1.last.val] = List.range' (wires c + 2) 4 := by
  rw [dealer_eq]
  dsimp only
  generalize hc : (listed' _ _ _ _ _).2 = c2
  have e2 : wires c2 = wires c + 2 := hc ▸ masked_wires (c := need c _) _ _ _ (by show wires c + 2 < _; omega)
  obtain ⟨a1, a2⟩ := given_wires (c := c2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32 (by omega)
  generalize given _ _ _ _ c2 = a at *
  obtain ⟨b1, b2⟩ := given_wires (c := a.2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32 (by omega)
  generalize given _ _ _ _ a.2 = b at *
  obtain ⟨c1, c2⟩ := given_wires (c := b.2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32 (by omega)
  generalize given _ _ _ _ b.2 = e at *
  obtain ⟨d1, d2⟩ := given_wires (c := e.2) .K c.plan.terms.slots (word (r + 4)) 0#u32 (by omega)
  generalize given _ _ _ _ e.2 = z at *
  refine ⟨show wires z.2 = _ by omega, ?_⟩
  simp only [List.range', List.cons.injEq, and_true]
  omega
theorem loop_wires {α β : Type} (f : α → Makes β) (k : ℕ) (hf : ∀ a c, wires c + k < 2 ^ 32 → wires (f a c).2 = wires c + k) (l : List α)
    (h : wires c + k * l.length < 2 ^ 32) : wires (l.mapM f c).2 = wires c + k * l.length ∧ (l.mapM f c).1.length = l.length :=
  mapM_inv f l (fun i _ d => wires d = wires c + k * i) c rfl fun i hi a d _ e => by
    have := Nat.mul_le_mul_left k (show i + 1 ≤ l.length from hi)
    rw [Nat.mul_succ] at this
    rw [hf _ _ (by omega), e, Nat.mul_succ, Nat.add_assoc]

theorem link_apart (h : wires c ≤ 2 ^ 31) : RowsApart (link c).2.plan := by
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after
  obtain ⟨a1, a2⟩ := loop_wires (c := c) nuOf 3 (fun j _ => nu_wires j) (ownersOf c.plan) (by omega)
  generalize (ownersOf c.plan).mapM nuOf c = a at *
  have b1 := coin_wires (c := a.2) after (by omega)
  generalize coin after a.2 = b at *
  obtain ⟨s1, s2⟩ := loop_wires (c := b.2) (sumsOf after) 2 (fun x _ => sums_wires after x) a.1 (by omega)
  generalize a.1.mapM (sumsOf after) b.2 = s at *
  have e1 := coin_wires (c := s.2) (after + 2) (by omega)
  generalize coin (after + 2) s.2 = e at *
  obtain ⟨⟨-, -, d2⟩, d3⟩ := mapM_inv (fun x : ℕ × Sums => dealer after x.1 x.2) s.1 (fun i l d => wires d = wires e.2 + 6 * i ∧
    (∀ w ∈ l.flatMap fun y => [y.left.val, y.right.val, y.claims.val, y.last.val], w < wires d) ∧
      (l.flatMap fun y => [y.left.val, y.right.val, y.claims.val, y.last.val]).Nodup) e.2 (by simp) fun i hi l d _ ⟨k1, k2, k3⟩ => by
    obtain ⟨m1, m2⟩ := dealer_wires (c := d) after s.1[i].1 s.1[i].2 (by omega)
    rw [List.flatMap_append, List.flatMap_singleton, m2]
    refine ⟨by omega, fun w hw => ?_, List.nodup_append.2 ⟨k3, List.nodup_range' .., fun w hw w' hw' => ?_⟩⟩
    · rcases List.mem_append.1 hw with hw | hw
      · have := k2 w hw; omega
      · have := List.mem_range'_1.1 hw; omega
    · have := k2 w hw
      have := List.mem_range'_1.1 hw'
      omega
  generalize s.1.mapM (fun x : ℕ × Sums => dealer after x.1 x.2) e.2 = d at *
  rw [RowsApart, dealers]
  dsimp only [Option.elim]
  rwa [vec_val (by omega)]

/-! ## Lines -/
theorem input_lines (j r k t) : (input j r k t c).2.plan.lines = c.plan.lines := rfl
theorem source_lines (y r k) : (source y r k c).2.plan.lines = c.plan.lines := rfl
theorem given_lines (r k t U) : (given r k t U c).2.plan.lines = c.plan.lines := rfl
theorem nu_lines (j) : (nuOf j c).2.plan.lines = c.plan.lines := by simp only [nuOf, run_bind, run_pure, input_lines, source_lines]
theorem sums_lines (r x) : (sumsOf r x c).2.plan.lines = c.plan.lines := by simp only [sumsOf, run_bind, run_pure, input_lines, told_lines]
theorem opened_lines (f U r k) : ∃ L, (opened f U r k c).2.plan.lines = snoc c.plan.lines L := ⟨_, rfl⟩
theorem coin_lines (r) (h : c.plan.lines.val.length + 1 < 2 ^ 32) : (coin r c).2.plan.lines.val.length = c.plan.lines.val.length + 1 := by
  obtain ⟨L, e⟩ := opened_lines (c := (source .All .K 1#usize c).2) ⟨vec [], some (source .All .K 1#usize c).1, none⟩ c.plan.parties.narrow (word r) 8
  simp only [coin, e, source_lines]
  rw [snoc_val L h, List.length_append, List.length_singleton]
theorem loop_lines {α β : Type} (f : α → Makes β) (hf : ∀ a c, (f a c).2.plan.lines = c.plan.lines) (l : List α) :
    (l.mapM f c).2.plan.lines = c.plan.lines ∧ (l.mapM f c).1.length = l.length :=
  mapM_inv f l (fun _ _ d => d.plan.lines = c.plan.lines) c rfl fun _ _ _ _ _ e => (hf ..).trans e
theorem Lined.mono {P P' : Plan} {d} (h : Lined P d) (e : P.lines.val ⊆ P'.lines.val) : Lined P' d :=
  ⟨h.1.imp fun _ a => ⟨e a.1, a.2⟩, h.2.imp fun _ a => ⟨e a.1, a.2⟩⟩
theorem dealer_lines (r j s) (h : c.plan.lines.val.length + 2 < 2 ^ 32) : let x := dealer r j s c
    x.2.plan.lines.val.length = c.plan.lines.val.length + 2 ∧ c.plan.lines.val ⊆ x.2.plan.lines.val ∧ Lined x.2.plan x.1 := by
  rw [dealer_eq]
  simp only [addLine, given_lines, listed', masked_lines, Lined]
  rw [show ∀ p, (need c p).plan.lines = c.plan.lines from fun _ => rfl, snoc_val _ (by rw [snoc_val _ (by omega)]; simpa using h),
    snoc_val _ (by omega)]
  refine ⟨by simp, fun x hx => by simp [hx], ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl, rfl,
    vec_val (by simp), rfl, rfl, rfl, rfl⟩, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, vec_nil, rfl, rfl, rfl, rfl⟩
theorem link_lines (h : c.plan.lines.val.length ≤ 2 ^ 31) : ∀ d ∈ dealers (link c).2.plan, Lined (link c).2.plan d := by
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after
  obtain ⟨a1, a2⟩ := loop_lines (c := c) nuOf (fun j _ => nu_lines j) (ownersOf c.plan)
  generalize (ownersOf c.plan).mapM nuOf c = a at *
  have b1 := coin_lines (c := a.2) after (by rw [a1]; omega)
  generalize coin after a.2 = b at *
  obtain ⟨s1, s2⟩ := loop_lines (c := b.2) (sumsOf after) (fun x _ => sums_lines after x) a.1
  generalize a.1.mapM (sumsOf after) b.2 = s at *
  have e1 := coin_lines (c := s.2) (after + 2) (by rw [s1, b1, a1]; omega)
  generalize coin (after + 2) s.2 = e at *
  rw [s1, b1, a1] at e1
  obtain ⟨⟨-, d2⟩, d3⟩ := mapM_inv (fun x : ℕ × Sums => dealer after x.1 x.2) s.1 (fun i l d =>
    d.plan.lines.val.length = e.2.plan.lines.val.length + 2 * i ∧ ∀ y ∈ l, Lined d.plan y) e.2 (by simp) fun i hi l d _ ⟨k1, k2⟩ => by
    obtain ⟨m1, m2, m3⟩ := dealer_lines (c := d) after s.1[i].1 s.1[i].2 (by omega)
    refine ⟨by omega, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact (k2 y hy).mono m2
    · exact List.mem_singleton.1 hy ▸ m3
  generalize s.1.mapM (fun x : ℕ × Sums => dealer after x.1 x.2) e.2 = d at *
  rw [dealers]
  dsimp only [Option.elim]
  rwa [vec_val (by omega)]

theorem closed_link (h : Built c n) : (closed c).plan.link = (linked (opening c)).plan.link ∧
    (closed c).plan.lines = (linked (opening c)).plan.lines := by
  have hn := h.lt
  obtain ⟨i1, -⟩ := linked_spec h
  unfold closed
  generalize linked (opening c) = d at *
  have w1 := weighedOf_le i1.1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (by omega)
  have x := checked_spec (c := weigh d) (n := n + 2 ^ 20 + 1) ((weigh_inv i1).mono (by omega) (by omega)) (by omega) (by omega)
  exact ⟨x.link, x.lines⟩

theorem _root_.Refine.SeedEngine.Batch.Proof.builtApart_holds : BuiltApart := by
  intro c n h P e
  obtain ⟨-, -, -, rfl⟩ := finish_some e
  have a : RowsApart (linked (opening c)).plan := by
    unfold linked
    split
    · exact link_apart (h.sound.lengths.1.trans h.lt.le)
    · rw [RowsApart, dealers, show (opening c).plan.link = none from h.unclosed.1]; simp
  rwa [RowsApart, dealers, (closed_link h).1]
theorem _root_.Refine.SeedEngine.Batch.Proof.builtLines_holds : BuiltLines := by
  intro c n h P e d hd
  obtain ⟨-, -, -, rfl⟩ := finish_some e
  have a : ∀ d ∈ dealers (linked (opening c)).plan, Lined (linked (opening c)).plan d := by
    unfold linked
    split
    · refine link_lines (le_trans ?_ (h.sound.sums.2.2.1.trans h.lt.le))
      exact (List.length_map _).symm.trans_le (List.length_le_sum_of_one_le _ fun x hx => by
        obtain ⟨L, -, rfl⟩ := List.mem_map.1 hx
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    · rw [dealers, show (opening c).plan.link = none from h.unclosed.1]; simp
  rw [dealers, (closed_link h).1] at hd
  exact (a d hd).mono (by rewrite [(closed_link h).2]; exact List.Subset.refl _)

end Refine.SeedEngine.Batch.Build
