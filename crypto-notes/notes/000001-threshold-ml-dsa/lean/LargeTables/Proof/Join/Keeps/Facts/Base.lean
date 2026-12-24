import LargeTables.Proof.Join.Keeps.Tidy

/-! # What follows from the invariant -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {s s' : F.Home × F.setting.Func} {f : F.setting.Func}
theorem degree_lt (ok : Setup F X C C') (U : Finset F.σ) : #C' + #U - 1 < #(univ : Finset p.Party) := by
  have h : 2 * (p.f + Fintype.card F.σ - 1) + 1 ≤ Fintype.card p.Party := ok.frame.engine.holders
  have := card_le_univ U
  rw [ok.sets.2, card_univ]; omega
/-- Some holder is honest. -/
theorem exists_honest (ok : Setup F X C C') : ∃ j, j ∉ C := by
  by_contra h
  have h1 : C = univ := eq_univ_iff_forall.2 fun j => by_contra fun hj => h ⟨j, hj⟩
  have h2 := card_le_card ok.sets.1
  have h3 := degree_lt ok {F.base}
  rw [h1] at h2; simp only [card_singleton] at h3; omega
theorem orderOf_eq {j n rid} {B : F.setting.Record} {o x} (a : f.joined j n = some rid) (b : f.records rid = some B) (e : B.x = .inl (o, x)) :
    orderOf f j n = some o := by simp [orderOf, a, b, e]
theorem orderOf_some {j n o} (h : orderOf f j n = some o) : ∃ rid B x, f.joined j n = some rid ∧ f.records rid = some B ∧ B.x = .inl (o, x) := by
  simp only [orderOf, Option.bind_eq_some_iff] at h
  obtain ⟨B, ⟨rid, a, b⟩, e⟩ := h
  rcases hx : (B.x : F.Order × (p.Party → F.Dg) ⊕ Bytes) with x | x <;> rw [hx] at e
  · obtain rfl : x.1 = o := by simpa using e
    exact ⟨rid, B, x.2, a, b, hx⟩
  · simp at e
theorem Holds.passed {j o g} (t : Tidy C C' X M f) (h : Holds f j o g) : Passed f o g := by
  obtain ⟨n, a, b⟩ := h
  obtain ⟨rid, B, x, a₁, a₂, a₃⟩ := orderOf_some a
  obtain ⟨rid', B', b₁, b₂, b₃⟩ := t.passed j n g b
  obtain rfl : rid = rid' := Option.some.inj (a₁.symm.trans b₁)
  obtain rfl : B = B' := Option.some.inj (a₂.symm.trans b₂)
  exact ⟨rid, B, x, a₂, a₃, b₃⟩
/-- A digest belongs to one order. -/
theorem Passed.order {o o' g} (t : Tidy C C' X M f) (h : Passed f o g) (h' : Passed f o' g) : o = o' := by
  obtain ⟨rid, B, x, a₁, a₂, a₃⟩ := h
  obtain ⟨rid', B', x', b₁, b₂, b₃⟩ := h'
  obtain rfl := t.alone rid rid' B B' g a₁ b₁ a₃ b₃
  obtain rfl : B = B' := Option.some.inj (a₁.symm.trans b₁)
  exact congrArg Prod.fst (Sum.inl.inj (a₂.symm.trans b₂))
/-- A holder with private values in a record has a run on its order. -/
theorem Tidy.run (t : Tidy C C' X M f) {rid B o x i} (a : f.records rid = some B) (e : B.x = .inl (o, x)) (hi : (B.priv i).isSome) :
    ∃ n, f.joined i n = some rid ∧ orderOf f i n = some o :=
  let ⟨n, hn⟩ := ((t.record rid B a).2.2 i hi).1; ⟨n, hn, orderOf_eq hn a e⟩
theorem Tidy.some_run (t : Tidy C C' X M f) {rid B o x} (a : f.records rid = some B) (e : B.x = .inl (o, x)) :
    ∃ i n, i ∉ C ∧ f.joined i n = some rid ∧ orderOf f i n = some o :=
  let ⟨i, hi⟩ := (t.record rid B a).2.1; let ⟨n, h₁, h₂⟩ := t.run a e hi; ⟨i, n, (t.joined i n rid h₁).1, h₁, h₂⟩
theorem Tidy.program (t : Tidy C C' X M f) {rid B o x} (a : f.records rid = some B) (e : B.x = .inl (o, x)) : X.program o = some B.prog := by
  obtain ⟨x', e', h⟩ := (t.record rid B a).1
  obtain rfl : (o, x) = x' := Sum.inl.inj (e.symm.trans e')
  exact h
/-- A record that all honest holders have joined is the only one of its kind. -/
theorem Reach.one_record (ok : Setup F X C C') (h : Reach C C' X M k₀ s) {rid rid' B B' x x'} (a : s.2.records rid = some B) (b : s.2.records rid' = some B')
    (ex : B.x = .inl (.first, x)) (ex' : B'.x = .inl (.first, x')) (all : ∀ j ∉ C, (B.priv j).isSome) : rid = rid' := by
  obtain ⟨i, n', hi, b₁, b₂⟩ := h.1.some_run b ex'
  obtain ⟨n, a₁, a₂⟩ := h.1.run a ex (all i hi)
  obtain rfl := h.2.firsts i n n' a₂ b₂
  exact Option.some.inj (a₁.symm.trans b₁)
theorem Reach.one_record₂ (h : Reach C C' X M k₀ s) {rid rid' B B' g o x g' o' x'} (a : s.2.records rid = some B) (b : s.2.records rid' = some B')
    (ex : B.x = .inl (.second g o, x)) (ex' : B'.x = .inl (.second g' o', x')) (all : ∀ j ∉ C, (B.priv j).isSome) : rid = rid' := by
  obtain ⟨i, n', hi, b₁, b₂⟩ := h.1.some_run b ex'
  obtain ⟨n, a₁, a₂⟩ := h.1.run a ex (all i hi)
  obtain rfl := h.2.seconds i n n' _ _ _ _ a₂ b₂
  exact Option.some.inj (a₁.symm.trans b₁)
/-- At most one first batch and one second batch pass, and the second one carries the first. -/
theorem Reach.one_first (ok : Setup F X C C') (h : Reach C C' X M k₀ s) {g g'} (a : Passed s.2 .first g) (b : Passed s.2 .first g') : g = g' := by
  obtain ⟨rid, B, x, a₁, a₂, a₃⟩ := a
  obtain ⟨rid', B', x', b₁, b₂, b₃⟩ := b
  obtain rfl := h.one_record ok a₁ b₁ a₂ b₂ (h.1.first rid B g a₁ a₃).1
  obtain rfl : B = B' := Option.some.inj (a₁.symm.trans b₁)
  exact Option.some.inj (a₃.symm.trans b₃)
theorem Reach.one_second (ok : Setup F X C C') (h : Reach C C' X M k₀ s) {g o g₂ g' o' g₂'} (a : Passed s.2 (.second g o) g₂) (b : Passed s.2 (.second g' o') g₂') :
    g = g' ∧ o = o' ∧ g₂ = g₂' := by
  obtain ⟨rid, B, x, a₁, a₂, a₃⟩ := a
  obtain ⟨rid', B', x', b₁, b₂, b₃⟩ := b
  obtain rfl := h.one_record₂ a₁ b₁ a₂ b₂ (h.1.first rid B g₂ a₁ a₃).1
  obtain rfl : B = B' := Option.some.inj (a₁.symm.trans b₁)
  have e := congrArg Prod.fst (Sum.inl.inj (a₂.symm.trans b₂))
  simp only [Order.second.injEq] at e
  exact ⟨e.1, e.2, Option.some.inj (a₃.symm.trans b₃)⟩
theorem Reach.second_first (h : Reach C C' X M k₀ s) {rid B g o x} (a : s.2.records rid = some B) (ex : B.x = .inl (.second g o, x)) : Passed s.2 .first g :=
  let ⟨i, n, _, _, b⟩ := h.1.some_run a ex; (h.2.carries i n g o b).passed h.1
/-- New slots on outputs, as values. -/
def reset (new : (ρ : Rg) → (x : F.Wires ρ) → Option (F.σ → (F.kind ρ).P)) (w : F.setting.Vals) : F.setting.Vals := (fun ρ x => (new ρ x).getD (w.1 ρ x), w.2)
theorem outs_eq {g} {o} (h : f.made g = some o) (j : p.Party) : f.outs j g = o j := by simp [Func.outs, h]
theorem point_outs {g} {P : F.setting.Program} {w y} (h : f.made g = some (P.outs C' w y)) {ρ x} (ho : P.output ρ x) (j : p.Party) :
    point (f.outs j g) ρ x = (F.kind ρ).fill (P.shape ρ x).used C' (w.1 ρ x) (y ρ x) j := by
  simp [point, outs_eq h, Program.outs, ho]
theorem refill_outs {g} {P : F.setting.Program} {w y} (hc : #C' = p.f) (h : f.made g = some (P.outs C' w y)) (new) :
    refill C' f g new = P.outs C' (reset new w) y := by
  funext j ρ x
  by_cases ho : P.output ρ x
  · have e : ∀ m, (F.kind ρ).fill (P.shape ρ x).used C' m (fun l => point (f.outs l g) ρ x) = (F.kind ρ).fill (P.shape ρ x).used C' m (y ρ x) :=
      fun m => Ring.fill_congr (fun _ _ => rfl) fun l hl => by rw [point_outs h ho, Ring.fill_mem _ _ _ hl]
    rw [refill, outs_eq h]
    simp only [Program.outs, ho, if_true, Option.map_some, reset, e]
    cases new ρ x <;> rfl
  · rw [refill, outs_eq h]; simp [Program.outs, ho]
/-- The slots of an output, read back from its points. -/
theorem slotsAt_outs (ok : Setup F X C C') {g} {P : F.setting.Program} {w y} (h : f.made g = some (P.outs C' w y)) {ρ x a} (ho : P.output ρ x)
    (ha : a ∈ (P.shape ρ x).used) : slotsAt f g ρ x a = w.1 ρ x a := by
  obtain ⟨m, e, hm⟩ := Ring.has_fill (k := (F.kind ρ).toRing) (P.shape ρ x).used C' (w.1 ρ x) (y ρ x) univ
  rw [slotsAt, funext (point_outs h ho), hm.extend subset_rfl (degree_lt ok _), e a ha]
/-- All outputs are fixed by slots and points of C'. -/
theorem Reach.filled (ok : Setup F X C C') (hw : Rewrites C' M.change) (h : Reach C C' X M k₀ s) {rid B g} (a : s.2.records rid = some B) (b : B.first = some g) :
    ∃ w y, s.2.made g = some (B.prog.outs C' w y) := by
  obtain ⟨piece, shift, y, -, -, c⟩ := (h.1.first rid B g a b).2
  dsimp only at c
  split_ifs at c
  · obtain ⟨f₀, c₁, c₂⟩ := c
    obtain ⟨new, e | e⟩ := hw f₀ g
    · exact ⟨_, y, by rw [c₂, e]; simp only [update_self]; rw [refill_outs ok.sets.2 c₁]⟩
    · exact ⟨_, y, by rw [c₂, e, c₁]⟩
  · exact ⟨_, y, c⟩
theorem Grows.outs (gr : Grows M s s') {g} (h : (s.2.made g).isSome) (j : p.Party) : s'.2.outs j g = s.2.outs j g := by
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 h
  rw [outs_eq e, outs_eq (gr.made g o e)]
theorem Grows.passes (gr : Grows M s s') {o g} (h : Passed s.2 o g) : Passed s'.2 o g := by
  obtain ⟨rid, B, x, a₁, a₂, a₃⟩ := h
  obtain ⟨B', b, -, -, -, e⟩ := gr.records rid B a₁
  exact ⟨rid, B, x, e g a₃ ▸ b, a₂, a₃⟩
theorem Reach.made_of (ok : Setup F X C C') (hw : Rewrites C' M.change) (h : Reach C C' X M k₀ s) {o g} (a : Passed s.2 o g) : (s.2.made g).isSome := by
  obtain ⟨rid, B, x, a₁, -, a₃⟩ := a
  obtain ⟨w, y, e⟩ := h.filled ok hw a₁ a₃
  simp [e]
/-- The outputs of the first batch, once the key is set. -/
theorem Reach.first_outs (ok : Setup F X C C') {dealer key} (h : Reach C C' X (star C' dealer key) k₀ s) {g} (a : Passed s.2 .first g) :
    ∃ w y, s.2.made g = some ((F.firstBatch.program (X .first)).outs C' w y) ∧ ∀ e, w.1 .long (.equal e) = fun _ => ((coefficient key.2 e + 4 : ℤ) : F.long.P) := by
  obtain ⟨rid, B, x, a₁, a₂, a₃⟩ := a
  obtain ⟨piece, shift, y, -, -, c⟩ := (h.1.first rid B g a₁ a₃).2
  have pr : F.firstBatch.program (X .first) = B.prog := Option.some.inj (h.1.program a₁ a₂)
  dsimp only at c
  rw [if_pos ⟨x, a₂⟩] at c
  obtain ⟨f₀, c₁, c₂⟩ := c
  refine ⟨_, y, by rw [c₂, pr]; simp only [star, setKey, update_self]; rw [refill_outs ok.sets.2 c₁], fun e => rfl⟩
/-- The given wires of a batch of attempts hold the key, with 4 added if it was generated. -/
theorem Reach.key_values (ok : Setup F X C C') {dealer key} (h : Reach C C' X (star C' dealer key) (shownKey key) s) {rid B kid n x} (a : s.2.records rid = some B)
    (ex : B.x = .inl (.attempts kid n, x)) (e : Entry) (z : F.σ) : (B.prog.shape .short (.key e)).values univ (givenOf s.2 B.prog .short (.key e)) z =
      ((coefficient key.2 e + if kid.isSome then 4 else 0 : ℤ) : F.short.P) ∧ kid.isSome = !dealer := by
  obtain ⟨i, m, -, -, b⟩ := h.1.some_run a ex
  have st := h.2.items i m kid n (.inl b)
  have pr : (F.attempts kid n).program (X (.attempts kid n)) = B.prog := by
    have := h.1.program a ex
    simp only [Rules.program, sketch] at this
    split_ifs at this
    · exact Option.some.inj this
    · simp at this
  have us : (F.shape .short .plain).used = univ := (ok.frame.shapes .short .plain).1
  have ul : (F.shape .long .plain).used = univ := (ok.frame.shapes .long .plain).1
  have sh : B.prog.shape .short (.key e) = F.shape .short .plain := by rw [← pr]; rfl
  rw [sh, Ring.Shape.values_on _ _ _ (us ▸ mem_univ z)]
  cases dealer
  · obtain ⟨-, g, o, g₂, rfl, h₁, -⟩ := (h.2.made rfl).2.2 i kid st
    obtain ⟨w, y, c, v⟩ := h.first_outs ok (h₁.passed h.1)
    have out : (F.firstBatch.program (X .first)).output .long (.equal e) := ⟨_, rfl, rfl⟩
    have gv : givenOf s.2 B.prog .short (.key e) = fun j => F.cut.map (point (s.2.outs j g) .long (.equal e)) := by
      funext j
      have ro : B.prog.role .short (.key e) = .carried .long g (.equal e) F.cut := by rw [← pr]; rfl
      have sl : (F.firstBatch.program (X .first)).shape .long (.equal e) = F.shape .long .plain := rfl
      simp [givenOf, Program.given, ro, sh, point, outs_eq c, Program.outs, out, sl, us, ul]
    refine ⟨?_, rfl⟩
    rw [gv]
    refine (Ring.Map.extend F.cut univ _ z).trans ?_
    have := slotsAt_outs ok c out (a := z) (show z ∈ (F.shape .long .plain).used from ul ▸ mem_univ z)
    rw [slotsAt] at this
    exact (congrArg F.cut.map (this.trans (congrFun (v e) z))).trans (ok.frame.cut _)
  · obtain ⟨-, -, -, -, c | ⟨c, -, ring, hr⟩⟩ := h.2.dealt key rfl
    · rw [c.1 i] at st; cases st
    · obtain rfl : kid = none := by rw [c i] at st; cases st; rfl
      have gv : givenOf s.2 B.prog .short (.key e) = F.short.fill univ C' (fun _ => (coefficient key.2 e : ℤ)) (ring e) := by
        funext j
        have ro : B.prog.role .short (.key e) = .stored e := by rw [← pr]; rfl
        simp [givenOf, Program.given, ro, sh, us, hr e]
      obtain ⟨m', e', hm⟩ := Ring.has_fill (k := F.short.toRing) univ C' (fun _ => (coefficient key.2 e : ℤ)) (ring e) univ
      refine ⟨?_, rfl⟩
      rw [gv]
      exact (hm.extend subset_rfl (degree_lt ok _) z).trans ((e' z (mem_univ z)).trans (by simp))
/-- A state that is not sound stays so. -/
theorem Reach.sound_of (ok : Setup F X C C') (hw : Rewrites C' M.change) {dealer key} (hM : M.dealt.isSome = dealer) (h : Reach C C' X M k₀ s)
    (m : Moves C C' N X M k₀ s s') (b : Sound key dealer s'.2 s'.1) : Sound key dealer s.2 s.1 := by
  have gr := h.grows ok hw m
  cases dealer
  · have none : M.dealt = none := by simpa using hM
    obtain ⟨b₁, b₂, b₃⟩ := b.resolve_left (by simp)
    refine .inr ⟨fun rid B g o x a ex => ?_, fun sd => ⟨(b₂ (gr.flags.1 sd)).1, fun g o g₂ a e => ?_⟩, fun k hk => ?_⟩
    · obtain ⟨B', c, e, -⟩ := gr.records rid B a
      rw [b₁ rid B' g o x c (e.trans ex), trueOpened, trueOpened, funext fun l => congrArg firstList (gr.outs (h.made_of ok hw (h.second_first a ex)) l)]
    · rw [← (b₂ (gr.flags.1 sd)).2 g o g₂ (gr.passes a) e, slotsAt, slotsAt]
      simp only [gr.outs (h.made_of ok hw a)]
    · exact ⟨(b₃ k (gr.key none k hk)).1, fun sp => (b₃ k (gr.key none k hk)).2 (gr.flags.2 sp)⟩
  · exact .inl rfl

end LargeTables.Run.Over
