import LargeTables.Proof.Join.Keeps.Facts
import LargeTables.Proof.Join.Values

/-! # A sound end is good, and keys are short -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
variable {s : F.Home × F.setting.Func} {key : KeyOnly.Key}

theorem map_lagrange {ι R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (x : ι → R) (T : Finset ι) (v : ι → R) (z : R) :
    e (lagrange x T v z) = lagrange (fun i => e (x i)) T (fun i => e (v i)) (e z) := by
  have inv (a : R) : e (Ring.inverse a) = Ring.inverse (e a) := by
    by_cases h : IsUnit a
    · obtain ⟨u, rfl⟩ := h
      rw [Ring.inverse_unit]
      exact (Ring.inverse_unit (Units.map (e : R →* S) u)).symm
    · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ fun h' => h (by simpa using h'.map e.symm), map_zero]
  simp only [lagrange, map_sum, map_mul, map_prod, map_sub, inv]
theorem toQ_fill (ok : F.Ok) (B : Finset p.Party) (m : F.σ → F.res.P) (y : p.Party → F.res.P) (j : p.Party) :
    F.toQ (F.res.fill univ B m y j) = lagrange (Sum.elim F.slotsQ.a F.ptsQ.x) (univ.disjSum B) (Sum.elim (fun z => F.toQ (m z)) fun l => F.toQ (y l)) (F.ptsQ.x j) := by
  rw [Ring.fill, map_lagrange, ok.residues.2.2.1]
  congr 1 <;> funext u <;> cases u <;> simp [ok.residues.2.2.1, ok.residues.2.2.2]

/-- The program and the values of a batch that has passed. -/
theorem Reach.came (h : Reach C C' X M k₀ s) {o g} (a : Passed s.2 o g) : ∃ (B : F.setting.Record) (t : F.Sketch) (x : _), F.sketch o = some t ∧
    B.prog = t.program (X o) ∧ B.x = .inl (o, x) ∧ Came C' M s.2 g B := by
  obtain ⟨rid, B, x, hB, ex, e⟩ := a
  obtain ⟨⟨x', ex', hp⟩, -⟩ := h.1.record rid B hB
  obtain rfl : x' = (o, x) := Sum.inl.inj (ex'.symm.trans ex)
  obtain ⟨t, ht, et⟩ := Option.map_eq_some_iff.1 hp
  exact ⟨B, t, x, ht, et.symm, ex, (h.1.first rid B g hB e).2⟩

/-- The points of Γ are true. -/
theorem Reach.gram_points (ok : Setup F X C C') {dealer} (h : Reach C C' X (star C' dealer key) k₀ s) {g} (a : Passed s.2 .first g) (k) (j : p.Party) :
    point (s.2.outs j g) .long (.gram k) = F.long.fill {F.base} C' (fun _ => ((MoulinTables.gram key.2 k : ℤ) : F.long.P)) (fun l => point (s.2.outs l g) .long (.gram k)) j := by
  obtain ⟨B, t, x, ht, hp, ex, piece, shift, y, -, -, c⟩ := h.came a
  obtain rfl : F.firstBatch = t := Option.some.inj ht
  rw [if_pos ⟨x, ex⟩] at c
  obtain ⟨f₀, e₀, e⟩ := c
  simp only [star, setKey, update_self] at e
  rw [refill_outs ok.sets.2 e₀] at e
  have out : B.prog.output .long (.gram k) := by rw [hp]; exact ⟨_, rfl, rfl⟩
  have used : (B.prog.shape .long (.gram k)).used = {F.base} := by rw [hp]; exact (ok.frame.shapes .long .one).1
  simp only [point_outs e out, used]
  exact congrFun (Ring.fill_congr (fun _ _ => rfl) fun l hl => (Ring.fill_mem _ _ _ hl).symm) j

/-- The points of the turns are true, if the copy modulo q is. -/
theorem Reach.turn_points (ok : Setup F X C C') (h : Reach C C' X M k₀ s) {g o g₂} (a : Passed s.2 (.second g o) g₂) {u : Pair}
    (hc : ∀ e, F.toQ (slotsAt s.2 g₂ .res (.copy e) F.base) = coefficient u e) (ς : Fin F.κz) (j : p.Party) :
    (fun i => F.toQ (point (s.2.outs j g₂) .res (.turn ς i))) = Wire.bundled (R := F.rings) C' (modq (rot (ς.val : ZMod 512) u.1))
      (fun l i => F.toQ (point (s.2.outs l g₂) .res (.turn ς i))) j := by
  obtain ⟨B, t, x, ht, hp, ex, piece, shift, y, hs, hpc, c⟩ := h.came a
  obtain rfl : F.secondBatch g o = t := Option.some.inj ht
  rw [if_neg fun ⟨x', e⟩ => by cases ex.symm.trans e] at c
  have sane : B.prog.Sane := hp ▸ sane_sketch ok.frame (o := .second g o) rfl _
  have hw := begins_start sane C' (givenOf s.2 B.prog) (fun j => (B.priv j).getD 0) hpc hs
  simp only [valuesOf] at c
  generalize B.prog.start C' (givenOf s.2 B.prog) (fun j => (B.priv j).getD 0) piece shift = w at hw c
  rw [hp] at hw c
  have copy (e) : copyOf w o e = coefficient u e := by
    rw [← hc e, slotsAt_outs ok c (ρ := .res) (x := .copy e) ⟨_, rfl, rfl⟩ ((ok.frame.shapes .res .plain).1.ge (mem_univ _)),
      second_copy ok.frame hw, RingEquiv.apply_symm_apply]
  funext i
  by_cases hi : F.κz ∣ i.val
  · have made : (F.secondBatch g o).made .res (.turn ς i) = some (.low, _, true) := if_pos hi
    have out : ((F.secondBatch g o).program (X (.second g o))).output .res (.turn ς i) := ⟨_, made, rfl⟩
    have used : (((F.secondBatch g o).program (X (.second g o))).shape .res (.turn ς i)).used = univ := by
      simp only [Sketch.program, made]; exact (ok.frame.shapes .res .low).1
    simp only [Wire.bundled, if_pos hi, point_outs c out, used]
    rw [show F.toQ _ = _ from congrArg F.toQ (congrFun (Ring.fill_congr (m' := _) (fun _ _ => rfl) fun l hl => (Ring.fill_mem univ _ (y .res (.turn ς i)) hl).symm) j),
      toQ_fill ok.frame, second_turn ok.frame hw ς hi, modq_rot]
    simp only [RingEquiv.apply_symm_apply, copy]
    rfl
  · have none (l) : point (s.2.outs l g₂) .res (.turn ς i) = 0 := by
      have made : (F.secondBatch g o).made .res (.turn ς i) = none := if_neg hi
      simp [point, Func.outs, c, Program.outs, Sketch.program, made]
    simp only [Wire.bundled, if_neg hi, none, map_zero]

/-- The stored points of a key whose copy is true. -/
theorem Reach.keyOf_true (ok : Setup F X C C') {dealer} (h : Reach C C' X (star C' dealer key) k₀ s) {g o g₂} (a : Passed s.2 .first g)
    (b : Passed s.2 (.second g o) g₂) (hc : ∀ e, F.toQ (slotsAt s.2 g₂ .res (.copy e) F.base) = coefficient key.2 e) (j : p.Party) :
    keyOf (s.2.outs j g) (s.2.outs j g₂) = keyPoints C' key.2 (fun l => keyOf (s.2.outs l g) (s.2.outs l g₂)) j := by
  simp only [keyOf, keyPoints]
  congr 1
  · funext ς; exact h.turn_points ok b hc ς j
  · funext k; exact h.gram_points ok a k j

theorem Reach.key_true (ok : Setup F X C C') (h : Reach C C' X (star C' false key) k₀ s) (sound : Sound key false s.2 s.1) (seeded : s.1.seeded) {g o g₂}
    (a : Passed s.2 .first g) (b : Passed s.2 (.second g o) g₂) (j) :
    keyOf (s.2.outs j g) (s.2.outs j g₂) = keyPoints C' key.2 (fun c => keyOf (s.2.outs c g) (s.2.outs c g₂)) j :=
  h.keyOf_true ok a b (((sound.resolve_left (by simp)).2.1 seeded).2 _ _ _ b) j

theorem Reach.good (ok : Setup F X C C') (h : Reach C C' X (star C' false key) k₀ s) (short : Short key) (b : Sound key false s.2 s.1) : s.1.Good C C' := by
  intro k hk
  obtain ⟨-, b₂, b₃⟩ := b.resolve_left (by simp)
  obtain ⟨rfl, split⟩ := b₃ k hk
  obtain ⟨-, some', all⟩ := h.2.made rfl
  obtain ⟨j₀, g₀, st₀⟩ := some' (.inl (by rw [hk]; simp))
  obtain ⟨seeded, g, o, g₂, -, p₁, p₂, -⟩ := all j₀ _ st₀
  obtain ⟨test, copy⟩ := b₂ seeded
  refine ⟨split, fun j j' a a' st st' => ?_, key.2, fun l => keyOf (s.2.outs l g) (s.2.outs l g₂), short.1, short.2, test, rfl, fun j _ kid st => ?_⟩
  · obtain ⟨-, u, -, -, rfl, q, -⟩ := all j _ st
    obtain ⟨-, u', -, -, rfl, q', -⟩ := all j' _ st'
    rw [h.one_first ok (q.passed h.1) (q'.passed h.1)]
  · obtain ⟨-, u, o', u₂, -, -, q₂, e⟩ := all j _ st
    obtain ⟨rfl, rfl, rfl⟩ := h.one_second ok (q₂.passed h.1) (p₂.passed h.1)
    rw [e]; exact h.keyOf_true ok (p₁.passed h.1) (p₂.passed h.1) (copy _ _ _ (p₂.passed h.1)) j

end LargeTables.Run.Over
namespace LargeTables.Run
open Common Over Finset

theorem soundGood : SoundGood := fun _ _ _ _ _ _ _ key _ P ok short _ h t r hr b =>
  Reach.good ok ((reach_runM ok false key P).mem h t r hr) short b

theorem mem_each {β : Type} {S : β → Prop} : ∀ {n : ℕ} {f : Fin n → PMF β}, (∀ i, ∀ b ∈ (f i).support, S b) → ∀ v ∈ (each n f).support, ∀ i, S (v i)
  | 0, _, _, _, _, i => i.elim0
  | n + 1, f, h, v, hv, i => by
    simp only [each, bind, PMF.mem_support_bind_iff, pure, PMF.support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨a, ha, u, hu, rfl⟩ := hv
    exact Fin.cases (h 0 a ha) (mem_each (fun i => h i.succ) u hu) i
theorem size_le {n : ℕ} {v : Fin n → ℤ} (h : ∀ i, -4 ≤ v i ∧ v i ≤ 4) : size v ≤ 4 := Finset.sup_le fun i _ => by have := h i; omega

theorem keysShort : KeysShort := by
  intro p F dealer ok key hk
  cases dealer
  · simp only [keyLaw, KeyOnly.ideal, indep₂, Bool.false_eq_true, if_false, bind, PMF.mem_support_bind_iff, pure, PMF.support_pure, Set.mem_singleton_iff] at hk
    obtain ⟨a, -, _, ⟨u, hu, v, hv, rfl⟩, rfl⟩ := hk
    have one : ∀ b ∈ ((unif (Fin F.key.drawn → MoulinCores.Circuits.Bit)).map fun b => (F.key.value b : ℤ) - 4).support, -4 ≤ b ∧ b ≤ 4 := fun b hb => by
      obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
      have := ok.circuits.2.2.2.1.2.1 c; omega
    exact ⟨size_le (mem_each (fun _ => one) u hu), size_le (mem_each (fun _ => one) v hv)⟩
  · simp only [keyLaw, KeyOnly.ideal, Stock.key, boxInt, if_true, bind, PMF.mem_support_bind_iff, pure, PMF.support_pure, Set.mem_singleton_iff,
      PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hk
    obtain ⟨a, -, _, ⟨_, ⟨u, -, rfl⟩, _, ⟨v, -, rfl⟩, rfl⟩, rfl⟩ := hk
    exact ⟨size_le fun i => by have := (u i).2; dsimp only; omega, size_le fun i => by have := (v i).2; dsimp only; omega⟩

end LargeTables.Run
