import LargeTables.Witness.Honest.Steps
import LargeTables.Proof.Join.Bad.True

/-! # Key generation at one point: the first batch -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame Over Over.Bad
open MoulinTables (KeyTest gram)
open MoulinCores (sideSquares)
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {X : F.Rules} {C' : Finset p.Party} {key : KeyOnly.Key}

/-- Each value from 0 to 8 has input bits. -/
theorem exists_bits {c : KeyGates} (h : c.Ok) {v : ℕ} (hv : v ≤ 8) : ∃ b, c.value b = v := by
  by_contra! no
  let μ := (unif (Fin c.drawn → Bit)).map c.value
  have off (u) (hu : u ∉ (range 9).erase v) : μ u = 0 := by
    refine (PMF.apply_eq_zero_iff _ _).2 fun m => ?_
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact hu (mem_erase.2 ⟨no b, mem_range.2 (Nat.lt_succ_of_le (h.2.1 b))⟩)
  have one : ∑ u ∈ (range 9).erase v, (μ u).toReal = 1 := by
    have e : ∑' u, μ u = ∑ u ∈ (range 9).erase v, μ u := tsum_eq_sum off
    rw [← ENNReal.toReal_sum fun u _ => μ.apply_ne_top u, ← e, μ.tsum_coe, ENNReal.toReal_one]
  have := sum_le_card_nsmul ((range 9).erase v) (fun u => (μ u).toReal) _ fun u _ => h.2.2 u
  rw [one, card_erase_of_mem (mem_range.2 (Nat.lt_succ_of_le hv)), card_range] at this
  norm_num at this
/-- A start in the sense of Starts is one in the sense of Begins. -/
theorem Starts.begins {G : Setting} {P : G.Program} (hP : P.Sane) {t mem priv w} (h : Starts P t mem priv w) : P.Begins w := by
  refine ⟨fun ρ x hx => ?_, fun ρ x y e => by have := h ρ x; rwa [e] at this⟩
  have a := h ρ x; have b := (hP.wires ρ x).2.2
  cases e : P.role ρ x <;> simp only [e, Program.slice, ne_eq, not_true_eq_false] at a b hx
  · exact a
  · rw [a]; exact sum_mem fun l _ => b l _
  · exact a
theorem HasE.points (ok : F.Ok) {y m} (h : HasE (F := F) univ y m) (j : p.Party) : Entries.at y (.inl j) = y j := by
  have s₀ : #(F.shown p.f) = p.f + 1 := ok.engine.shown.1
  have s₁ : #(F.shown F.setting.f') = F.setting.f' + 1 := ok.engine.shown.2
  have s₂ : #(F.shown (F.setting.f' + Fintype.card F.σ - 1)) = F.setting.f' + Fintype.card F.σ - 1 + 1 := by have := slots_pos F; rw [ok.last]; omega
  have m := mem_univ j
  refine entries_ext (funext fun t => (h.e t).extend_point (subset_univ _) (by omega) m) (h.d.extend_point (subset_univ _) (by omega) m)
    (h.less.extend_point (subset_univ _) (by omega) m) (funext fun k => (h.v k).extend_point (subset_univ _) (by omega) m) (funext fun k => ?_)
    (funext fun t => (h.seed t).extend_point (subset_univ _) (by omega) m) (funext fun i => ?_)
  · rw [← (h.v' k).point (subset_univ (F.shown F.setting.f')) (by omega) m]
    simp only [Entries.at, Sum.elim_inl, ← ok.residues.2.2.1, weight_q ok]
  · rw [← (h.t i).point (subset_univ (F.shown (F.setting.f' + Fintype.card F.σ - 1))) (by omega) m]
    simp only [Entries.at, Sum.elim_inl, ← ok.residues.2.2.1, weight_q ok]

/-- The start of the first batch: the bits b, the seed, and zeros. -/
def firstStart (b : F.Keys × F.σ × F.bits.Lane → Fin F.key.drawn → Bit) (ρ₀ : Rho) : F.setting.Vals :=
  (fun | .bit, .keyIn t i => fun s => F.bits.inn fun l => up F (b (t, s, l) i)
       | .bit, .seed t => Pi.single F.base (F.bits.whole.repr (F.toK.symm (F.seed.symm ρ₀)) t)
       | _, _ => 0, 0)
theorem starts_first (ok : F.Ok) (b ρ₀) (L : F.Layout) : Starts (F.firstBatch.program L) (fun _ _ => none) (fun _ _ _ _ => none) 0 (firstStart b ρ₀) := by
  intro ρ x
  cases ρ <;> cases x <;> simp only [Sketch.program, firstBatch, firstStart, Option.map_some, Option.getD_some, Pi.zero_apply, map_zero, sum_const_zero] <;>
    first | exact zero_mem _ | exact ((ok.shapes .bit .laned).2 _).2 fun s => ⟨_, rfl⟩ | exact ((ok.shapes .bit .whole).2 _).2 ⟨_, rfl⟩
theorem given_first (L : F.Layout) : Given (F.firstBatch.program L) (fun _ _ => none) fun _ _ _ _ => none := by
  have e (j ρ x) : (F.firstBatch.program L).given j (fun _ _ => none) (fun _ _ _ => none) ρ x = some 0 := by
    cases ρ <;> cases x <;> rfl
  exact ⟨fun j ρ x => by rw [e]; rfl, fun ρ x => by simp only [e, Option.getD_some]; exact (Ring.Has.zero _ _ _).fits⟩
/-- The slots of the outputs of a first batch with zero masks. -/
structure Firsts (key : KeyOnly.Key) (w : F.setting.Vals) : Prop where
  packed : ∀ e, F.long.out (w.1 .long (.packed (F.keyAt e).1) (F.keyAt e).2.1) (F.lane (F.keyAt e).2.2 .long) = (coefficient key.2 e + 4 : ℤ)
  equal : ∀ e, w.1 .long (.equal e) = fun _ => ((coefficient key.2 e + 4 : ℤ) : F.long.P)
  gram : ∀ k, w.1 .long (.gram k) = Pi.single F.base ((gram key.2 k : ℤ) : F.long.P)
  squares : w.1 .long .squares = Pi.single F.base ((sideSquares (MoulinTables.gram key.2) : ℤ) : F.long.P)
  masks : ∀ i, F.long.out (w.1 .long .masks F.base) (F.lane (F.maskLane i) .long) = 0
  maskBit : ∀ b, w.1 .bit (.maskBit b) = 0
  seed : ∀ t, w.1 .bit (.seed t) F.base = F.bits.whole.repr (F.toK.symm (F.seed.symm key.1.1)) t
  zero : (∀ t, w.1 .long (.r t) = 0) ∧ (∀ k, w.1 .long (.m k) = 0) ∧ (∀ t b, w.1 .res (.r t b) = 0) ∧ ∀ k, w.1 .res (.m k) = 0
theorem exists_first (ok : F.Ok) (fine : Fine key) (L : F.Layout) : ∃ w, Starts (F.firstBatch.program L) (fun _ _ => none) (fun _ _ _ _ => none) 0 w ∧
    Firsts key ((F.firstBatch.program L).last w) := by
  have range (e) := coefficient_le (key := key) ⟨fine.1, fine.2.1⟩ e
  have (a : F.Keys × F.σ × F.bits.Lane) : ∃ b, ∀ e, F.keyAt e = a → (F.key.value b : ℤ) = coefficient key.2 e + 4 := by
    by_cases h : ∃ e, F.keyAt e = a
    · obtain ⟨e, rfl⟩ := h
      obtain ⟨b, hb⟩ := exists_bits ok.circuits.2.2.2.1 (v := (coefficient key.2 e + 4).toNat) (by have := range e; omega)
      exact ⟨b, fun e' h => by rw [F.keyAt.injective h, hb]; have := range e; omega⟩
    · exact ⟨0, fun e he => absurd ⟨e, he⟩ h⟩
  choose b hb using this
  have st := starts_first ok b key.1.1 L
  have hw := st.begins (Rules.sane_first ok L)
  have drawn (t a) : drawnAt (firstStart b key.1.1) t a = F.key.value (b (t, a)) := by
    simp only [drawnAt, bitAt, firstStart, Ring.out_inn, val_up, ZMod.natCast_zmod_val]
  have sec : secretOf (firstStart b key.1.1) = key.2 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [secretOf, drawn, hb _ _ rfl, coefficient, Sum.elim_inl, Sum.elim_inr] <;> ring
  refine ⟨_, st, fun e => ?_, fun e => by rw [first_equal ok hw, sec], fun k => by rw [first_gram ok hw, sec], by rw [first_squares ok hw, sec], fun i => ?_,
    fun i => by rw [first_maskBit ok hw]; exact funext fun _ => map_zero _, fun t => ?_,
    fun t => last_source (by nofun) (by nofun), fun t => last_source (by nofun) (by nofun), fun t b => last_source (by nofun) (by nofun),
    fun t => last_source (by nofun) (by nofun)⟩
  · rw [first_packed ok hw, Ring.out_inn, drawn, ← hb _ e rfl, Int.cast_natCast]
    simp only [Frame.lane, Equiv.apply_symm_apply]
  · rw [first_masks ok hw, Pi.single_eq_same]
    have ex : ∃ i', True ∧ pos (F := F) .long (F.base, F.maskLane i') = (F.base, F.lane (F.maskLane i) .long) := ⟨i, trivial, rfl⟩
    simp only [mixed, Ring.out_inn, named, dif_pos ex, Option.getD_some]
    simp [maskOf, liftAt, firstStart, MoulinCores.Circuits.number]
  · rw [last_source (by nofun) (by nofun)]; simp only [firstStart, Pi.single_eq_same]

end LargeTables.Witness.Honest
