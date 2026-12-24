import LargeTables.Proof.Join.Mid.Attempts

/-! # Attempts: the law of the outputs -/
noncomputable section
namespace LargeTables.Run.Over.Attempts
open Common Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (bundle)
open MoulinTables (product)
variable {p : Profile} {F : Frame p} (hκ : 0 < F.κz) {n : ℕ} {kid : Option F.Dg} {L : F.Layout} (ok : F.Ok) {w : F.setting.Vals} {δ : Raw F} {d : Items F}

set_option maxHeartbeats 1600000 in
theorem out_cases {ρ x} (hx : ((F.attempts kid n).program L).output ρ x) : (∃ a : F.Index, ∃ t, a.val < n ∧ (⟨ρ, x⟩ : (ρ : Rg) × F.Wires ρ) = ⟨.bit, .toss a t⟩) ∨
    (∃ a : F.Index, ∃ l t, a.val < n ∧ (⟨ρ, x⟩ : (ρ : Rg) × F.Wires ρ) = ⟨.bit, .blind a l t⟩) ∨
    (∃ i e, Has n i ∧ (⟨ρ, x⟩ : (ρ : Rg) × F.Wires ρ) = ⟨.short, .x i e⟩) ∨ (∃ k, (⟨ρ, x⟩ : (ρ : Rg) × F.Wires ρ) = ⟨.short, .u k⟩) ∨
    ∃ a : F.Index, ∃ i : Fin (5 * 256), (a.val < n ∧ F.κz ∣ i.val) ∧ (⟨ρ, x⟩ : (ρ : Rg) × F.Wires ρ) = ⟨.res, .mu a i⟩ := by
  cases ρ <;> cases x <;> try (exfalso; revert hx; simp [Sketch.program, attempts]; done)
  · exact .inl ⟨_, _, by by_contra h; simp [Sketch.program, attempts, h] at hx, rfl⟩
  · exact .inr (.inl ⟨_, _, _, by by_contra h; simp [Sketch.program, attempts, h] at hx, rfl⟩)
  · rename_i i e
    exact .inr (.inr (.inl ⟨_, _, by by_contra h; cases e <;> simp [Sketch.program, attempts, h] at hx, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, by by_contra h; simp [Sketch.program, attempts, h] at hx, rfl⟩)))
theorem last_drawn {P : F.setting.Program} {ρ x} (e : P.role ρ x = .drawn) (v : F.setting.Vals) : (P.last v).1 ρ x = v.1 ρ x :=
  last_source (fun _ h => by rw [e] at h; cases h) fun _ _ _ h => by rw [e] at h; cases h
include ok in
theorem base_of {ρ x h z} (e : ((F.attempts kid n).program L).shape ρ x = F.shape ρ h) (hh : h = .whole ∨ h = .lanes)
    (hz : z ∈ (((F.attempts kid n).program L).shape ρ x).used) : z = F.base := by
  rw [e, (ok.shapes ρ h).1] at hz
  rcases hh with rfl | rfl <;> exact mem_singleton.1 hz
theorem nonce_of (hd : ∀ a : F.Index, a.val < n → (d a).1 = dec (readOne hκ w a)) {a : F.Index} (h : a.val < n) :
    (d a).1.1 = nonceAt w (F.spot a).1 (F.spot a).2 := by rw [hd a h, nonceAt_read hκ, dec]
theorem x_new (hd : ∀ a : F.Index, a.val < n → (d a).1 = dec (readOne hκ (w + wr n δ) a)) (i e z) {old : F.σ → F.short.P}
    (ho : old z = F.short.inn fun b => (doubled (nonceAt w i (z, F.downS.lane b)) e : ℤ)) :
    (F.short.inn fun b => (doubled (nonceAt (w + wr n δ) i (z, F.downS.lane b)) e : ℤ)) = mixed (ρ := .short) (fun a : F.Index => a.val < n ∧ (F.spot a).1 = i)
      (fun a => pos .short (F.spot a).2) (fun a => (e.elim (d a).1.1.1 fun k => 2 * (d a).1.1.2 k : ℤ)) old z := by
  refine congrArg _ (funext fun b => ?_)
  have back (a : F.Index) : pos .short (F.spot a).2 = (z, b) ↔ (F.spot a).2 = (z, F.downS.lane b) :=
    ⟨fun e => pos_inj .short (by simp) (e.trans (by simp [pos, Frame.lane])), fun e => by simp [e, pos, Frame.lane]⟩
  by_cases h : ∃ a : F.Index, a.val < n ∧ F.spot a = (i, z, F.downS.lane b)
  · obtain ⟨a, ha, e'⟩ := h
    have e₁ : (F.spot a).1 = i := by rw [e']
    have e₂ : (F.spot a).2 = (z, F.downS.lane b) := by rw [e']
    rw [← (back a).2 e₂, named_at _ (fun a a' h h' e => F.spot.injective (Prod.ext (h.2.trans h'.2.symm) (pos_inj .short (by simp) e))) ⟨ha, e₁⟩,
      Option.getD_some, nonce_of hκ hd ha, e₁, e₂]
    cases e <;> simp only [doubled, Sum.elim_inl, Sum.elim_inr]
  · rw [named_off _ fun a ha e' => h ⟨a, ha.1, Prod.ext ha.2 ((back a).1 e')⟩, Option.getD_none, ho,
      Ring.out_inn, nonceAt_off _ _ fun a ha e' => h ⟨a, ha, e'⟩]

include ok in
/-- The outputs on a start with other values at the places in use are the refilled outputs. -/
theorem refilled {C' : Finset p.Party} (hC : #C' = p.f) {s : Pair} (hw : ((F.attempts kid n).program L).Begins w)
    (hk : ∀ e, w.1 .short (.key e) = fun _ => ((coefficient s e + if kid.isSome then 4 else 0 : ℤ) : F.short.P))
    (hd : ∀ a : F.Index, a.val < n → (d a).1 = dec (readOne hκ (w + wr n δ) a)) (f g y) :
    refill C' (setMade f g (((F.attempts kid n).program L).outs C' (((F.attempts kid n).program L).last w) y)) g
      (itemSlots s (setMade f g (((F.attempts kid n).program L).outs C' (((F.attempts kid n).program L).last w) y)) g n d) =
      ((F.attempts kid n).program L).outs C' (((F.attempts kid n).program L).last (w + wr n δ)) y := by
  have hw' : ((F.attempts kid n).program L).Begins (w + wr n δ) := hw.add (wr_mem ok δ) (wr_off δ)
  have same (ρ x) (h : slotsOf n δ ρ x = 0) : (w + wr n δ).1 ρ x = w.1 ρ x := by simp only [Prod.fst_add, Pi.add_apply, wr_fst, h, add_zero]
  refine refill_made f g _ _ y _ fun ρ x hx z hz => ?_
  rcases out_cases hx with ⟨a, t, ha, e⟩ | ⟨a, l, t, ha, e⟩ | ⟨i, e', hi, e⟩ | ⟨k, e⟩ | ⟨a, i, ha, e⟩ <;> cases e
  · rw [last_drawn (by simp [Sketch.program, attempts, ha]), base_of ok (h := .whole) (by simp [Sketch.program, attempts, ha]) (.inl rfl) hz,
      whole_eq (x := .toss a)]
    simp only [itemSlots, Option.getD_some, hd a ha, dec, Equiv.apply_symm_apply, readOne]
  · rw [last_drawn (by simp [Sketch.program, attempts, ha]), base_of ok (h := .whole) (by simp [Sketch.program, attempts, ha]) (.inl rfl) hz,
      whole_eq (x := .blind a l)]
    simp only [itemSlots, Option.getD_some, hd a ha, dec, readOne]
  · rw [attempts_x ok hw' hi]
    simp only [itemSlots, Option.getD_some]
    exact x_new hκ hd i e' z (by rw [slotsAt_made ok hC hx _ _ _ _ hz, attempts_x ok hw hi])
  · obtain rfl := base_of ok (h := .lanes) (by simp [Sketch.program, attempts]) (.inr rfl) hz
    rw [attempts_u ok hw' (s := s) (fun e => (same .short (.key e) rfl).trans (hk e)), Pi.single_eq_same, same .short (.u k) rfl]
    simp only [itemSlots, Option.getD_some]
    refine mixed_congr (fun a ha => by rw [nonce_of hκ hd ha.1]) fun b hb => ?_
    rw [slotsAt_made ok hC hx _ _ _ _ hz, attempts_u ok hw hk, Pi.single_eq_same, out_mixed, named_off _ hb, Option.getD_none]
  · have hr : ((F.attempts kid n).program L).role .res (.mu a i) = .drawn := by simp [Sketch.program, attempts, ha]
    have hm := hw'.1 .res (.mu a i) (by simp [Program.slice, hr])
    rw [show ((F.attempts kid n).program L).shape .res (.mu a i) = F.shape .res .low by simp [Sketch.program, attempts, ha], (ok.shapes .res .low).2] at hm
    rw [last_drawn hr]
    simp only [itemSlots, Option.getD_some, hd a ha.1, dec]
    exact low_eq hκ ok hm ha.2 (fun l e => by subst e; simp only [readOne]) z
/-- The refilled outputs read the attempts of the items only. -/
theorem refill_first {C' : Finset p.Party} (s : Pair) (f g) (v y) {d d' : Items F} (h : ∀ a, (d a).1 = (d' a).1) :
    refill C' (setMade f g (((F.attempts kid n).program L).outs C' v y)) g (itemSlots s (setMade f g (((F.attempts kid n).program L).outs C' v y)) g n d) =
    refill C' (setMade f g (((F.attempts kid n).program L).outs C' v y)) g (itemSlots s (setMade f g (((F.attempts kid n).program L).outs C' v y)) g n d') := by
  funext j ρ x
  by_cases hx : ((F.attempts kid n).program L).output ρ x
  · rcases out_cases hx with ⟨a, t, ha, e⟩ | ⟨a, l, t, ha, e⟩ | ⟨i, e', hi, e⟩ | ⟨k, e⟩ | ⟨a, i, ha, e⟩ <;> cases e <;> simp only [refill, itemSlots, h]
  · simp only [refill, outs_setMade, Program.outs, hx, if_false, Option.map_none]
include ok in
theorem items_first {β : Type} (G : Items F → β) (h : ∀ d d', (∀ a, (d a).1 = (d' a).1) → G d = G d') (φ : β → ENNReal) :
    mean (itemsLaw F) (fun d => φ (G d)) = mean (unif (Raw F)) fun r => φ (G fun a => (dec (r a), ⟨0, 0, 0⟩, 0)) :=
  (mean_congr _ fun d _ => congrArg φ (h d (fun a => ((d a).1, ⟨0, 0, 0⟩, 0)) fun _ => rfl)).trans (items_law ok fun c => φ (G fun a => (c a, ⟨0, 0, 0⟩, 0)))
include ok in
theorem step {C' : Finset p.Party} (hC : #C' = p.f) {s : Pair} (hw : ((F.attempts kid n).program L).Begins w)
    (hk : ∀ e, w.1 .short (.key e) = fun _ => ((coefficient s e + if kid.isSome then 4 else 0 : ℤ) : F.short.P)) (f g y)
    (φ : (p.Party → F.setting.Outs) → ENNReal) :
    (mean (unif (Raw F)) fun r => φ (((F.attempts kid n).program L).outs C' (((F.attempts kid n).program L).last (w + wr n (r - rd hκ n w))) y)) =
      mean (itemsLaw F) fun d => φ (refill C' (setMade f g (((F.attempts kid n).program L).outs C' (((F.attempts kid n).program L).last w) y)) g
        (itemSlots s (setMade f g (((F.attempts kid n).program L).outs C' (((F.attempts kid n).program L).last w) y)) g n d)) := by
  rw [items_first ok _ (fun _ _ h => refill_first s f g _ y h) φ]
  exact mean_congr _ fun r _ => congrArg φ (refilled hκ ok hC hw hk (fun a ha => by rw [read_new hκ n w r ha]) f g y).symm
theorem key_start {C' given priv shift u} {s : Pair} (key : HoldsKey ((F.attempts kid n).program L) given kid s) (e) :
    (((F.attempts kid n).program L).start C' given priv u shift).1 .short (.key e) = fun _ => ((coefficient s e + if kid.isSome then 4 else 0 : ℤ) : F.short.P) := by
  refine Eq.trans ?_ (funext (key e))
  cases kid <;> simp only [Program.start, Sketch.program, attempts, Option.elim]

end LargeTables.Run.Over.Attempts

namespace LargeTables.Run
open Common Finset Function Classical LargeTables.Setting Frame Over Over.Attempts

theorem lawAttempts : LawAttempts := by
  intro p F L C' kid n s given priv shift y f g ok hC P key within
  have hκ : 0 < F.κz := Nat.pos_of_dvd_of_pos ok.messages.bundles (by norm_num)
  refine ext_mean fun φ => ?_
  rw [mean_map, mean_bind]
  have e := P.start_exchange (rd hκ n) (wr n) (wr_mem ok) wr_off (rd_only hκ) (rd_wr_rd hκ n) (wr_rd_wr hκ n) C' given priv shift
    fun w => φ (P.outs C' (P.last w) y)
  refine e.trans (mean_congr _ fun u hu => ?_)
  rw [mean_map]
  exact step hκ ok hC (begins_start (sane_attempts ok kid n L) C' given priv hu within) (key_start key) f g y φ

end LargeTables.Run
