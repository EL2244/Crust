import MoulinCores.Proof.Engine.Values
import MoulinCores.Proof.Lift.Range

/-! # The outputs of the three programs on a whole run -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Circuits Frame Frame.Order
namespace Outputs
open Wired Gates
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {o : F.Order} {L : F.Layout C C'}

/-- The known pieces and the hidden one are the pieces of all sets. -/
theorem sum_spread (few : p.N.choose p.f ≤ 2 ^ 23) {β M : Type} [Zero β] [AddCommMonoid M] (φ : β → M) (z : φ 0 = 0)
    (g : Sets p.Party p.f → β) : ∑ i, φ (spread (C' := C') g i) + φ (g C') = ∑ U, φ (g U) := by
  have n : Fintype.card (Sets p.Party p.f) ≤ 2 ^ 23 := by
    rw [show Fintype.card (Sets p.Party p.f) = p.N.choose p.f from (Fintype.card_finset_len _).trans (by rw [Fintype.card_fin])]; exact few
  let k (i : ℕ) : M := if h : i < Fintype.card (Sets p.Party p.f) then
    (if (Fintype.equivFin _).symm ⟨i, h⟩ = C' then 0 else φ (g ((Fintype.equivFin _).symm ⟨i, h⟩))) else 0
  have e (i : Fin (2 ^ 23)) : φ (spread (C' := C') g i) = k i := by
    simp only [spread, k]; split_ifs <;> first | exact z | rfl
  rw [sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range k, ← sum_subset (range_mono n) fun i _ hi => dif_neg (by simpa using hi),
    ← Fin.sum_univ_eq_sum_range k, ← (Fintype.equivFin _).sum_comp, ← add_sum_erase univ (fun U => φ (g U)) (mem_univ C'), add_comm,
    ← add_sum_erase univ _ (mem_univ C')]
  simp only [k, Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply, if_true, zero_add]
  exact congrArg _ (sum_congr rfl fun U hU => if_neg (ne_of_mem_erase hU))

/-- The cell of a kit, from the difference that opened. -/
theorem cell_eq (few : p.N.choose p.f ≤ 2 ^ 23) (t : F.Streams) (a) (β : Fin 41 → Bit) :
    ((((∑ U, down ((t U).1.mask a) : ℕ) : ZMod (2 ^ 41)) - (number β : ℕ)).val + number β + number (F.kit.coinBits ((Over.tot o t).coin a))) % 2 ^ 41 /
      2 ^ 35 = (Over.kitOf C' o t a).cell := by
  refine congrArg (· / 2 ^ 35) ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_)
  rw [show ∑ U, down ((Over.kitOf C' o t a).known U) + down (Over.kitOf C' o t a).hidden = _ from
    sum_spread few down (by simp [down]) fun U => (t U).1.mask a]
  rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel, Nat.cast_add]; rfl

variable {t : F.Streams}
theorem dithers (a i) : (Over.hiddenDither C' o t a i + o.others (C' := C') t (fun _ => True) a i : ZMod 16) =
    (∑ h, number ((Over.tot o t).dither a h i) : ℕ) := by
  rw [← sum_filter_add_sum_filter_not univ (o.Hidden (C' := C') i), Nat.cast_add]
  simp only [Order.others, and_true]; rfl
/-- The bits of the top, from the arc. -/
theorem top_bits (ok : F.Ok) (B l) {J : ℕ} (hJ : J < 2 ^ p.r₂) (u) (b : Fin 4) :
    let J' := J * 2 ^ (p.r - p.r₂)
    bitAt (((∑ h, number (u h) : ℕ) : ZMod 16) - F.e.liftOf p.r p.r₂ B l J' (F.e.residue B l + 16 * ((Common.q - 1) / 2 ^ p.r * J' : ℕ)) -
      (J' / 2 ^ (p.r - 4) : ℕ)).val b = F.core.topBits J (F.core.keptBits (fun d => spell (B d)) l) u b := by
  intro J'
  have r := ok.engine.1.sizes.2.1
  have lt : J' < 2 ^ p.r := by
    rw [show 2 ^ p.r = 2 ^ p.r₂ * 2 ^ (p.r - p.r₂) by rw [← pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right hJ (by positivity)
  rw [(inRange F.e p.r p.r₂ B l J' ok.engine.1 lt (Dvd.intro_left _ rfl)).2.2.2, ← ok.circuits.1.top B l J u hJ, Nat.cast_add, add_sub_cancel_right,
    ZMod.val_cast_of_lt (number_lt _), bitAt_number]
end Outputs
open Outputs Wired Gates

theorem valuesOut : ValuesOut := by
  intro p F C C' X o s₁ h x named r G size P fair hr value a
  have ok := G.frame; have few := ok.sizes.1
  have shape : P.Shape X.profile := (G.good.good (.inl o) _ (if_pos size)).1.shape
  have opened (y) (u : Uses o y) (c : cls y = .fixed ∨ cls y = .covered) : P.run h x named r y = Over.shown o h.t s₁ y := by
    have := (valuesShown p F C C' X o s₁ h x named r G size fair).2.2.1 y
    rwa [pub_uses u (by rcases c with c | c <;> rw [c] <;> exact ⟨nofun, nofun, nofun⟩), if_pos (((shape.places y).2.trans_eq (Depth.span_eq _)).trans hr),
      if_pos (c.elim (fun c => ⟨_, opens_fixed.2 ⟨u, c⟩⟩) fun c => ⟨_, opens_covered.2 ⟨u, c⟩⟩)] at this
  refine ⟨fun ha => ⟨fun i => ?_, fun c => ?_⟩, fun ha => ⟨?_, fun c => ?_⟩, fun ha ties grid ω new old i => ?_⟩
  · refine (congrArg (Option.map _) (if_pos ⟨ha, rfl⟩)).trans (congrArg some ?_)
    exact (wire_nonceWire _ fair.1 _ a i).trans ((congrArg _ (Values.nonceValue_run ok.circuits.2.1.1 fair.1 ha
      (((Nat.le_succ _).trans_eq (show o.depth = F.nonce.gates.depth + 2 by simp only [Order.depth, ha.1]).symm).trans hr) i)))
  · refine (congrArg (Option.map _) (if_pos ha)).trans (congrArg some ((wire_product _ _ h a c).trans ?_))
    rw [opened (.cover a c) ha (.inr rfl), Nonce.product, Nat.cast_add, show ∑ U, up ((Over.nonceOf C' o h.t s₁ a).known U c) +
      up ((Over.nonceOf C' o h.t s₁ a).hidden c) = _ from sum_spread few (fun v : Fin 256 → Short => up (v c)) (by simp [up]) fun U => (h.t U).1.r a,
      Nat.cast_sum]
    rfl
  · refine (congrArg (Option.map _) (if_pos ha)).trans (congrArg some ((wire_drawWide _ _ h _).trans ?_))
    exact (sum_spread few id rfl fun U => (h.t U).1.mask a).symm
  · refine (congrArg (Option.map _) (if_pos ha)).trans (congrArg some ((wire_cell _ _ h a c).trans ?_))
    have d : o.depth = max F.kit.toss.depth 2 + F.kit.add.depth := by simp only [Order.depth, ha.1]
    rw [add_run ok.circuits.2.2.1 ok.circuits.2.2.2.1 ha (d ▸ hr), ok.circuits.2.2.2.2.2,
      (opened (.difference a) ha (.inr rfl)).trans (if_pos ha), ← cell_eq (C' := C') (o := o) few h.t a]
    split_ifs with c₁ c₂ c₂
    exacts [map_one _, absurd c₁ c₂, absurd c₂ c₁, map_zero _]
  intro J x' arc
  have d : o.ready + F.core.carry.depth ≤ r := (ready_le_depth ha.1).trans hr
  have d₁ := sends_pos (o := o); have d₂ := sends_le_ready (o := o)
  have home := ok.engine.2.2
  have car (c) : h.car .bit c ∈ (F.kind .bit).W := (fair.1.1 .bit c).1
  have sent : P.run h x named r (.terms a) = named (.terms a) :=
    run_named' (y := .terms a) ha (fun f => by rcases ((formed_iff (x := .terms a) nofun).1 f).2 with f | f | f <;> cases f)
      d₁ (show o.sends ≤ r by omega)
  have words (n : o.New a (p.slot i)) : ω (p.slot i) (F.e.seat i).1 = Over.wordsOf C' o h.t named a (F.e.seat i).1 := by
    rw [home i] at n ⊢; exact new _ n
  have core (e) : P.wire (o.coreWire a i) none h e = F.e.residues (ω (p.slot i)) i := by
    rw [(valuesTerms p F C C' X o s₁ h x named G size fair).2.1 a i e]
    split_ifs with n
    · exact congrArg (F.e.residue · _) (words n).symm
    · exact (old i n).1
  have kept (n) : keptBit o h.t (P.run h x named r) h.car a i n = Over.keptOf (ω (p.slot i)) i n := by
    unfold keptBit
    split_ifs with m
    · rw [make_run ok.circuits.1.layered.1 (home i ▸ m) (by have := make_le_ready m; omega), Over.keptOf, words m]
      refine congrArg (fun y => Lin.value _ () (F.core.make.wires () y)) (funext fun y => ?_)
      exact (input_run (c := (a, _, y.1)) (home i ▸ m) (by omega) _).trans (congrFun (Values.spell_words ok ties (home i ▸ m) y.1) y.2)
    · rw [(old i m).2 n]; exact prE_up _
  refine ⟨?_, fun b => ?_, fun n => ⟨?_, fun k => ?_⟩⟩
  · refine (congrArg (Option.map _) (if_pos ha)).trans (congrArg some ((wire_point _ _ h a i).trans ?_))
    rw [← wire_coreWire P h 0, core]
    exact congrArg (fun d : Vec 6 Fq => _ + 16 * p.moved (fun l => (d l).val * 2 ^ (p.r - p.r₂)) i) sent
  · refine (congrArg (Option.map _) (if_pos ha)).trans (congrArg some ((wire_top _ _ h car a i b).trans (congrArg _ ?_)))
    rw [carry_run ok.circuits.1.layered.1 ok.circuits.1.layered.2 home car ha d, funext kept,
      show reply a (run o (X.layout o) h x named r) i = reply a named i from congrArg (fun d : Vec 6 Fq => (d i).val) sent]
    have t := top_bits ok (ω (p.slot i) (F.e.seat i).1) (F.e.seat i).2 (grid i) (fun l => (Over.tot o h.t).dither a l i) b
    rw [← dithers (C' := C')] at t
    exact t.symm
  · exact (congrArg (Option.map _) (if_pos n)).trans (congrArg some (core _))
  · exact (congrArg (Option.map _) (if_pos n)).trans (congrArg some ((wire_keptWire _ h _ car a i k).trans (congrArg _ (kept k))))

end MoulinCores.Run
