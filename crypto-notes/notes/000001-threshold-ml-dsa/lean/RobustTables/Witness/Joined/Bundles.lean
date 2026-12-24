import RobustTables.Witness.Joined.Gathers
import RobustTables.Witness.Joined.Met

/-! # The joined account of a run: bundles of eight elements

Points modulo `2^17` lie in a Galois ring of degree 8. A basis of this ring gives eight independent factors, and a bundle takes one coefficient of eight groups along them. -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly SeedEngine SeedEngine.Witness MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint Run
open MoulinCores (bits)
open MoulinCores.Run.Witness (Cover exists_tower)
open MoulinTables.Wire.Witness (AsInText coord_linear coord_one)
open Adaptive.Records (Scheme)
open Joining (Faithful course_faithful double_injective)
variable {p : Profile}

/-- The factors are independent over the values modulo `2^17`. -/
def Loose (R : Rings p) {m : ℕ} (z : Fin m → R.R₁) : Prop := ∀ y : Fin m → Short, ∑ t, z t * R.up₁ (y t) = 0 → y = 0

section Along
variable {X : Firm p} (J : X.Joint) {m : ℕ} (z : Fin m → X.R.R₁)
/-- The coefficient `x.2` of the groups from `x.1` on, along the factors. The last block may be short. -/
def block (x : Fin J.R.most × Fin 256) : J.Bundle :=
  (List.finRange m).filterMap fun t => if h : x.1.val + t.val < J.R.most then some (z t, ⟨_, h⟩, x.2) else none
/-- The bundles that take one coefficient of `m` groups in a row. -/
def along : List J.Bundle := (univ.toList.filter fun x : Fin J.R.most × Fin 256 => decide (m ∣ x.1.val)).map (block J z)
variable {J z}
theorem mem_block {x w} : w ∈ block J z x ↔ ∃ (t : Fin m) (h : x.1.val + t.val < J.R.most), w = (z t, ⟨_, h⟩, x.2) := by
  simp only [block, List.mem_filterMap, List.mem_finRange, true_and, Option.dite_none_right_eq_some, Option.some.injEq]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm
theorem mem_along {B} : B ∈ along J z ↔ ∃ x : Fin J.R.most × Fin 256, m ∣ x.1.val ∧ block J z x = B := by
  simp only [along, List.mem_map, List.mem_filter, mem_toList, mem_univ, true_and, decide_eq_true_eq]
theorem sum_filterMap {T T' R : Type} [AddCommMonoid R] (l : List T) (f : T → Option T') (g : T' → R) :
    ((l.filterMap f).map g).sum = (l.map fun t => (f t).elim 0 g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f a <;> simp [e, ih]
theorem free_block (h : Loose X.R z) (x) : Free (block J z x) := fun y e w hw => by
  obtain ⟨t, ht, rfl⟩ := mem_block.1 hw
  have := congrFun (h (fun t => if k : x.1.val + t.val < J.R.most then y (⟨_, k⟩, x.2) else 0) ?_) t
  · simpa only [dif_pos ht, Pi.zero_apply] using this
  · rw [block, sum_filterMap, ← Fin.sum_univ_def] at e
    refine (sum_congr rfl fun t _ => ?_).trans e
    split_ifs <;> simp
/-- **Bundles along independent factors are independent, share no element and cover all elements.** -/
theorem along_fits (h : Loose X.R z) (pos : 0 < m) : (∀ x, ∃ B ∈ along J z, ∃ w ∈ B, w.2 = x) ∧ (∀ B ∈ along J z, Free B) ∧ Apart (along J z) ∧
    (along J z).length ≤ J.R.most * 256 ∧ (m ≤ J.R.most → ∃ B ∈ along J z, B.length = m) := by
  refine ⟨fun x => ?_, fun B hB => ?_, fun B hB B' hB' w hw w' hw' e => ?_, ?_, fun le => ?_⟩
  · have split := Nat.div_add_mod x.1.val m
    have lt := x.1.2
    let g : Fin J.R.most := ⟨m * (x.1.val / m), by omega⟩
    exact ⟨block J z (g, x.2), mem_along.2 ⟨_, Nat.dvd_mul_right .., rfl⟩, _, mem_block.2 ⟨⟨x.1.val % m, Nat.mod_lt _ pos⟩, split.trans_lt lt, rfl⟩,
      Prod.ext (Fin.ext split) rfl⟩
  · obtain ⟨x, -, rfl⟩ := mem_along.1 hB
    exact free_block h x
  · obtain ⟨x, ⟨a, ha⟩, rfl⟩ := mem_along.1 hB
    obtain ⟨x', ⟨a', ha'⟩, rfl⟩ := mem_along.1 hB'
    obtain ⟨t, ht, rfl⟩ := mem_block.1 hw
    obtain ⟨t', ht', rfl⟩ := mem_block.1 hw'
    have e₁ : x.1.val + t.val = x'.1.val + t'.val := congrArg (·.1.val) e
    have e₂ : x.2 = x'.2 := congrArg (·.2) e
    have d := congrArg (· / m) e₁
    simp only [ha, ha', Nat.mul_add_div pos, Nat.div_eq_of_lt t.2, Nat.div_eq_of_lt t'.2, add_zero] at d
    rw [show x = x' from Prod.ext (Fin.ext (by rw [ha, ha', d])) e₂]
  · rw [along, List.length_map]
    exact (List.length_filter_le ..).trans (by simp)
  · refine ⟨block J z (⟨0, pos.trans_le le⟩, 0), mem_along.2 ⟨_, dvd_zero _, rfl⟩, ?_⟩
    have all (t : Fin m) : 0 + t.val < J.R.most := by have := t.2; omega
    simp only [block, dif_pos (all _)]
    rw [show (fun t : Fin m => some (z t, (⟨0 + t.val, all t⟩ : Fin J.R.most), (0 : Fin 256))) = some ∘ fun t => (z t, ⟨0 + t.val, all t⟩, 0) from rfl,
      List.filterMap_eq_map, List.length_map, List.length_finRange]
end Along

/-! ## Rings with eight independent factors -/
/-- A ring over the field of 256 elements has a basis of eight elements or more. -/
theorem eight_le (G : Cover 16 (GaloisField 2 8)) : 8 ≤ Fintype.card G.ι := by
  let g (c : G.ι → Fin 2) : GaloisField 2 8 := ∑ i, ((c i).val : GaloisField 2 8) * G.red (G.basis i)
  have onto : Surjective g := fun e => by
    obtain ⟨y, rfl⟩ := G.onto e
    refine ⟨fun i => ⟨(G.basis.repr y i).val % 2, Nat.mod_lt _ two_pos⟩, ?_⟩
    conv_rhs => rw [← G.basis.sum_repr y, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← CharP.cast_eq_mod (GaloisField 2 8) 2]
    conv_rhs => rw [← ZMod.natCast_zmod_val (G.basis.repr y i), map_natCast, map_natCast]
  have := Nat.card_le_card_of_surjective g onto
  rw [GaloisField.card 2 8 (by norm_num), Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
theorem exists_loose (G : Cover 16 (GaloisField 2 8)) : ∃ z : Fin 8 → G.R, ∀ y : Fin 8 → ZMod (2 ^ (16 + 1)), ∑ t, z t * algebraMap _ G.R (y t) = 0 → y = 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 8) (β := G.ι) (by simpa using eight_le G)
  refine ⟨fun t => G.basis (e t), fun y h => funext (Fintype.linearIndependent_iff.1 (G.basis.linearIndependent.comp e e.injective) y ?_)⟩
  rw [← h]
  exact sum_congr rfl fun t _ => by rw [Algebra.smul_def, mul_comm]; rfl
/-- The rings of the run, with eight independent factors among the points modulo `2^17`. -/
theorem rings_loose {κ : ℕ} {ε : ℝ} (R : Rings p) (ok : R.Ok ε) (text : AsInText R 256 (κ + 1)) (hN : p.N + (κ + 1) ≤ 2 ^ 8)
    (res : ∀ j, R.ptsL.x j ∈ R.up.range) : ∃ R' : Rings p, R'.Ok ε ∧ AsInText R' 256 (κ + 1) ∧ (∀ j, R'.ptsL.x j ∈ R'.up.range) ∧
      (∃ z : Fin 8 → R'.R₁, Loose R' z) ∧ ∃ D : Checked R', Injective D.emb ∧ Injective D.twice := by
  have fin : Finite R.Slot := Nat.finite_of_card_ne_zero (by rw [text.slots.1]; omega)
  obtain ⟨s, s0⟩ := exists_spots (H := p.Party) (σ := R.Slot) (GaloisField 2 8)
    (by rw [GaloisField.card 2 8 (by norm_num), text.slots.1]; simpa using hN) default
  obtain ⟨ι⟩ := exists_embedding 2 8 256 (by norm_num)
  obtain ⟨T⟩ := exists_tower ι 16
  let s₁ := T.low.spots s
  let s₂ := s₁.map (Ideal.Quotient.mk (Ideal.span {(2 ^ 16 : T.low.R)}))
  have z : s₁.slots.a default = 0 := (congrArg T.low.lift s0).trans (sub_self _)
  have large : residues T.high.R = 2 ^ 256 := T.high.residues_eq.trans (GaloisField.card 2 256 (by norm_num))
  obtain ⟨ν, hν, -⟩ := exists_nodes T.high.R (by rw [large]; norm_num)
  refine ⟨{ R with
      R₁ := T.low.R, R₂ := Half T.low, ring₁ := inferInstance, ring₂ := inferInstance, pts₁ := s₁.points, pts₂ := s₂.points, slot₁ := s₁.slots.a, slot₂ := s₂.slots.a
      up₁ := algebraMap _ _, pr₁ := (T.low.basis.coord T.low.first).toAddMonoidHom, up₂ := upHalf _, pr₂ := prHalf _ },
    ⟨ok.majority, ok.zero, fun t => ⟨(ok.slots t).1, s₁.slots.slot t, s₂.slots.slot t⟩, ok.lanes,
      ⟨coord_linear T.low, coord_one T.low, prHalf_linear _, prHalf_one _⟩, ok.back, ok.enc, ok.large⟩,
    ⟨text.fields, ⟨text.slots.1, fun a b h => ⟨(text.slots.2 a b h).1, s₁.slots.apart a b h, s₂.slots.apart a b h⟩⟩,
      ⟨text.first.1, z, (congrArg (Ideal.Quotient.mk _) z).trans (map_zero _)⟩, text.lanes, text.coin⟩, res, exists_loose T.low,
    { slots := Fintype.ofFinite R.Slot, points := inferInstanceAs (Fintype T.low.R), twice := double _
      doubles := ⟨fun _ => double_mul _ _, fun _ => double_mul _ _, double_int _⟩
      Λ := T.high.R, emb := T.emb, node := ν, faithful := T.inj.comp T.low.faithful, nodes := hν, residues := large }, T.inj, double_injective _⟩
theorem met_loose {X : Firm p} {d : MoulinTables.Chains} (h : Met p d X) (hf : p.f ≤ 8) (res : ∀ j, X.R.ptsL.x j ∈ X.R.up.range) :
    ∃ (X' : Firm p) (_ : Fintype X'.R.Slot) (_ : Fintype X'.R.R₁) (z : Fin 8 → X'.R.R₁), X'.digits = X.digits ∧ Met p d X' ∧ Loose X'.R z ∧ KnitMet X' := by
  obtain ⟨R, hR, text, res', ⟨z, hz⟩, D, inj⟩ := rings_loose X.R h.ok.rings h.rings (by have := h.ok.holders.1; omega) res
  have ok : Firm.Ok { X with R := R } (bits 256) := ⟨h.ok.profile, h.ok.holders, hR, le_rfl, h.ok.items, h.ok.crews, h.ok.panels, h.ok.nested⟩
  have laid : Laid { X with R := R } := ⟨h.laid.field, h.laid.items, h.laid.often, h.laid.panels⟩
  obtain ⟨a, b, Y, hY⟩ := course_faithful ok D inj (fun s t e => (text.slots.2 s t e).2.1) text.slots.1 fun b => by simp [laid.attempts]
  have met : Met p d { X with R := R } := ⟨h.seeds, h.rank, h.fit, h.dev, h.picked, ok, text, laid, fun C hC => (h.sets C hC).imp fun _ e => ⟨ok, e.sub, e.card⟩⟩
  exact ⟨_, a, b, z, rfl, met, hz, exists_knit met hf res' hY⟩

/-- With the bundles along the factors `z`, the premises of the game hold, a bundle has eight elements, each element lies in a bundle, and some first reply is what an honest
coordinator forms from any messages. -/
def Bundled (X : Firm p) [Fintype X.R.Slot] [Fintype X.R.R₁] (z : Fin 8 → X.R.R₁) : Prop :=
  ∀ (Γ : Scheme) (n : ℕ) (C : Finset p.Party), #C ≤ p.f → ∃ (U : Sets p.Party p.f) (J : X.Joint), let θ := along J z
    KnitFits ⟨J, joinedRun fun _ => θ⟩ (fun _ => θ) C U Γ n ∧ (∃ B ∈ θ, B.length = 8) ∧ (∀ x, ∃ B ∈ θ, ∃ w ∈ B, w.2 = x) ∧
      ∀ b u m K, ∃ e, Gathers θ b u m (.first e K)
theorem bundled {X : Firm p} [Fintype X.R.Slot] [Fintype X.R.R₁] {z : Fin 8 → X.R.R₁} (hz : Loose X.R z) (h : KnitMet X) : Bundled X z := fun Γ n C hC => by
  obtain ⟨U, J, fit⟩ := h Γ n C hC
  obtain ⟨cover, free, apart, few, full⟩ := along_fits (J := J) hz (by norm_num)
  exact ⟨U, J, fit.2 _ fun _ => few.trans (by rw [fit.1]), full (by rw [fit.1]; norm_num), cover, fun b u m K => gathers_met fit.run.ok free apart u m K⟩

/-- **The premises on bundles and on the first reply can be met with bundles of eight elements,** among 4 holders beside 1 and among 25 beside 8. The points modulo `2^17` have eight
independent factors. For each scheme, length of digests and set of at most `f` corrupt holders, the premises of the game hold with bundles that take one coefficient of eight groups
in a row along these factors. These bundles cover all elements of round 1, and for any messages some first reply is what an honest coordinator forms from them. -/
theorem bundles_met : ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)],
    ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p) (_ : Fintype X.R.Slot) (_ : Fintype X.R.R₁) (z : Fin 8 → X.R.R₁),
      (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ Loose X.R z ∧ Bundled X z := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  obtain ⟨d, R, h, a, -⟩ := Ledgers.met_over (f := 1) (T₁ := 2) (T₂ := 3) 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨d', R', h', a', -⟩ := Ledgers.met_over (f := 8) (T₁ := 12) (T₂ := 17) 12 (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
  obtain ⟨X, i, k, z, e, m, l, t⟩ := met_loose h (show 1 ≤ 8 by decide) a
  obtain ⟨X', i', k', z', e', m', l', t'⟩ := met_loose h' le_rfl a'
  exact ⟨⟨_, d, X, i, k, z, by rw [e]; rfl, m, l, bundled l t⟩, _, d', X', i', k', z', by rw [e']; rfl, m', l', bundled l' t'⟩

end RobustTables.Witness.Knitted
