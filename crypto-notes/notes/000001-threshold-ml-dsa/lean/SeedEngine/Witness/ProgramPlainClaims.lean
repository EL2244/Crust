import SeedEngine.Witness.ProgramPlain
import SeedEngine.Proof.PlainWires
import SeedEngine.Proof.Game.ErrorsDealer

/-! # Honest code meets its claims, and the gap of the tie is known -/
noncomputable section
namespace SeedEngine.Witness.Pair
open Finset Function Classical Setting Proof.Plain

/-- The wire of an input that stands holds the value of the input. -/
theorem wire_stands {S : Setting} {P : S.Program} {h : S.Hand} {x : S.H → S.Priv} {e : S.Replies} {j p value} {r : ℕ}
    (hk : (S.kind (S.sort p)).Exact) (hs : P.Stands h x e j) (hp : P.role p = .input j value) (hr : P.round p < r) :
    P.wire (.held p (P.maskSlot p) (some j) (P.mask p)) none h (P.before r e) =
      (S.kind _).up (value (P.own j h (x j)) (P.pub (P.before (P.round p) e))) := by
  rw [wire_input P none h _ hp]
  refine eq_of_exact hk ((S.kind _).W.add_mem (masked_mem P h p) ((S.kind _).up_mem _)) ((S.kind _).up_mem _) ?_
  have : P.before r e p = e p := if_pos hr
  rw [map_add, Kind.pr_up, Kind.pr_up, this, hs p value hp]
  simp only [Program.truth, hp]
  abel

section General
variable {S : Setting} {P : S.Program} {h : S.Hand} {e : S.Replies} {k : Kind S.H S.σ}

theorem own_vals (hV : P.Values h) {j s c} (x) (hj : j ∈ P.knows s c) :
    (P.own j h x).vals s c = (P.reads s c).map fun _ => h.car s c := by
  simp [Program.own, Program.mine, hj, (hV.1 s c).2]

theorem form_product {a b c : S.Wire k} {a' b' c' : k.P} (ha : P.wire a none h e = a') (hb : P.wire b none h e = b')
    (hc : P.wire c none h e = c') (z : k.pr (a' * b' + c') = 0) : k.pr (P.form ⟨[(a, b)], [c]⟩ 1 none h e) = 0 := by
  simp [form_one, ha, hb, hc, ← z]

theorem form_sum {a b : S.Wire k} {a' b' : k.P} (ha : P.wire a none h e = a') (hb : P.wire b none h e = b')
    (z : k.pr (a' + b') = 0) : k.pr (P.form ⟨[], [a, b]⟩ 1 none h e) = 0 := by
  simp [form_one, ha, hb, ← z]

theorem gap_one {j l} (hd : P.dealers = {j}) (hn : P.numbers j = {l}) (hf : P.factor = 1) (ι) :
    P.gap h e ι = P.num h e j l - P.wire (P.side ι) none h (P.before (P.tied + 1) e) := by
  simp [Program.gap, hd, hn, hf]
end General

variable {Z : Sizes}

theorem pieces_held {V : Type} [AddCommMonoid V] (g : Src Z.N → V) (j : Fin Z.N) (t : (G Z).Sets → (G Z).Stream) :
    pieces g (Program.held (G := G Z) j t) = ∑ U : (G Z).Sets, if j ∈ U.1 then 0 else g (t U).1 := by
  refine sum_congr rfl fun U _ => ?_
  unfold Program.held
  by_cases hU : j ∈ U.1 <;> simp [hU]

theorem wire_bit (P : (G Z).Program) (j g h e) :
    P.wire (known Z.bit j g) none h e = Z.bit.up (pieces g (Program.held (G := G Z) j h.t)) := by
  rw [known, wire_known_none, pieces_held]
  change _ = ZMod.castHom (dvd_refl 2) FieldE _
  rw [map_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases hU : j ∈ U.1 <;> simp [hU]

theorem wire_res (P : (G Z).Program) (j g h e) :
    P.wire (known Z.res j g) none h e = pieces g (Program.held (G := G Z) j h.t) := by
  rw [known, wire_known_none, pieces_held]
  rfl

theorem first_meets : (first Z).Meets := by
  rintro h x e c j φ - ⟨⟩ - hs j φ ⟨⟩
  have e₁ := wire_stands (P := first Z) (p := Place.product) (r := 6) Z.bit_exact hs rfl (by decide : 1 < 6)
  have e₂ := wire_bit (first Z) 0 (·.u) h ((first Z).before 6 e)
  have e₃ := wire_bit (first Z) 0 (·.v) h ((first Z).before 6 e)
  have key (u v : ZMod 2) : Z.bit.pr (Z.bit.up u * Z.bit.up v + Z.bit.up (u * v)) = 0 := by
    change Sizes.prE (ZMod.castHom (dvd_refl 2) FieldE u * ZMod.castHom (dvd_refl 2) FieldE v +
      ZMod.castHom (dvd_refl 2) FieldE (u * v)) = 0
    rw [map_mul, CharTwo.add_self_eq_zero, map_zero]
  exact form_product (P := first Z) (k := Z.bit) e₂ e₃ e₁ (key _ _)

theorem second_meets (rid : Digest) : (second Z rid).Meets := by
  rintro h x e c j φ hV ⟨⟩ - hs j φ ⟨⟩
  have e₁ : (second Z rid).wire (held .bit (some 0)) none h ((second Z rid).before 2 e) =
      Z.bit.up (Z.bit.pr ((((second Z rid).own 0 h (x 0)).vals .bit true).getD 0)) :=
    wire_stands (P := second Z rid) (p := Place.bit) (r := 2) Z.bit_exact hs rfl (by decide : 1 < 2)
  have e₀ : (0 : Fin Z.N) ∈ (second Z rid).knows Row4.bit true := mem_singleton_self _
  have e₂ : ((second Z rid).own 0 h (x 0)).vals .bit true = some (h.car .bit true) :=
    own_vals hV _ e₀
  have e₃ := wire_carry (second Z rid) none h ((second Z rid).before 2 e) 0 Row4.bit true
  have key (c : FieldE) : Z.bit.pr (Z.bit.up (Z.bit.pr c) + c) = 0 := by
    rw [map_add, Z.bit.pr_up]
    exact CharTwo.add_self_eq_zero (R := ZMod 2) _
  rw [e₂] at e₁
  exact form_sum (P := second Z rid) (k := Z.bit) e₁ e₃ (key _)

theorem first_gap (h e) : (first Z).gap h e ⟨(), ()⟩ = (first Z).num h e 0 () - pieces (·.R) (Program.held (G := G Z) 0 h.t) :=
  (gap_one (P := first Z) rfl rfl rfl ⟨(), ()⟩).trans (congrArg _ (wire_res (first Z) 0 (·.R) h _))

theorem first_gaps : (first Z).Gaps (matching (first Z)) := by
  intro _ h x y e _ hs _
  funext ⟨⟨⟩, ⟨⟩⟩
  change _ = gap (first Z) (Setting.known h.t) ((first Z).open' h.vals) e ((first Z).showsOn h x y e) ⟨(), ()⟩
  unfold gap
  split_ifs with h0
  · have ht : ∀ U : (G Z).Sets, 0 ∉ U.1 → (Setting.known h.t U).getD (Classical.arbitrary _) = h.t U := fun U hU => by
      have : U ≠ (G Z).plus := fun e => hU (e ▸ h0)
      simp [Setting.known, this]
    generalize hh : (⟨fun U => (Setting.known h.t U).getD (Classical.arbitrary _), _, 0, 0⟩ : (G Z).Hand) = h'
    have ht' : ∀ U : (G Z).Sets, 0 ∉ U.1 → h.t U = h'.t U := fun U hU => hh ▸ (ht U hU).symm
    have hw (i : Fin 23) (e : (G Z).Replies) : (first Z).wire (held (.digit i) (some 0)) none h e =
        (first Z).wire (held (.digit i) (some 0)) none h' e := by
      unfold held
      rw [wire_held, wire_held, wire_mask_some_none, wire_mask_some_none]
      refine congrArg (· + _) (sum_congr rfl fun U _ => ?_)
      by_cases hU : 0 ∈ U.1
      · rw [if_pos hU, if_pos hU]
      · rw [if_neg hU, if_neg hU, ht' U hU]
    have hn : (first Z).num h e 0 () = (first Z).num h' e 0 () :=
      congrArg (number gammaWeight) (funext fun i => congrArg (fun y : FieldE => decide (y ≠ 0)) (hw i _))
    rw [first_gap, first_gap, pieces_held, pieces_held, hn]
    refine congrArg _ (sum_congr rfl fun U _ => ?_)
    by_cases hU : 0 ∈ U.1
    · rw [if_pos hU, if_pos hU]
    · rw [if_neg hU, if_neg hU, ht' U hU]
  · have st := (hs 0 (mem_univ _) fun c => h0 (Z.within c)).2
    have e₁ (i : Fin 23) := wire_stands (P := first Z) (p := Place.digit i) (r := 2) Z.bit_exact st rfl (by decide : 1 < 2)
    have e₂ : (first Z).num h e 0 () =
        number (Modulus.large 9).weight ((Modulus.large 9).preimage (pieces (·.R) (Program.held (G := G Z) 0 h.t))) :=
      congrArg (number gammaWeight) (funext fun i => Proof.Game.Errors.decide_up (G := G Z) (e₁ i))
    rw [first_gap, e₂, (Proof.largeFits 9).onto, ZMod.natCast_zmod_val, sub_self]
    rfl

end SeedEngine.Witness.Pair
