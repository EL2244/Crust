import Refine.MoulinUnaided.Proof.Program.Meaning
import Refine.MoulinUnaided.Proof.Read
import MoulinUnaided.Proof.Names.RunView
/-! # The engine's forms as functions of the base values -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.Moulin.Engine (Form Var)

variable {k : Kind}
theorem lin_ext {S : Type} [AddCommGroup S] [Module Fp S] {f g : Lin →ₗ[Fp] S} (ha : ∀ a, f (atom a) = g (atom a))
    (h1 : f 1 = g 1) : f = g :=
  LinearMap.prod_ext (M := Atom →₀ Fp) (M₂ := Fp) (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (ha a)) (LinearMap.ext_ring h1)
/-- A form on the values σ of slots and u of the constant. -/
def onWith (σ : Var → Fp) (u : Fp) : Form →ₗ[Fp] Fp where
  toFun f := f.on σ + f.2 * u
  map_add' f f' := by
    show ∑ v, (f.1 v + f'.1 v) * σ v + (f.2 + f'.2) * u = ∑ v, f.1 v * σ v + f.2 * u + (∑ v, f'.1 v * σ v + f'.2 * u)
    simp only [add_mul, sum_add_distrib]; ring
  map_smul' c f := by
    show ∑ v, c * f.1 v * σ v + c * f.2 * u = c * (∑ v, f.1 v * σ v + f.2 * u)
    simp only [mul_add, mul_sum, mul_assoc]
theorem onWith_one (σ u v) : onWith σ u (Moulin.Engine.one v) = σ v := by
  show ∑ w, (Pi.single v 1 : Var → Fp) w * σ w + 0 * u = σ v
  rw [zero_mul, add_zero, Fintype.sum_eq_single v fun w h => by rw [Pi.single_eq_of_ne h, zero_mul], Pi.single_eq_same, one_mul]
theorem onWith_unit (σ u) : onWith σ u 1 = u := by
  show ∑ w, (0 : Fp) * σ w + 1 * u = u
  simp
/-- A form as a function of the base values. -/
def evF (k : Kind) : Form →ₗ[Fp] Val := LinearMap.pi fun σ => onWith (fun v => σ (place k v)) (σ (oneOf k))
theorem evF_one (v : Var) : evF k (Moulin.Engine.one v) = cell (place k v) := funext fun _ => onWith_one ..

theorem cts_le (hk : k.Valid) : k.cts ≤ 176 := (MoulinUnaided.Proof.Placing.counts hk).2.2
theorem pairs_le (hk : k.Valid) : k.pairs.length ≤ 192 := (MoulinUnaided.Proof.Placing.listed hk).1
theorem place_spot (hk : k.Valid) {x : Name} (hx : x.Uses k) :
    place k (.inl ((placing k).spot x)) = k.address x ∧ Inside k (.inl ((placing k).spot x)) := by
  have := MoulinUnaided.Proof.Placing.address_lt hk hx; have := cts_le hk
  simp only [place, Inside, placing, Fin.val_ofNat]
  omega
theorem place_at (hk : k.Valid) {x : Pr} (hx : x.Uses k) :
    place k (.inr ((placing k).at k x)) = prodAt k x ∧ Inside k (.inr ((placing k).at k x)) :=
  ⟨rfl, (List.getElem?_eq_some_iff.1 ((MoulinUnaided.Proof.Placing.placingOk k hk).paired x hx).2).1.trans_eq (by simp [placing])⟩
theorem form_atom (a : Atom) : (placing k).form k (atom a) = match a with
    | .cell x => if x.Uses k then Moulin.Engine.one (.inl ((placing k).spot x)) else 0
    | .prod x => if x.Uses k then Moulin.Engine.one (.inr ((placing k).at k x)) else 0
    | .loose .. => 0 := by
  rw [Placing.form, lift_atom]; cases a <;> rfl
theorem evF_form (hk : k.Valid) (x : Lin) : evF k ((placing k).form k x) = ev k x := by
  refine LinearMap.congr_fun (lin_ext (f := evF k ∘ₗ (placing k).form k) (fun a => ?_) ?_) x
  · rw [LinearMap.comp_apply, form_atom, ev, lift_atom]
    rcases a with y | y | _ <;> dsimp only
    · split_ifs with h
      · rw [evF_one, (place_spot hk h).1]
      · exact map_zero _
    · split_ifs with h
      · rw [evF_one, (place_at hk h).1]
      · exact map_zero _
    · exact map_zero _
  · rw [LinearMap.comp_apply, Placing.form, lift_one, ev_one]
    exact funext fun _ => onWith_unit ..

/-- The form reads slots of the session alone. -/
def supp (k : Kind) : Submodule Fp Form where
  carrier := {f | ∀ v, ¬ Inside k v → f.1 v = 0}
  add_mem' {a b} ha hb v h := by show a.1 v + b.1 v = 0; rw [ha v h, hb v h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf v h := by show c * f.1 v = 0; rw [hf v h, mul_zero]
theorem supp_one {v : Var} (h : Inside k v) : Moulin.Engine.one v ∈ supp k := fun w hw =>
  Pi.single_eq_of_ne (fun e : w = v => hw (e ▸ h)) _
theorem supp_form (hk : k.Valid) (x : Lin) : (placing k).form k x ∈ supp k := by
  have : (supp k).mkQ ∘ₗ (placing k).form k = 0 := lin_ext (fun a => ?_) ?_
  · exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun this x)
  · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [form_atom]
    rcases a with y | y | _ <;> dsimp only
    · split_ifs with h
      exacts [supp_one (place_spot hk h).2, zero_mem _]
    · split_ifs with h
      exacts [supp_one (place_at hk h).2, zero_mem _]
    · exact zero_mem _
  · refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [Placing.form, lift_one]
    exact fun _ _ => rfl
theorem place_lt {v : Var} (h : Inside k v) : place k v < oneOf k := by
  rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [place, Inside, oneOf] at h ⊢ <;> omega
theorem place_inj {v w : Var} (h : Inside k v) (h' : Inside k w) (e : place k v = place k w) : v = w := by
  rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases w with ⟨c, d⟩ | ⟨c, d⟩ <;> simp only [place, Inside] at h h' e <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq] <;> omega
theorem evF_at {f : Form} (hf : f ∈ supp k) {v : Var} (h : Inside k v) : evF k f (Pi.single (place k v) 1) = f.1 v := by
  show ∑ w, f.1 w * (Pi.single (place k v) 1 : ℕ → Fp) (place k w) + f.2 * (Pi.single (place k v) 1 : ℕ → Fp) (oneOf k) = _
  rw [Pi.single_eq_of_ne (place_lt h).ne', mul_zero, add_zero, Fintype.sum_eq_single v fun w e => ?_, Pi.single_eq_same, mul_one]
  by_cases hw : Inside k w
  · rw [Pi.single_eq_of_ne fun e' => e (place_inj hw h e'), mul_zero]
  · rw [hf w hw, zero_mul]
theorem evF_const {f : Form} (hf : f ∈ supp k) : evF k f (Pi.single (oneOf k) 1) = f.2 := by
  show ∑ w, f.1 w * (Pi.single (oneOf k) 1 : ℕ → Fp) (place k w) + f.2 * (Pi.single (oneOf k) 1 : ℕ → Fp) (oneOf k) = _
  rw [Pi.single_eq_same, mul_one, sum_eq_zero fun w _ => ?_, zero_add]
  by_cases hw : Inside k w
  · rw [Pi.single_eq_of_ne (place_lt hw).ne, mul_zero]
  · rw [hf w hw, zero_mul]

/-- The slot at a place. -/
def varAt (k : Kind) (w : ℕ) : Var :=
  if w < 16384 * k.cts then .inl (.ofNat _ (w / 16384), .ofNat _ w) else .inr (.ofNat _ (w / 16384 - k.cts), .ofNat _ w)
theorem varAt_place {v : Var} (h : Inside k v) : varAt k (place k v) = v := by
  rcases v with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [place, Inside] at h ⊢ <;> unfold varAt
  · rw [if_pos (by omega)]; simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]; omega
  · rw [if_neg (by omega)]; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat]; omega
theorem place_varAt (hk : k.Valid) {w : ℕ} (h : w < oneOf k) : Inside k (varAt k w) ∧ place k (varAt k w) = w := by
  have := cts_le hk; have := pairs_le hk
  unfold varAt oneOf at *
  split_ifs <;> simp only [place, Inside, Fin.val_ofNat] <;> omega
/-- The holder's shares of the base values. -/
def baseOf (k : Kind) : Holder → ℕ → Fp
  | .party σ least, w => if w < oneOf k then σ (varAt k w) else least.toNat
  | .coordinator, _ => 0
theorem baseOf_one (h : Holder) : baseOf k h (oneOf k) = h.least.toNat := by cases h <;> simp [baseOf, Holder.least]
theorem share_eq (h : Holder) {f : Form} (hf : f ∈ supp k) : h.share f = evF k f (baseOf k h) := by
  show _ = ∑ v, f.1 v * baseOf k h (place k v) + f.2 * baseOf k h (oneOf k)
  rcases h with ⟨σ, least⟩ | _
  · show ∑ v, f.1 v * σ v + _ = _
    refine congrArg₂ (· + ·) (sum_congr rfl fun v _ => ?_) ?_
    · by_cases hv : Inside k v
      · rw [baseOf, if_pos (place_lt hv), varAt_place hv]
      · rw [hf v hv, zero_mul, zero_mul]
    · cases least <;> simp [baseOf]
  · simp only [Holder.share, baseOf, mul_zero, sum_const_zero, add_zero]
theorem share_form (hk : k.Valid) (h : Holder) (x : Lin) : h.share ((placing k).form k x) = ev k x (baseOf k h) := by
  rw [share_eq h (supp_form hk x), evF_form hk]
theorem Spans.fps (hk : k.Valid) {l a b f} (h : Spans k l a b f) (hb : b ≤ oneOf k) : Fps l (b - a) fun i => f (varAt k (a + i)) :=
  ⟨h.1, fun i hi => by
    obtain ⟨u, e⟩ := place_varAt hk (w := a + i) (by omega)
    simpa only [e, Nat.add_sub_cancel_left] using h.2 _ u (by omega) (by omega)⟩

variable [Ext]
theorem weighs {R : Run} {p : program.Program} {seen : List (Form × Fp)} (g : Formed R p) (one : oneAt p = oneOf k)
    (all : p.values.val.length = p.count.val) (ho : opens R p = seen.map fun x => evF k x.1)
    (hs : ∀ x ∈ seen, x.1 ∈ supp k) (hv : ∀ i : Fin seen.length, R.vals i = seen[i].2) : Weighs k p seen := by
  intro wide f p' shed
  have keep : Formed R p' ∧ opens R p' = opens R p ∧ p'.layout = p.layout ∧ p'.count = p.count ∧ p'.values = p.values := by
    induction shed with
    | refl => exact ⟨g, rfl, rfl, rfl, rfl⟩
    | tail _ e ih =>
      obtain ⟨a, b, c, d, f⟩ := (spec_ok _).1 (e ▸ shed_spec ih.1)
      exact ⟨a, b.trans ih.2.1, c.trans ih.2.2.1, d.trans ih.2.2.2.1, f.trans ih.2.2.2.2⟩
  obtain ⟨g', o', l', c', v'⟩ := keep
  have len : p'.count.val = seen.length := by rw [← g'.opens_length, o', ho, List.length_map]
  have one' : oneAt p' = oneOf k := by rw [oneAt, l']; exact one
  let c (i : ℕ) : Fp := if h : i < seen.length then Wire.filled P seen.length f ⟨i, h⟩ else 0
  refine spec_mono (weigh_spec g' (by rw [v', c', all]) wide f (c := c) fun i => ?_) fun y ⟨w, κ, hw, ht, e⟩ => ?_
  · simp only [c, dif_pos (i.2.trans_eq len), Wire.filled, len]
  rw [one', len, o', ho] at *
  rw [show ∑ i, Wire.filled P seen.length f i • seen[i] = ∑ i : Fin seen.length, c i • seen[i] from
    sum_congr rfl fun i _ => by simp only [c, dif_pos i.2]]
  clear_value c
  set sum := ∑ i : Fin seen.length, c i • seen[i] with hsum
  have s1 : sum.1 = ∑ i : Fin seen.length, c i • seen[i].1 := by rw [hsum, Prod.fst_sum]; rfl
  have s2 : sum.2 = ∑ i ∈ range seen.length, c i * R.vals i := by
    rw [hsum, Prod.snd_sum, sum_range]; exact sum_congr rfl fun i _ => by rw [hv]; rfl
  have mem : sum.1 ∈ supp k := s1 ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs _ (List.getElem_mem _))
  have val (σ) : evF k sum.1 σ = ∑ j ∈ range (oneOf k), w j * σ j + κ * σ (oneOf k) := by
    rw [← e, s1, map_sum, Finset.sum_apply, sum_range]
    exact sum_congr rfl fun i _ => by simp
  refine ⟨⟨hw.1, fun v hv _ lt => (hw.2 _ lt).congr ?_⟩, ht.congr ?_⟩
  · rw [← evF_at mem hv, val, Pi.single_eq_of_ne (place_lt hv).ne', mul_zero, add_zero,
      sum_eq_single (s := range (oneOf k)) (place k v) (fun j _ e => by rw [Pi.single_eq_of_ne e, mul_zero])
        (fun h => absurd (mem_range.2 (place_lt hv)) h), Pi.single_eq_same, mul_one]
  · rw [s2, ← evF_const mem, val, Pi.single_eq_same, mul_one,
      sum_eq_zero (s := range (oneOf k)) fun j hj => by rw [Pi.single_eq_of_ne (mem_range.1 hj).ne, mul_zero], zero_add]
end Refine.MoulinUnaided.Prog
