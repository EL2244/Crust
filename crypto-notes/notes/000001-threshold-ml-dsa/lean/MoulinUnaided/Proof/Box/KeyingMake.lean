import MoulinUnaided.Proof.Box.GadgetNum
import MoulinUnaided.Proof.Box.GadgetTrit
import MoulinUnaided.Proof.Box.KeyingGram
import MoulinUnaided.Proof.Box.KeyingHand
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup}

def keyTest (r : Moulin.Proof.Row) (v : Moulin.Fp) (f : Fin 127 → Moulin.Fp) : Program Moulin.Fp (Moulin.Fp × Moulin.Fp) := do
  let good := (List.ofFn (← each 6 fun _ => candidate)).reduceOption
  need (2 ≤ good.length)
  let sq ← mul f f
  let b0 ← (good.getD 0 ⟨0, 0⟩).atMost v r.cap0
  let b1 ← (good.getD 1 ⟨0, 0⟩).atMost (∑ i, sq i) r.cap1
  pure (b0, b1)
theorem total_keyTest (c : Moulin.Proof.Class) (view : ℕ → Moulin.Fp) (w : ℕ) : ∃ (M : ℝ≥0∞) (w' : ℕ), ∀ v f F,
    (keyTest c.row v f).total view w F =
      M * F (if v.val ≤ c.row.cap0 then 1 else 0, if (∑ i, f i * f i).val ≤ c.row.cap1 then 1 else 0) w' := by
  obtain ⟨t, M, w', h⟩ := total_each (view := view) 6 (fun (_ : Unit) _ => candidate)
    (fun _ _ (t : Bool) (gr : Moulin.Fp) => if t then some (Num.of 22 gr.val) else none) (fun _ w =>
      let ⟨t, M, w', h⟩ := total_candidate view w; ⟨t, M, w', fun _ => h⟩) w
  replace h := h ()
  rcases first_two (α := Num 22 Moulin.Fp) t with no | ⟨i, j, hij, yes⟩
  · refine ⟨0, 0, fun v f F => ?_⟩
    simp only [keyTest, total_bind, h, total_need, if_neg (no _), tsum_zero, mul_zero, zero_mul]
  obtain ⟨C, hC⟩ := two_pins hij (view w') (view (w' + 1))
  refine ⟨M * C, w' + 1 + 1, fun v f F => ?_⟩
  simp only [keyTest, total_bind, h, total_need, total_mul, total_pure]
  rw [mul_assoc, ← hC v (∑ i, f i * f i)]
  refine congrArg _ (tsum_congr fun x => ?_)
  obtain ⟨l, hl⟩ := yes fun i => Num.of 22 (x i).val
  rw [hl, if_pos (by simp), List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, total_atMost (caps_lt c).1,
    total_atMost (caps_lt c).2]
  rfl
def keyRest (r : Moulin.Proof.Row) (k : Auth Moulin.Fp) : Program Moulin.Fp (Auth Moulin.Fp × Conversion Moulin.Fp × Image Moulin.Fp) := do
  let s := keyOn (← trits Trit)
  let move ← conversion s.1
  let slots ← pairing 1 16 s s
  let gm : Fin 128 → Moulin.Fp := fun i => nth (intt slots) i
  let tk ← fresh (Fin 3)
  let tg ← tags tk (.of s gm)
  let b ← keyTest r (gm 0) fun i => gm i.succ
  let row ← tied fun _ : Unit => ![b.1, b.2]
  let qb ← bits (Fin (6 * 256) × Fin 20)
  let tz ← tied (meet s.1 fun c => s.2 c + (q : Moulin.Fp) • ∑ j, (2 : Moulin.Fp) ^ j.val • qb (c, j))
  pure (← open' (Auth.of (.of s gm) tk tg - k), move, ⟨row (), tz⟩)
theorem total_making (ρ : ℕ) (g : Toss) (view : ℕ → Moulin.Fp) (F : KeygenOut G Moulin.Fp → ℕ → ℝ≥0∞) : (keygen G ρ g).total view 0 F =
    ∑' k, (dealing G (G.t ρ) g k).total view 0 fun d w => (keyRest (G.cls ρ).row k).total view w fun a w =>
      F ⟨d, a.1, a.2.1, a.2.2⟩ w := by
  simp only [keygen, keyRest, keyTest, total_bind, total_fresh, total_pure]
def blankTee (t : Fin 2 → Moulin.Fp) (t' : Fin 256 × Fin 2 → Fin 5 ⊕ Fin 3 → Moulin.Fp) : Image Moulin.Fp := ⟨.blank t, fun i => .blank (t' i)⟩
theorem total_keyRest (c : Moulin.Proof.Class) (view : ℕ → Moulin.Fp) (w : ℕ) : ∃ (Δ : Auth Moulin.Fp) (t₁ : _) (t₂ : _) (t₃ : _) (M : ℝ≥0∞),
    ∀ k (F : Auth Moulin.Fp × Conversion Moulin.Fp × Image Moulin.Fp → ℝ≥0∞), (keyRest c.row k).total view w (fun a _ => F a) =
      M * ∑' e : Signs, ∑' x : Moving, ∑' tk, ∑' β : Moulin.F, ∑' qm : Moulin.Proof.Quotient, ∑' β',
        if Δ = whole c.row (keyOf e) tk - k then F (Δ, (Conversion.blank t₁).plus (modP (keyOf e)).1 x.1 x.2.1 x.2.2.1 x.2.2.2,
          (blankTee t₂ t₃).plus c.row (keyOf e) qm β β') else 0 := by
  obtain ⟨M1, w1, h1⟩ := total_trits Trit view w
  obtain ⟨t₁, w2, h2⟩ := total_moving view w1
  obtain ⟨M3, w3, h3⟩ := total_keyTest c view w2
  obtain ⟨t₂, w4, h4⟩ := total_tied Unit (Fin 2) view w3
  obtain ⟨M5, w5, h5⟩ := total_bits (Fin (6 * 256) × Fin 20) view w4
  obtain ⟨t₃, w6, h6⟩ := total_tied (Fin 256 × Fin 2) (Fin 5 ⊕ Fin 3) view w5
  refine ⟨since Spot view w6, t₁, t₂ (), t₃, M1 * (M3 * M5), fun k F => ?_⟩
  rw [← digits.tsum_eq]
  simp only [keyRest, total_bind, h1, keyOn_trit, h2, total_pairing]
  simp only [gram'_slots c]
  simp only [total_fresh, total_tags, h3,
    h4, h5, h6, total_tell, total_pure, quotientBits_val, ENNReal.tsum_mul_left, mul_assoc]
  refine congrArg _ (congrArg _ (congrArg _ (tsum_congr fun e => tsum_congr fun x => tsum_congr fun tk => ?_)))
  rw [← (Equiv.funUnique Unit Moulin.F).tsum_eq]
  refine tsum_congr fun β => Eq.trans ?_ (quotientBits.tsum_eq _)
  refine tsum_congr fun qb => tsum_congr fun β' => ite_same Iff.rfl fun hΔ => congrArg F ?_
  refine Prod.ext hΔ.symm (Prod.ext rfl (congrArg₂ Image.mk (congrArg (Row.plus (.blank (t₂ ())) · (β ())) ?_) rfl))
  rw [bitVals_eq, Moulin.Proof.bits, sides_eq]
  simp only [Int.cast_sum, Int.cast_mul, sq, Fin.castLE_zero]
theorem tsum_order {K Ψ E X T B Q B' : Type} (g : K → Ψ → E → X → T → B → Q → B' → ℝ≥0∞) :
    ∑' k, ∑' ψ, ∑' e, ∑' x, ∑' t, ∑' b, ∑' q, ∑' b', g k ψ e x t b q b' = ∑' z : E × Q × T × Ψ × X × B × B', ∑' k,
      g k z.2.2.2.1 z.1 z.2.2.2.2.1 z.2.2.1 z.2.2.2.2.2.1 z.2.1 z.2.2.2.2.2.2 := by
  let e : (E × Q × T × Ψ × X × B × B') × K ≃ K × Ψ × E × X × T × B × Q × B' :=
    ⟨fun ((e, q, t, ψ, x, b, b'), k) => (k, ψ, e, x, t, b, q, b'),
      fun (k, ψ, e, x, t, b, q, b') => ((e, q, t, ψ, x, b, b'), k), fun _ => rfl, fun _ => rfl⟩
  have := e.tsum_eq fun (k, ψ, e, x, t, b, q, b') => g k ψ e x t b q b'
  rw [tsum_pair] at this
  refine Eq.trans ?_ this.symm
  simp only [tsum_pair]
theorem tsum_pin (Δ v : Auth Moulin.Fp) {_ : ∀ k, Decidable (Δ = v - k)} (H : Auth Moulin.Fp → ℝ≥0∞) :
    ∑' k, (if Δ = v - k then H k else 0) = H (v - Δ) := by
  rw [tsum_eq_single (v - Δ) fun k hk => if_neg fun e => hk (by rw [e, sub_sub_cancel]), if_pos (sub_sub_cancel _ _).symm]

def teeOver (x a : Image Moulin.Fp) : Image Moulin.Fp := ⟨rowOver x.bits a.bits, fun i => rowOver (x.tz i) (a.tz i)⟩
theorem teeOver_share {P : Finset (Party G)} {h : Party G} (hP : h ∈ P) {x x' : Image (Sh G)}
    (e : x'.map (blind h) = x.map (blind h)) : x'.map (share P h) = teeOver (x.map (stand P h)) (x'.map (value P)) :=
  congrArg₂ Image.mk (rowOver_share hP (congrArg (·.bits) e)) (funext fun i => rowOver_share hP (congrArg (·.tz i) e))
theorem teeOver_plus {S : Type} {t t'} {x : Image S} (e : blankTee t t' = x.map fun _ => 0) (φ : S → Moulin.Fp) (r s qm β β') :
    teeOver (x.map φ) ((blankTee t t').plus r s qm β β') = (x.map φ).plus r s qm β β' :=
  congrArg₂ Image.mk (rowOver_plus (congrArg (·.bits) e) φ _ _) (funext fun i => rowOver_plus (congrArg (·.tz i) e) φ _ _)

attribute [local irreducible] keygen keyRest dealing whole keyOf curve modP in
theorem keygenGives : KeygenGives := by
  intro G N h o hG hh P c r ho hf
  have hP : h ∈ P := (mem_sdiff.1 hh).1
  have hv := image_making (G := G) (value_one P) N.ρ N.g
  obtain ⟨M, w1, h1⟩ := total_dealing hG N (d₀ := o.deal.map (value P)) ((sure_making N.ρ N.g).values hv ho hf.1) N.x.view 0
  obtain ⟨Δ, t₁, t₂, t₃, M', h2⟩ := total_keyRest (G.cls N.ρ) N.x.view w1
  let out (y : Party G → Auth Moulin.Fp) (a : Auth Moulin.Fp × Conversion Moulin.Fp × Image Moulin.Fp) : (Party G → Auth Moulin.Fp) × (Party G → Conversion Moulin.Fp × Image Moulin.Fp) :=
    (fun j p => y j p + N.off j (.inl p) + a.1 p, fun j => if j = h then
      (moveOver (o.move.map (stand P h)) a.2.1, teeOver (o.tee.map (stand P h)) a.2.2)
      else (o.move.map (share P j), o.tee.map (share P j)))
  let E (a : Auth Moulin.Fp × Conversion Moulin.Fp × Image Moulin.Fp) : Prop :=
    a.1 = o.Δ ∧ a.2.1.map (fun _ => (0 : Moulin.Fp)) = o.move.map (fun _ => 0) ∧ a.2.2.map (fun _ => (0 : Moulin.Fp)) = o.tee.map fun _ => 0
  refine keying_law hP hv (image_making (blind_one h) _ _) (image_making (φ := (0 : Moulin.Fp →ₗ[Moulin.Fp] Unit)) rfl _ _)
    (takes_making hG _ _) ho (·.deal) (·.deal) (fun _ => rfl) (fun _ => rfl) hf (fun a => E (a.Δ, a.move, a.tee))
    (fun o' e => ⟨(congrArg (·.Δ) e :), (congrArg (·.move.map fun _ => (0 : Moulin.Fp)) e :),
      (congrArg (·.tee.map fun _ => (0 : Moulin.Fp)) e :)⟩) _
    (fun a => out (fun j p => a.deal.point (some j) (.inl p)) (a.Δ, a.move, a.tee)) (fun o' e => ?_)
    (M := (if E (Δ, .blank t₁, blankTee t₂ t₃) then M * M' else 0) * Fintype.card (Signs × Moulin.Proof.Quotient × (Fin 3 → Moulin.Fp) ×
      (Fin 127 → Auth Moulin.Fp) × Moving × Moulin.F × (Fin 256 × Fin 2 → Moulin.F))) fun F => ?_
  · have e1 : o'.move.map (blind h) = o.move.map (blind h) := congrArg KeygenOut.move e
    have e2 : o'.tee.map (blind h) = o.tee.map (blind h) := congrArg KeygenOut.tee e
    refine Prod.ext rfl (funext fun j => ?_)
    show (_, _) = ite _ _ _
    split_ifs with hj
    · rw [hj, moveOver_share hP e1, teeOver_share hP e2]
      rfl
    · rw [← share_comp_blind (P := P) hj]
      exact Prod.ext (congrArg (Conversion.map (share P j)) e1) (congrArg (Image.map (share P j)) e2)
  have step (k : Auth Moulin.Fp) := h1 k fun y w => (keyRest r k).total N.x.view w fun a _ => if E a then F (out y a) else 0
  rw [total_making]
  simp only [total_test]
  refine (tsum_congr step).trans ?_
  refine (tsum_congr fun k => congrArg _ (tsum_congr fun ψ => h2 k _)).trans ?_
  simp only [ENNReal.tsum_mul_left]
  rw [tsum_order, mean_map, mul_assoc, ← tsum_eq_avg, ← mul_assoc]
  by_cases hE : E (Δ, .blank t₁, blankTee t₂ t₃)
  · rw [if_pos hE]
    refine congrArg _ (tsum_congr fun ⟨e, qm, tk, ψ, ⟨mb, ω, a, a'⟩, β, β'⟩ => (tsum_pin _ _ _).trans ?_)
    refine (if_pos hE).trans (congrArg F (Prod.ext (funext₂ fun j p => ?_) (funext fun j => ?_)))
    · have e' : whole r (keyOf e) tk - Δ - (fun p => (o.deal.map (value P)).point none (.inl p)) =
          whole r (keyOf e) tk - fun p => o.deal.holds P N.off none (.inl p) + o.Δ p := by
        rw [sub_sub, ← holds_none, add_comm, show Δ = o.Δ from hE.1]
        rfl
      simp only [r] at e'
      simp only [out, r, e', Pi.add_apply]
      rw [show Δ = o.Δ from hE.1, add_right_comm _ _ (N.off j _), add_right_comm]
      rfl
    · simp only [out, r, moveOver_plus (t := t₁) hE.2.1, teeOver_plus (t := t₂) (t' := t₃) hE.2.2]
  · rw [if_neg hE, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    simp only [ENNReal.tsum_eq_zero]
    exact fun _ _ => ite_eq_right_iff.2 fun _ => if_neg hE
end MoulinUnaided.Box
