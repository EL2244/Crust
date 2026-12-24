import MoulinUnaided.Proof.Box.BatchLaw
import MoulinUnaided.Proof.Box.KeyingMake
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup}

theorem batchValues {r nb} {P : Finset (Party G)} {h} {x : Script G} {o} (hP : h ∈ P) (ho : x.out (batch r nb) = some o)
    (hx : x.True P (batch r nb)) : (x.again P h (batch r nb) o).map (·.map (value P)) =
      (unif Free).map fun d => (o.map fun _ => (0 : Moulin.Fp)).plus r d := by
  obtain ⟨t, N, w, ht⟩ := total_batching r nb x.view 0
  refine batch_law hP ho hx _ id (fun _ _ => rfl) _
    (if (t.map fun _ => (0 : Moulin.Fp)) = o.map fun _ => 0 then N * Fintype.card Free else 0) fun F => ?_
  have twice : (t.map fun _ => (0 : Moulin.Fp)).map (fun _ => (0 : Moulin.Fp)) = t.map fun _ => 0 := Batch.map_map ..
  simp only [ht, Batch.plus_zero, twice]
  split_ifs with e
  · simp only [e, id]
    rw [tsum_eq_avg, mean_map, mul_assoc]
  · rw [tsum_zero, mul_zero, zero_mul]
theorem handValues {N : Named G} {P : Finset (Party G)} {h o} (hG : G.Ok) (hP : h ∈ P) (ho : N.x.out (reshare G N.ρ N.g) = some o)
    (hf : N.Fits P (reshare G N.ρ N.g) (·.deal) N.x) :
    (N.again P h (reshare G N.ρ N.g) (·.deal) o).map (fun o' => ((fun j p => o'.deal.holds P N.off (some j) (.inl p) : Party G → Auth Moulin.Fp),
      o'.entry.map (value P), o'.move.map (value P))) =
    (unif (Auth Moulin.Fp × (Fin 982 → Moulin.F) × (Fin 127 → Auth Moulin.Fp) × Moving)).map fun (k, β, ψ, mb, ω, α, α') => let u := o.deal.holds P N.off
      (fun j => (fun p => u (some j) (.inl p)) + curve Moulin.Fp N.ρ (k - fun p => u none (.inl p)) ψ j,
        (o.entry.map fun _ => (0 : Moulin.Fp)).plus k β, (o.move.map fun _ => (0 : Moulin.Fp)).plus k.v.s.1 mb ω α α') := by
  have hv := image_handing (G := G) (value P) N.ρ N.g
  obtain ⟨t, w1, h1⟩ := total_entering N.x.view 0
  obtain ⟨M, w2, h2⟩ := total_dealing hG N (d₀ := o.deal.map (value P)) ((sure_handing N.ρ N.g).values hv ho hf.1) N.x.view w1
  obtain ⟨t', w3, h3⟩ := total_moving N.x.view w2
  let out (y : Party G → Auth Moulin.Fp) (e : Loading Moulin.Fp) (m : Conversion Moulin.Fp) : (Party G → Auth Moulin.Fp) × Loading Moulin.Fp × Conversion Moulin.Fp :=
    (fun j p => y j p + N.off j (.inl p), e, m)
  let E (e : Loading Moulin.Fp) (m : Conversion Moulin.Fp) : Prop :=
    e.map (fun _ => (0 : Moulin.Fp)) = o.entry.map (fun _ => 0) ∧ m.map (fun _ => (0 : Moulin.Fp)) = o.move.map fun _ => 0
  refine keying_law hP hv (image_handing (blind h) _ _) (image_handing (0 : Moulin.Fp →ₗ[Moulin.Fp] Unit) _ _) (takes_handing hG _ _) ho
    (·.deal) (·.deal) (fun _ => rfl) (fun _ => rfl) hf (fun a => E a.entry a.move)
    (fun o' e => ⟨(congrArg (·.entry.map fun _ => (0 : Moulin.Fp)) e :), (congrArg (·.move.map fun _ => (0 : Moulin.Fp)) e :)⟩) _
    (fun a => out (fun j p => a.deal.point (some j) (.inl p)) a.entry a.move) (fun o' e => rfl)
    (M := (if E (.blank t) (.blank t') then M else 0) *
      Fintype.card (Auth Moulin.Fp × (Fin 982 → Moulin.F) × (Fin 127 → Auth Moulin.Fp) × Moving)) fun F => ?_
  have step (k : Auth Moulin.Fp) (e : Loading Moulin.Fp) := h2 k fun y w => (conversion k.v.s.1).total N.x.view w fun m _ =>
    if E e m then F (out y e m) else 0
  have ek (k α) : ((Loading.blank t).plus k α).k = k := zero_add k
  simp only [reshare, total_bind, h1, total_pure, total_test, ek]
  simp only [h3] at step
  refine (tsum_congr fun k => tsum_congr fun α => step k _).trans ?_
  rw [mean_map, mul_assoc, ← tsum_eq_avg]
  simp only [ENNReal.tsum_mul_left, tsum_pair (X := Auth Moulin.Fp), tsum_pair (X := Fin 982 → Moulin.F), tsum_pair (X := Fin 127 → Auth Moulin.Fp)]
  by_cases hE : E (.blank t) (.blank t')
  · rw [if_pos hE]
    refine congrArg _ (tsum_congr fun k => tsum_congr fun α => tsum_congr fun ψ => tsum_congr fun ⟨mb, ω, a, a'⟩ => ?_)
    refine (if_pos hE).trans (congrArg F (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact (holds_curve _ _ _).trans (by rw [← holds_none])
    · exact congrArg (Loading.plus · k α) hE.1
    · exact congrArg (Conversion.plus · k.v.s.1 mb ω a a') hE.2
  · rw [if_neg hE, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    simp only [ENNReal.tsum_eq_zero]
    exact fun _ _ _ _ => if_neg hE
attribute [local irreducible] keygen keyRest dealing whole keyOf curve modP in
theorem makeValues {N : Named G} {h o} (hG : G.Ok) (hP : h ∈ G.on N.ρ) (ho : N.x.out (keygen G N.ρ N.g) = some o)
    (hf : N.Fits (G.on N.ρ) (keygen G N.ρ N.g) (·.deal) N.x) : let P := G.on N.ρ; let r := (G.cls N.ρ).row
    (N.again P h (keygen G N.ρ N.g) (·.deal) o).map (fun o' =>
      ((fun j p => o'.deal.holds P N.off (some j) (.inl p) + o'.Δ p : Party G → Auth Moulin.Fp), o'.move.map (value P), o'.tee.map (value P))) =
    (unif (Signs × Moulin.Proof.Quotient × (Fin 3 → Moulin.Fp) × (Fin 127 → Auth Moulin.Fp) × Moving × Moulin.F × (Fin 256 × Fin 2 → Moulin.F))).map
      fun (e, qm, tk, ψ, (mb, ω, α, α'), β, β') => let s := keyOf e; let u := o.deal.holds P N.off
      (fun j => (fun p => u (some j) (.inl p) + o.Δ p) + curve Moulin.Fp N.ρ (whole r s tk - fun p => u none (.inl p) + o.Δ p) ψ j,
        (o.move.map fun _ => (0 : Moulin.Fp)).plus (modP s).1 mb ω α α', (o.tee.map fun _ => (0 : Moulin.Fp)).plus r s qm β β') := by
  intro P r
  have hv := image_making (G := G) (value_one P) N.ρ N.g
  obtain ⟨M, w1, h1⟩ := total_dealing hG N (d₀ := o.deal.map (value P)) ((sure_making N.ρ N.g).values hv ho hf.1) N.x.view 0
  obtain ⟨Δ, t₁, t₂, t₃, M', h2⟩ := total_keyRest (G.cls N.ρ) N.x.view w1
  let out (y : Party G → Auth Moulin.Fp) (a : Auth Moulin.Fp × Conversion Moulin.Fp × Image Moulin.Fp) : (Party G → Auth Moulin.Fp) × Conversion Moulin.Fp × Image Moulin.Fp :=
    (fun j p => y j p + N.off j (.inl p) + a.1 p, a.2)
  let E (a : Auth Moulin.Fp × Conversion Moulin.Fp × Image Moulin.Fp) : Prop :=
    a.1 = o.Δ ∧ a.2.1.map (fun _ => (0 : Moulin.Fp)) = o.move.map (fun _ => 0) ∧ a.2.2.map (fun _ => (0 : Moulin.Fp)) = o.tee.map fun _ => 0
  refine keying_law hP hv (image_making (blind_one h) _ _) (image_making (φ := (0 : Moulin.Fp →ₗ[Moulin.Fp] Unit)) rfl _ _)
    (takes_making hG _ _) ho (·.deal) (·.deal) (fun _ => rfl) (fun _ => rfl) hf (fun a => E (a.Δ, a.move, a.tee))
    (fun o' e => ⟨(congrArg (·.Δ) e :), (congrArg (·.move.map fun _ => (0 : Moulin.Fp)) e :),
      (congrArg (·.tee.map fun _ => (0 : Moulin.Fp)) e :)⟩) _
    (fun a => out (fun j p => a.deal.point (some j) (.inl p)) (a.Δ, a.move, a.tee)) (fun o' e => rfl)
    (M := (if E (Δ, .blank t₁, blankTee t₂ t₃) then M * M' else 0) * Fintype.card (Signs × Moulin.Proof.Quotient × (Fin 3 → Moulin.Fp) ×
      (Fin 127 → Auth Moulin.Fp) × Moving × Moulin.F × (Fin 256 × Fin 2 → Moulin.F))) fun F => ?_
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
    refine (if_pos hE).trans (congrArg F (Prod.ext (funext₂ fun j p => ?_) (Prod.ext ?_ ?_)))
    · have e' : whole r (keyOf e) tk - Δ - (fun p => (o.deal.map (value P)).point none (.inl p)) =
          whole r (keyOf e) tk - fun p => o.deal.holds P N.off none (.inl p) + o.Δ p := by
        rw [sub_sub, ← holds_none, add_comm, show Δ = o.Δ from hE.1]
        rfl
      simp only [r] at e'
      simp only [out, r, e', Pi.add_apply]
      rw [show Δ = o.Δ from hE.1, add_right_comm _ _ (N.off j _), add_right_comm]
      rfl
    · exact congrArg (Conversion.plus · _ mb ω a a') hE.2.1
    · exact congrArg (Image.plus · r _ qm β β') hE.2.2
  · rw [if_neg hE, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    simp only [ENNReal.tsum_eq_zero]
    exact fun _ _ => ite_eq_right_iff.2 fun _ => if_neg hE
end MoulinUnaided.Box
