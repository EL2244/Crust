import Model.QM.FamPick
namespace Skel.Q
open Skel Skel.Dist Skel.Prog
set_option linter.unusedSectionVars false

theorem add_le_add' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind

theorem mixE {α β : Type} (T : Dist α) (d : Dist β) {f f' : β → α → Rat} {e : Rat} (he : 0 ≤ e)
    (h : ∀ b, d.Supp b → T.E (f b) ≤ T.E (f' b) + e) :
    T.E (fun x => d.E fun b => f b x) ≤ T.E (fun x => d.E fun b => f' b x) + e := by
  rw [E_comm T d, E_comm T d]
  have a := E_mono_supp (d := d) h
  rw [E_add, E_const] at a
  have b := Rat.mul_le_mul_of_nonneg_right d.mass_le_one he
  exact Rat.le_trans a (Rat.add_le_add_left.2 (by rwa [Rat.one_mul] at b))

theorem sumLe {β : Type} (l : List β) {f f' N D : β → Rat} {A C N0 D0 : Rat} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ o ∈ l, f o ≤ f' o + (A * N o + C * D o)) (hN : lsum l N ≤ N0) (hD : lsum l D ≤ D0) :
    lsum l f ≤ lsum l f' + (A * N0 + C * D0) := by
  have a := lsum_le h
  rw [lsum_add, lsum_add, lsum_mul_left, lsum_mul_left] at a
  have b := Rat.mul_le_mul_of_nonneg_left hN hA
  have c := Rat.mul_le_mul_of_nonneg_left hD hC
  grind

def eA (c1 c2 : Rat) (L a m : Nat) : Rat := m * (c1 + c2 * (4 * ((a + (L + 1) * m : Nat) : Rat)))
def eB (c2 : Rat) (m : Nat) : Rat := m * c2
section arith
variable {c1 c2 : Rat} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2)
include h2
theorem eB_nonneg (m : Nat) : 0 ≤ eB c2 m := Rat.mul_nonneg Rat.natCast_nonneg h2
theorem e_call (L a m : Nat) (N D : Rat) :
    eA c1 c2 L a m * N + eB c2 m * (D + 4 * N) = eA c1 c2 L (a + 1) m * N + eB c2 m * D := by
  unfold eA eB
  rw [show a + 1 + (L + 1) * m = (a + (L + 1) * m) + 1 by omega, Rat.natCast_add (a + (L + 1) * m) 1]
  generalize ((a + (L + 1) * m : Nat) : Rat) = K
  simp only [Rat.natCast_ofNat]
  grind
theorem e_open (L a m : Nat) {N : Rat} (hN : 0 ≤ N) (D : Rat) :
    (eA c1 c2 L a m + eB c2 m * (4 * L) + c1) * N + (eB c2 m + c2) * (D + 4 * N) ≤
      eA c1 c2 L a (m + 1) * N + eB c2 (m + 1) * D := by
  unfold eA eB
  rw [show a + (L + 1) * (m + 1) = (a + (L + 1) * m) + L + 1 by rw [Nat.mul_succ]; omega, Rat.natCast_add (a + (L + 1) * m + L) 1,
    Rat.natCast_add (a + (L + 1) * m) L, Rat.natCast_add m 1]
  have k0 : (0 : Rat) ≤ ((a + (L + 1) * m : Nat) : Rat) := Rat.natCast_nonneg
  have l0 : (0 : Rat) ≤ (L : Rat) := Rat.natCast_nonneg
  generalize ((a + (L + 1) * m : Nat) : Rat) = K at *
  have p := Rat.mul_nonneg (Rat.mul_nonneg h2 (Rat.add_nonneg k0 l0)) hN
  simp only [Rat.natCast_ofNat]
  grind
include h1
theorem eA_nonneg (L a m : Nat) : 0 ≤ eA c1 c2 L a m :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.add_nonneg h1 (Rat.mul_nonneg h2 (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)))
end arith

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {R : Reg X Y} {uY : List Y} {zs : List X}

theorem opts_nodup (hY : Full uY) : (none :: uY.map some).Nodup :=
  List.nodup_cons.2 ⟨by simp, List.pairwise_map.2 (hY.nodup.imp fun h e => h (Option.some.inj e))⟩
theorem opts_all (hY : Full uY) (o : Option Y) : o ∈ none :: uY.map some := by
  cases o with
  | none => simp
  | some y => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, hY.all y, rfl⟩)

theorem ar_w {x y z A C N D L η b S t : Rat} (h1 : x ≤ y + (A * N + C * (D + 4 * t * N))) (h2 : y ≤ z + (L * η * N + b * N + S))
    (ht : C * (4 * t * N) ≤ C * (4 * L * N)) : x ≤ z + ((A + C * (4 * L)) * N + C * D + L * η * N) + (b * N + S) := by grind

theorem open_w (hY : Full uY) (hn : zs.Nodup) {η : Rat} (hη : 0 < η) (pass : Y → Bool) {V W : (X → Y) → Option Y → R.V → Rat}
    (hV : Quad η V) (W0 : ∀ g o, W g o (fun _ => 0) = 0) (τ : Table X Y) (l : List X) (hl : ∀ x ∈ l, x ∈ zs) {L : Nat}
    (hL : l.length ≤ L) {A C : Rat} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (ih : ∀ o (Ψ : Fam R), (tabs uY R.y0 zs).E (fun h => W (over τ h) o (Ψ h)) ≤
      (tabs uY R.y0 zs).E (fun h => V (over τ h) o (Ψ h)) + (A * Nf uY zs Ψ + C * Df uY zs Ψ)) (Φ : Fam R) :
    (tabs uY R.y0 zs).E (fun h => W (over τ h) (pickH pass (over τ h) l) (Φ h)) ≤
      (tabs uY R.y0 zs).E (fun h => ((pickProg pass l).run (lazy uY) []).E fun r => V (over r.2 (over τ h)) r.1 (Φ h)) +
      ((A + C * (4 * L)) * Nf uY zs Φ + C * Df uY zs Φ + L * η * Nf uY zs Φ) +
      (lsum τ (fun e => ind (decide (e.1 ∈ l))) * Nf uY zs Φ + (1 + η⁻¹) * lsum zs fun z => ind (decide (z ∈ l)) * Dx uY zs z Φ) := by
  have dep : ∀ (h : X → Y) x y, x ∉ l → pickH pass (over τ (setAt h x y)) l = pickH pass (over τ h) l := fun h x y hx =>
    pickH_congr pass fun z hz => over_set_ne τ h y fun e => hx (e ▸ hz)
  have N0 := Nf_nonneg (uY := uY) (zs := zs) Φ
  have lL : (l.length : Rat) ≤ (L : Rat) := Rat.natCast_le_natCast.2 hL
  have a1 := sumLe (none :: uY.map some) hA hC (fun o _ => ih o (cut (fun h => pickH pass (over τ h) l) o Φ))
    (Nf_cut (opts_nodup hY) _ Φ) (Df_cut (opts_nodup hY) _ hY hn l dep Φ)
  rw [← E_cut (opts_nodup hY) (fun h => pickH pass (over τ h) l) (fun _ => opts_all hY _) _ (fun o h v => W (over τ h) o v)
      (fun _ _ => W0 _ _) Φ,
    ← E_cut (opts_nodup hY) (fun h => pickH pass (over τ h) l) (fun _ => opts_all hY _) _ (fun o h v => V (over τ h) o v)
      (fun _ _ => hV.zero _ _) Φ] at a1
  have η0 : 0 ≤ η := Rat.le_of_lt hη
  have S0 : 0 ≤ (1 + η⁻¹) * lsum zs fun z => ind (decide (z ∈ l)) * Dx uY zs z Φ :=
    Rat.mul_nonneg (Rat.add_nonneg zero_le_one' (inv_nonneg' η0)) (lsum_nonneg fun z _ => Rat.mul_nonneg (ind_nonneg _) (Dx_nonneg _ _))
  have b0 : 0 ≤ lsum τ fun e => ind (decide (e.1 ∈ l)) := lsum_nonneg fun _ _ => ind_nonneg _
  have Lη : 0 ≤ (L : Rat) * η * Nf uY zs Φ := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg η0) N0
  refine ar_w a1 ?_ (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left lL (by decide)) N0) hC)
  by_cases c : ∀ x ∈ l, look τ x = none
  · have p := pick_fam hY hn hη pass hV τ l hl c Φ
    have q := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right lL η0) N0
    have r := Rat.mul_nonneg b0 N0
    grind
  · obtain ⟨x, hx⟩ := Classical.not_forall.1 c
    obtain ⟨hx, hτ⟩ := Classical.not_imp.1 hx
    obtain ⟨e, he, ex⟩ := look_ne_none hτ
    have b1 := le_lsum_of_mem (f := fun e : X × Y => ind (decide (e.1 ∈ l))) (fun _ _ => ind_nonneg _) he
    rw [ex, decide_eq_true hx, ind_true] at b1
    have p : (tabs uY R.y0 zs).E (fun h => V (over τ h) (pickH pass (over τ h) l) (Φ h)) ≤ Nf uY zs Φ := E_mono _ fun _ => hV.le ..
    have q : 0 ≤ (tabs uY R.y0 zs).E (fun h => ((pickProg pass l).run (lazy uY) []).E fun r => V (over r.2 (over τ h)) r.1 (Φ h)) :=
      E_nonneg _ fun _ => E_nonneg _ fun _ => hV.nn ..
    have r := Rat.mul_le_mul_of_nonneg_right b1 N0
    grind

theorem mean_w {ω : Type} (d : Dist ω) (l : ω → List X) {p : Rat} (hp : ∀ x, d.Pr (fun w => decide (x ∈ l w)) ≤ p) {c : Rat}
    (hc : 0 ≤ c) (τ : Table X Y) (Φ : Fam R) :
    d.E (fun w => lsum τ (fun e => ind (decide (e.1 ∈ l w))) * Nf uY zs Φ + c * lsum zs fun z => ind (decide (z ∈ l w)) * Dx uY zs z Φ)
      ≤ τ.length * p * Nf uY zs Φ + c * p * Df uY zs Φ := by
  rw [E_add, E_mul_right, E_mul_left, E_lsum, E_lsum]
  have a : lsum τ (fun e => d.E fun w => ind (decide (e.1 ∈ l w))) ≤ lsum τ fun _ => p := lsum_le fun e _ => hp e.1
  have b : lsum zs (fun z => d.E fun w => ind (decide (z ∈ l w)) * Dx uY zs z Φ) ≤ lsum zs fun z => p * Dx uY zs z Φ :=
    lsum_le fun z _ => by rw [E_mul_right]; exact Rat.mul_le_mul_of_nonneg_right (hp z) (Dx_nonneg _ _)
  rw [lsum_const] at a
  rw [lsum_mul_left] at b
  have a' := Rat.mul_le_mul_of_nonneg_right a (Nf_nonneg (uY := uY) (zs := zs) Φ)
  have b' := Rat.mul_le_mul_of_nonneg_left b hc
  rw [← Rat.mul_assoc] at b'
  exact add_le_add' a' b'

end Skel.Q
