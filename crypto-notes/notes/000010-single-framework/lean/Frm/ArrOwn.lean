import Frm.ArrMasked
import Frm.SumWitness
namespace Frm.Arr
open Skel Skel.Dist Comp Lean.Grind
variable {K P HX HY : Type} [Field K]
/-- A value beside three masks. -/
instance rowMod : Mod K (K × (Fin 3 → K)) := @prodMod K K _ _ selfMod (@funMod K K _ _ selfMod)

theorem three_fits {a : Arr} (h1 : a.cls.once = true) (hd : a.cls.depthOne = false) (n : Nat) :
    Fits a K (Lin K) (Sum.three (K := K) (Fin a.N) P HX HY n) := by
  refine ⟨h1.symm, fun h => absurd (hd.symm.trans h) nofun, fun s p m vs φ e => ?_, rfl⟩
  have rd := fun φ e => (Sum.three_shape (K := K) (Pt := Fin a.N) (P := P) (HX := HX) (HY := HY) n).reads s p m vs φ e
  match vs, e, rd with
  | [], e, rd => exact ⟨by cases e; exact fun u v r => rfl, rd φ e⟩
  | [y], e, rd =>
    refine ⟨?_, rd φ e⟩
    cases e
    intro u v r
    show (u (s + 1)).2 2 + r * (v (s + 1)).2 2 + y * ((u 0).1 + r * (v 0).1) =
      (u (s + 1)).2 2 + y * (u 0).1 + r * ((v (s + 1)).2 2 + y * (v 0).1)
    grind
  | [y, _], e, rd =>
    refine ⟨?_, rd φ e⟩
    cases e
    intro u v r
    show (m - y) * ((u 0).1 + r * (v 0).1) - ((u (s + 1)).2 2 + r * (v (s + 1)).2 2) =
      (m - y) * (u 0).1 - (u (s + 1)).2 2 + r * ((m - y) * (v 0).1 - (v (s + 1)).2 2)
    grind
/-- **Owned masks on the ordinary dealer.** Over each finite field with more than N elements, each valid configuration with
conditional release, not of depth 1, has a world with f corrupt members of a set W, a setting and masks for the claims such that
the program three on n slots is masked, realizes on the dealer the holder of the key who answers m with m x, with error 0, and
opens its three values on each slot with probability 1. -/
theorem own_dealt {a : Arr} (hv : a.valid = true) (hg : a.form = .gated) (hd : a.cls.depthOne = false) {u : List K} (hu : Lists u)
    (hN : a.N < u.length) (n : Nat) :
    ∃ (w : World a) (E : Env a K (K × (Fin 3 → K)) K) (G : a.form = .gated → Gate a K K Nat (K × (Fin 3 → K)) K E.pad) (uX : _) (uM : _)
      (W : List (Fin a.N)), w.bad.Nodup ∧ w.bad.length = a.f ∧ w.bad ⊆ W ∧
      let Γ := Sum.three (Fin a.N) P HX HY n
      let M := Sum.masks (unif u) 0 (n + 1) 3
      (∀ e, (G e).kind = Sum.twoSums ∧ Lists (uM e) ∧ Nonempty (Sum.Masked Γ (G e).kind M Sum.beside 0 (G e).mask)) ∧
      ∀ (gen : Dist K) (pub : K → P) (uY : List HY), gen.mass = 1 → uY ≠ [] →
        let F := Sum.times gen pub (Fin a.N) HX HY
        let S := Sum.withMask (Std.stdSrc gen F.pub (fun _ => unif u) .inr n) M Sum.beside
        let p := fullDealt a w E Γ uY S (Dl.maskBorn _ (Dl.stdBorn _ _ _ _ _) _ _) uX G uM
        Realizes 0 p.R (p.σ.comp (Std.simStd Γ (target a w) .inr some n fun _ _ _ => Sum.threeSim u)) (F.res (target a w) true uY) ∧
        ∀ s m, s < n → Obtains p (session w (prepare .inr s W (honest (cor a w) W)) s W W m 3 fun _ => 0) (values Γ uY
          (M.bind fun μ => gen.bind fun k => (unif u).map fun x => ([.inl (pub k), .inr W], fun j => (Std.two k x j, μ j))) s m 3) := by
  have h1 : a.cls.once = true := by have := (Arr.secure hv).2; rw [hg] at this; exact this.2.1
  have he : a.eng = .covers := by have := (Arr.secure hv).2; rw [hg] at this; exact this.1
  have μ := mass_unif (List.ne_nil_of_mem (hu.2 0))
  obtain ⟨w, H, W, V, hs, nd, l, sub⟩ := sets_full hv
  obtain ⟨rfl, rfl⟩ : H = W ∧ V = W := by have := hs.2; simpa only [hg] using this
  obtain ⟨_, h3⟩ := lists_fun hu.2 3
  obtain ⟨uX, hX⟩ := lists_prod hu.2 h3.2
  obtain ⟨E, tot, -, -, pad, -, ind⟩ := env_exists (O := K) a hu hN hX hu 0 0
  obtain ⟨⟨uC, hC⟩, uM, hM⟩ := gate_lists hu.2 hX.2 (n + 1) 2
  have ser := finGate_serves (In := K) (kind := Sum.twoSums) (pad := E.pad) hC (fun _ => V) (Γ := Sum.three (Fin a.N) P HX HY n) (j := 3)
    fun s p m vs φ y g => by
      match vs, y, g with
      | [_, _], _, _ => rfl
      | _ :: _ :: _ :: _, y, _ => cases y
  have wit := fun gen pub uY => Sum.masked_witness (Pt := Fin a.N) (P := P) (HX := HX) (HY := HY) hu.1 hu.2 gen pub n uY (0, fun _ => 0)
  have mk : Nonempty (Sum.Masked (Sum.three (Fin a.N) P HX HY n) Sum.twoSums (Sum.masks (unif u) 0 (n + 1) 3) Sum.beside
      (0, fun _ => 0) E.pad) := by
    rw [pad]; exact (Sum.three_own n).suffices μ (fun δ G => Sum.unif_add hu.1 hu.2 δ G) μ
      (fun y G => by rw [← Sum.unif_add hu.1 hu.2 y G]; exact E_congr _ fun δ => congrArg G (by grind)) 0 _
  refine ⟨w, E, fun _ => finGate a Sum.twoSums E.pad hC fun _ => V, uX, fun _ => uM, V, nd, l, sub, fun _ => ⟨rfl, hM, mk⟩,
    fun gen pub uY hk hY => ?_⟩
  intro F S p
  refine ⟨?_, fun s m c => (trace_masked (pub := F.pub) (mk := .inr) hv (three_fits h1 hd n) hY hs m (by decide) _ (fun q e => by simp [cap, he] at e) tot
    (fun _ => ser.1) hX.2 (fun _ => hM.2) hk (fun _ _ => μ) (Sum.each_mass (Sum.row_mass μ 0 3) _ _) c rfl
    (fun _ _ => (if_pos c).trans rfl) fun k _ _ => ser.2 _ (by simp [Sum.three]) (Nat.succ_lt_succ c) (Nat.le_refl _) rfl).all
      fun vs _ => kept_of (fun _ k z => ?_) vs⟩
  · have one := secure_dealt (w := w) (uY := uY) (G := fun _ => finGate a Sum.twoSums E.pad hC fun _ => V) hv
      (Dl.maskBorn _ (Dl.stdBorn gen F.pub (fun _ => unif u) .inr n) (Sum.masks (unif u) 0 (n + 1) 3) Sum.beside) (three_fits h1 hd n)
      hX.1 hX.2 (fun lam _ _ => ind lam) (fun _ _ => .inr ⟨_, _, _, _, _, rfl, mk⟩) fun _ => hM
    have two := Sum.masks_sim (F := F) (D := fun _ => unif u) (Sum.row_mass μ 0 3) (fun _ => 0) (target a w) n hY Rat.le_refl
      (wit gen pub uY).1 (wit gen pub uY).2.1 0
    exact (Realizes.trans one two).mono (le_of_eq' (by rw [show err a E 0 = 0 by simp only [err, he], Rat.mul_zero, Rat.add_zero]))
  · change Sum.twoSums _ = _ at z; unfold Sum.twoSums at z; split at z <;> cases z

end Frm.Arr
