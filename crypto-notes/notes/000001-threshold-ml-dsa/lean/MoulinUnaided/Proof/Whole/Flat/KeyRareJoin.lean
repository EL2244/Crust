import Moulin.Proof.Majority.Grant.UpperBase
import Moulin.Proof.Majority.Link.ComCoinTop
import Moulin.Proof.Majority.String.FourTop
import MoulinUnaided.Proof.Shared.RareBox
import MoulinUnaided.Proof.Shared.RareDeferTop
import MoulinUnaided.Proof.Shared.RareEnd
import MoulinUnaided.Proof.Shared.RareJoin
import MoulinUnaided.Proof.Shared.RareLift
import MoulinUnaided.Proof.Shared.RareLoose
import MoulinUnaided.Proof.Whole.Flat.KeyMissDrop
import MoulinUnaided.Proof.Whole.Flat.KeyRareLaw
open Common Moulin.Proof MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical Finset
open scoped ENNReal
open Common (avg Near)
open Common.Hop (avg_le_avg)
open Shared.Gauss.Tool.Hyb (avg_add avg_mono avg_le_one avg_const avg_sum avg_map val_le_one)
open Moulin.Engine.Maj.Com (near_avg of_ofReal)
open MoulinUnaided.Whole.KeyStore.Fourth (near_le)

section
variable {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {β : Type} {x : Fin 256}
def Spare (x : Fin 256) (y : Moulin.Engine.Act (upper F)) : Prop :=
  ∀ j n, y = .move (.start j ⟨.make n⟩) → (Moulin.Engine.honest (G.on n)).head? = some j → Placed.Apart G x n
theorem clean_of {p : Prog (Moulin.Engine.Act (upper F)) Reply β} (h : Taken.Grant.Asks (Spare x) p) : Placed.Clean x p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask y k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem asks_of {z} {p : Prog (Moulin.Engine.Act (upper F)) Reply β} (h : Clear z p) : Taken.Grant.Asks (Spare (z.castLE (by decide))) p := by
  induction p with
  | ret b => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask y k ih => exact ⟨fun j n e l i hi q => h.1 j n e l (mem_image.2 ⟨i, hi, q⟩), fun r => ih r (h.2 r)⟩
theorem asks_watch {z} {B : F.I → Prog (Moulin.Engine.Act (upper F)) Reply Unit} (h : ∀ i, Taken.Grant.Asks (Spare x) (B i)) (i) :
    Taken.Grant.Asks (Spare x) ((watch F z).run B i) := by
  let S : Moulin.Engine.Act (upper F) ⊕ Empty → Prop := Sum.elim (Spare x) fun _ => True
  have a : Taken.Grant.Asks S ((B i).serve (watch F z).host ([], 0, [])) := (h i).serve (fun y τ hy => by
    rcases y with (_ | _ | _ | _ | _ | _ | _) | _
    case move.pass => exact ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩
    case move.reply => exact ⟨nofun, fun _ => ⟨nofun, fun _ => trivial⟩⟩
    all_goals exact ⟨hy, fun _ => trivial⟩) _
  exact .map ((a.bind fun _ => .pure _).serve (fun | .inl _, _, hy => ⟨hy, fun _ => trivial⟩ | .inr e, _, _ => e.elim) _)
theorem clean_around (hG : G.Ok) {z} {B : F.I → Prog (Moulin.Engine.Act (upper F)) Reply Unit} (h : ∀ i, Clear z (B i))
    (hx : x ∈ around z) (i) : Placed.Clean x ((watch F z).run B i) := by
  rcases mem_insert.1 hx with rfl | hx
  · exact clean_of (asks_watch (fun i => asks_of (h i)) i)
  refine clean_of (.all (fun y j n _ _ c _ q => ?_) _)
  have := hG.1 c
  have h1 := (mem_filter.1 hx).2
  have h2 := congrArg Fin.val q
  simp only [place, Fin.val_ofNat] at h2
  simp at h2
  omega
attribute [local irreducible] atTold deals Game.chance in
theorem missing_law {D name gate} {K : Taking F (Unit × List ℕ)} {ρ bad A} : missing D name gate K ρ bad A =
    (avg (deals (withTrapdoors D)) fun y => atTold name gate K ρ y.1 y.2 A fun a _ S w => Missed ρ bad a.2 S w).toReal := by
  rw [← lawsTold G F _ D name gate K ρ A fun a _ S w => Missed ρ bad a.2 S w, ENNReal.toReal_ofReal (Hop.chance_nonneg ..)]
  rfl
end
attribute [local irreducible] played atPlain Moulin.Engine.learning atTold missing
theorem rarePair_of (parts : PartsWatch) : RarePair := fun G F D name gate K ρ o B z v M hG hρ hN hL hP hv hM one bad δ h0 hb => by
  have clean {x} := clean_around (x := x) hG one
  have parts := fun k π => parts G F D name gate K ρ k π B z bad hG hρ
  generalize (watch F z).run B = A at *
  let E (x) : Event G := HitAt ρ bad x
  let T := Supply D G × Moulin.Engine.Trapdoor (naming D G).N
  let p (x) (y : T) := atPlain name gate K ρ y.1 y.2 A (E x)
  let q (x new) (y : T) := played name gate K ρ y.1 y.2 A (boxer name y.1 x new) (loosely y.1 x) (E x) ((0, fun _ => none), fun _ => none)
  have fin {μ : PMF T} {f : T → ℝ≥0∞} (h : ∀ s, f s ≤ 1) : avg μ f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ h)
  have p1 (x s) : p x s ≤ 1 := atPlain_le ..
  have q1 (x new s) : q x new s ≤ 1 := played_one ..
  have part (x) : (avg (deals (lifted D x)) (p x)).toReal ≤ (√(G.R * δ + ρ.nb / 2 ^ 257 + G.R ^ 2 / 2 ^ 512 +
      max 0 (v.freshE 1 (M + 2) G.R (1 / 2 ^ 512))) + max 0 (v.freshX 1 (M + 2) G.R (1 / 2 ^ 512))) ^ 2 := by
    have a : avg (deals (lifted D x)) (p x) ≤ avg (deals (lifted D x)) (q x false) + ρ.nb * (1 / 2 ^ 257) := by
      refine (avg_mono _ fun s : T => (copies G F _ D name gate K ρ s.1 s.2 A bad x).trans_le ((loosens.1 G F _ D name gate K ρ s.1 s.2 A _ x).trans
        (add_le_add (defers G F _ D name gate K ρ s.1 s.2 A bad x hG hρ) le_rfl))).trans ((avg_add ..).trans_le (add_le_add le_rfl ?_))
      exact (Moulin.Base.mean_mul ..).trans_le (by gcongr; exact loosens.2 G D x)
    have b := near_avg (deals (lifted D x)) (q1 x false) (q1 x true) (le_max_left 0 _) (le_max_left 0 _) fun s _ =>
      (boxes G F _ D name gate K ρ o A v M hG hρ hN hL hP hv hM (E x) s.1 s.2 x).mono (le_max_right _ _) (le_max_right _ _)
    have c : avg (deals (lifted D x)) (q x true) ≤ G.R * .ofReal δ + G.R ^ 2 / 2 ^ 512 :=
      (avg_le_avg (ends G F _ D name gate K ρ A bad δ x hG hρ h0 hb)).trans_eq (avg_const ..)
    have t1 : (ρ.nb * (1 / 2 ^ 257) : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) (by simp))
    have t2 : (G.R * .ofReal δ : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
    have t3 : (G.R ^ 2 / 2 ^ 512 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    have a' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin (q1 x false), t1⟩) a
    have c' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t2, t3⟩) c
    rw [ENNReal.toReal_add (fin (q1 x false)) t1] at a'
    rw [ENNReal.toReal_add t2 t3] at c'
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_one, ENNReal.toReal_ofReal h0] at a' c'
    refine a'.trans ((near_le b c' _ (by positivity) (by positivity) (le_max_left 0 _)).trans_eq ?_)
    rw [mul_one_div]
    congr 3
    ring
  have drop (x) (hx : x ∈ around z) : avg (deals (withTrapdoors D)) (p x) ≤ avg (deals (dropped x <$> withTrapdoors D)) (p x) := by
    rw [avg_deals, avg_deals, Moulin.Engine.lawM_map, avg_map]
    exact avg_le_avg fun s hs => avg_mono _ fun y => avg_mono _ fun π => Placed.drops hG hρ (clean hx) hs
  let f (x) := (avg (deals (dropped x <$> withTrapdoors D)) (p x)).toReal
  have top : missing D name gate K ρ bad A ≤ ∑ x, f x := by
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := around z) fun _ => ENNReal.toReal_nonneg)
    rw [missing_law, ← ENNReal.toReal_sum fun x _ => fin (p1 x)]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun x _ => fin (p1 x)) (le_trans ?_ (sum_le_sum drop))
    refine (avg_mono _ fun y : T => parts y.1 y.2).trans_eq ?_
    simp only [← sum_coe_sort (around z)]
    exact avg_sum ..
  refine top.trans ((sum_le_sum fun x _ => (lifts laws G F _ D name gate K ρ A (E x) x).trans (add_le_add le_rfl (part x))).trans ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_add_distrib, sum_const,
    nsmul_eq_mul, four]
  refine add_le_add (add_le_add le_rfl ?_) (le_of_eq (by norm_num))
  rw [mul_one_div]
  gcongr
  exact_mod_cast (card_le_univ D).trans_eq (Fintype.card_fin _)
end MoulinUnaided.Whole.CrsLayer.Fourth
