import Common.Hops.Proof.On
import Common.Hops.Proof.TableName
import Graupel.Proof.SignTableVia
import Graupel.Proof.UpPadSpec
open Common.Hop Graupel.Proof.Sign.Table
noncomputable section
namespace Graupel.Proof.Up
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer)
open Common.Hop (once play)
open Graupel.Proof.Sign (Engine Top Caps Output)
open Graupel.Proof.Sign.Table (via_via via_call via_sample via_each via_digest via_verify)
variable {I Q Q' Z Z' α Y : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

def drawing (ν : (z : Z) → PMF (V z)) : (c : Z ⊕ Z') → Prog Z' V' (Two V V' c) | .inl z => sample (ν z) | .inr z => call z
theorem served_le (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') Bool)
    (l : List Z) (T : Tab V) (T' : Tab V') :
    lazy ν (Moment.rest (fun z l => (·, z :: l) <$> sample (ν z)) List.Nodup (Prod.fst <$> p.serve (keeps ν') T') l) T true ≤
      lazy ν' (p.via (drawing ν)) T' true := by
  have mean {β : Type} (d : PMF β) {f g : β → PMF Bool} (h : ∀ b, f b true ≤ g b true) : d.bind f true ≤ d.bind g true := by
    simp only [PMF.bind_apply]; exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _
  induction p generalizing l T' with
  | ret b =>
    show PMF.pure (b && _) true ≤ PMF.pure b true
    cases b <;> simp [PMF.pure_apply]
    split_ifs <;> simp
  | draw d k ih => exact mean d fun b => ih b l T'
  | ask c k ih =>
    rcases c with z | z
    · exact mean (ν z) fun v => ih v (z :: l) T'
    · have e : (Prog.ask (R := Two V V') (.inr z) k).via (drawing ν) = .ask z fun v => (k v).via (drawing ν) := rfl
      rw [e, Prog.serve, keeps]
      cases h : T' z with
      | some v => rw [lazy_ask_some _ h]; exact ih v l T'
      | none => rw [lazy_ask_none _ h]; exact mean (ν' z) fun v => ih v l _
theorem once_le (ν : (z : Z) → PMF (V z)) (L : Layer I R α Unit V Bool) (A : I → Prog Q R α) :
    (once ν true).chance (L.run A) ≤ (Game.on L.ν ((L.first ()).via (drawing ν)) (fun x s => (L.host x s).via (drawing ν))
      fun a s => (L.last a s).via (drawing ν)).chance A := by
  rw [chance_on, ← via_play, once, Moment.chance_box]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (served_le ν L.ν (play (L.first ()) L.host L.last A) [] _ _)

variable (r : (x : Q) → Prog Q' R' (R x)) {E : Engine} (C : Caps) (S : Setup E) (T : Table E)
def Code.via (c : Code R E Y) : Code R' E Y where
  up z := (c.up z).via r
  piece x := (c.piece x).via r
  shown x a := (c.shown x a).via r
  told h := (c.told h).via r
  closed h l' := (c.closed h l').via r
theorem via_code (c : Code R E Y) (x : Sums.Call) (t : Tries Y) :
    (c.serve C S T x t).via r = (c.via r).serve C S T x t := by
  rcases x with z | x | x | x | ⟨x, l'⟩
  · exact Hop.via_map ..
  · simp only [Code.serve]
    split_ifs
    · simp only [streams, Hop.via_bind, Hop.via_map, Sign.Table.via_each]; rfl
    · rfl
  · simp only [Code.serve]
    split
    · split_ifs
      · refine (Hop.via_bind ..).trans (congrArg _ (funext fun y => ?_))
        split
        · rfl
        · simp only [steer, Sign.balls, Hop.via_bind, Hop.via_map, Hop.via_pure, Sign.Table.via_each, Sign.Table.via_digest]; rfl
      · rfl
    · rfl
  all_goals
    simp only [Code.serve]
    split
    · exact Hop.via_map ..
    · rfl
end Graupel.Proof.Up
