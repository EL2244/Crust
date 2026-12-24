import Rime.Proof.Adaptive.Narrow
import Rime.Reasons.Proof.Adaptive.Base
import Rime.Reasons.Statement.AdaptiveReductions
open Common.Hop Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Model.Adaptive (Act seenCall maskWhole toFull maskFull)
open Rime.Model.Adaptive.Narrow (mid Mid fromBoth fromFull toBoth_inj toFull_inj reads_both reads_full calls_named)
variable {ρ : Row} {W : World ρ.n} {α : Type}

theorem judged_route (Φ Φ' : Face (signer ρ W)) (r : (z : Φ.Z) → Prog Φ'.Z Φ'.V (Φ.V z))
    (keep : ∀ p : Prog Φ.Z Φ.V Bool, lazy Φ'.ν (p.via r) (fun _ => none) = lazy Φ.ν p fun _ => none)
    (text : ∀ z, (Φ.text z).via r = Φ'.text z) (e : Φ.O → Φ'.O) (back : (o : Φ.O) → Φ'.Rep (e o) → Φ.Rep o)
    (shown : ∀ o, (Φ.shown o).via r = back o <$> Φ'.shown (e o)) (x : Tests) (E) (A : Player Φ (Output ρ W)) :
    (judged Φ x E).chance A = (judged Φ' x E).chance (seenBy e back A) := by
  have code {β : Type} (p : X (signer ρ W) β) : (p.via Φ.text).via r = p.via Φ'.text :=
    (Small.via_via ..).trans (congrArg (p.via ·) (funext text))
  have step : (fun y s => (host Φ x y s).via r) =
      fun y s => (fun a => (seenBack e back y a.1, a.2)) <$> host Φ' x (seenCall e y) s := by
    funext y s
    rcases y with o | y
    · show (((·, s) <$> Φ.shown o)).via r = (fun a => (back o a.1, a.2)) <$> ((·, s) <$> Φ'.shown (e o))
      rw [Hop.via_map, shown, Narrow.map_map, Narrow.map_map]
    · exact (code _).trans (Small.map_same _).symm
  unfold judged
  rw [← on_via r keep, chance_on, chance_on, step, code]
  simp only [play, seenBy, Small.serve_renamed, code]
theorem seenBy_self {O : Type} {Rep : O → Type} (A : Model.Keys ρ W → Prog (O ⊕ Act ρ W) (Upper ρ W Rep) α) :
    seenBy id (fun _ r => r) A = A := funext fun vk => by
  have e : (fun y : O ⊕ Act ρ W => (.ask (seenCall id y) fun r => .ret (seenBack (Rep := Rep) id (fun _ r => r) y r) :
      Prog (O ⊕ Act ρ W) (Upper ρ W Rep) (Upper ρ W Rep y))) = call := funext fun | .inl _ => rfl | .inr _ => rfl
  exact (congrArg ((A vk).via ·) e).trans (Small.via_call (A vk))
variable (C : Whole.Coding (signer ρ W))
theorem whole_eq (x : Tests) (E) (A : Player (bytes C false) (Output ρ W)) :
    (judged (bytes C false) x E).chance A = (judged (bytes C true) x E).chance (wholeOf C A) :=
  judged_route (bytes C false) (bytes C true) (fun z => call z) (fun p => congrArg (lazy _ · _) (Small.via_call p))
    (fun z => Small.via_call (C.text z)) id (maskWhole C) (fun | .o _ => rfl | .a _ => rfl) x E A
theorem mid_both (x : Tests) (E) (A : Player (both C) (Output ρ W)) :
    (judged (mid C) x E).chance A = (judged (both C) x E).chance A :=
  (judged_route (mid C) (both C) (fun z => fromBoth C.L z <$> call (Narrow.toBoth z))
    (fun p => Moment.tables.1 _ _ _ (Mid C.L) (Wide.With (Whole.Hash.Ans C.L)) _ _ Narrow.toBoth (fromBoth C.L) p toBoth_inj
      (by rintro (_ | _) <;> exact PMF.map_id _))
    (fun z => (Small.via_via ..).trans (congrArg ((C.text z).via ·) (funext (reads_both C)))) id (fun _ r => r)
    (fun | .inl _ => rfl | .inr _ => rfl) x E A).trans (congrArg _ (seenBy_self A))
theorem mid_full (x : Tests) (E) (A : Player (both C) (Output ρ W)) :
    (judged (mid C) x E).chance A = (judged (Shake.full C) x E).chance (fullOf C A) :=
  judged_route (mid C) (Shake.full C) (fun z => fromFull C.L z <$> call (toFull z))
    (fun p => Moment.tables.1 _ _ _ (Mid C.L) (Shake.Ans C.L) _ _ toFull (fromFull C.L) p toFull_inj
      (by rintro (_ | _) <;> exact PMF.map_id _))
    (fun z => (Small.via_via ..).trans (congrArg ((C.text z).via ·) (funext (reads_full C)))) toFull (maskFull C)
    (fun | .inl _ => rfl | .inr _ => rfl) x E A
theorem full_eq (x : Tests) (E) (A : Player (both C) (Output ρ W)) :
    (judged (both C) x E).chance A = (judged (Shake.full C) x E).chance (fullOf C A) :=
  (mid_both C x E A).symm.trans (mid_full C x E A)
omit C in
theorem keeps_seen {O O' : Type} {Rep : O → Type} {Rep' : O' → Type} (e : O → O') (back : (o : O) → Rep' (e o) → Rep o)
    (A : Model.Keys ρ W → Prog (O ⊕ Act ρ W) (Upper ρ W Rep) α) : (∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft (seenBy e back A)) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft (seenBy e back A) N) ∧
    ∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (seenBy e back A i) q := by
  have same (y : O ⊕ Act ρ W) : (seenCall e y).isLeft = y.isLeft := by cases y <;> rfl
  have named : seenBy e back A = Moves.named (seenCall e) (seenBack e back) id A := funext fun vk => (id_map _).symm
  exact ⟨fun v hv => named ▸ Moves.named_bounds _ _ _ same A v hv, fun N hN => named ▸ Moves.named_sends _ _ _ same A N hN,
    fun q hq i => calls_named _ _ same (A i) q (hq i)⟩
end Rime.Reasons.Adaptive
