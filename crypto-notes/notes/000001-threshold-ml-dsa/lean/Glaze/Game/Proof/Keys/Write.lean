import Glaze.Game.Proof.Keys.Pairs
import MoulinUnaided.Proof.EngineWire.IdealRows
/-! # The write under the key's seed -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (Setup Face After Crs Piece nth)
open MoulinUnaided.EngineWire (Suite Wider Matrix matrix strings)
open scoped ENNReal
variable {G : Setup} {α β Z σ : Type} {V : Z → Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] (E : (z : Z) → σ → PMF (V z × σ))

theorem each_fresh (sd : Dig) (e : σ) {n : ℕ} (ι : Fin n → Fin G.n) (inj : Injective ι) (T : Table F Φ) (new : ∀ j, T (.matrix sd (ι j)) = none)
    (ψ : (Fin n → Matrix) × Table F Φ × σ → ℝ≥0∞) (φ : (Fin n → Matrix) → ℝ≥0∞)
    (h : ∀ W T', (∀ j, T' (.matrix sd (ι j)) = some (W j)) → (∀ z, (∀ j, z ≠ .matrix sd (ι j)) → T' z = T z) → ψ (W, T', e) ≤ φ W) :
    mean (lawWith (under E (keeps Ora₆.law)) (each n fun j => (.ask (.inr (.matrix sd (ι j))) .ret : Prog _ (Two V (Ora₆.Ans F Φ)) _)) (T, e)) ψ ≤
      mean (each n fun _ => matrix) φ := by
  induction n generalizing T with
  | zero => exact (mean_pure ..).trans_le ((h _ T (fun j => j.elim0) fun _ _ => rfl).trans_eq (mean_pure ..).symm)
  | succ n ih =>
    rw [each_succ, mean_lawWith_seq]
    erw [lawWith_call _ (Sum.inr _), under_right, ro_none _ (new 0), mean_map, mean_map]
    show _ ≤ mean (PMF.bind _ _) _
    rw [mean_bind]
    refine mean_mono _ fun v _ => ?_
    show _ ≤ mean (PMF.bind _ _) _
    rw [mean_bind, mean_lawWith_seq]
    have ne (j : Fin n) : Ora₆.matrix sd (ι j.succ) ≠ .matrix sd (ι 0) := fun c => Fin.succ_ne_zero j (inj (Ora₆.matrix.inj c).2)
    refine ih (fun j => ι j.succ) (inj.comp (Fin.succ_injective n)) _ (fun j => (update_of_ne (ne j) ..).trans (new _)) _ _ fun W T' a b => ?_
    refine (mean_pure ..).trans_le ((h _ T' (fun j => Fin.cases ?_ a j) fun z hz => (b z fun j => hz j.succ).trans (update_of_ne (hz 0) ..)).trans_eq
      (mean_pure ..).symm)
    exact (b _ fun j => (ne j).symm).trans (update_self ..)
attribute [local irreducible] matrix in
/-- Name, seed and matrices are fresh, unless the table held the name or the seed. -/
theorem write_le (T : Table F Φ) (pk : PK) (e : σ) {h : ℕ} (few : {z | T z ≠ none}.encard ≤ h) (new : T (.group pk) = none)
    (k : (Fin G.n → Matrix) → Prog _ (Two V (Ora₆.Ans F Φ)) β) (ψ : β × Table F Φ × σ → ℝ≥0∞) (one : ∀ r, ψ r ≤ 1) :
    mean (lawWith (under E (keeps Ora₆.law)) (do
      let sd ← (.ask (.inr (.seed (← (.ask (.inr (.group pk)) .ret : Prog _ (Two V (Ora₆.Ans F Φ)) _)))) .ret : Prog _ (Two V (Ora₆.Ans F Φ)) _)
      let W ← each _ fun j => (.ask (.inr (.matrix sd j)) .ret : Prog _ (Two V (Ora₆.Ans F Φ)) _)
      k W) (T, e)) ψ ≤ mean (each G.n fun _ => matrix) (fun W => mean (Common.unif Dig) fun g => mean (Common.unif Dig) fun sd =>
        mean (lawWith (under E (keeps Ora₆.law)) (k W) (written T pk g sd W, e)) ψ) + 2 * h / 2 ^ 512 := by
  have rare (S : Set Dig) (f : Dig → Set (Ora₆ G)) (hf : ∀ x ∈ S, ∃ z ∈ f x, T z ≠ none) (d : ∀ x y z, z ∈ f x → z ∈ f y → x = y) :
      mean (Common.unif Dig) (fun x => ind (x ∈ S)) ≤ h / 2 ^ 512 := by
    have : Nonempty (Ora₆ G) := ⟨.seed 0⟩
    choose! c hc using hf
    exact card_Dig ▸ mean_unif_set S h ((Set.encard_le_encard_of_injOn (f := c) (fun x m => (hc x m).2) fun x m y m' w =>
      d x y _ (hc x m).1 (w ▸ (hc y m').1)).trans few)
  rw [mean_comm, mean_lawWith_seq]
  erw [lawWith_call _ (Sum.inr _), under_right, ro_none _ new, mean_map, mean_map]
  rw [two_mul, ENNReal.add_div, ← add_assoc, ← mean_add_const]
  refine (mean_le_add_bad _ (B := fun g => g ∈ {g | T (.seed g) ≠ none}) (fun _ => mean_le_one _ one) fun g _ ng => ?_).trans
    (add_le_add_right (rare _ (fun g => {.seed g}) (fun x m => ⟨_, rfl, m⟩) fun x y z a b => Ora₆.seed.inj (a.symm.trans b)) _)
  have ng : T (.seed g) = none := not_not.1 ng
  rw [mean_comm, mean_lawWith_seq]
  erw [lawWith_call _ (Sum.inr _), under_right, ro_none _ ((update_of_ne (by simp) ..).trans ng), mean_map, mean_map]
  refine (mean_le_add_bad _ (B := fun sd => sd ∈ {sd | ∃ j, T (.matrix sd j) ≠ none}) (fun _ => mean_le_one _ one) fun sd _ ns => ?_).trans
    (add_le_add_right (rare _ (fun sd => {z | ∃ j, z = .matrix sd j}) (fun x m => m.elim fun j m => ⟨_, ⟨j, rfl⟩, m⟩) fun x y z a b =>
      a.elim fun _ a => b.elim fun _ b => (Ora₆.matrix.inj (a.symm.trans b)).1) _)
  rw [mean_lawWith_seq]
  refine each_fresh E sd e id injective_id _ (fun j => (update_of_ne (by simp) ..).trans ((update_of_ne (by simp) ..).trans (not_not.1 fun c => ns ⟨j, c⟩))) _ _
    fun W T' a b => le_of_eq ?_
  suffices T' = written T pk g sd W by rw [this]
  funext z
  cases z with
  | group x =>
    rw [b _ (by simp), update_of_ne (by simp), written]
    split_ifs with c
    exacts [c ▸ update_self .., update_of_ne (fun w => c (Ora₆.group.inj w)) ..]
  | seed x =>
    rw [b _ (by simp), written]
    split_ifs with c
    exacts [c ▸ update_self .., (update_of_ne (fun w => c (Ora₆.seed.inj w)) ..).trans (update_of_ne (by simp) ..)]
  | matrix x j =>
    rw [written]
    split_ifs with c
    exacts [c ▸ a j, (b _ fun _ w => c (Ora₆.matrix.inj w).1).trans ((update_of_ne (by simp) ..).trans (update_of_ne (by simp) ..))]
  | pair x => exact (b _ (by simp)).trans ((update_of_ne (by simp) ..).trans (update_of_ne (by simp) ..))
  | name x => exact (b _ (by simp)).trans ((update_of_ne (by simp) ..).trans (update_of_ne (by simp) ..))
attribute [local irreducible] matrix Moulin.Engine.crs in
/-- Fresh matrices in the place of the constant ones leave the distribution of the string as it is. -/
theorem strings_again (inj : Injective G.point) (hG : G.Ok) (φ : Crs G → ℝ≥0∞) :
    mean strings (fun s : Crs G => mean (each G.n fun _ => matrix) fun W => φ { s with W }) = mean strings φ := by
  simp only [strings, mean_bind, mean_map, mean_const]
  refine mean_congr _ fun s _ => ?_
  have lt (j : Fin G.n) : G.point j - 1 < 128 := by have := hG.1 j; omega
  rw [← MoulinUnaided.EngineWire.mean_some matrix (fun j => (⟨_, lt j⟩ : Fin 128)) fun i j c => inj (by
    have := hG.1 i; have := hG.1 j; have := congrArg Fin.val c; dsimp only at this; omega)]
  exact mean_congr _ fun c _ => congrArg (fun W => φ { s with W }) (funext fun j => by simp [nth, lt j])

end Glaze.Game.OnKeys
