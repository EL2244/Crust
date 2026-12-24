import Rime.Estimates.Repair.Proof.Costs.KeyBase
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
open Rime.Estimates.Repair.Still.Keygen (n_le)
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {r : ℕ} {cost : T.Req → ℕ} {wd : ℕ} {π : Bound.Route}
theorem work_small (h : wd ≤ G.width + 2) : 16 * workPrice G wd ≤ keyed G := by
  unfold workPrice keyed
  have a : (G.width + 8) * wd ≤ (G.width + 8) * (G.width + 2) := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le G.width, Nat.zero_le (G.width * G.width), Nat.zero_le (G.width * G.width * G.width)]
theorem load_small (h : wd ≤ G.width + 2) : 16 * loadPrice G wd ≤ keyed G := by
  unfold loadPrice keyed
  have a : (72 * G.width + 30) * wd ≤ (72 * G.width + 30) * (G.width + 2) := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le G.width, Nat.zero_le (G.width * G.width), Nat.zero_le (G.width * G.width * G.width)]
theorem take_small (h : wd ≤ G.width + 2) : 16 * takePrice G wd ≤ keyed G := by
  unfold takePrice keyed
  have l := n_le (G := G)
  have a : (G.n + 72) * (G.width + 1) * wd ≤ (G.width + 72) * (G.width + 1) * (G.width + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h
  nlinarith [Nat.zero_le G.width, Nat.zero_le (G.width * G.width), Nat.zero_le (G.width * G.width * G.width)]
theorem billed_of_calls (hd : wd ≤ G.width + 2) {w : ℕ} (hw : ∀ y, cost y ≤ w) {p : Prog (Call T) Call.Reply (Forgery G)}
    {s : Moves.Over G × Still.Keygen.Up T} {a b n : ℕ}
    (ha : Law.Calls (fun x => !x.isOra && !Call.isRequest x) p a) (hb : Law.Calls Call.isRequest p b) (l : a * keyed G + b * w ≤ n) :
    Billed (upper C' ld T r) Call.isOra (price wd C' ld r cost) p s n := by
  induction p generalizing s a b n with
  | ret f => trivial
  | draw q k ih => exact fun c hc => ih c (ha c hc) (hb c hc) l
  | ask x k ih =>
    show if x.isOra then ∀ y, Billed (upper C' ld T r) Call.isOra (price wd C' ld r cost) (k y) s n else
      price wd C' ld r cost x s ≤ n ∧ Law.Spends (fun _ => false) ((upper C' ld T r).host x s) 0 fun y _ =>
        Billed (upper C' ld T r) Call.isOra (price wd C' ld r cost) (k y.1) y.2 (n - price wd C' ld r cost x s)
    have a₁ : (!x.isOra && !Call.isRequest x).toNat ≤ a := ha.1
    have b₁ := hb.1
    have m (c d : ℕ) (u : ℕ) : (u - c) * d ≤ u * d := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    split_ifs with o
    · exact fun y => ih y (ha.2 y) (hb.2 y) ((Nat.add_le_add (m ..) (m ..)).trans l)
    have e : price wd C' ld r cost x s ≤ (!x.isOra && !Call.isRequest x).toNat * keyed G + (Call.isRequest x).toNat * w := by
      have hk := work_small hd; have hl := load_small hd; have ht := take_small hd
      unfold price
      split_ifs
      · exact Nat.zero_le _
      cases x
      case ora => exact absurd rfl o
      case request n l y => dsimp only; split_ifs <;> simp [Call.isRequest, hw]
      case away | publish | give | other | bare => simp [Call.isRequest, Call.isOra]; omega
      case recover | reload => simp [Call.isRequest, Call.isOra]; omega
      case take => simp [Call.isRequest, Call.isOra]; omega
      all_goals simp [Call.isRequest, Call.isOra]
    have s₁ := Nat.sub_mul a (!x.isOra && !Call.isRequest x).toNat (keyed G); have s₂ := Nat.sub_mul b (Call.isRequest x).toNat w
    have t₁ := Nat.mul_le_mul_right (keyed G) a₁; have t₂ := Nat.mul_le_mul_right w b₁
    exact ⟨by omega, (spends_none _).imp fun y _ _ => ih y.1 (ha.2 y.1) (hb.2 y.1) (by beta_reduce; omega)⟩
theorem kinds (hp : Weighed π) : Kinds π := fun G _ _ _ _ _ _ _ _ _ hw ha hb _ =>
  (spends_none _).imp fun y _ _ => billed_of_calls (hp.width G).2 hw (ha y.1) (hb y.1) le_rfl
end Rime.Estimates.Repair.Costs
