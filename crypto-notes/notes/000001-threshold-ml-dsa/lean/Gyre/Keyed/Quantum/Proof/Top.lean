import Gyre.Keyed.Quantum.Proof.Defs
import Gyre.Keyed.Proof.Service
import Gyre.Online.Main
import Gyre.Engine.Proof.GyreGood
import Quantum.Main
import Common.OracleGames.Main
import Quantum.Lift.Main
/-! # The claims, from the steps -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Quantum

theorem rooted_mono (p : Setup) (a : ℕ) {e₁ x e₂ e₃ b b' : ℝ} (hx : 0 ≤ x) (h : b ≤ b') : rooted p a e₁ x e₂ e₃ b ≤ rooted p a e₁ x e₂ e₃ b' := by
  unfold rooted; gcongr
theorem hides_of (h₀ : Splits) (h₁ : Conceals) (h₂ : Scrubs) (h₃ : Redraws) (h₄ : Follows) (h₅ : Passes) (hR : Late.Records)
    (hB : Late.Begins) : Hides := by
  intro p π enc mat H E 𝒜 NG N a e₁ x e₂ e₃ hp hT hr he z₁ zx z₂ z₃ m W
  refine ⟨?_, fun g => hB p _ _ H E _ N g⟩
  have c := fun k => (m k).1
  have a₀ := h₀ p π enc mat gyre gyreGood H E 𝒜 NG N a hp hT hr he c e₁ z₁ fun k => (m k).2.1
  have a₁ := games.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 _ _ _ _ ENNReal.toReal_nonneg
    (h₁ p π enc mat gyre gyreGood H E 𝒜 NG N a hp hT hr he c x e₂ zx z₂ fun k => (m k).2.2.1)
  have a₂ := h₂ p π enc mat gyre gyreGood H E 𝒜 NG N a hp hT hr he c
  have a₃ := h₃ p π enc mat gyre gyreGood H E 𝒜 NG N a hp hT hr he c
  have a₄ := h₄ p π enc mat gyre gyreGood H E 𝒜 NG N a hp hT hr he c
  have a₅ := h₅ p π enc mat gyre gyreGood H E 𝒜 NG N a hp hT hr he c e₃ z₃ fun k => (m k).2.2.2
  have a₆ := hR p _ (format mat) H E (simulator enc mat gyre H E 𝒜) NG N hp (by
    rintro (⟨_ | _, _, _, _ | _⟩ | _ | _ | ⟨_, _, _, _ | _⟩ | _ | _ | _ | _) <;> simp [format, call, NoDraw, Prog.bind_eq, Prog.map_eq, Prog.bind, Prog.pure_eq])
  have b : wins 1 enc mat gyre H E NG N 𝒜 + e₂ ≤
      ∑ g ∈ range NG, W.Pr (Online.game W false (online enc mat H E g N 𝒜)) + e₃ + 2 * p.N * a / 2 ^ 256 + e₂ := by
    dsimp only [online] at a₆ ⊢; linarith
  have := pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) zx) (add_le_add_left (Real.sqrt_le_sqrt b) x) 2
  unfold rooted; change wins 0 enc mat gyre H E NG N 𝒜 ≤ _ at a₁; linarith
theorem byRules_of (h : Hides) : ByRules := by
  intro p π _ enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ hp hT hr he hL z₁ zx z₂ z₃ m
  obtain ⟨h₁, h₂⟩ := h p π enc mat H E 𝒜 NG N a e₁ x e₂ e₃ hp hT hr he z₁ zx z₂ z₃ m
  have h₃ := h₁.trans (rooted_mono p a zx ((sum_le_sum fun g _ => (Online.unforgeable H E N L _ (h₂ g) hL).1).trans_eq (by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul])))
  have h₄ := provides p.N π p.C (client enc mat gyre H E NG N 𝒜)
  unfold Below; dsimp only; linarith
theorem tables : Tables := by
  rintro p π enc mat Γ H E keys (x | x) s hx
  swap; · cases hx
  have one (y : In p π) : Law.Plain Sum.isRight (ask y) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  cases x
  case nonce => exact ⟨.ret (0 : Digest), trivial, rfl⟩
  all_goals exact ⟨_, one _, rfl⟩
theorem share_nonneg (p : Setup) : 0 ≤ Late.share p := by unfold Late.share; positivity
theorem fewer {S Q α} {R : Q → Type} {t : Tree S Q R α} {o o' ok q d n n'} (ht : t.Caps o ok q d n) (h : ∀ x, o' x → o x) (hn : n ≤ n') :
    t.Caps o' ok q d n' := by
  induction t generalizing q d n n' with
  | ret => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) hn
  | ask x k ih =>
    have : (o' x).toNat ≤ (o x).toNat := by cases e : o' x <;> simp [h x, e]
    exact ⟨by have := ht.1; omega, fun r => ih r (ht.2 r) (by omega)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) hn⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2 hn⟩
theorem calls_fewer {Q α} {R : Q → Type} {c : Prog Q R α} {o o' n} {m} (hc : Law.Plain o c n) (h : n ≤ m) : Law.Calls o' c m := by
  induction c generalizing n m with
  | ret => trivial
  | draw => exact hc.elim
  | ask x k ih => exact ⟨(Bool.toNat_le _).trans (hc.2.1.trans_le h), fun r => ih r (hc.2.2 r) (by have := Bool.toNat_le (o' x); omega)⟩
theorem againstQuantum_of (h : ByRules) : AgainstQuantum := by
  intro p π _ enc mat H E A NG N L a q d k hp hT hr he hL caps ha
  refine h p π enc mat H E _ NG N L a _ _ _ _ hp hT hr he hL (by unfold collisions collisionBound; positivity) (by positivity) (by positivity)
    (by unfold chains chainBound; positivity) fun key => ⟨ha key, ?_, ?_, ?_⟩
  all_goals let B : Attacker Unit _ _ _ := ⟨A.S, A.start, fun _ => A.tree key⟩
  all_goals have cB : B.Caps Sum.isLeft 1 q d k := ⟨caps.1, fun _ => caps.2 key⟩
  · have := allClaims.2.2.2.2.2.2.2.2.1 _ _ _ B _ 1 q d k cB 2 (2 * busy p * a) (1 / 2 ^ 512) (by positivity)
    unfold collisions; norm_num at this ⊢; exact this
  · have := allClaims.2.2.1.1 _ _ _ B _ 1 q d k cB 1 0 (1 / 2 ^ 256)
    simp only [div_eq_mul_inv, one_mul, Nat.cast_one, Nat.cast_zero, zero_add] at this ⊢; exact this
  · have := allClaims.2.2.2.2.2.2.2.2.2.1 _ _ _ B Sum.isLeft hashes q d k (sizes p π) (chained p π * a) (parted p * a) (Late.share p)
      ⟨caps.1, fun _ => fewer ((caps.2 key).mono (fun f u => ⟨⟨1, u⟩, calls_fewer u le_rfl⟩) le_rfl le_rfl le_rfl)
        (fun x u => (Bool.and_eq_true_iff.1 u).1) le_rfl⟩ (share_nonneg p) fun _ _ => le_rfl
    unfold chains; push_cast at this; exact this
end Gyre.Keyed.Typed.Lifted
