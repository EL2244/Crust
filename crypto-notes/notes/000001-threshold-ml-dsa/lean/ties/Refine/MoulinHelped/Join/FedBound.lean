import Refine.MoulinHelped.Join.FedCost
import MoulinHelped.Proof.Game.All.Real
open MoulinMajority MoulinHelped
/-! # The bounds of the game on bytes, carried to the code -/
noncomputable section
namespace Refine.Helped.Fed
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Sharp
open Common (Gains)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type} {k : Kit G}

theorem mixed_under (n d h m : ℕ) : (Mix.mixed n d h).under id m = Mix.mixed n d (h + m) := by
  simp only [Mix.mixed, Gains.quantum, Gains.under, id, Nat.cast_add, Nat.cast_mul, Gains.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext a b <;> simp only [mul_add, add_assoc, add_comm]
/-- The figure holds for each attacker that meets the gains of 2^180 quantum calls in 2^32 layers and 2^180 classical calls. -/
theorem figure_mixed (rb : ByteMove.Bound) (hk : k.Ok) (B : ByteAdversary G Win) {n d h M : ℕ} (hv : (Mix.mixed n d h).Bounds ByteMove.isOra B)
    (hn : n ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 180) : ConcreteAt k B M (1 / 2 ^ 19) := by
  intro hnb hR hB hN hS hM b Y Z hZ hY
  have c0 : (0 : ℝ) ≤ calls M := Nat.cast_nonneg _
  have num : (1 : ℝ) / 2 ^ 89 + 1 / 2 ^ 100 + 1 / 2 ^ 72 ≤ 1 / 2 ^ 70 := by norm_num
  have two : (2 : ℝ) * 2 ^ 180 + 2 ^ 111 ≤ 2 ^ 182 := by norm_num
  have C := (rb G k 4096 hk (by norm_num) (by norm_num)).1 B (Mix.mixed n d h) M hv hS
  simp only at C
  have bq := bound_mixed (k := k) (d := d) B hn hh hnb hR hB hN hM hY
  have hc := Byte.calls_le hM
  have hh' : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
  have es := e_small (c := calls M + 2 * h) (by linarith) c0 hc (price_small (Q := n) (D := d) (H := h) (N := calls M)
    (Nat.cast_nonneg _) (by exact_mod_cast hn) (Nat.cast_nonneg _) (by exact_mod_cast hd) (Nat.cast_nonneg _) hh' c0 (hc.trans (by norm_num)))
  have hx := x_small (q := n) (d := d) (Nat.cast_nonneg _) (by exact_mod_cast hn) (by exact_mod_cast hd) c0 hc
  obtain ⟨C1, C2⟩ := C
  unfold Close at C1 C2
  have es' : max 0 ((Mix.mixed n d h).hideE 2 (calls M) (2 / 2 ^ 256)) +
      3 * max 0 ((Mix.mixed n d h).hideE 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) +
      max 0 ((Mix.mixed n d h).collide 2 (calls M) (1 / 2 ^ 512)) + 3 * (calls M : ℝ) / 2 ^ 256 +
      3 * (calls M : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 2 ^ 72 := by
    simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]; exact es
  have hx' : max 0 ((Mix.mixed n d h).hideX 2 (calls M) (2 / 2 ^ 256)) +
      3 * max 0 ((Mix.mixed n d h).hideX 2 (calls M) ((calls M : ℝ) / 2 ^ 512)) ≤ 1 / 2 ^ 19 := by
    simp only [Mix.mixed, Gains.quantum, Nat.cast_ofNat]; exact hx
  cases b
  · refine near_final C2 (Byte.chance_nonneg _ _) hx' ?_ hZ
    refine (add_le_add (add_le_add bq (u_collide_mixed hn hd hh hM)) es').trans ?_
    linarith
  · refine near_final C1 (Byte.chance_nonneg _ _) hx' ?_ hZ
    refine (add_le_add bq es').trans ?_
    linarith [show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]

/-- A claim against attackers of the game on bytes holds for the relay's attackers. -/
theorem facing_of {claim : Gains → ℕ → ByteAdversary G α → Prop} {claim' : Gains → ℕ → Adversary G α → Prop} (h : Against claim)
    (carry : ∀ v M A, Reach G M → Common.Sends Call.isOra A M → claim v (2 * M) ((relay k α).run A) → claim' v M A) : Facing claim' :=
  ⟨fun A v M hR hv hM => carry _ M A hR hM (h.1 _ _ _ (relay_gains k hv hM) (relay_sends k hM)),
    fun A n M hR hn hM => carry _ M A hR hM (h.2.1 _ _ _ (relay_calls k hn hM) (relay_sends k hM)),
    fun A n d q M hR hA hM => carry _ M _ hR hM
      (h.1 _ _ _ (relay_gains k ((Hop.tools.meets _ _ _ _ _).2 A n d q hA) hM) (relay_sends k hM))⟩
/-- The transfer and the claims on bytes give the bounds on the code. -/
theorem bounded_of (rc : ByteMove.Claims) (hT : Transfer) : Bounded := by
  intro h64 G k r hk hL hS
  obtain ⟨-, rb, rk, rf⟩ := rc
  obtain ⟨hW, hB⟩ := hT h64 G k hk hL hS
  refine ⟨fun a h1 h2 => facing_of (rb G k a hk h1 h2) fun v M A hR hM c => ⟨⟨hW true r A M hR hM, c.1⟩, hW false r A M hR hM, c.2⟩,
    facing_of (rk G k hk) fun v M A hR hM c => ⟨hB r A M hR hM, c⟩, fun M hR => ⟨fun A n d h hA hn hd hh hM =>
      ⟨fun b => hW b r _ M hR hM, relay_sends k hM, figure_mixed rb hk _ ?_ hn hd hh⟩, fun A n hn hl hM =>
      ⟨fun b => hW b r _ M hR hM, relay_sends k hM, (rf G k _ hk).2 _ fun i => Law.calls_mono (relay_calls k hn hM i) hl⟩⟩⟩
  exact mixed_under n d h (2 * M) ▸ relay_gains k (Mix.claim _ _ _ _ _ A n d h hA) hM
/-- The bounds on the code follow from the transfer. -/
theorem bounded (hT : Transfer) : Bounded := bounded_of real_held hT
end Refine.Helped.Fed
