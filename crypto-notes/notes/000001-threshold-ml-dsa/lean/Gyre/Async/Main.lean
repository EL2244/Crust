import Gyre.Async.Proof.Approval
import Gyre.Async.Proof.Solvers.All
import Gyre.Async.Proof.Strong.Top
/-! # Gyre without a synchronous network: the theorems in short form -/
open Gyre.Async.Approval Gyre.Async.Game Gyre.Async.Ordinary Gyre.Async.Solvers Common Common.Coin
noncomputable section
namespace Gyre.Async.Claim
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Classical
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

omit [Fintype L] in
set_option exponentiation.threshold 400 in
theorem first_le (p : Game.Setup L) {e : ℕ} (he : p.eps ≤ 2 ^ e * q ^ 4) (n a : ℕ) :
    ((91 * (n + a) * p.eps : ℕ) : ℝ) / q ^ 16 + (n : ℝ) / 2 ^ 256 ≤ luck e n a := by
  have hb : 91 * (n + a) * p.eps * 2 ^ 269 ≤ (n + a) * 2 ^ e * q ^ 16 := calc
    _ ≤ 91 * (n + a) * (2 ^ e * q ^ 4) * 2 ^ 269 := by gcongr
    _ = (n + a) * 2 ^ e * (91 * q ^ 4 * 2 ^ 269) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by norm_num [q])
  refine add_le_add_left ?_ _
  rw [div_le_div_iff₀ (by norm_num [q]) (by positivity)]
  exact_mod_cast hb
set_option exponentiation.threshold 400 in
theorem serves : Serves := fun r hn hf ht => by
  have h1 := min_le_left r.f (r.n - r.t)
  have h2 := min_le_right r.f (r.n - r.t)
  have small : ∀ f < 19, ∀ a < 19, 2 * f + 1 + a ≤ 38 → a ≤ f → 28 * 38 ^ 2 * ((f + a + 1).descFactorial a / a.factorial) ≤ 2 ^ 38 := by
    decide +kernel
  unfold degree Committee.a Luck.epsNum
  generalize min r.f (r.n - r.t) = a at *
  split_ifs with h
  · refine Nat.mul_le_mul_right _ (le_trans ?_ (small r.f (by omega) a (by omega) (by omega) h1))
    rw [← Nat.choose_eq_descFactorial_div_factorial]
    gcongr
  · rw [Nat.sub_self, pow_zero, mul_one]
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_left (show r.t + a ≤ 128 by omega) 2))
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (show r.f + a + 1 ≤ 86 by omega)))).trans (by norm_num [q])
omit [Algebra Fq L] [Fintype L] in
theorem calls_seeded {c : Call₂ (V L) → Bool} {c' : Call₂ (V L) ⊕ Omega → Bool} (h : ∀ x, c x = c' (.inl x)) (u : Public)
    (z : Coin.Prog (Call₂ (V L) ⊕ Omega) Reply Forgery) : ∀ n, z.Calls c' n → (Prod.fst <$> z.serve (fun
      | .inl x, _ => (·, ()) <$> Coin.call x
      | .inr ω, _ => pure (u.2.1 ω, ())) () : Coin.Prog (Call₂ (V L)) Call₂.Reply Forgery).Calls c n := by
  induction z with
  | ret f => exact fun _ _ => trivial
  | coin k f ih => exact fun n hz i => ih i n (hz i)
  | ask x f ih =>
    intro n hz
    rcases x with x | ω
    · exact ⟨h x ▸ hz.1, fun r => h x ▸ ih r _ (hz.2 r)⟩
    · exact Calls.mono (ih _ _ (hz.2 _)) (Nat.sub_le _ _)
omit [Fintype L] in
theorem Premises.bounded {p : Game.Setup L} {𝒜 : Adversary L} {e n a : ℕ} (h : Premises p 𝒜 e n a) : Bounded (seeded 𝒜) n a :=
  fun u => ⟨calls_seeded (by rintro ((_ | _ | _ | _) | _ | _) <;> rfl) u _ n (h.2.2.2 _).1,
    calls_seeded (by rintro ((_ | _ | _ | _) | _ | _) <;> rfl) u _ a (h.2.2.2 _).2⟩

theorem unforgeable : Unforgeable L := fun p H Ex 𝒜 e n a passes h hL => by
  have hb := h.bounded
  obtain ⟨hp, hB, he, -⟩ := h
  have h1 := first_le p he n a
  have h2 := Bind.unbound_le
  have h3 : (1 : ℝ) / 2 ^ 138 + 1 / 2 ^ 138 = 1 / 2 ^ 137 := by norm_num
  refine ⟨?_, (Ordinary.unforgeable.2 p H Ex _ n a passes hp hB hb hL).2⟩
  filter_upwards [(premise p H Ex _ n a passes hp hB hb hL).1, Strong.unforgeable p H Ex _ n a passes hp hB hb hL]
    with S e1 e2
  unfold Setup.cost Setup.luck at e1
  unfold Strong.cost Setup.luck at e2
  constructor <;> linarith

theorem fromHighBits : FromHighBits L := fun p H Ex 𝒜 _ n a passes m pre Z h hL => by
  refine ⟨fun S i => LowBits.Main.asks _ pre Z m _ p.N ((unforgeable p H Ex 𝒜 _ n a passes h hL).2 S i), ?_⟩
  filter_upwards [(unforgeable p H Ex 𝒜 _ n a passes h hL).1] with S e
  refine e.1.trans (add_le_add_left (add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _) _)
  have := (Common.LowBits.Main.forTypicalKeys H Ex Common.Stock.key passes pre Z m (Gyre.Online.toStock _ passes
    (forger H Ex (p.sim H S (wrap p (seeded 𝒜))) i)) fun s hs => Common.Stock.key_short hs).1
  have k : (Common.World.plain H Ex).euf65 true passes _ ≤ (Common.World.plain H Ex).euf65 false passes _ + _ := this
  linarith

theorem safe : Safe L := fun p H Ex 𝒜 _ n a h => by
  have hb := h.bounded
  obtain ⟨hp, -, he, -⟩ := h
  have h1 := first_le p he n a
  have h2 := Bind.unbound_le
  have h3 : (0 : ℝ) ≤ n / 2 ^ 256 := by positivity
  filter_upwards [Coupling.all_hold.1 p H Ex _ n a hp hb] with S e
  refine le_trans ?_ (e.trans (by unfold Setup.luck; linarith))
  unfold Setup.run
  refine Pr_le (bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ =>
    bind_le fun _ _ => bind_le fun _ _ => bind_le fun r _ T => pure_le (fun h => ?_) T)
  refine decide_eq_true fun ⟨g, b, r, l⟩ => of_decide_eq_true h ?_
  exact ⟨Top.neverFails _ g _ r, Top.neverNamed _ g _ r, Top.joinedOk _ g _ r, Top.oneDecision _ g _ r, Top.oneDigest _ g _ r,
    Top.oneProof _ g _ r, Top.echoedFirst _ g _ r, Top.afterHold _ g _ r, Top.attemptsInTurn _ g _ r l, Top.oneDealing _ g _ r,
    Top.planUse _ g _ r, Top.oneChallenge _ g _ r l, Top.oneOutcome _ g _ r l, b, Top.outputsTrue _ g _ r l,
    Top.oneKey _ g _ r l, Top.seedsFixKey _ g _ r l⟩
theorem lazily : Lazily L := Solvers.lazily L
end Gyre.Async.Claim
