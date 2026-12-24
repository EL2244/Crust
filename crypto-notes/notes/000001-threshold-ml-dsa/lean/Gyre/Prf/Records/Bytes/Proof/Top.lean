import Gyre.Prf.Records.Bytes.Proof.Joint
import Gyre.Prf.Records.Proof.Words
import Gyre.Party.Many.Main
import Gyre.Party.Many.Quantum.Proof.Top
import Gyre.Party.Many.Quantum.Proof.Sized
/-! # The bounds on bytes -/
noncomputable section
namespace Gyre.Prf.Records
open Common Classical Finset Quantum
open Gyre.Engine (Setup askOnline)
open Gyre.Records (Primitives chance Tag Slot)
open Gyre.Records.Typed.Givers (client)
open Gyre.Records.Typed.Lifted (rooted rooted_mono online_frugal client_point)
open Gyre.Keyed.Typed.Lifted (pointwise_comp)
open Gyre.Party.Bridge (mat suiteOf)
open Gyre.Party.Many (primitives enc movesOf enc_injective)
open Gyre.Party.Many.Lifted (isHash own collided chains staysQuantum translatesBy passes rooted_mean masses_nonneg meets_shadow sized_of countSizes)
open Gyre.Prf.Bytes.Main (layer_same)
open Gyre.Prf.Links.Main (run_same)
open Gyre.Prf.Words (Block advantage counter label twin write family close_label)
open scoped BigOperators

section
variable {p : Setup} {π : Primitives} [Inhabited π.kem.EK] {enc mat H E} {w : Bool} {T T' : Gyre.Records.Typed.Adversary p π}
  (e : ∀ k, Quantum.Same (T k) (T' k))
include e
theorem chance_same (ideal NG N) :
    chance p.C ideal (client enc mat (suiteOf w) H E NG N T) = chance p.C ideal (client enc mat (suiteOf w) H E NG N T') := by
  rw [← serves, ← serves, ← parties_run, ← parties_run]
  exact Prog.Same.pr (run_same _ (layer_same _ e)) _
theorem below_same (N g) : below enc mat H E w T N g = below enc mat H E w T' N g := by
  cases w
  · have fr := (online_frugal (p := p) (π := π) enc mat H E Engine.gyre askOnline g N).same
    refine ((congrArg _ ((Main.plays H E).1 _)).symm.trans (Prog.Same.pr (run_same (onlineCode H E) fun k => ?_) _)).trans (congrArg _ ((Main.plays H E).1 _))
    exact Prog.Same.trans (fr T k) (Prog.Same.trans (layer_same _ e k) (Prog.Same.symm (fr T' k)))
  · have fr := (online_frugal (p := p) (π := π) enc mat H E Band.Engine.band Band.Engine.ask g N).same
    refine ((congrArg _ ((Main.plays H E).2.2.1 _)).symm.trans (Prog.Same.pr (run_same (bandCode H E) fun k => ?_) _)).trans
      (congrArg _ ((Main.plays H E).2.2.1 _))
    exact Prog.Same.trans (fr T k) (Prog.Same.trans (layer_same _ e k) (Prog.Same.symm (fr T' k)))
end
theorem bytesOnFamilies : BytesOnFamilies := by
  intro w full p κ K H E Ends dec A X _ _ f F F' NG N L a b G q d h r pre R ⟨cd, hN, hr, sz, good, ha, hL⟩ caps hs a' h' m n j cl J B key
  let μ := Party.Many.Drawn.masses K a
  have st (k) := staysQuantum w p κ K H E Ends A a b G q d h (f k) (0, [], Classical.arbitrary Sig) caps hs
  have mv (k x) : Law.Calls Sum.isRight ((B k).shadow x) a' := ((st k).2 x).2
  obtain ⟨tell, ex⟩ := ((Lift.keyed _ _ _ _ _ _ _ _ J (Bytes.both f F')).1 A isHash q d h 2 caps
    (pointwise_comp _ _ translating_point (client_point enc (mat E) H E (suiteOf w) NG N))).1 _ _ Env.closed (serviceCode p _ False) _ (joint_own NG N hs)
  have o (k) := outer_le (B k) F' (st k).1 (sends_of (mv k)) (parties_frugal enc (mat E) H E w NG N) (parties_keys enc (mat E) H E w NG N F' _ (mv k))
  have i (k) := inner_le enc (mat E) H E w full (B k) F NG N L a' q d h' r pre R hL (st k).1 (mv k)
  have pos (k) := (sum_nonneg fun g _ => below_nonneg enc (mat E) H E w (B k).shadow N g).trans (i k).1
  refine ⟨?_, expect_nonneg fun k _ => pos k, tell, fun k => ⟨(st k).1, (o k).2.1, (i k).2.1, (o k).2.2.1, (i k).2.2⟩⟩
  obtain ⟨mt, hid⟩ := meets_shadow κ K A caps hs
  have z₁ : 0 ≤ collided p q d h a b G := by unfold collided collisionBound; positivity
  have z₃ : 0 ≤ chains p κ K q d h a b G := by unfold Party.Many.Lifted.chains chainBound; positivity
  have left := drawn_first (κ := κ) (K := K) (H := H) (E := E) (w := w) (Ends := Ends) cl (serviceCode p _ False) A.shadow
  have right := keyed_first (κ := κ) (K := K) (H := H) (E := E) (w := w) (Ends := Ends) cl (serviceCode p _ False) f F' A.shadow
    (fun k => (B k).shadow) fun k y => ((st k).2 y).1
  simp only [cl, serves _ _ _, parties_run] at left
  simp only [serves _ _ _] at right
  have each (k) : chance p.C False ((keyed cl F').run (B k).shadow) ≤
      (serviceTerms (B k) (keyed cl F') - told Env.closed (B k) cl F' (serviceCode p _ True) m) +
      rooted p (primitives p κ K) a' (collided p q d h a b G) (2 * √(d * q / 2 ^ 256)) ((own p a b + h) / 2 ^ 256) (chains p κ K q d h a b G)
        (keyTerms enc (mat E) H E w (B k) F NG N L full pre R r + ∑ g ∈ range NG, gain enc (mat E) H E w (B k) F N n g) := by
    have same (y) := ((st k).2 y).1
    have u := (ideal_le w enc (mat E) H E _ NG N a' ⟨hN, hr, le_rfl, enc_injective⟩ z₁ (by positivity) (by positivity) z₃
      (passes w p κ K H E Ends A.shadow a b G _ _ _ _ (f k) mt)).trans
      (rooted_mono p _ a' (by positivity) ((sum_congr rfl fun g _ => below_same same N g).trans_le (i k).1))
    rw [chance_same same] at u
    have v := (o k).1; have v' := (o k).2.2.2 False
    have fin {x y s t t' z ρ : ℝ} (v : x ≤ s + (t - t') + z) (v' : x = y + t) (u : z ≤ ρ) : y ≤ s - t' + ρ := by linarith
    exact fin v v' u
  have s₁ := Party.Many.Main.seedsBy p κ K H E Ends dec w NG N A.shadow a _ _ cd.2.1 ha
    (fun i => ⟨by positivity, mul_nonneg (Nat.cast_nonneg _) (masses_nonneg K a i)⟩) hid
  have s₂ := translatesBy w p κ K H E Ends dec A.shadow NG N a b G _ _ _ _ cd sz good z₁ mt
  have m₁ := expect_le_expect (s := univ) fun k _ => each k
  have m₂ := rooted_mean p (primitives p κ K) a' (e₁ := collided p q d h a b G) (x := 2 * √(d * q / 2 ^ 256)) (e₂ := (own p a b + h) / 2 ^ 256)
    _ pos (by positivity) (by positivity) z₃
  rw [expect_add_distrib] at m₁
  rw [serves, serves] at ex
  have ex := left.symm.trans (ex.trans (congrArg (· + _) right))
  rw [ex] at s₂
  exact s₁.trans (add_le_add_left (Real.sqrt_le_sqrt (by linarith)) _)
theorem twin_family {p : Setup} (κ K) : Bytes.both (fun k x => label x.1 (counter k (write x))) (forParties p (primitives p κ K)) =
    (⟨Dig × Dig, unif _, twin⟩ : Family fun _ : Bytes ⊕ Bytes => Block).mapped (Sum.map write write) joint := by
  have pair {K K' : Type} [Fintype K] [Nonempty K] [Fintype K'] [Nonempty K'] : ((unif K).bind fun k => (unif K').map (k, ·)) = unif (K × K') := by
    ext ⟨a, b⟩
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul]
    rw [tsum_eq_single a (fun c hc => by simp [Ne.symm hc]), tsum_eq_single b (fun c hc => by simp [Ne.symm hc])]
    simp [ENNReal.mul_inv]
  unfold Bytes.both forParties family Family.mapped
  simp only [pair]
  congr 1
  funext k z
  cases z <;> rfl
theorem onBytes : OnBytes := by
  intro w full p κ K H E Ends dec A NG N L a b G q d h r pre R hp caps hs a' h' j cl F B D key
  obtain ⟨u, pos, v, x⟩ := bytesOnFamilies w full p κ K H E Ends dec A Dig (fun k x => label x.1 (counter k (write x))) F (forParties p _)
    NG N L a b G q d h r pre R hp caps hs
  have c := Words.Main.coded.2.2.1
  have s (k ideal) := near_served (π := primitives p κ K) c c c ideal ((x k).2.1 ideal)
  have y (k) := near_keying (π := primitives p κ K) (NG := NG) c c c (hp.1.1.trans_lt (by norm_num)) (x k).2.2.1
  have t := Words.Main.near_prf A ((translating κ K H E w Ends).comp (parties enc (mat E) H E w NG N)) (serviceCode p _ False) twin (m := joint)
    (by rintro (x | x); exacts [Finite.of_fintype x.1.Out, finite_typed x])
    (Words.Main.coded.2.2.2.1.sumMap (coded p (primitives p κ K) c c c).1)
    (by rintro (x | x); exacts [close_label x.1 inferInstance inferInstance, close_typed x]) v
  have up := expect_le_expect (s := univ) fun k _ => add_le_add_right (y k).2 (keyTerms enc (mat E) H E w (B k) F NG N L full pre R r)
  refine ⟨?_, pos.trans up, t.1, fun k => ⟨(x k).1, ⟨fun i => (s k i).1, (y k).1⟩, (x k).2.2.2⟩⟩
  refine u.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (add_le_add (add_le_add (expect_le_expect fun k _ => ?_) ?_)
    (rooted_mono p _ a' (by positivity) up)) _)) _)
  · have one {x z z' s : ℝ} (v : |z - z'| ≤ s) : x - z ≤ x - z' + s := by linarith [abs_le.1 v]
    exact one (s k True).2
  · exact (congrArg (fun F => told Env.closed A _ F _ _) (twin_family κ K)).trans_le (sub_le_iff_le_add'.1 (le_of_abs_le t.2))
set_option exponentiation.threshold 600 in
theorem share_le {k q n : ℕ} (h : 2 * k * q + n ≤ 2 ^ 132) : Words.share k q n ≤ 1 / 2 ^ 330 := by
  have : (2 * k * q + n : ℝ) ≤ 2 ^ 132 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this zero_le_two) Words.zero_le).trans (by norm_num)
theorem sized : Sized := by
  intro p κ K win P k a b G q d h co a' h'
  obtain ⟨-, c₁, c₂, c₃, -⟩ := countSizes p κ K q d h a b G co
  have hq : q ≤ 2 ^ 128 := co.2.2.2.2.2.2.2.2.1
  have c₂ : innerCalls p a' h' ≤ 2 ^ 103 := c₂
  have c₃ : outerCalls p a' h' ≤ 2 ^ 101 := c₃
  exact ⟨fun hk u => sized_of co hk _ rfl u, share_le (by omega), share_le (by omega), share_le (by omega)⟩
theorem totalOnBytes : TotalOnBytes := by
  intro w full p κ K H E Ends dec A NG N L a b G q d h r pre R s c e m t μ l hp co caps hs π a' h' cl F B s₀ c₀ t₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ hμ hl
  obtain ⟨u, pos, -⟩ := onBytes w full p κ K H E Ends dec A NG N L a b G q d h r pre R hp caps hs
  obtain ⟨z, s₁, s₂, s₃⟩ := sized p κ K _ _ _ a b G q d h co
  refine (z pos u).trans ?_
  have f₀ : 0 ≤ π.failure := Env.pr_nonneg _ _
  have l₁ := (sum_le_card_nsmul p.Cᶜ _ s fun i _ => h₁ i).trans (show _ ≤ (p.N : ℝ) * s by
    rw [nsmul_eq_mul]; gcongr; exact_mod_cast (card_le_univ _).trans (by simp))
  have l₂ := (sum_le_card_nsmul (univ : Finset (Tag π.seats × Slot π)) _ c fun y _ => h₂ y.1 y.2).trans_eq (show _ = 2 * (p.T : ℝ) * K * c by
    rw [nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; show ((p.T * 2 * K : ℕ) : ℝ) * c = _; push_cast; ring)
  have l₃ := sum_le_card_nsmul (range NG) _ (e + N * m) fun g _ => add_le_add (h₃ g)
    ((sum_le_card_nsmul (range N) _ m fun τ _ => h₄ g τ).trans_eq (by rw [card_range, nsmul_eq_mul]))
  have l₄ := sum_le_card_nsmul (range NG) _ (t + 1 / 2 ^ 330) fun g _ => add_le_add (h₇ g) s₃
  rw [card_range, nsmul_eq_mul] at l₃ l₄
  have l₅ := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α := ℝ) NG)
  have l₆ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) NG)
  have top {P x y z : ℝ} (h : P ≤ x) (x₀ : 0 ≤ x) (h' : 2 * x + y ≤ z) : 2 * max P 0 + y ≤ z := by linarith [max_le h x₀]
  rw [add_assoc, add_assoc]
  refine top (x := p.N * s + 2 * p.T * K * (c + π.failure) + 2 * (t + 1 / 2 ^ 330)) ?_ (by positivity) ?_
  · have fin {X Y Z T s₁ s₂ x u ε : ℝ} (l₁ : X ≤ x) (l₂ : Y ≤ u * c) (h₅ : - Z ≤ t) (h₆ : T ≤ t) (a : s₁ ≤ ε) (b : s₂ ≤ ε) :
        X + Y + u * π.failure - Z + s₁ + (T + s₂) ≤ x + u * (c + π.failure) + 2 * (t + ε) := by linarith
    simp only [serviceTerms, expect_add_distrib, expect_sub_distrib, expect_sum_comm, Fintype.expect_const]
    exact fin l₁ l₂ h₅ h₆ s₁ s₂
  · simp only [keyTerms, keyGains, expect_add_distrib, expect_sum_comm, Fintype.expect_const]
    generalize (1 : ℝ) / 2 ^ 330 = ε at *
    generalize (N : ℝ) / 2 ^ 299 = δ
    linarith
end Gyre.Prf.Records
