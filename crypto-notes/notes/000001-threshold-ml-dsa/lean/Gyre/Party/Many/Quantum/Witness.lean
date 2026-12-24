import Gyre.Party.Many.Quantum.Statement.Prices
import Gyre.Party.Many.Witness.Win
import Gyre.Keyed.Proof.ServiceBase
import Common.OracleGames.Main
import Common.Tools.Calls
/-! # Witnesses: the premises hold together, each classical adversary meets those on the games at its count of calls, and a control wins -/
noncomputable section
namespace Gyre.Party.Many.Lifted.Witness
open Common Finset
open scoped ENNReal
open Gyre.Engine (Setup)
open Gyre.Records.Late (share)
open Gyre.Records.Typed.Lifted (busy chained parted sizes cross)
open Gyre.Party.Witness (toy decoder)
open Gyre.Party.Many.Witness (setup coded good)

theorem sends {p : Setup} {α : Type} {w} {P : Prog (Move p) Move.Reply α} {a F} (ha : P.Calls (fun x => !(x matches .hash _)) a)
    (hF : Frames w P F) : SendsBy w P a F := by
  induction P generalizing a F with
  | ret => trivial
  | draw l k ih => exact fun b _ => ih b (ha b) (hF b)
  | ask x k ih =>
    cases x
    case hash => exact fun r => ih r (ha.2 r) (hF r)
    case deliver => exact ⟨ha.1, hF.1, fun r => ih r (ha.2 r) (hF.2 r)⟩
    all_goals exact ⟨ha.1, fun r => ih r (ha.2 r) (hF r)⟩
/-- An adversary within the counts of the classical claim meets the premises on the games at the values of the birthday count. -/
theorem counted (p : Setup) (κ : Fixed) (K : ℕ) (𝒜 : Adversary p) (Q a F G : ℕ) (h : Bounded 𝒜 Q a F G) :
    let a' := movesOf a G; let n := own p a F; let N : ℝ := 2 * Q + (2 * busy p * a' + 2 * n)
    Meets κ K 𝒜 a F G (N * (N - 1) / 2 * (1 / 2 ^ 512)) 0 ((Q + n) * (1 / 2 ^ 256)) ((Q + (parted p * a' + n)) * share p +
      (2 * (p.f + 1) * (p.T + 1) ^ 2 + 6) * (Q + (chained p (primitives p κ K) * a' + n)) ^ 2 * (1 / Fintype.card Gyre.Keyed.Digest)) ∧
    Drawn.Hides K 𝒜 a 0 fun i => Q * Drawn.masses K a i := by
  intro a' n N
  have c (k) := games.2.2.2.2.2.2.2.2.2.1.2.1 _ _ _ isHash (𝒜 k) Q
  have one (k μ) := (c k 1 0 μ (h k).1.law).2.1
  simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero] at one
  refine ⟨fun k => ⟨⟨sends (h k).2.1 (h k).2.2.1, sends (h k).2.1 (h k).2.2.2⟩, ?_, ?_, ?_⟩, fun k => ⟨(h k).2.1.law, one k _, one k _, one k _⟩⟩
  · have := (c k 2 (2 * busy p * a' + 2 * n) (1 / 2 ^ 512) (h k).1.law).2.2.2 (by positivity)
    push_cast at this; exact this
  · have := (c k 1 n (1 / 2 ^ 256) (h k).1.law).2.1
    rw [Nat.cast_one, one_mul] at this; exact this
  · have := more_games.2.1.2 _ _ _ isHash (fun _ => true) (𝒜 k) (sizes p (primitives p κ K)) Q (chained p (primitives p κ K) * a' + n) (parted p * a' + n) (share p)
      (by simp only [Bool.and_true]; exact (h k).1.law) (one_div_nonneg.2 (Nat.cast_nonneg _)) (by unfold share; positivity) fun _ _ => le_rfl
    rw [show (((sizes p (primitives p κ K)).ν : ℝ) + 1) = 2 * (p.f + 1) * (p.T + 1) ^ 2 + 6 by
      show ((2 * (p.f + 1) * (p.T + 1) ^ 2 + 4 + 1 : ℕ) : ℝ) + 1 = _; push_cast; ring] at this
    push_cast at this; exact this
/-- The toy functions, where a ciphertext repeats its key and an identity key carries its seed. -/
def apart : Fixed :=
  { toy with encapsulate := fun ek _ => some ((ek ++ zeros kemBytes).take kemBytes, zeros 32), keygen := fun s => (s ++ zeros 2560, []) }
theorem apart_alike (p) : alike p apart ≤ p.N ^ 2 * (1 / 2 ^ 256) := by
  rw [alike, Keyed.pr_closed]
  simp only [Bridge.prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, Keyed.dist_pure, mean_bind, mean_map, mean_pure]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun a _ => (mean_mono _ fun s _ =>
    ind_mono fun e => show s = a from (List.ofFn_injective (List.append_cancel_right e)).symm).trans ?_)) (by positivity)
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_le_inv.2 (by exact_mod_cast (by norm_num : 2 ^ 256 ≤ 256 ^ 32))
theorem apart_opens (p K) : (primitives p apart K).failure = 0 := by
  simp [Keyed.Primitives.failure, Keyed.pr_closed, primitives, Bridge.prims, apart, toy, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, mean_bind,
    mean_map, ind]
theorem rare {α : Type} (l : PMF α) {g : α → Seed → ℝ≥0∞} (f : α → Seed) (h : ∀ a s, g a s ≤ ind (s = f a)) :
    (mean l fun a => mean (unif Seed) (g a)).toReal ≤ 1 / 2 ^ 250 := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun a _ => (mean_mono _ fun s _ => h a s).trans ?_)
  rw [mean_ind_eq, unif_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_le_inv.2 (by exact_mod_cast (by norm_num : 2 ^ 250 ≤ 256 ^ 64))
/-- The premises of the bound and the caps of `Corner` hold together, for either width, with eight honest parties and records of up to 25 members, at
each count of queries and layers up to `2^128`. Equal identity keys are rare, the KEM does not fail, and at `2^96` queries in `2^96` layers the term of the
hash is small. The toy signatures always verify and the toy KEM has one secret, so nothing is said of the solvers' advantages. -/
theorem met (wide : Bool) : Premises wide (setup wide) apart decoder 6 (2 ^ 55) ∧
    (∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 128, Corner (setup wide) apart (2 ^ 30) q d (2 ^ 96) (2 ^ 55) (2 ^ 77) (2 ^ 55)) ∧
    alike (setup wide) apart ≤ 1 / 2 ^ 240 ∧ (primitives (setup wide) apart (2 ^ 30)).failure = 0 ∧ hashed (setup wide) (2 ^ 96) (2 ^ 96) ≤ 1 / 2 ^ 52 := by
  have s := Party.Witness.sizes
  have key {s s' : Seed} (e : List.ofFn s ++ zeros 1504 = List.ofFn s' ++ zeros 1504) : s' = s := (List.ofFn_injective (List.append_cancel_right e)).symm
  have cut (s : Seed) : (List.ofFn s ++ zeros 1504 ++ zeros kemBytes).take kemBytes = List.ofFn s ++ zeros 1504 :=
    List.take_left' (by simp only [zeros, List.length_append, List.length_replicate, List.length_ofFn])
  refine ⟨⟨coded wide, (by decide : 33 ≤ 2 ^ 20), le_rfl, ⟨s.kem, fun ek _ _ _ => ⟨_, rfl, ?_, List.length_replicate⟩, s.decap, fun t => ?_,
    fun t m r hr => s.sig t m r hr⟩, good, by norm_num, le_rfl⟩, fun q hq d hd => ⟨(by decide : 33 ≤ 2 ^ 10), (by decide : 25 ≤ 128), (by decide : 12 ≤ 63),
    le_rfl, (by norm_num : 2 ^ 40 ≤ 2 ^ 64), le_rfl, Real.iSup_le (fun ek => ?_) (by positivity), ?_, hq, hd, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    (apart_alike _).trans (show ((33 : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 256) ≤ 1 / 2 ^ 240 by norm_num), apart_opens _ _, by simp only [hashed]; norm_num⟩
  · simp only [zeros, List.length_take, List.length_append, List.length_replicate]; omega
  · simp only [apart, zeros, List.length_append, List.length_replicate, List.length_ofFn]
  · rw [Keyed.pr_closed]
    simp only [Bridge.prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, Keyed.dist_pure, mean_bind, mean_map, mean_pure]
    rw [← mean_pure () fun _ => mean _ _]
    refine rare _ (fun _ => Classical.epsilon fun s : Seed => List.ofFn s ++ zeros 1504 = ek) fun _ s => ind_mono fun e => ?_
    exact key ((Classical.epsilon_spec (p := fun s : Seed => List.ofFn s ++ zeros 1504 = ek) ⟨s, e⟩).trans e.symm)
  · rw [cross, Keyed.pr_closed]
    simp only [primitives, Bridge.prims, Keyed.dist_bind, Keyed.dist_map, Keyed.dist_sample, Keyed.dist_pure, mean_bind, mean_map, mean_pure]
    exact rare _ id fun a b => mean_le _ fun _ _ => mean_le _ fun _ _ => ind_mono fun e => key ((cut a).symm.trans (e.trans (cut b)))
theorem enlarge {wide : Bool} {p : Setup} {κ dec} (C : Finset (Fin 256)) (hC : 128 ≤ #C) {L a K q d h F G} (pre : Premises wide p κ dec L a)
    (co : Corner p κ K q d h a F G) : let p' : Setup := ⟨256, 128, 63, p.rows, 2 ^ 64, C, p.used⟩
    Premises wide p' κ dec L a ∧ Corner p' κ K q d h a F G := by
  obtain ⟨⟨-, -, c₃, c₄⟩, -, r, sz, gd, ha, hL⟩ := pre
  obtain ⟨-, -, -, -, -, hK, hs, hx, rest⟩ := co
  have same (p' : Setup) : cross (primitives p' κ K) = cross (primitives p κ K) := rfl
  exact ⟨⟨⟨le_rfl, hC, c₃, c₄⟩, (by norm_num : 256 ≤ 2 ^ 20), r, sz, gd, ha, hL⟩, (by norm_num : 256 ≤ 2 ^ 10), le_rfl, le_rfl, r, le_rfl, hK, hs,
    (same _).trans_le hx, rest⟩
/-- The same at the largest caps: records of up to 128 members with bounds up to 63, and 128 honest parties. -/
theorem metLarge (wide : Bool) : ∃ p : Setup, p.T = 128 ∧ p.f = 63 ∧ p.N = 256 ∧ #p.C = 128 ∧ Premises wide p apart decoder 6 (2 ^ 55) ∧
    (∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 128, Corner p apart (2 ^ 30) q d (2 ^ 96) (2 ^ 55) (2 ^ 77) (2 ^ 55)) ∧
    alike p apart ≤ 1 / 2 ^ 240 ∧ (primitives p apart (2 ^ 30)).failure = 0 ∧ hashed p (2 ^ 96) (2 ^ 96) ≤ 1 / 2 ^ 21 :=
  have c : #(Ici (⟨128, by norm_num⟩ : Fin 256)) = 128 := Fin.card_Ici _
  have h (q hq d hd) := enlarge _ c.ge (met wide).1 ((met wide).2.1 q hq d hd)
  ⟨_, rfl, rfl, rfl, c, (h _ le_rfl _ le_rfl).1, fun q hq d hd => (h q hq d hd).2,
    (apart_alike _).trans (show ((256 : ℕ) : ℝ) ^ 2 * (1 / 2 ^ 256) ≤ 1 / 2 ^ 240 by norm_num), apart_opens _ _, by simp only [hashed]; norm_num⟩
theorem gains (p : Setup) (K a Q b c t a' n : ℕ) (hQ : 1 ≤ Q) : let N : ℝ := 2 * Q + (2 * b * a' + 2 * n)
    0 ≤ N * (N - 1) / 2 * (1 / 2 ^ 512) ∧ 0 ≤ ((Q : ℝ) + n) * (1 / 2 ^ 256) ∧ 0 ≤ ((Q : ℝ) + (t * a' + n)) * share p +
      (2 * (p.f + 1) * (p.T + 1) ^ 2 + 6) * (Q + (c * a' + n)) ^ 2 * (1 / Fintype.card Gyre.Keyed.Digest) ∧ ∀ i, 0 ≤ Q * Drawn.masses K a i := by
  have one : (1 : ℝ) ≤ 2 * Q := by exact_mod_cast (by omega : 1 ≤ 2 * Q)
  refine ⟨mul_nonneg (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 (le_add_of_le_of_nonneg one (by positivity)))) two_pos.le) (by positivity),
    by positivity, by unfold share; positivity, fun k => mul_nonneg (Nat.cast_nonneg _) ?_⟩
  fin_cases k <;> simp only [Drawn.masses] <;> simp <;> positivity
/-- Control. An adversary that meets all premises of `ByRules` wins with a positive chance. The toy primitives and the counts lie outside `Corner`. -/
theorem winnable (H E) {Ends : Rho → Prop} (hE : ∀ rho, Ends rho) (wide : Bool) (m : Bytes) : ∃ (𝒜 : Adversary (setup wide)) (e₁ e₂ e₃ : ℝ) (e : Fin 3 → ℝ),
    Premises wide (setup wide) toy decoder 6 (2 ^ 40) ∧ (0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ e₃ ∧ ∀ i, 0 ≤ e i) ∧
    Meets toy 16 𝒜 (2 ^ 40) (2 ^ 100) (2 ^ 100) e₁ 0 e₂ e₃ ∧ Drawn.Hides 16 𝒜 (2 ^ 40) 0 e ∧ 0 < forged toy 16 H E wide Ends decoder 𝒜 1 0 :=
  let ⟨_, _, _, _, _, ⟨_, a, c, d, _, f, g, h, i, _, _, j⟩, _, w⟩ := Many.Witness.winnable H E hE wide m
  ⟨_, _, _, _, _, ⟨a, c, d, f, g, i, j⟩, gains _ _ _ _ _ _ _ _ _ Nat.one_le_two_pow, (counted _ toy 16 _ _ _ _ _ h).1, (counted _ toy 16 _ _ _ _ _ h).2, w⟩
/-- Registers with one state. -/
abbrev bare : Quantum.Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
theorem shadow_after {Q α} {R : Q → Type} (P : Prog Q R α) (ψ) : (Quantum.after (S := bare) P .ret).shadow ψ = P := by
  induction P with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem caps_after {Q α} {R : Q → Type} {o ok} {P : Prog Q R α} {h} (c : P.Calls o h) : (Quantum.after (S := bare) P .ret).Caps o ok 0 0 h := by
  induction P generalizing h with
  | ret => trivial
  | draw l k ih => exact fun b _ => ih b (c b)
  | ask x k ih => exact ⟨c.1, fun r => ih r (c.2 r)⟩
/-- Control. The same adversary is a circuit with no query that meets all premises of `AgainstQuantum`. -/
theorem circuitWins (H E) {Ends : Rho → Prop} (hE : ∀ rho, Ends rho) (wide : Bool) (m : Bytes) : ∃ A : Circuit (setup wide),
    Premises wide (setup wide) toy decoder 6 (2 ^ 40) ∧ A.Caps isHash 1 0 0 (2 ^ 128) ∧ (∀ k, Sends (A.shadow k) (2 ^ 40) (2 ^ 100) (2 ^ 100)) ∧
    0 < forged toy 16 H E wide Ends decoder A.shadow 1 0 := by
  obtain ⟨l, name, σ, _, -, ⟨-, cd, hN, hr, -, sz, gd, b, ha, -, -, hL⟩, -, win⟩ := Many.Witness.winnable H E hE wide m
  let A : Circuit (setup wide) := ⟨bare, fun _ => 1, fun k => Quantum.after (Many.Witness.script l (name, m, σ) k) .ret⟩
  have s : A.shadow = Many.Witness.script l (name, m, σ) := funext fun k => shadow_after _ _
  refine ⟨A, ⟨cd, hN, hr, sz, gd, ha, hL⟩, ⟨by simp [A, Quantum.mass], fun k => caps_after (b k).1⟩, fun k => ?_, ?_⟩ <;> rw [s]
  exacts [⟨sends (b k).2.1 (b k).2.2.1, sends (b k).2.1 (b k).2.2.2⟩, win]
end Gyre.Party.Many.Lifted.Witness
