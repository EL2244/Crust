import Refine.Glaze.Proof.Pairs.Top
import Refine.Glaze.Proof.Pairs.Charge
/-! # The claim on masks at honest pairs -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Names (ind avg_le avg_add avg_const)
open Common (avg lazy)
open Common.Ladder (calls_mono calls_bind law_calls_of_calls)
open scoped ENNReal
variable {Y : Setup} {α β : Type}

/-! ## Counts -/
theorem c_some {Q : Type} {A : Q → Type} {o : Q → Bool} (hN : Y.ρ.N ≤ 20) (S : Finset (Party Y.ρ)) (i : Party Y.ρ) (hi : i ∉ S) (d : α)
    (f : Party Y.ρ → Prog Q A α) (h : ∀ j, (f j).Calls o 1) : (forMembers (Γ := Y.G) S d f).Calls o 19 := by
  have (n : ℕ) (P : Fin n → Prop) [DecidablePred P] (f : Fin n → Prog Q A α) (h : ∀ j, (f j).Calls o 1) :
      (Common.each n fun j => if P j then f j else pure d).Calls o (Finset.univ.filter P).card := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [Fin.card_filter_univ_succ']
      refine calls_bind ?_ fun _ => c_then (ih (fun j => P j.succ) _ fun j => h _) fun _ => trivial
      dsimp only
      split <;> [exact h 0; trivial]
  refine calls_mono (this _ (· ∈ S) f h) ((Finset.card_le_card (t := Finset.univ.erase i) fun j hj => by
    simpa using fun e : j = i => hi (e ▸ (Finset.mem_filter.1 hj).2)).trans ?_)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  show Y.ρ.N - 1 ≤ 19
  omega
theorem aside_calls {Q Z : Type} {A : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {o : Q → Bool} (p : Prog (Q ⊕ Z) (Two A V) α) {n}
    (h : Common.Law.Calls (Sum.elim o fun _ => false) p n) : Common.Law.Calls o (Common.aside ν p) n :=
  Common.Law.calls_map.2 (Common.Law.calls_mono (calls_serve (c := 1) (fun x T => by
    rcases x with x | z
    · exact ⟨(Nat.one_mul _).ge, fun _ => trivial⟩
    · unfold Common.keeps; dsimp only; cases T z
      exacts [fun _ _ => trivial, trivial]) p n _ h) (Nat.one_mul _).le)
theorem mending_calls (hN : Y.ρ.N ≤ 20) (key x t) :
    (mending (Y := Y) key x t).Calls (Sum.elim (·.isOracle) fun _ => false) (x.isOracle.toNat + 19 * (!x.isOracle).toNat) ∧
    (mending (Y := Y) key x t).Calls (Sum.elim (!·.isOracle) fun _ => false) (1 * (!x.isOracle).toNat) := by
  unfold mending
  split
  · exact ⟨c_map (c_call (Nat.zero_le _)), c_map (c_call (Nat.zero_le _))⟩
  · refine ⟨c_bind (c_call le_rfl) fun _ => ?_, c_then (c_call le_rfl) fun _ => ?_⟩ <;> dsimp only <;> split <;>
      refine c_then ?_ fun _ => trivial
    · exact c_map (c_some hN _ _ (fun m => Finset.notMem_erase _ _ (Finset.mem_filter.1 m).1) _ _ fun _ => c_bind (c_call le_rfl) fun _ => c_then (c_call le_rfl) fun _ => trivial)
    · trivial
    · exact c_map (c_members fun _ => c_bind (c_call le_rfl) fun _ => c_bind (c_call le_rfl) fun _ => trivial)
    · trivial
  · exact ⟨c_map (c_call (Nat.le_add_right _ _)), c_map (c_call (Nat.one_mul _).ge)⟩

theorem unmasked : Unmasked := fun Y B q M a row ha h14 hB => by
  have hN := row_le row
  refine ⟨?_, fun x => ⟨aside_calls _ _ (Common.Law.calls_map.2 (serve_two (fun y t => law_calls_of_calls (mending_calls hN _ y t).1) _ q M _ (hB x).1 (hB x).2)),
    aside_calls _ _ (Common.Law.calls_map.2 (Common.Law.calls_mono (calls_serve (fun y t => law_calls_of_calls (mending_calls hN _ y t).2) _ M _ (hB x).2)
      (Nat.one_mul _).le))⟩⟩
  let P : Prog (Y.Point ⊕ MaskAt) (Split Y) Prop := .draw (Common.unif _) fun a => .draw (Common.given (deal Y.ρ) Y.Δ.pass) fun d =>
    .draw (Common.unif (KeyTable Y)) fun K => (namedGame K a d B).via (twoTables K).run
  have calls : Common.Law.Calls (Sum.elim atMask fun _ => false) P (380 * Y.n.Qs) := fun a _ d _ K _ => by
    refine Common.Law.calls_mono (Common.Hop.calls_via (k := 1) (named_charged hN K a d B) fun c => ⟨?_, fun _ => trivial⟩) (Nat.one_mul _).le
    · rcases c with z | z
      · show (Sum.elim atMask (fun _ => false) (aparted z).1).toNat ≤ 0
        unfold aparted; split
        · exact le_rfl
        · rename_i n
          show (atMask _).toNat ≤ 0
          unfold atMask; split
          exacts [(n _ _ _ rfl).elim, le_rfl]
      · show (atMask (rekey _ z.1).1).toNat ≤ 1 * (atMask z.1).toNat
        rw [rekey_mask, Nat.one_mul]
  have hm (z : Y.Point ⊕ MaskAt) : Common.Hop.moment a (Common.laws biased (maskLaw Y) z) (Common.laws (Streams.oracles Y.N) (maskLaw Y) z) 1 ≤
      Common.Hop.Moment.ex (a ^ 2 / 2 ^ (108.8 : ℝ) * (Sum.elim atMask (fun _ => false) z).toNat) := by
    rcases z with z | z
    · exact moment_biased ha h14 z
    · exact (Common.Hop.Moment.moment_self ha _ _).trans_le ((avg_const _ 1).le.trans (one_le_ex (by positivity)))
  have one (p : PMF Prop) : avg p ind = p True := by
    rw [avg, tsum_eq_single True fun b hb => by rw [ind, if_neg fun h => hb (eq_true h), mul_zero], ind, if_pos trivial, mul_one]
  have le1 (b : Prop) : ind b ≤ 1 := by unfold ind; split <;> simp
  have key := lazy_renyi ha (by positivity) hm le1 P _ (fun _ => none) calls
  have i1 : 0 ≤ 1 - a⁻¹ := by have := inv_lt_one_of_one_lt₀ ha; linarith
  have right : lazy (Common.laws (Streams.oracles Y.N) (maskLaw Y)) P (fun _ => none) =
      lazy (Streams.oracles Y.N) (Y.model.game Y.C (Y.model.unapproved 0) (unmask B)) fun _ => none := by
    have e (a d K) : lazy (Streams.oracles Y.N) (realGame K a d (unmask B)) (fun _ => none) =
        lazy (Common.laws (Streams.oracles Y.N) (maskLaw Y)) ((namedGame K a d B).via (twoTables K).run) fun _ => none := by
      rw [unmask_game, Common.ExpandA.Swap.lazy_aside]
      exact lazy_of_fixed _ (split_parted a d B hN)
    rw [lazy_game]
    simp only [P, lazy, e]
  have left : avg (lazy biased (Y.model.game Y.C (Y.model.unapproved 0) B) fun _ => none) ind ≤
      avg (lazy (Common.laws biased (maskLaw Y)) P fun _ => none) ind + (400 * (q + 2 ^ 10) : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    rw [lazy_game]
    simp only [P, lazy, Common.avg_bind]
    rw [← avg_const (Common.unif (Common.Rho × Common.Mat)) (_ * _)]
    refine (avg_le fun a _ => ?_).trans (avg_add _ _ _).le
    rw [← avg_const (Common.given (deal Y.ρ) Y.Δ.pass) (_ * _)]
    refine (avg_le fun d _ => ?_).trans (avg_add _ _ _).le
    exact ((avg_le fun K _ => real_le a d B hN le1).trans (avg_add _ _ _).le).trans (add_le_add le_rfl (met_le a d B hN fun x => (hB x).1))
  rw [right, one (lazy (Streams.oracles Y.N) _ _), ENNReal.mul_rpow_of_nonneg _ _ i1, Common.Hop.Moment.ex_rpow] at key
  rw [one] at left
  unfold Common.Threshold.Model.adv Common.Env.Pr
  rw [Common.Env.law_random, Common.Env.law_random]
  have fin1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (a ^ 2 / 2 ^ (108.8 : ℝ) * (380 * Y.n.Qs : ℕ) / (a - 1) * (1 - a⁻¹))))
    (ENNReal.rpow_ne_top_of_nonneg i1 ((lazy (Streams.oracles Y.N) (Y.model.game Y.C (Y.model.unapproved 0) (unmask B)) fun _ => none).apply_ne_top True))
  have fin2 : ((400 * (q + 2 ^ 10) : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (by positivity))
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin1, fin2⟩) (left.trans (add_le_add key le_rfl))).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add fin1 fin2, add_comm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ENNReal.toReal_rpow,
    one_div, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have : a - 1 ≠ 0 := by linarith
  congr 1
  · push_cast; ring
  · congr 2
    push_cast; field_simp

end Refine.Glaze.Play
