import Frm.ArrLatEx
import Frm.ArrMutSumOnce
import Frm.EvHonest
namespace Frm.Arr
open Skel Comp Lean.Grind Frm.Ev
attribute [local instance] Ring.intCast
variable {K S O Ct M Pr Pb HX HY : Type} {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a)

include hv in
theorem target_honest (W) (h : (target a w).ok W) : ∃ i ∈ W, (target a w).cor i = false := by
  have lt : a.f < a.T := by
    obtain ⟨⟨x, y⟩, -, -, -, -, z⟩ := (valid_split a).1 hv
    revert y z
    cases a.form <;> simp only [Arr.Opens] <;> omega
  unfold target at h ⊢
  split at h
  · exact Late.quorumPol_honest _ _ (honest_in lt) W h
  · exact honest_in lt W h
include hv ho
/-- **Honestly generated ciphertexts, on the dealer**: under any guard no term is added if T has honest parties approve only
inputs in U p for the key p that it reads at the parties, and these are good. -/
theorem lat_within [CommRing K] [Mod K O] [Mod K S] (n : Nat)
    (L : Lat S O Ct M Pr Pb HX HY) (hL : L.Linear K) (who : Pb → Option (List (Fin a.N))) (mk : List (Fin a.N) → Pb)
    (E : Env a K (S × O) O) {uY : List HY} (hU : uY ≠ []) {u : List (S × O)} (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) {U : Pb → Ct × O × Pr → Prop} {α : Type} : let N := L.gev K
    let p := Dl.onDealer w E (N.src mk n) (Dl.stdBorn ..) (N.prg who 0) uY u (fun e => (hf e).elim) fun e => (hf e).elim
    (∀ k c, N.gen.Supp k → U (N.pub k) c → N.good k c) → ∀ T : Prog _ _ α, (∀ y, Std.Within (target a w) (U y) y T) →
    Close (err a E 0 + n * L.err) (T.out p.R.sys)
      (((Std.simStd (N.prg who 0) (target a w) mk some n N.sim).absorb (p.σ.absorb T)).out (N.alg.res (target a w) true uY).sys) :=
  fun h T hT => ((Dl.arrangement_dealt (Γ := (L.gev K).prg who 0) w E _ _ hv
    ⟨ho.symm, fun _ _ _ _ _ _ => rfl, fun s p m vs => all_std (L.lin K who hL s p m vs), rfl⟩
    hn hm hV _ (fun e => (hf e).elim) (fun e => (hf e).elim) α T).congr (fun _ => rfl) (out_absorb _ _ T)).trans
    ((L.gev K).within_ideal who 0 _ mk n L.err_nn (L.flood K) hU 0 (target_honest hv w) h _ fun _ _ => (hT _).absorb _)

/-- **Regev's encryption on the dealer, with numbers.** At the parameters of rows_numbers, with m η = 2^30, each scale with
2^31 < Δ ≤ q / t and any guard, 2^20 slots cost 2^(−50) beside the error of the configuration if T has honest parties
approve only encryptions under the key that it reads at the parties. -/
theorem regev_dealt {q k Δ l m η : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1) (hk : k = 2 ^ 10) (hm : m * η = 2 ^ 30) (hN : a.N < q)
    (ht : 2 ^ 15 * Δ ≤ q) (hΔ : 2 ^ 31 < Δ) (A : Fin m → Fin l → Fin q) {gen : Dist (Fin (l + m) → Fin q)}
    (hg : ∀ s, gen.Supp s → ∀ i : Fin m, ∃ z : Int, z.natAbs ≤ η ∧ s (i.natAdd l) = (z : Fin q))
    {guard : _ → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → HP HX HY Bool}
    (who : (Fin m → Fin q) ⊕ List (Fin a.N) → Option (List (Fin a.N))) {uY : List HY} (hU : uY ≠ []) :
    ∃ (E : Env a (Fin q) ((Fin (l + m) → Fin q) × (Fin k → Fin q)) (Fin k → Fin q)) (u : List _), E.Total ∧ Lists u ∧
      (∀ lam, E.eps lam = (1 / (2 ^ 127 - 1)) ^ lam) ∧
      let N := (rows q (2 ^ 15) Δ l m k (2 ^ 110) (m * η) (-2 ^ 109) gen (regevPub A _) guard).gev (Fin q)
      let p := Dl.onDealer w E (N.src .inr (2 ^ 20)) (Dl.stdBorn ..) (N.prg who fun _ => 0) uY u (fun e => (hf e).elim) fun e => (hf e).elim
      ∀ (α : Type) (T : Prog _ _ α), (∀ y, Std.Within (target a w) (RegevCt Δ A (2 ^ 15) y) y T) →
        Close (err a E 0 + 1 / 2 ^ 50) (T.out p.R.sys) (((Std.simStd (N.prg who fun _ => 0) (target a w) .inr some (2 ^ 20) N.sim).absorb
          (p.σ.absorb T)).out (N.alg.res (target a w) true uY).sys) := by
  haveI : Arith.FermatPrime q := by rw [hq]; exact Arith.prime_m127.fermatPrime (by decide)
  have hK : Lists (List.finRange q) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  obtain ⟨uS, hS⟩ := lists_fun hK.2 (l + m)
  obtain ⟨uO, hO⟩ := lists_fun hK.2 k
  obtain ⟨u, hu⟩ := lists_prod hS.2 hO.2
  obtain ⟨E, tot, -, -, -, eps, ind⟩ := env_exists (K := Arith.Zp q)
    (X := (Fin (l + m) → Arith.Zp q) × (Fin k → Arith.Zp q)) (O := Fin k → Arith.Zp q)
    a hK (Nat.lt_of_lt_of_eq hN List.length_finRange.symm) hu hO 0 0
  refine ⟨E, u, tot, hu, fun lam => (eps lam).trans (congrArg (· ^ lam) ?_), fun α T hT => ?_⟩
  · refine (congrArg (fun n : Nat => (n : Rat)⁻¹) (List.length_finRange.trans hq)).trans (by decide +kernel)
  · refine (lat_within hv ho hf w (2 ^ 20) _ (rows_linear (guard := guard)) who .inr E hU hu.1 hu.2 (fun lam _ _ => ind lam)
      (regevCt_good _ A ht (by rw [hm]; exact hΔ) hg) T hT).mono (Rat.add_le_add_left.2 ?_)
    simp only [Lat.err, rows, List.length_map, List.length_finRange, hm, hk]
    exact (by decide +kernel :
      ((2 ^ 20 : Nat) : Rat) * (((2 ^ 10 : Nat) : Rat) * (((2 ^ 30 : Nat) : Rat) / ((2 ^ 110 : Nat) : Rat))) ≤ 1 / 2 ^ 50)
omit hv ho
/-- **Keys for these statements**: s uniform and each error uniform on the residues of size at most η. -/
theorem regev_keys (q l m η : Nat) [NeZero q] : ∃ u : List (Fin (l + m) → Fin q), u.Nodup ∧ (Dist.unif u).mass = 1 ∧
    ∀ s, (Dist.unif u).Supp s ↔ ∀ i : Fin m, ∃ z : Int, z.natAbs ≤ η ∧ s (i.natAdd l) = (z : Fin q) := by
  classical
  obtain ⟨v, hv⟩ := lists_fun (u := List.finRange q) List.mem_finRange (l + m)
  let c (s : Fin (l + m) → Fin q) : Bool := decide (∀ i : Fin m, ∃ z : Int, z.natAbs ≤ η ∧ s (i.natAdd l) = (z : Fin q))
  refine ⟨v.filter c, hv.1.sublist List.filter_sublist, Dist.mass_unif (List.ne_nil_of_mem (a := fun _ => 0)
    (List.mem_filter.2 ⟨hv.2 _, decide_eq_true fun i => ⟨0, Nat.zero_le _, Ring.intCast_zero.symm⟩⟩)), fun s =>
    ⟨fun h => of_decide_eq_true (List.mem_filter.1 (supp_unif h)).2, fun h => ?_⟩⟩
  have x : s ∈ v.filter c := List.mem_filter.2 ⟨hv.2 _, decide_eq_true h⟩
  exact ⟨_, List.mem_map.2 ⟨s, x, rfl⟩, Rat.inv_pos.2 (Rat.natCast_pos.2 (List.length_pos_of_mem x))⟩

end Frm.Arr
