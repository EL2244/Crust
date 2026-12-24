import Frm.ArrRowsLat
import Frm.ArrWorld
import Frm.EvKey
import Frm.InvPrime
namespace Frm.Arr
open Skel Comp Lean.Grind Frm.Ev
variable {K M Pr Pb HX HY : Type} {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (w : World a)
  (who : Pb → Option (List (Fin a.N))) (mk : List (Fin a.N) → Pb) {uY : List HY} (hU : uY ≠ [])
include hv ho hU

/-- **LWE decryption on the dealer, with numbers.** At the parameters of rows_numbers each valid one-time configuration without
conditional release has a setting and a list of all records, and 2^20 slots cost 2^(−50) beside the error of the configuration,
which is 0 or q' / q^λ for q' deliveries under MACs. A guard that is not sound adds its term. -/
theorem rows_dealt {q k : Nat} [NeZero q] (hq : q = 2 ^ 127 - 1) (hk : k = 2 ^ 10) (hN : a.N < q) {l e : Nat}
    {gen : Dist (Fin (l + e) → Fin q)} {pub : (Fin (l + e) → Fin q) → Pb}
    {guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → HP HX HY Bool} :
    ∃ (E : Env a (Fin q) ((Fin (l + e) → Fin q) × (Fin k → Fin q)) (Fin k → Fin q)) (u : List _), E.Total ∧ Lists u ∧ (∀ lam, E.eps lam = (1 / (2 ^ 127 - 1)) ^ lam) ∧
      let N := (rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).gev (Fin q)
      let p := Dl.onDealer w E (N.src mk (2 ^ 20)) (Dl.stdBorn ..) (N.prg who fun _ => 0) uY u (fun e => (hf e).elim) fun e => (hf e).elim
      (N.Sound → Realizes (err a E 0 + 1 / 2 ^ 50) p.R 
        (p.σ.comp (Std.simStd (N.prg who fun _ => 0) (target a w) mk some (2 ^ 20) N.sim)) (N.alg.res (target a w) true uY)) ∧
      ∀ (α : Type) (T : Prog _ _ α), let T' := (Std.simStd (N.prg who fun _ => 0) (target a w) mk some (2 ^ 20) N.sim).absorb (p.σ.absorb T)
        Close (err a E 0 + 1 / 2 ^ 50 + Std.unsound N.alg uY (Std.Passes N.good) (Std.toAsk T')) (T.out p.R.sys)
          (T'.out (N.alg.res (target a w) true uY).sys) := by
  haveI : Arith.FermatPrime q := by rw [hq]; exact Arith.prime_m127.fermatPrime (by decide)
  have hK : Lists (List.finRange q) := ⟨List.nodup_finRange _, List.mem_finRange⟩
  obtain ⟨uS, hS⟩ := lists_fun hK.2 (l + e)
  obtain ⟨uO, hO⟩ := lists_fun hK.2 k
  obtain ⟨u, hu⟩ := lists_prod hS.2 hO.2
  obtain ⟨E, tot, -, -, -, eps, ind⟩ := env_exists (K := Arith.Zp q)
    (X := (Fin (l + e) → Arith.Zp q) × (Fin k → Arith.Zp q)) (O := Fin k → Arith.Zp q)
    a hK (Nat.lt_of_lt_of_eq hN List.length_finRange.symm) hu hO 0 0
  have num : ((2 ^ 20 : Nat) : Rat) * (((2 ^ 10 : Nat) : Rat) * (((2 ^ 30 : Nat) : Rat) / ((2 ^ 110 : Nat) : Rat))) = 1 / 2 ^ 50 := by
    decide +kernel
  have len : (rows q (2 ^ 15) (2 ^ 112 - 1) l e k (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).bs.length = 2 ^ 10 := by
    simp only [rows, List.length_map, List.length_finRange, hk]
  refine ⟨E, u, tot, hu, fun lam => (eps lam).trans (congrArg (· ^ lam) ?_), fun hs => ?_, fun α T => ?_⟩
  · refine (congrArg (fun n : Nat => (n : Rat)⁻¹) (List.length_finRange.trans hq)).trans (by decide +kernel)
  · have := (lat_pick hv ho hf w (2 ^ 20) _ rows_linear hs who mk E hU).2 (Dl.stdBorn ..) u hu.1 hu.2 fun lam _ _ => ind lam
    rw [len] at this
    exact num ▸ this
  · have := lat_guarded hv ho hf w (2 ^ 20) _ (rows_linear (guard := guard) (pub := pub) (gen := gen)) who mk E hU hu.1 hu.2 (fun lam _ _ => ind lam) T
    rw [Lat.err, len] at this
    exact num ▸ this

/-- **Module LWE on the dealer**: over a finite ring the records are finite in number, and a sound guard gives the error of the
configuration plus n d b / B. The setting E is a hypothesis. -/
theorem ring_dealt [CommRing K] {uK : List K} (hK : Lists uK) (n : Nat) {x : K} {d l e B b : Nat} {lo gen} {pub : _ → Pb}
    {enc : M → K} {dec} {guard : Pb → _ × _ × Pr → HP HX HY Bool} (E : Env a K ((Fin (l + e) → K) × K) K)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) :
    let N := (ring x d l e B b lo gen pub enc dec guard).gev K
    ∃ u, Lists u ∧
      let p := Dl.onDealer w E (N.src mk n) (Dl.stdBorn ..) (N.prg who 0) uY u (fun e => (hf e).elim) fun e => (hf e).elim
      N.Sound → Realizes (err a E 0 + n * (d * (b / B))) p.R (p.σ.comp (Std.simStd (N.prg who 0) (target a w) mk some n N.sim))
        (N.alg.res (target a w) true uY) := by
  obtain ⟨uS, hS⟩ := lists_fun hK.2 (l + e)
  obtain ⟨u, hu⟩ := lists_prod hS.2 hK.2
  refine ⟨u, hu, fun hs => ?_⟩
  have := (lat_pick hv ho hf w n _ ring_linear hs who mk E hU).2 (Dl.stdBorn ..) u hu.1 hu.2 hV
  rwa [show (ring x d l e B b lo gen pub enc dec guard).bs.length = d by simp only [ring, List.length_map, List.length_finRange]] at this

end Frm.Arr
