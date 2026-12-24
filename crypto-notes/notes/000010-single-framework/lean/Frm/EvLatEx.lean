import Frm.LssInst
import Frm.EvLatInst
namespace Frm.Ev
open Skel Skel.Dist Comp Frm.Std Lean.Grind
open Frm.Key (sub)
attribute [local instance] Ring.intCast
variable {Pt Pb Pr HX HY : Type}

section regev
variable {K ι : Type} [CommRing K]
theorem small_units {k b : Nat} {l : List (Fin k)} {e : Fin k → K} (h0 : ∀ i, i ∉ l → e i = 0)
    (h : ∀ i, ∃ z : Int, z.natAbs ≤ b ∧ e i = z) : Small K b (l.map unit) e := by
  induction l generalizing e with
  | nil => exact funext fun i => h0 i nofun
  | cons j l ih =>
    obtain ⟨z, hz, ez⟩ := h j
    refine ⟨z, fun i => if i = j then 0 else e i, hz, ih (fun i hi => ?_) fun i => ?_, funext fun i => ?_⟩
    · split
      · rfl
      · next c => exact h0 i fun m => (List.mem_cons.1 m).elim c hi
    · split
      · exact ⟨0, Nat.zero_le _, Ring.intCast_zero.symm⟩
      · exact h i
    · show e i = (z : K) * (if i = j then 1 else 0) + (if i = j then 0 else e i)
      split
      · next c => rw [c, ez]; grind
      · grind
theorem ksum_small {η : Nat} (T : List ι) {e : ι → K} (h : ∀ i, ∃ z : Int, z.natAbs ≤ η ∧ e i = z) :
    ∃ z : Int, z.natAbs ≤ T.length * η ∧ Lss.ksum T e = z := by
  induction T with
  | nil => exact ⟨0, Nat.zero_le _, Ring.intCast_zero.symm⟩
  | cons i T ih =>
    obtain ⟨z, hz, ez⟩ := ih
    obtain ⟨u, hu, eu⟩ := h i
    refine ⟨u + z, by rw [List.length_cons, Nat.add_mul]; omega, ?_⟩
    show e i + Lss.ksum T e = _
    rw [ez, eu, Ring.intCast_add]
theorem ksum_add' (T : List ι) (f g : ι → K) : Lss.ksum T (fun i => f i + g i) = Lss.ksum T f + Lss.ksum T g := by
  induction T with
  | nil => show (0 : K) = 0 + 0; grind
  | cons i T ih => show f i + g i + Lss.ksum T _ = f i + Lss.ksum T f + (g i + Lss.ksum T g); rw [ih]; grind
theorem inner_ksum {l w : Nat} (T : List ι) (A : ι → Fin l → K) (s : Fin (l + w) → K) :
    inner (fun j => Lss.ksum T (A · j)) s = Lss.ksum T fun i => inner (A i) s := by
  induction T with
  | nil =>
    show Lss.ksum _ (fun j : Fin l => 0 * s (j.castAdd w)) = 0
    induction List.finRange l with
    | nil => rfl
    | cons j u ih => show 0 * s (j.castAdd w) + Lss.ksum u _ = 0; rw [ih]; grind
  | cons i T ih =>
    show _ = inner (A i) s + Lss.ksum T _
    rw [← ih]
    exact (Lss.ksum_congr fun j _ => show (A i j + Lss.ksum T (A · j)) * s (j.castAdd w) = _ by grind).trans (ksum_add' _ _ _)

theorem ar_regev (a e y : K) : a + e + y - a = y + e := by grind
theorem rows_good {q t Δ l w k B b : Nat} [NeZero q] [NeZero t] {lo gen} {pub : _ → Pb} {guard : Pb → _ × _ × Pr → HP HX HY Bool}
    (hq : t * Δ ≤ q) (hr : 2 * b < Δ) {s o c}
    (h : ∀ r, ∃ (μ : Fin t) (z : Int), z.natAbs ≤ b ∧ c.2.1 r - inner (c.1 r) s = scale q Δ μ + z) :
    ((rows q t Δ l w k B b lo gen pub guard).gev (Fin q)).good (s, o) c := by
  have e : ∀ r, sub (Fin q) c.2.1 (fun i => inner (c.1 i) s) r = c.2.1 r - inner (c.1 r) s := fun r => by
    show c.2.1 r + -1 * inner (c.1 r) s = _; grind
  refine ⟨fun r => c.2.1 r - inner (c.1 r) s - scale q Δ (round t Δ (c.2.1 r - inner (c.1 r) s)),
    small_units (fun i h => absurd (List.mem_finRange i) h) fun r => ?_, funext fun r => (e r).trans ?_⟩
  · obtain ⟨μ, z, hz, ez⟩ := h r
    exact ⟨z, hz, by rw [ez, round_scale hq hr _ hz]; clear e; grind⟩
  · refine Eq.trans ?_ (congrArg (fun x => scale q Δ (round t Δ x) + _) (e r).symm)
    clear e; grind

variable {q t : Nat} [NeZero q] [NeZero t] (Δ l k m B η : Nat) (lo : Int) (A : Fin m → Fin l → Fin q) (gen : Dist (Fin (l + m) → Fin q))
/-- Regev's encryption, k ciphertexts at a time. The key holds s in its first l places and the errors of the m samples of the
public key after them. The guard checks the coins: for each ciphertext at most m samples and the plaintext. -/
def regev (Pt HX HY : Type) := rows (Pb := (Fin m → Fin q) ⊕ List Pt) (Pr := Fin k → List (Fin m) × Fin t) (HX := HX) (HY := HY)
  q t Δ l m k B (m * η) lo gen (fun s => .inl fun i => inner (A i) s + s (i.natAdd l)) fun p c => .ret (match p with
    | .inl y => decide (∀ r, (c.2.2 r).1.length ≤ m ∧ (∀ j, c.1 r j = Lss.ksum (c.2.2 r).1 (A · j)) ∧
        c.2.1 r = Lss.ksum (c.2.2 r).1 y + scale q Δ (c.2.2 r).2)
    | .inr _ => false)
/-- **The premise is met**: with errors of size at most η in the public key and 2 m η < Δ ≤ q / t, this guard is sound. -/
theorem regev_sound (hq : t * Δ ≤ q) (hr : 2 * (m * η) < Δ)
    (hg : ∀ s, gen.Supp s → ∀ i : Fin m, ∃ z : Int, z.natAbs ≤ η ∧ s (i.natAdd l) = z) :
    ((regev (t := t) Δ l k m B η lo A gen Pt HX HY).gev (Fin q)).Sound := fun s c hs v => by
  obtain ⟨s', hs', e0⟩ := supp_map hs
  obtain ⟨s, o⟩ := s
  obtain rfl : s = s' := congrArg Prod.fst e0
  have v : ∀ r, (c.2.2 r).1.length ≤ m ∧ (∀ j, c.1 r j = Lss.ksum (c.2.2 r).1 (A · j)) ∧
      c.2.1 r = Lss.ksum (c.2.2 r).1 (fun i => inner (A i) s + s (i.natAdd l)) + scale q Δ (c.2.2 r).2 := _root_.of_decide_eq_true v
  refine rows_good hq hr fun r => ?_
  obtain ⟨z, a, b⟩ := ksum_small (c.2.2 r).1 (hg s hs')
  refine ⟨(c.2.2 r).2, z, Nat.le_trans a (Nat.mul_le_mul_right _ (v r).1), ?_⟩
  rw [funext (v r).2.1, inner_ksum, (v r).2.2, ksum_add', ← b]; exact ar_regev _ _ _
end regev

instance : NeZero (2 ^ 127 - 1) := ⟨by decide⟩
instance : NeZero (2 ^ 15) := ⟨by decide⟩
/-- **Numbers.** q = 2^127 − 1, 15 bits in each of 2^10 coordinates, errors up to 2^30 and noise on 2^110 integers: 2^20
slots cost 2^(−50) under a sound guard, and the opened value decodes. -/
theorem rows_numbers {l w gen} {pub : _ → Pb} {guard : Pb → _ × _ × Pr → HP HX HY Bool} (who : Pb → Option (List Pt)) (P : Pol Pt)
    (mk : List Pt → Pb) {uY : List HY} (hY : uY ≠ []) (o0 x0) :
    let N := (rows (2 ^ 127 - 1) (2 ^ 15) (2 ^ 112 - 1) l w (2 ^ 10) (2 ^ 110) (2 ^ 30) (-2 ^ 109) gen pub guard).gev (Fin (2 ^ 127 - 1))
    (N.Sound → Realizes (1 / 2 ^ 50) (ideal (N.prg who o0) P x0 uY (N.src mk (2 ^ 20)))
      (simStd (N.prg who o0) P mk some (2 ^ 20) N.sim) (N.alg.res P true uY)) ∧
    ∀ s c x, N.good s c → N.noise.Supp x → (fun i => round (2 ^ 15) (2 ^ 112 - 1) (c.2.1 i + N.opn c s x i)) = N.val c s :=
  ⟨fun hs => (rows_realizes who P mk (2 ^ 20) hY o0 x0 hs).mono (by decide +kernel),
   fun _ _ _ => rows_decodes (R := 2 ^ 109) (by decide) (by decide) (by decide) (by decide)⟩

end Frm.Ev
