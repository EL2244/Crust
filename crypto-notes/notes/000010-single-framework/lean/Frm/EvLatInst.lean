import Frm.EvLat
import Frm.SelDef
namespace Frm.Ev
open Skel Comp Classical Frm.Std Lean.Grind
open Frm.Mod (smul)
attribute [local instance] Ring.intCast
variable {S O Ct M Pr Pb Pt HX HY ι : Type}

section coords
variable {K K₀ : Type} [CommRing K] [CommRing K₀] [Mod K O]
/-- co i reads the coefficient of β i. -/
structure Coords (K : Type) [CommRing K] [Mod K O] (β : ι → O) (co : ι → O → K₀) : Prop where
  add : ∀ i x y, co i (x + y) = co i x + co i y
  unit : ∀ i j (z : Int), co i (smul (z : K) (β j)) = if i = j then (z : K₀) else 0
theorem Coords.small {β : ι → O} {co : ι → O → K₀} (h : Coords K β co) {r : Nat} {l : List ι} (hl : l.Nodup) {w : O}
    (hw : Small K r (l.map β) w) (i : ι) : (i ∉ l → co i w = 0) ∧ ∃ z : Int, z.natAbs ≤ r ∧ co i w = z := by
  induction l generalizing w with
  | nil =>
    cases hw
    have := h.add i 0 0
    rw [Mod.zero_add (K := K)] at this
    have e : co i 0 = 0 := by grind
    exact ⟨fun _ => e, 0, Nat.zero_le _, e.trans Ring.intCast_zero.symm⟩
  | cons j l ih =>
    obtain ⟨z, w', hz, hw', rfl⟩ := hw
    obtain ⟨a, u, hu, b⟩ := ih (List.nodup_cons.1 hl).2 hw'
    rw [h.add, h.unit]
    split
    · next e => subst e; exact ⟨fun c => absurd List.mem_cons_self c, z, hz, by rw [a (List.nodup_cons.1 hl).1]; grind⟩
    · exact ⟨fun c => by rw [a fun m => c (List.mem_cons_of_mem _ m)]; grind, u, hu, by rw [b]; grind⟩
end coords

section round
variable {q t : Nat} [NeZero q] [NeZero t]
/-- μ ↦ Δ μ modulo q, and rounding to the nearest multiple of Δ. -/
def scale (q Δ : Nat) [NeZero q] (μ : Fin t) : Fin q := ((Δ * μ.val : Nat) : Int)
def round (t Δ : Nat) [NeZero t] (x : Fin q) : Fin t := Fin.ofNat t ((x + ((Δ / 2 : Nat) : Int)).val / Δ)
theorem val_cast {n : Nat} (h : n < q) : (((n : Nat) : Int) : Fin q).val = n := by
  show (Fin.intCast (n : Int) : Fin q).val = n
  unfold Fin.intCast; rw [if_pos (Int.natCast_nonneg n)]; exact Nat.mod_eq_of_lt h
theorem round_scale {Δ r : Nat} (hq : t * Δ ≤ q) (hr : 2 * r < Δ) (μ : Fin t) {z : Int} (hz : z.natAbs ≤ r) :
    round t Δ (scale q Δ μ + (z : Fin q)) = μ := by
  obtain ⟨d, hd, e⟩ : ∃ d : Nat, d < Δ ∧ z + (Δ / 2 : Nat) = d := ⟨(z + (Δ / 2 : Nat)).toNat, by omega, by omega⟩
  have m : Δ * μ.val + d < q := by
    have := Nat.mul_le_mul_left Δ (show μ.val + 1 ≤ t from μ.isLt)
    rw [Nat.mul_add, Nat.mul_comm Δ t] at this; omega
  unfold round scale
  rw [← Ring.intCast_add, ← Ring.intCast_add, Int.add_assoc, e, ← Int.natCast_add, val_cast m,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd]
  exact Fin.ext (Nat.mod_eq_of_lt μ.isLt)
/-- **Rounding in each coordinate** removes errors below Δ / 2. -/
theorem Lat.rounds {K : Type} [CommRing K] [Mod K O] (L : Lat S O Ct (ι → Fin t) Pr Pb HX HY) {β : ι → O} {co : ι → O → Fin q}
    (h : Coords K β co) {l : List ι} (hl : l.Nodup) (hb : L.bs = l.map β) {Δ r : Nat} (hq : t * Δ ≤ q) (hr : 2 * r < Δ)
    (he : ∀ μ i, co i (L.enc μ) = scale q Δ (μ i)) (hd : ∀ x i, L.dec x i = round t Δ (co i x)) : L.Decodes K r :=
  fun μ w hw => funext fun i => by
    obtain ⟨z, hz, e⟩ := (h.small hl (hb ▸ hw) i).2
    rw [hd, h.add, he, e, round_scale hq hr _ hz]
end round

section inst
variable {K : Type} [CommRing K]
def unit {k : Nat} (i : Fin k) : Fin k → K := fun j => if j = i then 1 else 0
theorem unit_coords {k : Nat} : Coords K (unit (K := K) (k := k)) fun i x => x i where
  add _ _ _ := rfl
  unit i j z := by show (z : K) * (if i = j then 1 else 0) = _; split <;> grind
/-- The inner product of a with the first l places of s. -/
def inner {l w : Nat} (a : Fin l → K) (s : Fin (l + w) → K) : K := Lss.ksum (List.finRange l) fun i => a i * s (i.castAdd w)
/-- k ciphertexts of LWE under one key of length l, or any matrix A of k rows, with rounding in each coordinate. The key record
has w more places, for the errors of the public key. -/
def rows (q t Δ l w k B b : Nat) [NeZero q] [NeZero t] (lo : Int) (gen : Dist (Fin (l + w) → Fin q)) (pub : (Fin (l + w) → Fin q) → Pb)
    (guard : Pb → (Fin k → Fin l → Fin q) × (Fin k → Fin q) × Pr → HP HX HY Bool) :
    Lat (Fin (l + w) → Fin q) (Fin k → Fin q) (Fin k → Fin l → Fin q) (Fin k → Fin t) Pr Pb HX HY where
  bs := (List.finRange k).map unit
  app A s i := inner (A i) s
  enc μ i := scale q Δ (μ i)
  dec x i := round t Δ (x i)
  lo := lo; B := B; b := b; gen := gen; pub := pub; guard := guard
/-- Module LWE of rank l over a ring K, with errors on the powers 1, x, …, x^(N−1), as in K = ℤ_q[x]/(x^N + 1), and w more places
in the key record. -/
def ring (x : K) (N l w B b : Nat) (lo : Int) (gen : Dist (Fin (l + w) → K)) (pub : (Fin (l + w) → K) → Pb) (enc : M → K) (dec : K → M)
    (guard : Pb → (Fin l → K) × K × Pr → HP HX HY Bool) :
    Lat (Fin (l + w) → K) K (Fin l → K) M Pr Pb HX HY where
  bs := (List.finRange N).map fun i => x ^ i.val
  app := inner
  lo := lo; B := B; b := b; gen := gen; pub := pub; enc := enc; dec := dec; guard := guard

variable (who : Pb → Option (List Pt)) (P : Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY}
section
variable {q t Δ l w k B b : Nat} [NeZero q] [NeZero t] {lo : Int} {gen} {pub : (Fin (l + w) → Fin q) → Pb}
  {guard : Pb → _ × _ × Pr → HP HX HY Bool}
/-- **Several coordinates**: the error is n k b / B. -/
theorem rows_realizes (hY : uY ≠ []) (o0 x0) : let N := (rows q t Δ l w k B b lo gen pub guard).gev (Fin q)
    N.Sound → Realizes (n * (k * (b / B))) (ideal (N.prg who o0) P x0 uY (N.src mk n)) (simStd (N.prg who o0) P mk some n N.sim)
      (N.alg.res P true uY) := fun hs => by
  have := (rows q t Δ l w k B b lo gen pub guard).realizes (Fin q) who P mk n hs hY o0 x0
  simp only [rows, List.length_map, List.length_finRange] at this
  exact this
/-- **The bound on B**: with noise in [−R, R] and 2 (b + R) < Δ ≤ q / t, the opened value decodes to the plaintext. -/
theorem rows_decodes {R : Nat} (h1 : -R ≤ lo) (h2 : lo + B ≤ R + 1) (hq : t * Δ ≤ q) (hr : 2 * (b + R) < Δ) {s c x} :
    let N := (rows q t Δ l w k B b lo gen pub guard).gev (Fin q)
    N.good s c → N.noise.Supp x → (fun i => round t Δ (c.2.1 i + N.opn c s x i)) = N.val c s :=
  Lat.decodes _ _ h1 h2 (Lat.rounds _ unit_coords (List.nodup_finRange k) rfl hq hr (fun _ _ => rfl) fun _ _ => rfl)
end
section
variable {x : K} {N l w B b : Nat} {lo : Int} {gen} {pub : (Fin (l + w) → K) → Pb} {enc : M → K} {dec}
  {guard : Pb → _ × _ × Pr → HP HX HY Bool}
/-- **Ring and module ciphertexts**: the error is n N b / B. -/
theorem ring_realizes (hY : uY ≠ []) (o0 x0) : let G := (ring x N l w B b lo gen pub enc dec guard).gev K
    G.Sound → Realizes (n * (N * (b / B))) (ideal (G.prg who o0) P x0 uY (G.src mk n)) (simStd (G.prg who o0) P mk some n G.sim)
      (G.alg.res P true uY) := fun hs => by
  have := (ring x N l w B b lo gen pub enc dec guard).realizes K who P mk n hs hY o0 x0
  simp only [ring, List.length_map, List.length_finRange] at this
  exact this
end
end inst

end Frm.Ev
