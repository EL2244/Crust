import Frm.EvGuard
import Frm.KeyMod
namespace Frm.Ev
open Skel Skel.Dist Comp Frm.Std Lean.Grind
open Frm.Mod (smul)
open Frm.Key (sub)
attribute [local instance] Ring.intCast
variable {S O Ct M Pr Pb Pt HX HY : Type} (K : Type) [CommRing K] [Mod K O]

/-- Σ uᵢ βᵢ over the list of coordinates β, with independent uᵢ uniform on the B integers from lo on. -/
def spread (lo : Int) (B : Nat) : List O → Dist O
  | [] => .pure 0
  | β :: l => (ival lo B).bind fun u => (spread lo B l).map fun x => smul (u : K) β + x
/-- e = Σ zᵢ βᵢ with integers |zᵢ| ≤ b. -/
def Small (b : Nat) : List O → O → Prop
  | [], e => e = 0
  | β :: l, e => ∃ (z : Int) (e' : O), z.natAbs ≤ b ∧ Small b l e' ∧ e = smul (z : K) β + e'

variable {K}
theorem div_nn (b B : Nat) : (0 : Rat) ≤ b / B := div_nonneg' Rat.natCast_nonneg Rat.natCast_nonneg
theorem mix (z u : Int) (β e x : O) : smul (z : K) β + e + (smul (u : K) β + x) = smul ((z + u : Int) : K) β + (e + x) := by
  rw [Ring.intCast_add, Mod.add_smul, Lss.add4 (K := K)]
/-- **Flooding in several coordinates**: the errors add. -/
theorem flood_spread (lo : Int) (B b : Nat) {l : List O} {e : O} (h : Small K b l e) :
    Close (l.length * (b / B)) ((spread K lo B l).map (e + ·)) (spread K lo B l) := by
  induction l generalizing e with
  | nil => intro g _; cases h; simp [spread, Mod.zero_add (K := K), Rat.le_refl]
  | cons β l ih =>
    obtain ⟨z, e', hz, he, rfl⟩ := h
    intro g hg
    have a := flood_ival lo z B b hz (fun w => (spread K lo B l).E fun x => g (smul (w : K) β + x)) fun w =>
      ⟨E_nonneg _ fun _ => (hg _).1, E_test_le_one _ fun _ => hg _⟩
    have c := E_le_add (ival lo B) (f := fun u => (spread K lo B l).E fun x => g (smul ((z + u : Int) : K) β + (e' + x)))
      (g := fun u => (spread K lo B l).E fun x => g (smul ((z + u : Int) : K) β + x))
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := l.length)) (div_nn b B)) fun u _ => by
        have := ih he (fun x => g (smul ((z + u : Int) : K) β + x)) fun _ => hg _
        rwa [E_map] at this
    simp only [spread, E_map, E_bind, mix, List.length_cons, Rat.natCast_add, ival] at a c ⊢
    simp only [show ∀ u : Nat, z + (lo + (u : Int)) = lo + z + u from fun u => by omega] at c ⊢
    grind
theorem small_add {a b : Nat} {l : List O} {x y : O} (hx : Small K a l x) (hy : Small K b l y) : Small K (a + b) l (x + y) := by
  induction l generalizing x y with
  | nil => cases hx; cases hy; exact Mod.zero_add (K := K) _
  | cons β l ih =>
    obtain ⟨z, x', a1, a2, rfl⟩ := hx
    obtain ⟨u, y', b1, b2, rfl⟩ := hy
    exact ⟨z + u, x' + y', by omega, ih a2 b2, mix z u β x' y'⟩
theorem ival_supp {lo u : Int} {B : Nat} (h : (ival lo B).Supp u) : lo ≤ u ∧ u < lo + B := by
  obtain ⟨v, ⟨w, hw, -⟩, rfl⟩ := supp_map h
  obtain ⟨y, hy, e⟩ := List.mem_map.1 hw
  cases e; have := List.mem_range.1 hy; omega
theorem spread_small {lo : Int} {B R : Nat} (h1 : -R ≤ lo) (h2 : lo + B ≤ R + 1) {l : List O} {x : O}
    (h : (spread K lo B l).Supp x) : Small K R l x := by
  induction l generalizing x with
  | nil => exact supp_pure h
  | cons β l ih =>
    obtain ⟨u, hu, h⟩ := supp_bind h
    obtain ⟨y, hy, rfl⟩ := supp_map h
    exact ⟨u, y, by have := ival_supp hu; omega, ih hy, rfl⟩
theorem spread_mass (lo : Int) {B : Nat} (h : 0 < B) (l : List O) : (spread K lo B l).mass = 1 := by
  induction l with
  | nil => exact mass_pure _
  | cons β l ih => exact mass_bind_supp (ival_mass lo h) fun _ _ => (Unif.map_mass _ _).trans ih

/-- Lattice decryption. A ciphertext (a, c, proof) has c − app a s = enc μ + e. The error e and the flooding noise are integer
combinations of the coordinates bs, with coefficients of size at most b and uniform on B integers from lo on. -/
structure Lat (S O Ct M Pr Pb HX HY : Type) where
  bs : List O
  lo : Int
  B : Nat
  b : Nat
  gen : Dist S
  pub : S → Pb
  app : Ct → S → O
  enc : M → O
  dec : O → M
  guard : Pb → Ct × O × Pr → HP HX HY Bool
variable (L : Lat S O Ct M Pr Pb HX HY) (K) [Mod K S]
/-- Record 0 holds (s, 0), a noise record holds (0, ν), and the opened value is ν − app a s. -/
def Lat.gev : Gev (S × O) Pb (Ct × O × Pr) O M HX HY where
  gen := L.gen.map (·, 0)
  noise := (spread K L.lo L.B L.bs).map (0, ·)
  pub k := L.pub k.1
  guard := L.guard
  good k c := ∃ e, Small K L.b L.bs e ∧ sub K c.2.1 (L.app c.1 k.1) = L.enc (L.dec (sub K c.2.1 (L.app c.1 k.1))) + e
  opn c k x := sub K x.2 (L.app c.1 k.1)
  val c k := L.dec (sub K c.2.1 (L.app c.1 k.1))
  fake c μ := (spread K L.lo L.B L.bs).map (sub K (L.enc μ) c.2.1 + ·)
/-- The error for one slot: b / B for each coordinate. -/
def Lat.err : Rat := L.bs.length * (L.b / L.B)
theorem Lat.err_nn : 0 ≤ L.err := Rat.mul_nonneg Rat.natCast_nonneg (div_nn _ _)

variable {K}
omit [Mod K S] in
theorem plus_open (c a ν : O) : c + sub K ν a = sub K c a + ν := by
  unfold sub; rw [Mod.add_comm (K := K) ν, Mod.add_assoc (K := K)]
omit [Mod K S] in
theorem open_eq {c a y e : O} (h : sub K c a = y + e) (ν : O) : sub K ν a = sub K y c + (e + ν) := Key.add_cancel K (c := c) (by
  rw [Mod.add_comm (K := K), plus_open, h, Mod.add_assoc (K := K), Mod.add_assoc (K := K) (sub K y c),
    Mod.add_comm (K := K) _ c, ← Mod.add_assoc (K := K) (sub K y c), Key.sub_add])
variable (K)
theorem Lat.flood : (L.gev K).Flood L.err := fun k c _ ⟨e, he, h⟩ g hg => by
  have := flood_spread L.lo L.B L.b he (fun x => g (sub K (L.enc ((L.gev K).val c k)) c.2.1 + x)) fun _ => hg _
  simp only [Lat.gev, E_map] at this ⊢
  exact Rat.le_trans (le_of_eq' (E_congr _ fun ν => congrArg g (open_eq h ν))) this

/-- dec removes every error with coefficients of size at most r. -/
def Lat.Decodes (r : Nat) : Prop := ∀ μ w, Small K r L.bs w → L.dec (L.enc μ + w) = μ
/-- **Correctness.** If the noise lies in [−R, R] and dec removes errors up to b + R, then c plus the opened value decodes to
the exact output. -/
theorem Lat.decodes {R : Nat} (h1 : -R ≤ L.lo) (h2 : L.lo + L.B ≤ R + 1) (h : L.Decodes K (L.b + R)) {k c x}
    (g : (L.gev K).good k c) (hx : (L.gev K).noise.Supp x) : L.dec (c.2.1 + (L.gev K).opn c k x) = (L.gev K).val c k := by
  obtain ⟨e, he, g⟩ := g
  obtain ⟨ν, hν, rfl⟩ := supp_map hx
  show L.dec (c.2.1 + sub K ν _) = _
  rw [plus_open, g, Mod.add_assoc (K := K)]
  exact h _ _ (small_add he (spread_small h1 h2 hν))

def Lat.Linear : Prop := ∀ a s t (r : K), L.app a (s + smul r t) = L.app a s + smul r (L.app a t)
variable (who : Pb → Option (List Pt)) (P : Pol Pt) (mk : List Pt → Pb) (n : Nat) {uY : List HY}
/-- The request is linear in key and noise. -/
theorem Lat.lin (h : L.Linear K) (a p m vs) :
    All (fun o => ∀ φ, o = some φ → Lin K [0, a + 1] φ) (((L.gev K).prg who 0).next a p m vs) :=
  all_imp (fun o z φ e => by
    rw [z φ e]
    refine ⟨fun u v r => ?_, fun u v e => by show sub K _ _ = sub K _ _; rw [e 0 (by simp), e (a + 1) (by simp)]⟩
    show sub K ((u (a + 1)).2 + smul r (v (a + 1)).2) (L.app m.1 ((u 0).1 + smul r (v 0).1)) = sub K _ _ + smul r (sub K _ _)
    unfold sub
    rw [h, Mod.smul_add, Mod.smul_add, ← Mod.mul_smul, ← Mod.mul_smul, show (-1 : K) * r = r * -1 by grind, Lss.add4 (K := K)]) ((L.gev K).maps who 0 a p m vs)
/-- **Lattice decryption with a sound guard**: error b / B for each coordinate and slot. -/
theorem Lat.realizes (hs : (L.gev K).Sound) (hY : uY ≠ []) (o0 x0) : let N := L.gev K
    Realizes (n * (L.bs.length * (L.b / L.B))) (ideal (N.prg who o0) P x0 uY (N.src mk n))
      (simStd (N.prg who o0) P mk some n N.sim) (N.alg.res P true uY) :=
  (L.gev K).realizes who o0 P mk n L.err_nn (L.flood K) hs x0 hY

end Frm.Ev
