import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.SolverLift
import Graupel.Proof.Top.NumThrough
import Graupel.Proof.TwoRowsLimbs
import Graupel.Proof.TwoUpHeldCount
import Graupel.Proof.TwoWholeCountDown
open Common.Hop Graupel.Proof Graupel.Reductions
/-! # Graupel: the calls of the hash by the key-only forger -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Common.Threshold
open Common (Layer Sends onBelow onSide)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Whole (Pays byMark Tallied)

section
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o : Q → Bool} {o' : Q' → Bool}
  {c : ℕ → ℕ} {A : I → Prog Q R α}
theorem calls_fewer {β : Type} {d d' : Q' → Bool} (l : ∀ x, d' x → d x) {p : Prog Q' R' β} {n : ℕ} (h : Law.Calls d p n) :
    Law.Calls d' p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    obtain ⟨h1, h2⟩ := h
    have e : (d' x).toNat ≤ (d x).toNat := by
      have := l x; revert this; cases d' x <;> cases d x <;> simp
    exact ⟨by omega, fun r => Law.calls_mono (ih r (h2 r)) (by omega)⟩
/-- If a call of weight k and at most one call below fits the profile, each call of the attacker makes at most one call
below, and the calls of the layer's own that d marks add n. -/
theorem calls_layer {d : Q' → Bool} {k q n : ℕ} (h : L.Profile o o' c) (hk : c k < 2 * k) (u : L.Own o (onBelow d) A n)
    (a : ∀ i, Law.Calls o (A i) q) (i : I') : Law.Calls d (L.run A i) (q + n) := by
  have all (p : Prog Q R α) : ∀ (s : L.σ) q n, Law.Calls o p q → L.Mine o (onBelow d) p s n →
      Law.Calls (onBelow d) ((p.serve L.host s).bind fun r => L.last r.1 r.2) (q + n) := by
    induction p with
    | ret b => exact fun _ q n _ u => Law.calls_mono u (Nat.le_add_left ..)
    | draw p f ih => exact fun s q n c u b hb => ih b s q n (c b hb) (u b hb)
    | ask x f ih =>
      intro s q n c u
      unfold Layer.Mine at u
      rw [show (Prog.ask x f : Prog Q R α).serve L.host s = (L.host x s).bind fun r => (f r.1).serve L.host r.2 from rfl,
        Law.bind_assoc, Law.calls_bind]
      split_ifs at u with hx
      · obtain ⟨g, e, w⟩ := h x s hx
        obtain ⟨c1, c2⟩ := c
        simp only [hx, Bool.toNat_true] at c1 c2
        rw [e, Law.spends_map]
        have one : Law.Calls (onBelow d) g 1 :=
          calls_fewer (fun y hy => by rcases y with y | y <;> simp_all [onBelow]) (Solver.weigh_below (b := 1) (w k) (by omega))
        exact Law.spends_of_calls one (by omega) fun r m l => Law.calls_mono (ih r s (q - 1) n (c2 r) (u r)) (by omega)
      · have c' : ∀ r, Law.Calls o (f r) q := by
          obtain ⟨-, c2⟩ := c; simpa [hx] using c2
        exact Pass.spends_up u (Nat.le_add_left ..) fun r m m' e l => Law.calls_mono (ih r.1 r.2 q m (c' r.1) e) (by omega)
  rw [Layer.run, aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down L.ν (Law.calls_iff.1 (Law.calls_bind.2 (Pass.spends_up (u i) (Nat.le_add_left ..)
    fun y m m' e l => Law.calls_mono (all _ _ _ _ (a y.1) e) (by omega)))) _
end

variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The layers from the real game to the game with one ideal party, as one layer. -/
def toCentral := ((((toWide F T N C).comp (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output)).comp
  (toHanded (rosters E T N C) (links F T N C) caps Sign.Output)).comp (toHeld (rosters E T N C) _)).comp
  (toSign (rosters E T N C) caps 0 _)
theorem central_eq (A : Adversary F T N) : central F T N C A = (toCentral F T N C).run A := by
  refine ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ ((composes ..).trans (congrArg _ (composes ..))))))).symm
theorem layered : Layered :=
  layered_of fun _ _ T => ⟨fun _ _ look => Up.Held.counts_held T look, fun C H α => Up.Held.counts_sign T C H α⟩
/-- Each step of the adversary costs at most 5,684,568 calls below and of the layers' own oracles. -/
theorem pays_central : Pays (toCentral F T N C) (byMark Sign.Call.isOra 1 1) 1
    (fun x => if x.isOracle then max 2 1 else 16 * 2 + 112 * 50752 + 312 * 1)
    (134 + (265 + (396 + (50752 + (3 * 2 + 50752))))) (0 + 50752 + 396 + 265 + 134) := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  have w := pays_toWide (F := F) (T := T) (N := N) (C := C) (d := 2) (g := 50752) (e := 1)
  rw [show rateBelow (E := E) (T := T) (N := N) (C := C) 2 50752 = byMark Wide.Call.isOra 2 50752 from rfl] at w
  exact (((w.comp (a.pays (d := 2) (d' := 2) (g := 396) (k := 50752) le_rfl le_rfl (by norm_num))).comp
    (b.pays (d := 1) (d' := 2) (g := 265) (k := 396) le_rfl le_rfl (by norm_num))).comp
    (e.pays (d := 1) (d' := 1) (g := 134) (k := 265) le_rfl le_rfl (by norm_num))).comp
    (f.pays (d := 1) (d' := 1) (g := 1) (k := 134) le_rfl le_rfl (by norm_num))
theorem profile_central : (toCentral F T N C).Profile Move.isOracle Sign.Call.isOra fun k => max (max k 2) 1 := by
  obtain ⟨a, b, e, f⟩ := layered caps engine (setup E T N C) (rosters E T N C) (links F T N C) 0 Sign.Output Sign.Output
    fun a _ _ => a
  exact Pass.profile_comp (Pass.profile_comp (Pass.profile_comp (Pass.profile_comp profile_toWide a.1) b.1) e.1) f.1
theorem forger_shaped : Sign.Shaped (toForger caps engine) Sign.Call.isOra (fun _ => true) (·.2.2) (max · 1)
    (Sign.Small caps) 18 :=
  let ⟨⟨ans, r⟩, steps⟩ := (Sign.profiles caps engine).2.2.2.2.2.2.2
  ⟨⟨ans, r.host, r.weigh⟩, fun _ _ _ => Sign.start_small .., steps.host, fun _ _ _ => trivial⟩
end Graupel
