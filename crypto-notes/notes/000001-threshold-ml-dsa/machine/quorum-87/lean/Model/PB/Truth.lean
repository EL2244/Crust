import Model.PB.TrKeep
namespace E2E.PB
open Lean.Grind MM Fields Classical Skel
attribute [local instance] Semiring.natCast Ring.intCast

theorem inv_init (E : Env) (cap : Caps) (k : FKey) (j : Nat) : Inv E cap k j ([], {}) := Tr.init E cap k j
theorem inv_keeps (E : Env) (cap : Caps) (k : FKey) (j : Nat) : Keeps (guarded E cap (core2 E k j)) (Inv E cap k j) :=
  Tr.keeps E cap k j
theorem val_fail (E : Env) (cap : Caps) (k : FKey) (j : Nat) (hs : Short k.s) (hp : k.pass = false) {α : Type} (T : Prog VQ VA α) (τ : Tb) :
    val (guarded E cap (core2 E k j)) (won j) T ([], {}) τ = 0 :=
  val_zero _ _ _ (inv_keeps E cap k j) (fun s _ hI => by
    unfold won
    rw [decide_eq_false fun w => by rw [Tr.won_pass (h := s.1) (g := s.2) hI hs w] at hp; cases hp]; rfl) T _ τ (inv_init E cap k j)

section
variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} (hI : Inv E cap k j (h, g))
include hI
def WasLegal (E : Env) (cap : Caps) (h : VH) (n : Nat) (i : Id) (w : What) : Prop :=
  Legal E h cap (.form n i w) ∨ ∃ v, h.Formed n i w v
theorem truth_run {n i w} (hn : n ∈ g.s.lin) (hw : WasLegal E cap h n i w) : ∃ R ω t x, g.s.runs[n]? = some (R, ω, t, some x) ∧
    R.Ok ∧ match w with | .seed | .tz .. | .tee _ => R.kind = .keygen | _ => R.kind = .batch :=
  let ⟨R, ω, t, x, _, _, r, hR, _, _, _, c⟩ := Tr.run' hI hw;
  ⟨R, ω, t, x, r, hR, by have := Tr.kind_of_legal c; cases w <;> exact this⟩
theorem truth_tz {n i ρ d} (hn : n ∈ g.s.lin) (hw : WasLegal E cap h n i (.tz ρ d)) :
    ρ = k.rho ∧ ∀ n' ∈ g.s.lin, ∀ i' ρ' d' v, h.Formed n' i' (.tz ρ' d') v → d' = d := Tr.tz' hI hn hw
/-- A batch in the line of the target that has joined a stored share knows the key. -/
theorem truth_keyAt {n m k' d} (hn : n ∈ g.s.lin) (p : h.Parent n m k' d) : KeyAt E k h g k' := Tr.key_at hI hn p
theorem truth_tee {n i V} (hn : n ∈ g.s.lin) (hw : Legal E h cap (.form n i (.tee V))) :
    TieOk (.tie V) ∧ ∀ n' ∈ g.s.lin, ∀ i' V' v, h.Formed n' i' (.tee V') v → V' = V := Tr.tee' hI hn hw
variable {n : Nat} {R : Par} {x : Fix} (hB : IsBat g n R x)
include hB
theorem truth_load {i ρ K} (hw : WasLegal E cap h n i (.load ρ K)) : ρ = k.rho ∧ K = R.K := Tr.load' hI hB hw
theorem truth_psi {i I M} (hw : WasLegal E cap h n i (.psi I M)) :
    Shape I ∧ phNo I < R.nph x.cs ∧ Fresh (h.Formed n) I M := Tr.psi' hI hB hw
local notation "VV" => viewsOf E (G2.s g) R (Fix.cs x) n
theorem truth_v {i st I L} (hw : WasLegal E cap h n i (.v st I L)) :
    st = (tab 3840 fun m => ((g.d n).sh m : FP)) ∧ ∃ i' M v tr μ k', ∃ (o : List (Sig.NP Int × Sig.NP Int)) (τ0 : Tb), KeyAt E k h g k' ∧
      h.Formed n i' (.psi I M) v ∧ (∀ b y, look τ0 b = some y → (.hash b, .y y) ∈ h) ∧
      look τ0 k'.pk = some tr ∧ look τ0 (bytesOf tr ++ M) = some μ ∧
      SeedT E τ0 (E.xa k.rho) μ (psiOf (g.bat R n) I) (wTrue E k g R x.cs n I) (o.map some) ∧ L = (VV).rows I (flatP o) := Tr.v' hI hB hw
/-- If all entries v of the phase are on the challenges cs, the values read are the true ones. -/
theorem truth_row {i G I L} (hw : WasLegal E cap h n i (.row G I L)) : G = R.partySlot i ∧ Tested (h.Formed n) I ∧
    ∀ cs, (∀ j st L' v, h.Formed n j (.v st I L') v → L' = (VV).rows I cs) → L = (VV).opens k (g.bat R n) I cs := Tr.row' hI hB hw
theorem truth_chk {i G I l ys} (hw : WasLegal E cap h n i (.chk G I l ys)) :
    G = R.partySlot i ∧ l < (nonces I).length ∧ Tested (h.Formed n) I := Tr.chk' hI hB hw
theorem truth_key {i I l y} (hw : WasLegal E cap h n i (.key I l y)) :
    l < 2 * (nonces I).length ∧ Tested (h.Formed n) I := Tr.key' hI hB hw
/-- A form after load comes from an honest holder, when all honest holders have passed. -/
theorem truth_ready {i w} (hw : WasLegal E cap h n i w) (nl : w.lin = false) : i ∈ R.hon R.S ∧ AllPassed h R n := Tr.ready' hI hB hw nl
/-- The views pass the tests of the functionality and give the true outputs and keys. -/
theorem truth_vis (hp : AllPassed h R n) : (VV).Ok (g.bat R n) ∧
    ∀ i ∈ R.hon R.S, g.tout k n i = (VV).out k (g.bat R n) i ∧ g.tkey k n i = (VV).key k i := Tr.vis' hI hB hp
end

end E2E.PB
