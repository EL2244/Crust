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
theorem truth_key {n m k' d} (hn : n ∈ g.s.lin) (p : h.Parent n m k' d) : KeyAt E k h g k' := Tr.key_at hI hn p
theorem truth_tee {n i V} (hn : n ∈ g.s.lin) (hw : Legal E h cap (.form n i (.tee V))) :
    TieOk (.tie V) ∧ ∀ n' ∈ g.s.lin, ∀ i' V' v, h.Formed n' i' (.tee V') v → V' = V := Tr.tee' hI hn hw
variable {n : Nat} {R : Par} {x : Fix} (hB : IsBat g n R x)
include hB
theorem truth_load {i ρ K} (hw : WasLegal E cap h n i (.load ρ K)) : ρ = k.rho ∧ K = R.K := Tr.load' hI hB hw
theorem truth_psi {i I M} (hw : WasLegal E cap h n i (.psi I M)) :
    Shape I ∧ phNo I < R.nph x.cs ∧ (∀ a ∈ nonces I, a < R.K) ∧
      (∀ i' I' M' v, h.Formed n i' (.psi I' M') v → (I' = I ∧ M' = M) ∨ ∀ c ∈ I, c ∉ I') ∧
      ∀ c ∈ I.dropLast, 32 ≤ c → ∃ i' I' l y, h.Formed n i' (.key I' l y) ⟨[1], []⟩ ∧ c ∈ back I' l := Tr.psi' hI hB hw
theorem truth_v {i st I L} (hw : WasLegal E cap h n i (.v st I L)) :
    st = (tab 2048 fun m => ((g.d n).sh m : FP)) ∧ ∃ i' M v tr μ k', ∃ (o : List (Sig.NP Int × Sig.NP Int)) (τ0 : Tb), KeyAt E k h g k' ∧
      h.Formed n i' (.psi I M) v ∧ (∀ b y, look τ0 b = some y → (.hash b, .y y) ∈ h) ∧
      look τ0 k'.pk = some tr ∧ look τ0 (bytesOf tr ++ M) = some μ ∧
      SeedT E τ0 (E.xa k.rho) μ (psiOf (g.bat R n) I) (wTrue E k g R x.cs n I) (o.map some) ∧
      L = rowsOf R x.cs I (flatP o) := Tr.v' hI hB hw
theorem truth_gate {i I lam pos m L} (hw : WasLegal E cap h n i (.gate I lam pos m L)) :
    lam = lag ptP R.S i 0 ∧ pos = R.S.idxOf i ∧ m = R.S.length ∧ ∃ st L₀ e, h.All R n (.v st I L₀) e ∧
      ∀ o, L₀ = rowsOf R x.cs I o → o.length = 2 * (nonces I).length → L = opened E k (g.bat R n) (rowsOf R x.cs I o) :=
  Tr.gate' hI hB hw
/-- The visible shares of all honest signers lie on sharings of the visible secrets, below the private values; these are known
parts plus the streams between honest signers. -/
theorem truth_vis (hp : ∀ i ∈ R.hon R.S, ∃ cs, h.Passed n i cs) :
    (∃ fam, FitS R.f (R.hon R.S) fam (visB R.K (g.s.yk n) (g.d n).sh) ∧
      ∀ i ∈ R.hon R.S, ∀ m, m < pv → (g.s.v.out n i).p m = (fam i).p m) ∧
    ∀ i ∈ R.hon R.S, (∀ m, m < pv → (g.tout k n i).p m = (g.s.v.out n i).p m + (g.hid k n).p m * ell ptP R.cOld (ptP i)) ∧
      (∀ m, (g.tout k n i).q m = (g.s.v.out n i).q m + (g.hid k n).q m * ell ptQ R.cOld (ptQ i)) ∧
      (∀ m, (g.tkey k n i).q m = (g.s.v.key n i).sec.q m + (hk k).q m * ell ptQ R.cOld (ptQ i)) ∧
      ∀ m, m < 262144 → (g.tout k n i).p (pv + m) = (g.s.v.out n i).p (pv + m) +
        if m % 8192 < 7680 then padAt (g.bat R n).st .late (R.hon R.S) i m else keyAmong (g.bat R n).st (R.hon R.S) i m :=
  Tr.vis' hI hB hp
end

end E2E.PB
