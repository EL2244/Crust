import HashSignerSecurity.Blake3Game
import HashSignerSecurity.DerivationLayerHop
/-! Seeds that are derived from a device's master by two more random functions (two layers of derivation, applied to the forgery game). -/
open Classical Finset BigOperators
namespace QuantumVerifier
open TowerField Leaf CompiledCircuits HashSigs HashSigs.OracleWorlds HashSigs.QuantumForgery HashSigs.SeedDerive
open WordSigSet (Sig)
variable (c : Cf) (S : WordSigSet.Set)
/-- the forgery game on the scheme's functions, key by key -/
@[reducible] noncomputable def base (Q : ℕ) : Game where
  F := (Dg × Xb → Out) × (Dg × Pt → Out)
  Sd := Dg
  X := Option Dg
  Y := Dg × Pt ⊕ Dg × Xb
  A := A1
  O := Dg × Sig K
  nO := ⟨(Z, ⟨Z, Z, [], []⟩)⟩
  use f s x := W1.ans c S (fun _ : Unit => s, f) (x.elim (.pub ()) (.sign ()))
  ev f y := .out (y.elim f.2 f.1)
  win f s o Xs := verify c S (W1.H (fun _ : Unit => s, f)) (W1.ak c S (fun _ : Unit => s, f) ()) o.1 o.2 ∧ some o.1 ∉ Xs
  lim Xs := Set.ncard {m | some m ∈ Xs} ≤ Q
  lim0 := by simp
variable {U : Type}
def gB : Qy U (Option Dg) (Dg × Pt ⊕ Dg × Xb) → Q1 U
  | .use u none => .pub u | .use u (some m) => .sign u m | .corrupt u => .corrupt u | .ev (.inl x) => .evH x | .ev (.inr x) => .evB x
def fB : Qy U (Option Dg) (Dg × Pt ⊕ Dg × Xb) → A1 → A1 ⊕ Dg
  | .corrupt _, .seed s => .inr s | _, a => .inl a
theorem base_sec (ctx) [Fintype U] (hU : crd U ≤ 2 ^ 30) : (base c (WordSigSet.Set.of c ctx WordSigSet.std) (2 ^ 64)).Sec (fun (_ : U) s => s) (10053 / 10000 / 2 ^ 76) (1011 / 1000 / 2 ^ 152) (1 / 2 ^ 140) := by
  intro R p ψ q e hR hψ hq hc
  have ev : ∀ y : Qy U _ _, (gB y).isEval = true ↔ y.isEv := by rintro (⟨u, _ | y⟩ | u | x | z) <;> simp [gB, Q1.isEval, Qy.isEv]
  have := eufW_std (c := c) (G := R.map gB fB) (fun x => (ev _).2 (hR x)) hψ (·.1) (nq_map _ _ _ [] _ hq) (nc_map _ _ _ _ _ _ (by simpa only [ev] using hc)) ctx univ (by exact_mod_cast hU) (hU.trans (by norm_num))
  refine le_trans (Real.sqrt_le_sqrt ?_) (this.trans (add_le_add (le_of_eq (by ring)) (Real.sqrt_le_sqrt (by nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hU 2]))))
  rw [← Fintype.expect_bijective Prod.swap Prod.swap_bijective _ _ (fun _ => rfl)]
  refine ex_le' fun w => ?_
  rw [show (base c _ _).ans w.swap.1 (fun u => w.swap.2 u) = fun y => fB y (W1.ans c _ w (gB y)) from funext fun y => by rcases y with ⟨u, _ | y⟩ | u | x | z <;> rfl, prob_map gB fB _ _ p [] [] ψ rfl]
  refine prob_mono ?_ _ _ _
  rintro ⟨x, η⟩ θ ⟨⟨⟨a, b⟩, d, f, -⟩, h⟩
  have h : ∀ y, asked θ (gB y) → asked η y := fun y k => by
    obtain ⟨v, k', n⟩ := (asked_of h _).1 k
    rcases v with ⟨_, _ | _⟩ | _ | _ | _ <;> rcases y with ⟨_, _ | _⟩ | _ | _ | _ <;> cases n <;> exact k'
  exact ⟨a, mt (h (.corrupt _)) d, mt (h (.use _ (some _))) b, (Set.ncard_le_ncard fun m => h (.use _ (some m))).trans ((f _).trans (by simp))⟩
/-- D devices whose masters are guessed with chance μ, r accounts a device under labels chosen at any time, sk = h(master, label), seed = h'(sk); siblings public -/
theorem euf_seeds (ctx) (r : ℕ) {D C S0 Lab A B : Type} [Fintype D] [Fintype C] [Nonempty C] [Fintype S0] [Nonempty S0] [Fintype Lab] [Nonempty Lab] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [Nonempty (D × Fin r)] (hU : crd (D × Fin r) ≤ 2 ^ 30) (law : D → C → S0) (μ : ℝ) (h0 : 0 ≤ μ) (hμ : ∀ d x, pr (fun y => law d y = x) ≤ μ) : let a := crd (D × Fin r) * (1 / crd Dg)
    (((base c (WordSigSet.Set.of c ctx WordSigSet.std) (2 ^ 64)).derive Dg Unit B 1).derive S0 Lab A r).Sec law (√(crd D * μ) + (√a + 10053 / 10000 / 2 ^ 76)) (crd D * μ + (a + 1011 / 1000 / 2 ^ 152))
      (1 / 2 ^ 140 + crd (D × Fin r) ^ 2 * (1 / crd Dg) + crd D ^ 2 * μ) :=
  SeedDerive.layer _ law μ h0 hμ (by positivity) (by positivity) (by positivity) (SeedDerive.layer _ (fun _ s => s) _ (by positivity) (fun _ x => (pr_eq x).le) (by positivity) (by positivity)
    (by positivity) (base_sec c ctx (by simpa [crd] using hU)))
end QuantumVerifier
#print axioms QuantumVerifier.euf_seeds
