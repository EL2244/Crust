import Model.PF.KoOf
namespace E2E.PF
open E2E.P44
open Lean.Grind MM Fields Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] List.finRange List.range

def carry (f : Nat) (res : Nat → Int) (us : Nat → Nat → Nat) (n : Nat) : Int :=
  let σ := Sig.sumTo f fun i => Sig.cmod (us i n) 16476570255361
  (σ + Sig.cmod (res n - σ) 16476570255361 - res n) / 16476570255361

theorem polysQ_add (a b : Nat → Int) (i : Nat) : polysQ (fun n => a n + b n) i = polysQ a i + polysQ b i := by
  apply Sig.NP.ext_coeff; intro j hj
  show _ = (polysQ a i).coeff j + (polysQ b i).coeff j
  simp only [polysQ, Sig.Assemble.ofInts, Sig.NP.coeff_ofCoeffs _ hj]
  exact Ring.intCast_add _ _
theorem polysQ_congr {a b : Nat → Int} (h : ∀ n, n < 3840 → a n = b n) {i : Nat} (hi : i < 15) : polysQ a i = polysQ b i := by
  apply Sig.NP.ext_coeff; intro j hj
  simp only [polysQ, Sig.Assemble.ofInts, Sig.NP.coeff_ofCoeffs _ hj]
  rw [h _ (by omega)]
theorem abar_add (A : Mat) (a b : Nat → Int) (i : Nat) :
    abar A (polysQ fun n => a n + b n) i = abar A (polysQ a) i + abar A (polysQ b) i := by
  unfold abar Sig.Assemble.matVec
  rw [polysQ_add, Sig.sumTo_congr (g := fun l => A i l * polysQ a l + A i l * polysQ b l) fun l _ => by rw [polysQ_add]; grind,
    Sig.sumTo_add]
  grind
theorem wOfA_add (A : Mat) (a b : Nat → Int) (n : Fin 2048) : wOfA A (fun m => a m + b m) n = wOfA A a n + wOfA A b n := by
  unfold wOfA; rw [abar_add]; rfl
theorem wOfA_congr (A : Mat) {a b : Nat → Int} (h : ∀ n, n < 3840 → a n = b n) : wOfA A a = wOfA A b := by
  funext n
  have := n.isLt
  unfold wOfA abar Sig.Assemble.matVec
  rw [polysQ_congr h (i := 7 + n / 256) (by omega),
    Sig.sumTo_congr (g := fun l => A (n / 256) l * polysQ b l) fun l hl => by rw [polysQ_congr h (by omega)]]

theorem flat_shift (c : Wv) (g : Wv → Rat) :
    (draws (unifNat 8380417) 0 2048).E (fun w => g fun n => (nat (w n.val) : Fq) + c n) = flatW.E g := by
  rw [draws_fin (unifNat 8380417) 0 2048 fun e => g fun n => (nat (e n) : Fq) + c n,
    ← prodF_map (fun _ => unifNat 8380417) (fun (j : Fin 2048) (x : Nat) => (nat x : Fq) + c j) (fun _ => 0),
    prodF_congr (k' := fun _ => unifT Fq) _ (fun j _ G => by
      rw [E_map]
      exact (unifNat_Zp q fun a => G (a + c j)).trans (unifT_shift q (c j) G)),
    prodF_base _ _ (fun _ => 0)]
  exact E_congr _ fun e => by simp only [List.mem_finRange, if_true]

end E2E.PF
