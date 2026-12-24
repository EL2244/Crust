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
theorem polysQ_congr {a b : Nat → Int} (h : ∀ n, n < 2816 → a n = b n) {i : Nat} (hi : i < 11) : polysQ a i = polysQ b i := by
  apply Sig.NP.ext_coeff; intro j hj
  simp only [polysQ, Sig.Assemble.ofInts, Sig.NP.coeff_ofCoeffs _ hj]
  rw [h _ (by omega)]
theorem abar_add (A : Mat) (a b : Nat → Int) (i : Nat) :
    abar A (polysQ fun n => a n + b n) i = abar A (polysQ a) i + abar A (polysQ b) i := by
  unfold abar Sig.Assemble.matVec
  rw [polysQ_add, Sig.sumTo_congr (g := fun l => A i l * polysQ a l + A i l * polysQ b l) fun l _ => by rw [polysQ_add]; grind,
    Sig.sumTo_add]
  grind
theorem wOfA_add (A : Mat) (a b : Nat → Int) (n : Fin 1536) : wOfA A (fun m => a m + b m) n = wOfA A a n + wOfA A b n := by
  unfold wOfA; rw [abar_add]; rfl
theorem wOfA_congr (A : Mat) {a b : Nat → Int} (h : ∀ n, n < 2816 → a n = b n) : wOfA A a = wOfA A b := by
  funext n
  have := n.isLt
  unfold wOfA abar Sig.Assemble.matVec
  rw [polysQ_congr h (i := 5 + n / 256) (by omega),
    Sig.sumTo_congr (g := fun l => A (n / 256) l * polysQ b l) fun l hl => by rw [polysQ_congr h (by omega)]]

theorem wOfA_lifted (A : Mat) (f : Nat) (X e : Nat → Int) (us : Nat → Nat → Nat) :
    wOfA A (lifted f X (e, us)) = fun n : Fin 1536 => (((liftView A X e).2 n.val : Int) : Fq) + wOfA A (carry f (liftView A X e).1 us) n := by
  funext n
  have hn := n.isLt
  rw [wOfA_congr A (b := fun m => Sig.Lift.Round (lam m) (X m) (e m) + carry f (liftView A X e).1 us m)
    (fun m hm => by simp only [lifted, carry, liftView, hm, if_true]), wOfA_add]
  refine congrArg (· + wOfA A (carry f (liftView A X e).1 us) n) ?_
  simp only [liftView, hn, if_true, Sig.Assemble.coef, wOfA]
  exact (Sig.ZP.intCast_val _).symm

theorem flat_shift (c : Wv) (g : Wv → Rat) :
    (draws (unifNat 8380417) 0 1536).E (fun w => g fun n => (nat (w n.val) : Fq) + c n) = flatW.E g := by
  rw [draws_fin (unifNat 8380417) 0 1536 fun e => g fun n => (nat (e n) : Fq) + c n,
    ← prodF_map (fun _ => unifNat 8380417) (fun (j : Fin 1536) (x : Nat) => (nat x : Fq) + c j) (fun _ => 0),
    prodF_congr (k' := fun _ => unifT Fq) _ (fun j _ G => by
      rw [E_map]
      exact (unifNat_Zp q fun a => G (a + c j)).trans (unifT_shift q (c j) G)),
    prodF_base _ _ (fun _ => 0)]
  exact E_congr _ fun e => by simp only [List.mem_finRange, if_true]

theorem w_dom {A : Mat} {F : Rat} {f : Nat} (X : Nat → Int) (h : Dom F ((eLaw f).map (liftView A X)) flatView) :
    Dom F ((dtLaw f).map fun d => wOfA A (lifted f X d)) flatW := by
  intro g hg
  have a := h (fun p => (usLaw f).E fun us => g fun n => ((p.2 n : Int) : Fq) + wOfA A (carry f p.1 us) n)
    fun _ => E_nonneg _ fun _ => hg _
  have b : flatView.E (fun p => (usLaw f).E fun us => g fun n => ((p.2 n : Int) : Fq) + wOfA A (carry f p.1 us) n)
      = flatW.E g := by
    simp only [flatView, E_bind, E_map]
    refine Eq.trans (E_congr _ fun r => ?_) (E_one (draws_mass unifP_mass 0 2816) _)
    rw [E_comm]
    refine Eq.trans (E_congr _ fun us => ?_) (E_one (usLaw_mass f) _)
    refine Eq.trans (E_congr _ fun w => ?_)
      (flat_shift (wOfA A (carry f (fun n => if n < 2816 then Sig.cmod (r n) 16476570255361 else 0) us)) g)
    refine congrArg g (funext fun n => ?_)
    rw [if_pos n.isLt, Ring.intCast_natCast]; rfl
  rw [b] at a
  refine Rat.le_trans (le_of_eq' ?_) a
  simp only [dtLaw, usLaw, E_bind, E_map, wOfA_lifted]

end E2E.PF
