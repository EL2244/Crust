import Moulin.QRun
/-! Tests: the usual registers exist, and a classical adversary is a quantum adversary with the same budgets and the same chance. No
theorem uses them. -/
namespace Threshold.Moulin.Test
open Skel Skel.Q Skel.Dist
open E2E (Y)
variable {Q σ α β : Type}

def xorY (a b : Y) : Y := fun i => ⟨(a i).val ^^^ (b i).val, Nat.xor_lt_two_pow (n := 8) (a i).isLt (b i).isLt⟩
theorem xor_xor (a b : Y) : xorY (xorY a b) b = a := funext fun i => Fin.ext (by
  show ((a i).val ^^^ (b i).val) ^^^ (b i).val = (a i).val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
/-- A register I that names the points p i, an answer register, and a workspace W. A call maps (i, y, w) to (i, y xor h(p i), w). -/
noncomputable def usual {I W : Type} [MM.FinT I] [MM.FinT W] (p : I → XQ) (i₀ : I) (w₀ : W) : Reg XQ Y where
  B := I × Y × W
  uB := MM.univ (I × Y × W)
  nodup := MM.nodup_univ
  all := MM.mem_univ
  b0 := (i₀, fun _ => 0, w₀)
  y0 _ := 0
  pt b := p b.1
  act y b := (b.1, xorY b.2.1 y, b.2.2)
  act_act y b := by rw [xor_xor]
  pt_act _ _ := rfl

theorem plain_ofProg {X A : Type} {R : Reg X Y} (P : Prog Q A α) : Plain (QP.ofProg P : QP R Q A α) := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact ih
/-- Reading points whose values are not used changes nothing. -/
theorem skip_read (i j : DecidableEq Q) {uY : List Y} (hY : uY ≠ []) (y0 : Y) (l : List Q) (T : Prog Q Y α) (τ : Table Q Y)
    (g : α → Rat) : (((@readAll Q Y i y0 l).bind fun _ => T).run (@lazy Q Y j uY) τ).E (fun r => g r.1) =
      (T.run (@lazy Q Y j uY) τ).E fun r => g r.1 := by
  induction l generalizing τ with
  | nil => rfl
  | cons x l ih =>
    rw [@run_lazy_presample Q Y α j uY hY T τ x g]
    have e : ((@readAll Q Y i y0 (x :: l)).bind fun _ => T) = .ask x fun _ => (@readAll Q Y i y0 l).bind fun _ => T :=
      congrArg (Prog.ask x) (funext fun _ => prog_bind_assoc ..)
    rw [e]
    simp only [Prog.run, E_bind]
    exact E_congr _ fun r => ih r.2

/-- **The classical game embeds.** -/
theorem embed [i : DecidableEq XQ] (R : Reg XQ Y) (m : Machine XQ σ) (W : Num → Com) (v) (A : Adv XQ) :
    succ m W v ((QP.ofProg A : QAdv R).den asXof) = succ m W v A := by
  have hY : MM.univ Y ≠ [] := List.ne_nil_of_mem (MM.mem_univ fun _ => 0)
  unfold succ
  rw [den_via]
  simp only [QP.born_ofProg]
  exact skip_read i _ hY R.y0 R.pts _ [] ind
theorem embed_budget {X A : Type} (R : Reg X Y) {c : Q → Nat} (cq : Nat) {P : Prog Q A α} {n : Nat} (h : Prog.Budget c P n) :
    (QP.ofProg P : QP R Q A α).Budget c cq n := QP.Budget.ofProg h
/-- The statement for quantum adversaries bounds each classical adversary. -/
theorem classical_case {code red} (h : SecureQ code red) (R : Reg XQ Y) (W : Num → Com) (A : Adv XQ) (q n k r g : Nat) (γ : Rat)
    (hW : ∀ d, (W d).Fit) (hγ : Spread γ) (hq : q ≤ 2 ^ 252) (hn : n ≤ 2 ^ 59) (h0 : Prog.Budget Cmd.isXof A q)
    (h1 : Prog.Budget Cmd.isCall A n) (h2 : Prog.Budget Cmd.isMake A k) (h3 : Prog.Budget Cmd.isKeyRun A r)
    (h4 : Prog.Budget Cmd.isKeygen A g) : let B := red R W (.ofProg A) n k r g
    Large fun z => Large fun z' => succ (codeMachine code) W Fips.verify A ≤ 21 / 20 * (21 / 20 * g * (141 / 100 * B.adv z z' + 1 / 2 ^ 258) +
      advKem k r B.kem + deltaQ γ q (q + 2 ^ 32 * (n + 1)) n (k * r) g) :=
  embed R (codeMachine code) W Fips.verify A ▸ (h R W (.ofProg A) q n k r g γ hW hγ hq hn (plain_ofProg A) (embed_budget R 1 h0)
    (embed_budget R 0 h1) (embed_budget R 0 h2) (embed_budget R 0 h3) (embed_budget R 0 h4)).1
end Threshold.Moulin.Test
