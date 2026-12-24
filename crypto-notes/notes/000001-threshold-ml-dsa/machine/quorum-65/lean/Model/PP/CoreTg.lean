import Model.PP.Lay
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)

section
variable (R : Par) (c0 : List Common)
noncomputable def cmbS (v : Nat → FP) : EP :=
  Packed.comb (fun _ => eltAt XP v (nS R.task)) (nS R.task) (upE v) (R.lay c0).γ 0
noncomputable def cmbW (v : Nat → FP) : EP :=
  Packed.comb (fun _ => eltAt XP v (nW R.task)) (nW R.task) (upE v) (R.lay c0).γ 0
noncomputable def cmbQ (v : Nat → Fq) : EQ :=
  Packed.comb (fun _ => eltAt XQ v (2816 * R.task.Kc)) (2816 * R.task.Kc) (fun n _ => XQ.emb (v n)) (R.pCoinQ c0) 0
noncomputable def xyS (a : Nat → Nat → FP) (b : Nat → FP) (g : Nat) : EP × EP :=
  let L := R.lay c0
  (L.P.lx L.Φ (thru R a) (upE b) L.ς L.γ L.γ1 L.γ2 (L.P.sl g), L.P.ly L.Φ (thru R a) (upE b) L.ς L.γ L.γ1 L.γ2 (L.P.sl g))
noncomputable def xyW (a : Nat → Nat → FP) (b : Nat → FP) : EP × EP :=
  let L := R.lay c0
  (L.P.lx' L.Φ (thru R a) (upE b) L.γ L.γ1 L.γ2 0, L.P.ly' L.Φ (thru R a) (upE b) L.γ L.γ1 L.γ2 0)
noncomputable def sum1 (a : Nat → Nat → FP) (b : Nat → FP) (j : Nat) : EP :=
  let L := R.lay c0
  (L.P.h1 j).fn (upE b) 0 - L.P.Hv1 L.Φ (thru R a) (upE b) L.ς L.γ (L.Φ.e1 j)
noncomputable def sum2 (a : Nat → Nat → FP) (b : Nat → FP) (j : Nat) : EP :=
  let L := R.lay c0
  (L.P.h2 j).fn (upE b) 0 - L.P.Hv2 L.Φ (thru R a) (upE b) L.ς L.γ L.γ1 (L.Φ.e2 j)

structure Tg (a : Nat → Nat → FP) (b : Nat → FP) (c : Nat → Fq) (a' : Nat → Nat → FP) (b' : Nat → FP) (c' : Nat → Fq) : Prop where
  rel : TrueOn R c0 a' b'
  ret : SameRet R a a' b b'
  zS : ∀ n g, ¬ RetS R n → ¬ (n < nS R.task + 12 ∧ g < R.kap) → a' n g = 0
  zW : ∀ n, ¬ n < nW R.task + 12 → b' n = 0
  zQ : ∀ n, ¬ n < R.task.n2 → c' n = 0
  xy : ∀ g, g < R.kap → xyS R c0 a' b' g = xyS R c0 a b g
  cS : ∀ g, g < R.kap → cmbS R c0 (a' · g) = cmbS R c0 (a · g)
  xy' : xyW R c0 a' b' = xyW R c0 a b
  cW : cmbW R c0 b' = cmbW R c0 b
  coin : ∀ n, oE R.task ≤ n → n < oE R.task + 48 → b' n = b n
  f1 : ∀ j, 1 ≤ j → j < 2 * R.task.M1 - 1 → sum1 R c0 a' b' j = sum1 R c0 a b j
  f2 : ∀ j, j ≠ 1 → j < 2 * R.task.M2 + 1 → sum2 R c0 a' b' j = sum2 R c0 a b j
  cq : cmbQ R c0 c' = cmbQ R c0 c
  coinq : ∀ x, x < 32 → c' (2816 * R.task.Kc + 32 + x) = c (2816 * R.task.Kc + 32 + x)
def CoinsOk : Prop := (R.lay c0).ς ≠ 0 ∧ ∀ j, 1 ≤ j → j ≤ (R.lay c0).Φ.M2 → (R.lay c0).γ2 ≠ (R.lay c0).Φ.e2 j
end

structure FillSpec (R : Par) (c0 : List Common) where
  fillS : (Nat → Nat → FP) → (Nat → FP) → (Nat → Nat → FP) → (Nat → FP) → Nat → Nat → FP
  fillW : (Nat → Nat → FP) → (Nat → FP) → (Nat → Nat → FP) → (Nat → FP) → Nat → FP
  fillQ : (Nat → Fq) → (Nat → Fq) → Nat → Fq
  fillS_low : ∀ a b a0 b0 n h, LowS R n → h < R.kap → fillS a b a0 b0 n h = a0 n h
  fillW_low : ∀ a b a0 b0 n, LowW R n → fillW a b a0 b0 n = b0 n
  fillQ_low : ∀ c c1 n, LowQ R n → fillQ c c1 n = c1 n
  fill_target : ∀ a b c a0 b0 c1, TrueOn R c0 a b → TrueOn R c0 a0 b0 → SameRet R a a0 b b0 →
    Tg R c0 a b c (fillS a b a0 b0) (fillW a b a0 b0) (fillQ c c1)
  unique : ∀ a₁ b₁ c₁ a₂ b₂ c₂ a' b' c', Tg R c0 a₁ b₁ c₁ a' b' c' → Tg R c0 a₂ b₂ c₂ a' b' c' →
    (∀ n, LowS R n → a₁ n = a₂ n) → (∀ n, LowW R n → b₁ n = b₂ n) → (∀ n, LowQ R n → c₁ n = c₂ n) →
    (∀ n g, n < nS R.task + 12 → g < R.kap → a₁ n g = a₂ n g) ∧ (∀ n, n < nW R.task + 12 → b₁ n = b₂ n) ∧
      ∀ n, n < R.task.n2 → c₁ n = c₂ n

structure OpenSpec (R : Par) : Prop where
  congr : ∀ n j v v', j < R.task.cnt n → (∀ m, m < nS R.task → v m = v' m) → R.opening n j v = R.opening n j v'
  poly : ∀ n j d (A : Nat → FP → FP), j < R.task.cnt n → (∀ m, m < nS R.task → IsPoly (d + 1) (A m)) →
    IsPoly (d + d + 1) fun x => R.opening n j (A · x)
  take : ∀ (v : View) i (tr : List Reply) r j, 1 ≤ r → j < R.task.cnt (r + 2) →
    R.opening (r + 2) j (R.onS v i (tr.take r)) = R.opening (r + 2) j (R.onS v i tr)
  tgt : ∀ c0 a b a' b' (Δ : A R.task → Nat → FP → FP), TrueOn R c0 a b → TrueOn R c0 a' b' → SameRet R a a' b b' →
    (∀ (x : Fin (a0 R.task)) y g, y < R.task.wd → g < R.kap → R.task.wd * x + y < Lay.base R.task →
      Δ (.inl x) y (slP g) = a' (R.task.wd * x + y) g - a (R.task.wd * x + y) g) →
    (∀ (x : Fin (a1 R.task)) y, y < R.task.wd → R.task.wd * x + y < baseW R.task →
      Δ (.inr x) y 0 = b' (R.task.wd * x + y) - b (R.task.wd * x + y)) →
    ∀ n j g, j < R.task.cnt n → g < R.kap →
      R.opening n j (a' · g) - R.opening n j (a · g) =
        (R.lay []).X.T (D0 R.task (R.task.maskNo (R.live c0) n j / R.task.wd)) g
          fun x => Δ x (R.task.maskNo (R.live c0) n j % R.task.wd)
  uval : ∀ c0 a b, TrueOn R c0 a b → ∀ x, x < 648 * R.task.K →
    (R.lay c0).C.uval x (fun n _ => b n) 0 - b (oU R.task + x) = Par.uSum c0 x
  upoly : ∀ c0 x d (B : Nat → FP → FP), (∀ m, m < nW R.task → IsPoly (d + 1) (B m)) →
    IsPoly (d + d + 1) fun y => (R.lay c0).C.uval x (fun n _ => B n y) 0
  ucongr : ∀ c0 x (v v' : Nat → FP), (∀ m, m < nW R.task → v m = v' m) →
    (R.lay c0).C.uval x (fun n _ => v n) 0 = (R.lay c0).C.uval x (fun n _ => v' n) 0

end E2E.PP
