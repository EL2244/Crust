import Model.PP.CoreDiff
import Model.Batch.PackedFull
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM MM.Packed
variable {E ι : Type} [Field E] [DecidableEq ι] {P : Prog E} {Φ : Fold E} {ς γ γ1 γ2 : E} {A B A' B' : Nat → E → E}

def term1 (P : Prog E) (Φ : Fold E) (pt : ι → E) (S D : List ι) (ς γ : E) (A B : Nat → E → E) (j : Nat) (i : ι) : E :=
  P.Lsig pt S ς i * Prog.in1 Φ ((P.log A B).first γ ς) (Φ.e1 j) (pt i)
    + if i ∈ D then lag pt D i 0 * (Prog.in1 Φ ((P.log A B).second γ) (Φ.e1 j) (pt i) - (P.h1 j).fn B (pt i)) else 0
def term2 (P : Prog E) (Φ : Fold E) (pt : ι → E) (S D : List ι) (ς γ γ1 : E) (A B : Nat → E → E) (j : Nat) (i : ι) : E :=
  P.Lsig pt S ς i * Prog.in2 Φ (P.x0.fn A) (P.y0.fn A) ((P.log A B).first γ ς) γ1 (Φ.e2 j) (pt i)
    + if i ∈ D then lag pt D i 0 *
      (Prog.in2 Φ (P.x0'.fn B) (P.y0'.fn B) ((P.log A B).second γ) γ1 (Φ.e2 j) (pt i) - (P.h2 j).fn B (pt i)) else 0
structure SameC (P : Prog E) (Φ : Fold E) (ς γ γ1 γ2 : E) (A B A' B' : Nat → E → E) : Prop where
  x : ∀ g, g < P.κ → P.lx Φ A' B' ς γ γ1 γ2 (P.sl g) = P.lx Φ A B ς γ γ1 γ2 (P.sl g)
  y : ∀ g, g < P.κ → P.ly Φ A' B' ς γ γ1 γ2 (P.sl g) = P.ly Φ A B ς γ γ1 γ2 (P.sl g)
  x' : P.lx' Φ A' B' γ γ1 γ2 0 = P.lx' Φ A B γ γ1 γ2 0
  y' : P.ly' Φ A' B' γ γ1 γ2 0 = P.ly' Φ A B γ γ1 γ2 0
  f1 : ∀ j, 1 ≤ j → j < 2 * Φ.M1 - 1 → (P.h1 j).fn B' 0 - P.Hv1 Φ A' B' ς γ (Φ.e1 j) = (P.h1 j).fn B 0 - P.Hv1 Φ A B ς γ (Φ.e1 j)
  f2 : ∀ j, j ≠ 1 → j < 2 * Φ.M2 + 1 →
    (P.h2 j).fn B' 0 - P.Hv2 Φ A' B' ς γ γ1 (Φ.e2 j) = (P.h2 j).fn B 0 - P.Hv2 Φ A B ς γ γ1 (Φ.e2 j)
def TrueC (P : Prog E) (A B : Nat → E → E) : Prop :=
  (∀ k, k < P.n1 → ∀ g, g < P.κ → (P.log A B).err k g = 0) ∧ ∀ t, t < P.n2 → (P.log A B).err' t = 0
structure Agree (P : Prog E) (A B A' B' : Nat → E → E) : Prop where
  s : ∀ g, g < P.κ → ∀ n, n < P.nS → A' n (P.sl g) = A n (P.sl g)
  w : ∀ n, n < P.nW → B' n 0 = B n 0

variable (o : P.Ok Φ)
include o
theorem in1_S {x : E} (e : ∀ n, n < P.nS → A' n x = A n x) (y : E) :
    Prog.in1 Φ ((P.log A' B').first γ ς) y x = Prog.in1 Φ ((P.log A B).first γ ς) y x := by
  have f := Prog.first_on o.readsS B' B e γ ς
  unfold Prog.in1; rw [f.1, f.2]
theorem in1_W {x : E} (e : ∀ n, n < P.nW → B' n x = B n x) (y : E) :
    Prog.in1 Φ ((P.log A' B').second γ) y x = Prog.in1 Φ ((P.log A B).second γ) y x := by
  have f := Prog.second_on o.readsW A' A e γ
  unfold Prog.in1; rw [f.1, f.2]
theorem in2_S {x : E} (e : ∀ n, n < P.nS → A' n x = A n x) (y : E) :
    Prog.in2 Φ (P.x0.fn A') (P.y0.fn A') ((P.log A' B').first γ ς) γ1 y x
      = Prog.in2 Φ (P.x0.fn A) (P.y0.fn A) ((P.log A B).first γ ς) γ1 y x := by
  have f := Prog.first_on o.readsS B' B e γ ς
  unfold Prog.in2 Fold.lst; rw [f.1, f.2, Aff.congr o.r0.1 e, Aff.congr o.r0.2 e]
theorem in2_W {x : E} (e : ∀ n, n < P.nW → B' n x = B n x) (y : E) :
    Prog.in2 Φ (P.x0'.fn B') (P.y0'.fn B') ((P.log A' B').second γ) γ1 y x
      = Prog.in2 Φ (P.x0'.fn B) (P.y0'.fn B) ((P.log A B).second γ) γ1 y x := by
  have f := Prog.second_on o.readsW A' A e γ
  unfold Prog.in2 Fold.lst; rw [f.1, f.2, Aff.congr o.r0'.1 e, Aff.congr o.r0'.2 e]
theorem term_congr {pt : ι → E} {S D : List ι} {i : ι} (e : ∀ n, n < P.nS → A' n (pt i) = A n (pt i))
    (e' : i ∈ D → ∀ n, n < P.nW → B' n (pt i) = B n (pt i)) (j : Nat) :
    term1 P Φ pt S D ς γ A' B' j i = term1 P Φ pt S D ς γ A B j i ∧
      term2 P Φ pt S D ς γ γ1 A' B' j i = term2 P Φ pt S D ς γ γ1 A B j i := by
  unfold term1 term2
  rw [in1_S (B := B) o e, in2_S (B := B) o e]
  split
  · rw [in1_W (A := A) o (e' ‹_›), in2_W (A := A) o (e' ‹_›), Aff.congr (o.ru j).2.1 (e' ‹_›), Aff.congr (o.ru j).2.2 (e' ‹_›)]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem Agree.same (a : Agree P A B A' B') : SameC P Φ ς γ γ1 γ2 A B A' B' where
  x g hg := (Prog.lxy_congr o B' B (a.s g hg) ς γ γ1 γ2).1
  y g hg := (Prog.lxy_congr o B' B (a.s g hg) ς γ γ1 γ2).2
  x' := (Prog.lw_congr o A' A a.w ς γ γ1 γ2 (fun _ => 0) fun _ => 0).1
  y' := (Prog.lw_congr o A' A a.w ς γ γ1 γ2 (fun _ => 0) fun _ => 0).2.1
  f1 j _ _ := by
    unfold Prog.Hv1
    rw [Aff.congr (o.ru j).2.1 a.w, in1_W (A := A) o a.w,
      lsum_congr fun g hg => by rw [in1_S (B := B) o (a.s g (List.mem_range.1 hg))]]
  f2 j _ _ := by
    unfold Prog.Hv2
    rw [Aff.congr (o.ru j).2.2 a.w, in2_W (A := A) o a.w,
      lsum_congr fun g hg => by rw [in2_S (B := B) o (a.s g (List.mem_range.1 hg))]]
omit o in
theorem SameC.symm (a : SameC P Φ ς γ γ1 γ2 A B A' B') : SameC P Φ ς γ γ1 γ2 A' B' A B :=
  ⟨fun g h => (a.x g h).symm, fun g h => (a.y g h).symm, a.x'.symm, a.y'.symm, fun j h h' => (a.f1 j h h').symm,
    fun j h h' => (a.f2 j h h').symm⟩
omit o in
theorem SameC.trans {A'' B'' : Nat → E → E} (a : SameC P Φ ς γ γ1 γ2 A B A' B') (b : SameC P Φ ς γ γ1 γ2 A' B' A'' B'') :
    SameC P Φ ς γ γ1 γ2 A B A'' B'' :=
  ⟨fun g h => (b.x g h).trans (a.x g h), fun g h => (b.y g h).trans (a.y g h), b.x'.trans a.x', b.y'.trans a.y',
    fun j h h' => (b.f1 j h h').trans (a.f1 j h h'), fun j h h' => (b.f2 j h h').trans (a.f2 j h h')⟩
theorem SameC.z (a : SameC P Φ ς γ γ1 γ2 A B A' B') (hς : ς ≠ 0) (t : TrueC P A B) (t' : TrueC P A' B') (s1 s2 : Nat → E) :
    P.lz Φ A' B' ς γ γ1 γ2 s1 s2 0 = P.lz Φ A B ς γ γ1 γ2 s1 s2 0 := by
  have sh : ∀ x y z w s : E, x - y = z - w → x + s - y = z + s - w := fun _ _ _ _ _ e => by grind
  rw [Prog.lz_zero o _ _ hς γ γ1 γ2 t'.1 t'.2, Prog.lz_zero o _ _ hς γ γ1 γ2 t.1 t.2,
    Chk.z1_congr _ _ fun j x y => sh _ _ _ _ (s1 j) (a.f1 j x y), Chk.z2_congr _ _ fun j x y => sh _ _ _ _ (s2 j) (a.f2 j x y),
    a.x', a.y', lsum_congr fun g hg => by rw [a.x g (List.mem_range.1 hg), a.y g (List.mem_range.1 hg)]]

structure Mov (P : Prog E) (pt : ι → E) (C : List ι) (A B A' B' : Nat → E → E) : Prop where
  dA : ∀ n, n < P.nS → DP (C.length + P.κ) (A n) (A' n)
  dB : ∀ n, n < P.nW → DP (C.length + 1) (B n) (B' n)
  cA : ∀ c ∈ C, ∀ n, n < P.nS → A' n (pt c) = A n (pt c)
  cB : ∀ c ∈ C, ∀ n, n < P.nW → B' n (pt c) = B n (pt c)
variable {pt : ι → E} {C : List ι} (m : Mov P pt C A B A' B') (a : SameC P Φ ς γ γ1 γ2 A B A' B')
include m a
theorem gate_S (hs : Packed.Sep pt P.sl C P.κ) (x : E) :
    P.lx Φ A' B' ς γ γ1 γ2 x = P.lx Φ A B ς γ γ1 γ2 x ∧ P.ly Φ A' B' ς γ γ1 γ2 x = P.ly Φ A B ς γ γ1 γ2 x :=
  have d := lxy_dp (b := B) (b' := B') o m.dA ς γ γ1 γ2
  have c := fun i hi => Prog.lxy_congr o B' B (m.cA i hi) ς γ γ1 γ2
  ⟨d.1.eq hs hs.party.nodup (Nat.le_refl _) (fun i hi => (c i hi).1) a.x x,
    d.2.eq hs hs.party.nodup (Nat.le_refl _) (fun i hi => (c i hi).2) a.y x⟩
theorem gate_W (hs : Packed.Sep pt P.sl C P.κ) (k1 : 1 ≤ P.κ) (s0 : P.sl 0 = 0) {s1 s2 : Nat → E}
    (z : P.lz Φ A' B' ς γ γ1 γ2 s1 s2 0 = P.lz Φ A B ς γ γ1 γ2 s1 s2 0) (x : E) :
    P.lx' Φ A' B' γ γ1 γ2 x = P.lx' Φ A B γ γ1 γ2 x ∧ P.ly' Φ A' B' γ γ1 γ2 x = P.ly' Φ A B γ γ1 γ2 x ∧
      P.lz Φ A' B' ς γ γ1 γ2 s1 s2 x = P.lz Φ A B ς γ γ1 γ2 s1 s2 x :=
  have d := lw_dp (a := A) (a' := A') o m.dB ς γ γ1 γ2 s1 s2
  have c := fun i hi => Prog.lw_congr o A' A (m.cB i hi) ς γ γ1 γ2 s1 s2
  have w : ∀ {f f' : E → E}, f' 0 = f 0 → ∀ g, g < 1 → f' (P.sl g) = f (P.sl g) := fun e g hg => by
    rw [show g = 0 by omega, s0, e]
  ⟨d.1.eq hs hs.party.nodup k1 (fun i hi => (c i hi).1) (w a.x') x, d.2.1.eq hs hs.party.nodup k1 (fun i hi => (c i hi).2.1) (w a.y') x,
    d.2.2.eq hs hs.party.nodup k1 (fun i hi => (c i hi).2.2) (w z) x⟩
theorem folds {S D H : List ι} (hS : Distinct pt S) (hD : D.Nodup) (hDS : D ⊆ S) (hH : H.Nodup) (hHS : H ⊆ S)
    (hC : ∀ j ∈ S, j ∉ H → j ∈ C) {fb f : Nat} (lS : fb + fb + 1 ≤ S.length) (lD : f + f + 1 ≤ D.length) (hk : P.κ ≤ fb + 1)
    (pA : ∀ n, n < P.nS → IsPoly (fb + 1) (A n)) (pA' : ∀ n, n < P.nS → IsPoly (fb + 1) (A' n))
    (pB : ∀ n, n < P.nW → IsPoly (f + 1) (B n)) (pB' : ∀ n, n < P.nW → IsPoly (f + 1) (B' n)) (j : Nat) :
    (1 ≤ j → j < 2 * Φ.M1 - 1 → lsum H (term1 P Φ pt S D ς γ A' B' j) = lsum H (term1 P Φ pt S D ς γ A B j)) ∧
    (j ≠ 1 → j < 2 * Φ.M2 + 1 → lsum H (term2 P Φ pt S D ς γ γ1 A' B' j) = lsum H (term2 P Φ pt S D ς γ γ1 A B j)) :=
  ⟨fun h1 h2 => Prog.honSum_eq (P := P) hS hD hDS hH hHS ς
    (Prog.in1_isPoly (Prog.first_isPoly o hk B pA _ _) _) (Prog.in1_isPoly (Prog.first_isPoly o hk B' pA' _ _) _) lS
    (Prog.in1_isPoly (Prog.second_isPoly o A pB _) _) ((Aff.isPoly (o.ru j).2.1 pB).mono (by omega))
    (Prog.in1_isPoly (Prog.second_isPoly o A' pB' _) _) ((Aff.isPoly (o.ru j).2.1 pB').mono (by omega)) lD
    (fun i hi hn => in1_S o (m.cA i (hC i hi hn)) _)
    (fun i hi hn => ⟨in1_W o (m.cB i (hC i (hDS hi) hn)) _, Aff.congr (o.ru j).2.1 (m.cB i (hC i (hDS hi) hn))⟩) (a.f1 j h1 h2),
   fun h1 h2 => Prog.honSum_eq (P := P) hS hD hDS hH hHS ς
    (Prog.in2_isPoly (Prog.first_isPoly o hk B pA _ _) (Aff.isPoly o.r0.1 pA) (Aff.isPoly o.r0.2 pA) _ _)
    (Prog.in2_isPoly (Prog.first_isPoly o hk B' pA' _ _) (Aff.isPoly o.r0.1 pA') (Aff.isPoly o.r0.2 pA') _ _) lS
    (Prog.in2_isPoly (Prog.second_isPoly o A pB _) (Aff.isPoly o.r0'.1 pB) (Aff.isPoly o.r0'.2 pB) _ _)
    ((Aff.isPoly (o.ru j).2.2 pB).mono (by omega))
    (Prog.in2_isPoly (Prog.second_isPoly o A' pB' _) (Aff.isPoly o.r0'.1 pB') (Aff.isPoly o.r0'.2 pB') _ _)
    ((Aff.isPoly (o.ru j).2.2 pB').mono (by omega)) lD
    (fun i hi hn => in2_S o (m.cA i (hC i hi hn)) _)
    (fun i hi hn => ⟨in2_W o (m.cB i (hC i (hDS hi) hn)) _, Aff.congr (o.ru j).2.2 (m.cB i (hC i (hDS hi) hn))⟩) (a.f2 j h1 h2)⟩

end E2E.PP
