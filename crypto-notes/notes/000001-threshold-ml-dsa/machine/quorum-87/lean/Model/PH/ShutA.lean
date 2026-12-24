import Model.PH.Shut
import Model.PH.FitA
namespace E2E.PB.Tr
open Lean.Grind MM Fields Classical Skel E2E.PB Alg
attribute [local irreducible] bShare phNo

theorem z_len (o b : Sec) (a c) : (zShare o b a c).length = 1792 := tab_len ..
attribute [local irreducible] zShare
theorem z_lc (o o' a key key' b : Sec) (β : Fq) (h : ∀ n, o'.q n = o.q n + a.q n * β) (h' : ∀ n, key'.q n = key.q n + b.q n * β) (x c t) :
    (zShare o' key' x c).getD t 0 = (zShare o key x c).getD t 0 + (zShare a b x c).getD t 0 * β := by
  rw [zShare_lc o o' a key key' b β h h', tab_getD]
  split
  · rfl
  · have z : ∀ u v, (zShare u v x c).getD t 0 = 0 := fun u v => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [z_len]; omega)]; rfl
    rw [z, z]; grind
theorem z_horner (c d : Nat → Sec) (x y a ch t m) : (zShare (horner c x y m) (horner d x y m) a ch).getD t 0 =
    MM.lsum (List.range m) fun r => (zShare (c r) (d r) a ch).getD t 0 * y ^ r := by
  induction m with
  | zero =>
    have z : ∀ n, Sec.zero.q n = Sec.zero.q n + Sec.zero.q n * 1 := fun n => by simp only [Sec.zero]; grind
    have := z_lc .zero .zero .zero .zero .zero .zero 1 z z a ch t
    show (zShare .zero .zero a ch).getD t 0 = 0
    grind
  | succ m ih => rw [lsum_range_succ, ← ih]; exact z_lc _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) ..
theorem z_fit {f : Nat} {H : List Id} {o key : Id → Sec} {a b : Sec} (ho : FitS f H o a) (hk : FitS f H key b) (x c t) :
    Fit ptQ f H (fun j => (zShare (o j) (key j) x c).getD t 0) ((zShare a b x c).getD t 0) := by
  obtain ⟨u, c1, c2⟩ := FitS.coeffs ho
  obtain ⟨d, d1, d2⟩ := FitS.coeffs hk
  refine ⟨_, IsPoly.of_coeffs (f + 1) fun r => (zShare (u r) (d r) x c).getD t 0, fun j hj => ?_, ?_⟩
  · simp only []; rw [c1 j hj, d1 j hj]; exact z_horner ..
  · rw [c2, d2]; exact (z_horner u d 0 0 ..).symm

def ZAt (h : VH) (o ky : Id → Sec) (n p u : Nat) (j : Id) (l : List Fq) : Prop := ∃ st I L v a t c, h.Formed n j (.v st I L) v ∧
  phNo I = p ∧ L[u]? = some (a, t, c) ∧ l = zShare (o j) (ky j) ((nonces I).getD (u / 2) 0) c
def XAt (h : VH) (o : Id → Sec) (n p u : Nat) (j : Id) (l : List FP) : Prop := ∃ G I L v, h.Formed n j (.row G I L) v ∧
  phNo I = p ∧ u < (nonces I).length ∧ l = (partOf G (o j) I L u).take 1
def HShut (h : VH) (o ky : Id → Sec) (n : Nat) : Prop := ∀ R p u, h.pars[n]? = some R → OnLineQ R (ZAt h o ky n p u) ∧ OnLine R (XAt h o n p u)
theorem onLineQ_none {R : Par} {F : Id → List Fq → Prop} (h : ∀ j l, ¬ F j l) : OnLineQ R F :=
  ⟨fun _ _ => 0, fun _ => 0, fun _ => Fit.const _ _ _ _, fun j l c => absurd c (h j l)⟩

variable {E : Env} {cap : Caps} {k : FKey} {j : Nat} {h : VH} {g : G2} (hI : Inv E cap k j (h, g)) (fn : Func h)
variable {n : Nat} {R : Par} {x : Fix} (hb : IsBat g n R x) {o ky : Id → Sec}
  (eo : ∀ i cs, h.Passed n i cs → o i = g.tout k n i ∧ ky i = g.tkey k n i)
include hI fn hb eo
theorem fit_z {i p u l} (a : ZAt h o ky n p u i l) : OnLineQ R (ZAt h o ky n p u) := by
  obtain ⟨st, I, L, v, a0, t0, c, f, rfl, e, -⟩ := a
  obtain ⟨hn, kb, ω, t, r⟩ := id hb
  have hR := ok_of_run hI.1 r
  obtain ⟨o1, -, b, fa, -⟩ := hI.2.kb n hn R ω t x r
  obtain ⟨m0, ps⟩ := ready' hI hb (.inr ⟨_, f⟩) rfl
  obtain ⟨cs0, p0⟩ := ps i m0
  obtain ⟨ka, fk, -⟩ := key_fit hI hn (par_of_run hI.1 r) fun i' hi' =>
    (hI.1.join n R ω t _ r i').1.1 (passed_all hI.1 r p0 i' (hon_S_places hi')).1
  refine ⟨_, _, z_fit (FitS.add fa (fitS_at hR.S_cor _ (g.hid k n))) (FitS.add fk (fitS_at hR.S_cor _ (hk k))) ((nonces I).getD (u / 2) 0) c, ?_⟩
  rintro i' _ ⟨st', I', L', v', a', t', c', f', e', y, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := one_v hI fn hb f f' e'.symm
  cases Option.some.inj (e.symm.trans y)
  have m := (ready' hI hb (.inr ⟨_, f'⟩) rfl).1
  obtain ⟨cs, p⟩ := ps i' m
  refine ⟨m, ext_getD 0 (by rw [z_len, tab_len]) fun w hw => ?_⟩
  rw [z_len] at hw
  rw [tab_getD, if_pos hw, (eo i' cs p).1, (eo i' cs p).2, z_lc ((famKB R ω t x i').add ((g.hid k n).at R.cOld i')) _ b
    ((g.s.v.key n i').sec.add ((hk k).at R.cOld i')) _ b 0 (fun w => ?_) fun w => ?_]
  · grind
  · unfold G2.tout
    simp only [r, hn, if_true]
    rw [o1 i' cs p]
    simp only [Sec.add, (dpr_low R ω t (g.lt n) i').2 w, (priv_low R _ i').2 w]; grind
  · unfold G2.tkey
    simp only [r, hn, if_true]; grind
theorem fit_x {i p u l} (a : XAt h o n p u i l) : OnLine R (XAt h o n p u) := by
  obtain ⟨G, I, L, v, a, rfl, -⟩ := a
  obtain ⟨ω, t, h', cs, r, hR, -, -, c, -, vs, -, -, eL⟩ := run_bat hI hb (.inr ⟨_, a⟩)
  obtain ⟨o1, -, b, fa, -⟩ := hI.2.kb n hb.1 R ω t x r
  have fs := FitS.add fa (fitS_at hR.S_cor (R.hon R.S) (g.hid k n))
  have one : ∀ u, Fit ptP R.f (R.hon R.S) (fun i => (L.map (bShare ((famKB R ω t x i).add ((g.hid k n).at R.cOld i)))).getD u 0)
      ((L.map (bShare (b.add (g.hid k n)))).getD u 0) := fun u => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[u]? with
    | none => exact Fit.const _ _ _ _
    | some y => exact Alg.bShare_fit fs y
  obtain ⟨-, ⟨i0, st0, L0, v0, f0⟩, tr⟩ := row' hI hb (.inr ⟨_, a⟩)
  obtain ⟨-, -, -, -, -, -, -, z, -, -, -, -, -, -, -, e0⟩ := Tr.v' hI hb (.inr ⟨_, f0⟩)
  have all : ∀ j st L' v, h.Formed n j (.v st I L') v → L' = (viewsOf E g.s R x.cs n).rows I (flatP z) := fun _ _ _ _ f =>
    (one_v hI fn hb f0 f rfl).2.2.trans e0
  refine ⟨1, fun _ i => bOf (L.map (bShare ((famKB R ω t x i).add ((g.hid k n).at R.cOld i)))) u, fun _ => _,
    fun _ => (one _).sub (one _), ?_⟩
  rintro i' _ ⟨G', I', L', v', f, e, -, rfl⟩
  obtain ⟨-, ⟨i1, st1, L1, v1, f1⟩, tr'⟩ := row' hI hb (.inr ⟨_, f⟩)
  obtain rfl := (one_v hI fn hb f0 f1 e.symm).2.1
  obtain rfl : L' = L := (tr' _ all).trans (tr _ all).symm
  obtain ⟨m, ps⟩ := ready' hI hb (.inr ⟨_, f⟩) rfl
  obtain ⟨cs', p⟩ := ps i' m
  refine ⟨m, ?_⟩
  rw [(eo i' cs' p).1]
  show [bOf (L'.map (bShare (g.tout k n i'))) u] = [_]
  refine congrArg (fun z => [bOf z u]) (List.map_congr_left fun y hy => ?_)
  have lt : y.1 < 160 := by
    rw [eL] at hy
    obtain ⟨u, hu, m2⟩ := List.mem_flatMap.1 (List.of_mem_zip (a := y.1) (b := y.2) hy).1
    have := (mem_kits hu).1; have := (T_le hR c).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m2; omega
  rw [bShare_lc ((famKB R ω t x i').add ((g.hid k n).at R.cOld i')) _ b 0 (fun u hu => ?_) y lt]
  · grind
  unfold G2.tout
  simp only [r, hb.1, if_true]
  rw [o1 i' cs' p]
  simp only [Sec.add, (dpr_low R ω t (g.lt n) i').1 u hu, (priv_low R _ i').1 u hu]; grind
omit hb eo in
theorem hshut (hn : n ∈ g.s.lin) (eo : ∀ R i cs, h.pars[n]? = some R → h.Passed n i cs → R.kind = .batch →
    o i = g.tout k n i ∧ ky i = g.tkey k n i) : HShut h o ky n := fun R p u pr => by
  refine ⟨?_, ?_⟩
  · by_cases c : ∃ j l, ZAt h o ky n p u j l
    case neg => exact onLineQ_none fun j l z => c ⟨j, l, z⟩
    obtain ⟨i, l, z⟩ := c
    obtain ⟨_, _, _, _, _, _, _, f, -⟩ := id z
    obtain ⟨R', ω, t, x, h', cs, r, -, -, -, -, lf⟩ := run' hI (.inr ⟨_, f⟩)
    obtain rfl := Option.some.inj (pr.symm.trans (par_of_run hI.1 r))
    exact fit_z hI fn ⟨hn, lf.1, ω, t, r⟩ (fun i cs a => eo _ i cs pr a lf.1) z
  · by_cases c : ∃ j l, XAt h o n p u j l
    case neg => exact onLine_none fun j l z => c ⟨j, l, z⟩
    obtain ⟨i, l, z⟩ := c
    obtain ⟨_, _, _, _, f, -⟩ := id z
    obtain ⟨R', ω, t, x, h', cs, r, -, -, -, -, lf⟩ := run' hI (.inr ⟨_, f⟩)
    obtain rfl := Option.some.inj (pr.symm.trans (par_of_run hI.1 r))
    exact fit_x hI fn ⟨hn, lf.1, ω, t, r⟩ (fun i cs a => eo _ i cs pr a lf.1) z

end E2E.PB.Tr
