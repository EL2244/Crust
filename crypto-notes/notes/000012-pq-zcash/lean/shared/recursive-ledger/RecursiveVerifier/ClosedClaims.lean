import RecursiveVerifier.ClosedTables
/-! The two claims, the final weight and the last test of V, in closed form. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds Fr
variable {F K Q Q' Msg Cell S : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q] [Fintype Q']
local notation "ι" => algebraMap F K
namespace Fr
variable (N : Fr K Cell)
/-- the true value of the claim on the block matrices: skip coin u, alpha a, xz t, rl w, the 64 elements s -/
def v1 (u a : K) (t w : List K) (s : ℕ → K) : K := ∑ b ∈ range 64, mle w (fun j => N.M u a t (j + 256 * b)) * s b
/-- the true value of the claim on the circuit's rows at the point rw -/
def v2 (μ a : K) (t rw : List K) : K := ∑ q ∈ range 32, N.cf μ a t q * mle (t.drop 6) fun r => mle rw (N.Mg q r)
theorem v2_eq (μ a : K) (t rw : List K) : N.v2 μ a t rw = mle rw fun y => ∑ q ∈ range 32, N.cf μ a t q * mle (t.drop 6) (N.Mg q · y) := by
  rw [mle_s, v2]; exact sum_congr rfl fun q _ => congrArg _ (mle_sw _ _ _)
/-- the table that the front returns -/
def tab (μ a : K) (t w : List K) (l2 : K) (sg : ℕ → K) (y : ℕ) : K := w.prod * N.Ag μ a t y + ∑ j ∈ range 64, (sg j * N.wt (w ++ t.drop 8) l2 y) ^ 2 ^ j + if y = N.star then l2 else 0
theorem ring_def (dE : Msg → ℕ → K) (μ u a t w) : N.ring dE μ u a t w = (N.zr dE 1 w.2.1 w.2.2).bind fun l2 => send 192 fun s => chal N.c2 fun g => .ret (N.tab μ a t w.1 l2.1 fun j => if j < 32 then g.1 else g.2,
    l2.2.1 + N.v1 u a t w.1 (dE s) + ∑ j ∈ range 64, (if j < 32 then g.1 else g.2) ^ 2 ^ j * ∑ b ∈ range 64, N.be b * dE s b ^ 2 ^ j, l2.2.2) := rfl
/-- conjugate j of the ring weight; u = rl ++ xz[8..], cut at n5 and n5 + 3 -/
def rg (u : List K) (l2 : K) (rw : List K) (j : ℕ) : K := let v := u.map (· ^ 2 ^ j); let zh := eqT (rw.drop (N.n5 + 3)) 0
  if N.zk then ((eqT (u.drop (N.n5 + 3)) 0 ^ 2 ^ j * zh + eqp (v.drop (N.n5 + 3)) (rw.drop (N.n5 + 3))) * eqp ((v.drop N.n5).take 3) ((rw.drop N.n5).take 3) +
    l2 ^ 2 ^ j * (eqT ((rw.drop N.n5).take 3) 2 * zh)) * eqp (v.take N.n5) (rw.take N.n5) else eqp v rw
theorem rg_eq [Fintype Cell] {u rw : List K} (e : u.length = rw.length) (l : N.n5 + 3 ≤ rw.length) {l2} (z : if N.zk then 256 * N.zb = 2 ^ (N.n5 + 3) else N.zb = 0 ∧ l2 = 0) (g j) :
    mle rw (fun y => (g * N.wt u l2 y) ^ 2 ^ j) = N.rg u l2 rw j * g ^ 2 ^ j := by
  rw [wt_end (k := N.n5 + 3) e (by split at z; exacts [.inr z, .inl z.1]) ⟨l, by omega⟩, rg, mul_comm]; congr 1
  split at z <;> rename_i k
  · have : N.zb ≠ 0 := fun y => by have := Nat.two_pow_pos (N.n5 + 3); omega
    have c := eqT_cut (rw.drop N.n5) (k := 3) (i := 2) (by simp; omega) (by omega) 0
    rw [if_neg this, if_pos k, eqp_cut (N.n5 + 3) _ rw, eqp_cut N.n5 (List.take _ _), eqT_fr, List.map_drop, show eqT (rw.drop N.n5) 2 = _ from c]
    simp only [List.take_take, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left, Nat.min_eq_left (Nat.le_add_right _ 3)]; ring
  · simp [k, z.1, z.2]
end Fr
namespace Pn
variable (P : Pn F K Q Msg Cell S) (s : Fin (P.r + 1) → F × F) (g g2 h : Msg)
/-- the right side of the last test -/
noncomputable def rhs (A : ℕ → K) (w : Q × K) (cs : Fin P.t → S) (ri ra : List K) : K := ri.prod * mle ra (trunc P.H (P.dE h)) * mle ra (trunc (2 ^ P.mh) A) + ∑ j : Fin P.t, let x := ι (P.pt (P.ps w.1 j))
    w.2 ^ (j.1 + 1) * mle ra (fun a => ∑ b ∈ range (2 ^ P.mm), (ri.prod * P.gK g g2 (b + 2 ^ P.mm * a) + mle ri (trunc P.w fun i => ι (P.d1 (cs j) i)) * P.cj s ri (b + 2 ^ P.mm * a)) * xw x b) * mle ra fun a => xw x (2 ^ P.mm * a)
theorem fin_def (l rs ζ A c) : P.fin l s g g2 h rs ζ A c = ask P.qc P.ps l fun w cs =>
    ((sr P.dE P.ch P.li (c + ∑ j : Fin P.t, w.2 ^ (j.1 + 1) * (P.χ * ι (P.es rs ζ (P.pt (P.ps w.1 j)) (cs j)))) []).bind fun i => (sr P.dE P.ch P.mq i.2.1 []).bind fun a => .ret (i.1, a)).andThen fun o =>
    if o.2.2.1 = P.rhs s g g2 h A w cs o.1 o.2.1 then .ret () else .rej := rfl
/-- cj of closing before the sums over a -/
def ck (ki : List K) (y : ℕ) : K := if h : y < P.r + 1 then ι (s ⟨y, h⟩).1 * kp ki (ι (s ⟨y, h⟩).2 ^ 2 ^ ·) else 0
/-- e of closing -/
noncomputable def ee (w : Q × K) (cs : Fin P.t → S) (ri ra ki ka : List K) : K := ∑ j : Fin P.t, let x := ι (P.pt (P.ps w.1 j))
  ((∑ i ∈ range P.w, eqT ri i * ι (P.d1 (cs j) i)) * ∑ b ∈ range (2 ^ P.mm), mle ra (fun a => P.ck s ki (b + 2 ^ P.mm * a)) * xw x b +
    ∑ b ∈ range (2 ^ P.mm), mle ra (fun a => P.gK g g2 (b + 2 ^ P.mm * a)) * xw x b) * (kp ka (fun b => σ^[b + P.mm] x) * w.2 ^ (j.1 + 1))
/-- one column: point x, weight γ, u = the column's value at ri -/
theorem col_end {ri ra ki ka : List K} (a : Kap ki ri) (b : Kap ka ra) (x γ u : K) :
    γ * mle ra (fun a => ∑ b ∈ range (2 ^ P.mm), (ri.prod * P.gK g g2 (b + 2 ^ P.mm * a) + u * P.cj s ri (b + 2 ^ P.mm * a)) * xw x b) * mle ra (fun a => xw x (2 ^ P.mm * a)) =
    (u * ∑ b ∈ range (2 ^ P.mm), mle ra (fun a => P.ck s ki (b + 2 ^ P.mm * a)) * xw x b + ∑ b ∈ range (2 ^ P.mm), mle ra (fun a => P.gK g g2 (b + 2 ^ P.mm * a)) * xw x b) *
      (kp ka (fun b => σ^[b + P.mm] x) * γ) * ra.prod * ri.prod := by
  have c : ∀ y, P.cj s ri y = ri.prod * P.ck s ki y := fun y => by unfold cj ck; split; rw [mle_pow a]; ring; simp
  simp only [xw_mul, mle_xw b, c, mle_s', mle_a, mle_m, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, Function.iterate_add_apply]; ring
/-- the right side of the last test in closed form -/
theorem rhs_eq {ri ra ki ka : List K} (a : Kap ki ri) (b : Kap ka ra) (l : P.w ≤ 2 ^ ri.length ∧ P.mh ≤ ra.length) (A w cs) : P.rhs s g g2 h A w cs ri ra =
    (P.ee s g g2 w cs ri ra ki ka * ra.prod + mle ra (trunc P.H (P.dE h)) * (mle (ra.take P.mh) A * ((ra.drop P.mh).map (1 + ·)).prod)) * ri.prod := by
  rw [rhs, mle_trunc ra l.2, ee, add_mul, sum_mul, sum_mul, add_comm]; congr 1; swap; ring
  exact sum_congr rfl fun j _ => mle_dot ri l.1 _ ▸ P.col_end s g g2 a b _ _ _
/-- the three words e, and the value that enters the claim -/
theorem es_eq {ζ} (hc : ∀ (e : Fin 3 → F) a, P.crd ζ a (∑ a, ι (e a) * ζ ^ (a : ℕ)) = e a) {rs x c} {e0 e1 e2 : F} (e : uv (rs.drop P.kk) (ι x) * mle (rs.take P.kk) (P.row c) + ι e1 * ζ + ι e2 * (ζ * ζ) = ι e0) :
    P.es rs ζ x c = σ^[P.mm] x * (σ^[P.mm] x * e2 + e1) + e0 := by
  rw [es, show mle (rs.take P.kk) (P.row c) * uv (rs.drop P.kk) (ι x) = ∑ a, ι (![e0, e1, e2] a) * ζ ^ (a : ℕ) by
    simp [Fin.sum_univ_three]; linear_combination e - (ι e1 * ζ + ι e2 * ζ ^ 2) * two0 (K := K)]
  simp only [hc, xw_pow]; simp [Fin.sum_univ_three]; ring
end Pn
namespace NarrowIop
variable (Z : NarrowIop F K Q Q' Msg Cell S)
/-- the table after the queries to tree 0 -/
noncomputable def A2 (A : ℕ → ℕ → K) (rr : List K) (l3 : K) (l : List K) (w : Q' × K) (i : ℕ) : K :=
  l3 * mle rr (A i) + (if Z.N.zk then push (range l.length) (l.getD · 0) (fun j => some (Z.pos j)) i else 0) + ∑ j : Fin Z.t, w.2 ^ (j.1 + 1) * xw (Z.pt (Z.ps w.1 j)) i
theorem opn_def (d A c l) : Z.opn d A c l = ((sr Z.P.dE Z.P.ch Z.k0 c l).bind fun o => (Z.z3 o.2.1).bind fun y => .ret (o, y)).andThen fun z => .commit 0 <|
    (chal Z.P.seed fun s => send (Z.P.k + Z.P.r + 1) fun g => .ret (s, g)).andThen fun s => ask Z.qc Z.ps 0 fun w cs => Z.P.gad 1 s.1 s.2 (Z.A2 A z.1.1 z.2.1 z.1.2.2 w)
    (z.2.2 + ∑ j : Fin Z.t, w.2 ^ (j.1 + 1) * (mle z.1.1 (fun ρ => d (cs j) (ρ + 1)) + z.2.1 * d (cs j) 0)) := rfl
def rw (rp rr : List K) : List K := rp.take Z.lo ++ rr ++ rp.drop Z.lo
variable {Z} {rp rr : List K} (a : Z.lo ≤ rp.length) (b : rr.length = Z.k0)
include a b
theorem mle_ix (A : ℕ → K) : mle rp (fun i => mle rr fun ρ => A (Z.ix i ρ)) = mle (Z.rw rp rr) A := by
  have l : (rp.take Z.lo).length = Z.lo := by simp [a]
  rw [rw, List.append_assoc, OracleLayers.mle_app, OracleLayers.mle_app, l, b]
  exact (mle2 rp a fun x y => mle rr fun ρ => A (x + 2 ^ Z.lo * (ρ + 2 ^ Z.k0 * y))).trans (congrArg _ (funext fun y => mle_sw _ _ _))
theorem eqT_ix (i) {ρ} (h : ρ < 2 ^ Z.k0) : eqT (Z.rw rp rr) (Z.ix i ρ) = eqT rr ρ * eqT rp i := by
  have m := Nat.mod_lt i (Nat.two_pow_pos Z.lo)
  rw [rw, ix, List.append_assoc, eqT_add _ _ (by simp [a]) m, eqT_add _ _ b h, mul_left_comm, ← eqT_cut rp a m, Nat.mod_add_div]
theorem rw_len : (Z.rw rp rr).length = rp.length + Z.k0 := by simp [rw, b]; omega
theorem rw_drop (h : Z.lo ≤ 8) : (Z.rw rp rr).drop (8 + Z.k0) = rp.drop 8 := by
  rw [rw, List.drop_append, List.drop_eq_nil_of_le (by simp [b]; omega), List.nil_append, List.drop_drop]; congr 1; simp [b]; omega
omit a b
variable (Z) (N : Fr K Cell) (μ a : K) (t w : List K) (l2 l3 : K) (sg : ℕ → K) (l : List K) (ρs : ℕ)
/-- the final weight of the inner verifier; v = the claim v2, l = the weights of all pads, ρs = the star's row -/
def wt (v : K) (rp rr : List K) : K := let q := Z.rw rp rr; let zh := eqT (q.drop (8 + Z.k0)) 0
  let u := (eqp (t.take 3) (q.take 3) * eqT (q.drop 3) (32 * N.zb + 21) * a ^ 8 + v) * w.prod + ∑ j ∈ range 64, N.rg (w ++ t.drop 8) l2 q j * sg j ^ 2 ^ j
  if N.zk then (u + l2 * eqT rr ρs * eqT (rp.take 8) 96 * zh) * l3 + pdot l (fun i => eqT (rp.take 8) (Z.pos i)) * zh else u
/-- sizes; in a plain shape the coins l2, l3 are 0, 1 -/
structure Fit : Prop where
  zk : N.zk = Z.N.zk
  sz : Z.lo + Z.k0 = 8 ∧ N.n5 = Z.k0 + 5 ∧ N.zb < 2 ^ N.nb ∧ (7 ≤ N.nb ∧ Z.k0 ≤ N.nb) ∧ t.length = N.nb + 8 ∧ w.length = 8
  z : if N.zk then 256 * N.zb = 2 ^ (N.n5 + 3) ∧ N.star = Z.ix 96 ρs ∧ ρs < 2 ^ Z.k0 ∧ ∀ i < l.length, Z.pos i < 256 else N.zb = 0 ∧ l2 = 0 ∧ l3 = 1
variable {Z N t w l2 l3 l ρs} [Fintype Cell] (f : Z.Fit N t w l2 l3 l ρs)
include f
/-- the weight without the queries -/
theorem wt_eq (e : rp.length = Z.lo + N.nb) (b : rr.length = Z.k0) : mle rp (fun i => l3 * mle rr (fun ρ => N.tab μ a t w l2 sg (Z.ix i ρ)) +
    if Z.N.zk then push (range l.length) (l.getD · 0) (fun j => some (Z.pos j)) i else 0) = Z.wt N a t w l2 l3 sg l ρs (N.v2 μ a t (Z.rw rp rr)) rp rr := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := f.sz; have z := f.z
  have q := rw_len (Z := Z) (rp := rp) (by omega) b
  have r := fun j => N.rg_eq (u := w ++ t.drop 8) (rw := Z.rw rp rr) (by simp; omega) (by omega) (l2 := l2) (by split at z <;> simp [*]) (sg j) j
  have sm : ∀ G : ℕ → ℕ → K, mle (Z.rw rp rr) (fun y => ∑ j ∈ range 64, G j y) = ∑ j ∈ range 64, mle (Z.rw rp rr) (G j) := fun G => by simpa using mle_s (range 64) 1 G _
  rw [mle_a, mle_m, mle_ix (by omega) b]
  unfold tab
  rw [mle_a, mle_a, mle_m, Ag_end s3 (by omega) (by omega), sm, sum_congr rfl fun j _ => r j, wt, ← f.zk, ← v2]
  split at z <;> rename_i y <;> simp only [y, if_true, Bool.false_eq_true, if_false]
  · have p : ∀ i < 256, eqT rp i = eqT (rp.take 8) i * eqT (rp.drop 8) 0 := fun i h => eqT_cut rp (k := 8) (by omega) h 0
    have p2 : 256 ≤ 2 ^ rp.length := Nat.pow_le_pow_right two_pos (show 8 ≤ _ by omega)
    have st : mle (Z.rw rp rr) (fun y => if y = N.star then l2 else 0) = l2 * eqT rr ρs * eqT rp 96 := by
      by_cases x : N.star < 2 ^ (Z.rw rp rr).length; rw [mle_pt _ x, z.2.1, eqT_ix (by omega) b _ z.2.2.1, mul_assoc]
      refine (x ?_).elim
      have m := Nat.mod_lt 96 (Nat.two_pow_pos Z.lo); have d : 96 / 2 ^ Z.lo + 1 ≤ 2 ^ N.nb := (Nat.div_le_self _ _).trans_lt (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right two_pos s4.1))
      have := Nat.mul_le_mul_left (2 ^ Z.lo) (show ρs + 2 ^ Z.k0 * (96 / 2 ^ Z.lo) + 1 ≤ 2 ^ Z.k0 * 2 ^ N.nb by have := Nat.mul_le_mul_left (2 ^ Z.k0) d; have := z.2.2.1; rw [mul_add] at *; omega)
      rw [z.2.1, ix, q, e, add_right_comm, pow_add, pow_add, mul_assoc]; rw [mul_add] at this; omega
    have pu : mle rp (push (range l.length) (l.getD · 0) fun j => some (Z.pos j)) = pdot l (fun i => eqT (rp.take 8) (Z.pos i)) * eqT (rp.drop 8) 0 := by
      rw [mle_eq, ip, sum_congr rfl fun _ _ => mul_comm _ _, ← dot, dot_push, pdot, dot, sum_mul]
      exact sum_congr rfl fun i m => by have := z.2.2.2 i (mem_range.1 m); rw [Option.elim_some, trunc, if_pos (by omega), p _ this, mul_assoc]
    rw [st, pu, rw_drop (by omega) b (by omega), p 96 (by omega)]; ring
  · simp only [z.2.1, z.2.2, ite_self, mle_c]; ring
theorem A2_eq {k : List K} (c : Kap k rp) (e : rp.length = Z.lo + N.nb) (b : rr.length = Z.k0) (w0) : mle rp (Z.A2 (fun i ρ => N.tab μ a t w l2 sg (Z.ix i ρ)) rr l3 l w0) =
    Z.wt N a t w l2 l3 sg l ρs (N.v2 μ a t (Z.rw rp rr)) rp rr + (∑ j : Fin Z.t, kp k (fun b => σ^[b] (Z.pt (Z.ps w0.1 j))) * w0.2 ^ (j.1 + 1)) * rp.prod := by
  unfold A2
  rw [mle_a, wt_eq μ a sg f e b, mle_s, sum_mul]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [mle_xw c]; ring)
/-- The last test of V is the equation of closing: (e pa + fe wt) pi = t. rs = the kk + mm coins of gad, rp = rs ++ ra[..mh]. -/
theorem end_eq {rs ri ra k ki ka : List K} (c : Kap k (rs ++ ra.take Z.P.mh)) (ci : Kap ki ri) (ca : Kap ka ra) (e : rs.length + Z.P.mh = Z.lo + N.nb) (b : rr.length = Z.k0)
    (n : Z.P.w ≤ 2 ^ ri.length ∧ Z.P.mh ≤ ra.length) (s g g2 h w0 w1 cs) : let rp := rs ++ ra.take Z.P.mh
    Z.P.rhs s g g2 h (folds rs (Z.A2 (fun i ρ => N.tab μ a t w l2 sg (Z.ix i ρ)) rr l3 l w0)) w1 cs ri ra = (Z.P.ee s g g2 w1 cs ri ra ki ka * ra.prod + mle ra (trunc Z.P.H (Z.P.dE h)) *
      ((Z.wt N a t w l2 l3 sg l ρs (N.v2 μ a t (Z.rw rp rr)) rp rr + (∑ j : Fin Z.t, kp k (fun b => σ^[b] (Z.pt (Z.ps w0.1 j))) * w0.2 ^ (j.1 + 1)) * rp.prod) * ((ra.drop Z.P.mh).map (1 + ·)).prod)) * ri.prod := by
  intro rp
  rw [Pn.rhs_eq _ _ _ _ _ ci ca n, ← A2_eq μ a sg f c (by simp [n.2, e]) b, mle, mle, mle, folds_append]
#print axioms end_eq
end NarrowIop
end RecursiveVerifier
