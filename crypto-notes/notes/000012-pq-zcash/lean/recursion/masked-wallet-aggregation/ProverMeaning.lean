import TowerZeroKnowledge.MaskedSealZk
/-! The prover of hideZ speaks to the verifier of safeX, and on a witness its released views pass that verifier's checks on the row g. -/
open Finset TowerProofs ReferenceVerifier AP VO VP
open Vs (sy)
set_option maxRecDepth 100000
namespace MaskedSeal
attribute [local irreducible] instFintypeQ
variable (s : Vs) (L : Lu) (x : ℕ → Q)

/-- steps 1 to 7, at the samples P and the first challenges y -/
def front (P : Pv) (y : List Q) : VP (Vs.ResM × List Q × Q × Q × (ℕ → Q) × Array Q) :=
  ((s.headY x y).bind fun g => s.backM g.1 g.2.1 g.2.2).bind fun o => (f8 L P o.v).bind fun a => .ret (o, a)

theorem lift_bind {α β} (X) (p : VP α) (f : α → VP β) (K) : lift X (p.bind f) K = lift X p fun a => lift X (f a) K := by
  induction p <;> simp only [VP.bind, lift, *]

/-- The verifier of safeX runs front after step 0. -/
theorem allM_front (U Z r P) : ∃ K, s.allM L U Z r P x = .cn (5 + s.k.f.X) (s.LN + s.k.NRB) fun w => lift s.k.f.X (front s L x P (s.ys w)) K :=
  ⟨fun o => let z := o.2.1 ++ [o.2.2.1]; comV s.k.f U fun P' => qryV s.k.f L (SY s.k.f) 0 P z
      (fun y D => let r := y.drop 8; (1 + o.2.2.1) * s.wtM o.1 (o.2.1 ++ r) D + o.2.2.1 * arF o.2.2.2.2.2 r D) o.2.2.2.1 o.2.2.2.2.1 (opnV s.k.f (SY s.k.f) Z r U 2 3 [z] P'),
    by simp only [Vs.allM, front, opM, lift_bind, lift, Vs.ys]⟩

/-- Step 0, front, the row g and n columns; the output says that the claim, the last values and the folded columns agree with g. -/
noncomputable def checks (n : ℕ) : VP Prop :=
  .chv (L.np * (L.R + L.nv)) fun w => .rcv (2 * L.np) fun m => .chv (s.LN + s.k.NRB) fun y => let P := pvM s.k.f L (ex0 w) m
  (front s L x P (s.ys (ex0 y))).bind fun ⟨o, a⟩ => .rcv L.k fun g => .chv ((L.t + 1) / 2) fun u => .rcv (129 * n) fun c => .ret <|
    a.2.2.1 = TowerProofs.ip L.nv (s.A2 o a) g ∧ (∀ q < L.np, a.2.2.2.1 q = mle ((P.1 q).drop 8) g) ∧
    ∀ i < n, (1 + a.2.1) * ∑ ρ ∈ range 128, eqT a.1 ρ * c (129 * i + ρ) + a.2.1 * c (129 * i + 128) = enc L ((xs L.t L.N (ex0 u) 0).getD i 0) g

variable {s L x}
theorem step (η : List Q) (R : ℕ → Q) (rs : List Q) (l : rs.length < η.length) (y : Q) :
    mle (η.drop rs.length) (folds rs R) + (y + η.getD rs.length 0) * mle (η.drop (rs.length + 1)) (fun i => folds rs R (2 * i + 1) - folds rs R (2 * i)) =
      mle (η.drop (rs ++ [y]).length) (folds (rs ++ [y]) R) := by
  rw [List.drop_eq_getElem_cons l, List.getD_eq_getElem _ _ l, folds_snoc, List.length_append, List.length_singleton, ← one_mul (mle _ _)]
  refine (mle_lin _ (TowerProofs.fold _ _) _ _ _).symm.trans (congrArg _ (funext fun i => ?_))
  simp only [TowerProofs.fold]; linear_combination η[rs.length] * (folds rs R (2 * i + 1) - folds rs R (2 * i)) * two0 (K := Q)

theorem fo_values {d R} {P : Pv} (h : ∀ q < L.np, 8 ≤ (P.1 q).length ∧ P.2.2 q = slp P.1 R [] q) : ∀ n A f rs (v : PX) a, rs.length + n = 7 →
    (∀ q < L.np, a q = mle (((P.1 q).take 8).drop rs.length) (folds rs (R q))) →
    Cmp (fun o => o.1.length = 7 ∧ ∀ q < L.np, o.2.2 q = mle (((P.1 q).take 8).drop o.1.length) (folds o.1 (R q))) (foA L d (slp P.1 R) P n A f rs v a)
  | 0, _, _, _, _, _, l, u => ⟨l, u⟩
  | n + 1, _, _, rs, _, _, l, u => fun m e y => fo_values h n _ _ _ _ _ (by simp; omega) fun q k => by
    have := (h q k).1
    rw [← step _ _ _ (by simp; omega), u q k, show ((P.1 q).take 8).getD rs.length 0 = (P.1 q).getD rs.length 0 by simp [List.getElem?_take_of_lt (show rs.length < 8 by omega)]]
    congr 2; split
    · subst rs; exact (h q k).2
    · refine (e _ (by rw [if_neg ‹_›]; omega)).trans ((if_neg (by omega)).trans ?_); rw [Nat.add_sub_cancel_left]; rfl

attribute [local irreducible] Vs.hfA Vs.enA foA in
/-- Completeness up to the row g: every released view of the prover on a witness passes checks. -/
theorem complete (G : s.Geo L) (h : s.CoreJ) {W n g S v} (b : s.Tb L W) (z : s.Hon (fun i => W (s.ix i)) x) (ω : s.Om L)
    (u : play S (s.prv L x 0 n g (s.tO L W ω) (ex0 ω.2)) [] = some v) : ∃ r, out (v.getD · 0) (checks s L x n) 0 = some r ∧ r.1 := by
  replace u := ((play_iff _ _).1 u).2.1
  have hC := Vs.tO_ok G b ω; have hp : ∀ c, L.k ≤ c → ex0 ω.2 c = 0 := fun c l => dif_neg (by omega)
  replace z : s.Hon (fun i => s.tO L W ω (s.N0 + s.ix i)) x := by simpa only [Vs.tO, Vs.tab_hi] using z
  generalize s.tO L W ω = C at u hC z; generalize ex0 ω.2 = p at u hp; generalize (v.getD · 0) = Z at u ⊢
  simp only [Vs.prv, ok, ok_bind, Vs.f8_er, List.length_nil] at u
  obtain ⟨u1, u2, o, e1, u3, r, e2, u4, a, e3, u5, -, u6, -⟩ := u
  simp only [checks, front, out]
  generalize hw : ex0 (A := Q) (n := L.np * (L.R + L.nv)) _ = w at *; generalize hy : s.ys _ = ys at *
  obtain ⟨V, t, e⟩ := s.hf_tri x ys
  have k := (Vs.f8_cmp G ((Vs.en_cmp _ h.num (fun i _ => by rw [Fmt.TF, h.k.cb]; rfl) (fun i c => (hC i c).1) ((Vs.hf_cmp _ h (A := fun i => C (s.N0 + i)) rfl (fun _ _ => (hC _ _).1) z
    (by simp [← hy, Vs.ys, Vs.LN])).out u2 e1)).out u3 e2)).out u4 ((Vs.f8_er ..).symm ▸ e3)
  rw [out_bind, out_bind, ← e C fun i => p (1024 + i), out_bind, ← t.1 (fun i => C (s.N0 + s.ix i)) fun i => p (1024 + i), e1, Option.bind_some, e2, Option.bind_some, out_bind, e3]
  have m0 : ∀ η A z y v, mv L η (sy C) p 0 A z y v = p := fun _ _ _ _ _ => funext fun _ => by simp [mv]
  rw [m0] at u5 u6
  have l := G.2.2.2
  generalize hP : pvM s.k.f L w (cut Z _ _) = P at *
  have hη : (pvM s.k.f L w 0).1 = P.1 := hP ▸ rfl
  rw [hη] at u1
  have len : ∀ q < L.np, (P.1 q).length = 8 + L.nv := fun q k => by simp [← hP, pvM, k]
  have vals : Cmp (fun a => a.1.length = 7 ∧ ∀ q < L.np, a.2.2.2.1 q = folds (a.1 ++ [a.2.1]) (Rw L P.1 (sy C) p q) 0) (s.f8A L C p P r.1) := by
    refine (fo_values (fun q k => ⟨by rw [len q k]; omega, ?_⟩) 7 _ _ [] _ _ rfl fun q k => ?_).bind fun b e => ?_
    · rw [← hP]; refine (if_pos (by omega)).trans ((u1 _ (by omega)).trans ((if_neg (by omega)).trans ?_)); rw [Nat.add_sub_cancel_left, hP]
    · conv_lhs => rw [← hP]
      exact (if_pos (by omega)).trans ((u1 _ (by omega)).trans (if_pos k))
    split; swap; trivial
    refine fun _ m u y _ => ⟨e.1, fun q k => ?_⟩
    have := step ((P.1 q).take 8) (Rw L P.1 (sy C) p q) b.1 (by simp [len q k, e.1]) y
    rw [List.drop_of_length_le (l := List.take 8 _) (i := (b.1 ++ [y]).length) (by simp [e.1])] at this
    refine Eq.trans ?_ this
    dsimp only; rw [e.2 q k, u _ (by omega), m8, if_neg (by omega), Nat.add_sub_cancel_left, e.1]; simp [slp, e.1, List.getElem?_take_of_lt]
  obtain ⟨l7, vl⟩ := vals.out u4 ((Vs.f8_er ..).symm ▸ e3)
  have eg : cut Z a.2 L.k = D2 (sy C) p a.1.1 a.1.2.1 := funext fun c => by
    unfold cut; split; exact u5 c ‹_›
    rw [D2, hp c (by omega), folds7 l7, sum_eq_zero fun ρ _ => by rw [sy, sum_eq_zero fun _ _ => by rw [(hC _ _).2 (by omega), mul_zero], mul_zero]]; simp
  have lin : ∀ (n : ℕ) (e : ℕ → Q), ∑ c ∈ range n, e c * D2 (sy C) p a.1.1 a.1.2.1 c =
      (1 + a.1.2.1) * ∑ ρ ∈ range 128, eqT a.1.1 ρ * ∑ c ∈ range n, e c * sy C (ρ + 128 * c) + a.1.2.1 * ∑ c ∈ range n, e c * p c := fun n e => by
    simp only [mul_sum (range n)]; rw [sum_comm, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by simp only [D2, folds7 l7, mul_left_comm _ (e c), ← mul_sum, CharTwo.sub_eq_add]; ring
  refine ⟨_, rfl, ?_⟩; dsimp only; rw [eg]
  refine ⟨k, fun q j => ?_, fun i j => ?_⟩
  · have one := mle_one a.1.1; rw [mle_eq, l7, TowerProofs.ip] at one
    rw [vl q j, folds_snoc, TowerProofs.fold, folds7 l7, folds7 l7, mle_eq, TowerProofs.ip, lin, CharTwo.sub_eq_add,
      sum_congr rfl fun ρ m => by rw [Rw, if_pos j, if_pos (by simpa using m), prw, mle_eq, TowerProofs.ip],
      sum_congr (s₁ := range 128) rfl (f := fun ρ => _ * Rw _ _ _ _ _ (ρ + 128 * (2 * 0 + 1))) fun ρ m => by rw [Rw, if_pos j, if_neg (by omega), prw, mle_eq, TowerProofs.ip], ← sum_mul]
    simp only [mul_one] at one; rw [show ∑ ρ ∈ range 128, eqT a.1.1 ρ = 1 from one]; simp only [mul_zero, add_zero]; ring
  have cm : ∀ ρ < 129, cut Z (a.2 + L.k + (L.t + 1) / 2) (129 * n) (129 * i + ρ) = _ := fun ρ m => (if_pos (by omega)).trans (u6 _ (by omega))
  rw [cm 128 (by omega), sum_congr rfl fun ρ m => by rw [cm ρ (by have := mem_range.1 m; omega), colm, if_pos (by have := mem_range.1 m; omega),
    show (129 * i + ρ) / 129 = i by have := mem_range.1 m; omega, show (129 * i + ρ) % 129 = ρ by have := mem_range.1 m; omega], colm, if_neg (by omega), show (129 * i + 128) / 129 = i by omega]
  simp only [enc, Code.enc, mul_comm _ (Code.gen ..)]; exact (lin ..).symm
end MaskedSeal
