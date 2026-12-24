import TowerProofs.KeccakFollows
/-! The main theorem from ANY point, first claim and added weights on the bits. -/
set_option linter.unusedSectionVars false
namespace TowerProofs
open IP
section
open Finset Classical
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2] (dK : Msg → ℕ → K) {s : Src K Cell} [Fintype Cell] {ε : ℝ} (hs : s.OK ε)
include hs
/-- a term T rides the stages with coefficient 1 -/
theorem stages_add {nt n} {x : T3 K} {T : ℕ → K} {E : ℕ → (ℕ → K) → Prop} : ∀ l c w v, c.length = n → (∀ j < 2 ^ n, StOk nt (x j) (E j) l w) → v ≠ mle c (fun j => dot nt w (x j l.length) + T j) →
    Safe ε (fun o => o.1.length = n ∧ (∀ j < 2 ^ n, E j o.2.1) ∧ o.2.2 ≠ mle o.1 fun j => dot nt o.2.1 (x j 0) + T j) (stages dK s l c w v)
  | [], _, _, _, e, o, h => ⟨e, o, h⟩
  | g :: l, c, w, v, e, o, h => by
    refine (safe_rounds (hs.d 1 (a := (2 : ℕ))) (fun k rs v => k + rs.length = c.length ∧ v ≠ eqv c (fun f : Option (ℕ → K) → K => f (some (g.lin w)) + f none + ∑ e ∈ range (2 ^ g.nh), f (some (g.a e)) * f (some (g.b w e)))
      (fun F j => F.elim (T j) fun F => dot nt F (x j l.length)) k rs) (fun k rs v m i => ?_) _ [] _ ⟨rfl, fun z => h ?_⟩).bind fun p y => ?_
    · refine le_trans (pr_mono fun z e => ?_) (eq_step (d := 2) (h := fun r => v + c.getD rs.length 0 * (dK m 0 + dK m 1) + r * (dK m 0 + r * dK m 1))
        (fun f hf => (((hf _).add (hf _)).le (by norm_num)).add (Deg.sum _ fun e _ => (hf _).mul (hf _))) (by omega) ((Deg.const _).add (Deg.id.mul (Deg.lin _ _))) ?_ i.2)
      · by_contra n; exact e ⟨by simp; omega, n⟩
      · linear_combination (c.getD rs.length 0 * (dK m 0 + dK m 1)) * two0 (K := K)
    · have := mle_cmul c (g.cst w) fun _ => 1
      rw [List.length_cons, mle_congr (g := fun j => g.cst w + (dot nt (g.lin w) (x j l.length) + T j + ∑ e ∈ range (2 ^ g.nh), dot nt (g.a e) (x j l.length) * dot nt (g.b w e) (x j l.length))) fun j l => (congrArg (· + T j) (o j (e ▸ l)).1).trans (by ring), mle, mle_add, ← mle, ← mle, mle_eq c fun _ => _ + _]
      simp only [eqv, List.length_nil, List.drop_zero, folds_nil, mul_one, mle_one, Option.elim] at z this
      rw [this, ip, ← z]; linear_combination -g.cst w * two0 (K := K)
    have l1 : p.1.length = c.length := by simpa using y.2
    have w1 := y.1.2
    have dm : ∀ F, mle p.1 (fun j => dot nt F (x j l.length)) = dot nt F fun t => mle p.1 (x · l.length t) := fun F => by simp only [dot, mle, folds_sum]
    rw [eqv_end _ _ l1] at w1
    simp only [Option.elim, dm] at w1
    generalize hρ : (fun t => mle p.1 (x · l.length t)) = ρ at w1 dm
    refine (safe_rounds (hs.d 1 (a := 2)) (fun n xs v => v ≠ ip n (ha xs fun e => dot nt (g.a e) ρ) (hb xs fun e => dot nt (g.b w e) ρ) + xs.prod * (dot nt (g.lin w) ρ + mle p.1 T))
      (fun n xs v m i => ?_) _ [] _ fun e => w1 (by simpa only [List.prod_nil, one_mul, add_comm, ip, ha, hb, List.foldl_nil] using e)).bind fun q z a => ?_
    · simp only [ha, hb, List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_append, List.prod_singleton] at i ⊢
      generalize List.foldl (fun f x => hf 1 x f) _ xs = a at *
      generalize List.foldl (fun f x => hf x 1 f) _ xs = b at *
      refine le_trans (pr_mono fun z e => ?_) (pow_ne (n := 3) (a := fun i => [dK m 0, v, dK m 1].getD i 0) (b := fun i => [∑ i ∈ range (2 ^ n), a (2 * i) * b (2 * i + 1),
        ip (n + 1) a b + xs.prod * (dot nt (g.lin w) ρ + mle p.1 T), ∑ i ∈ range (2 ^ n), a (2 * i + 1) * b (2 * i)].getD i 0) (m := 2) ⟨1, by norm_num, i⟩ (by norm_num))
      have : ip n (hf 1 z a) (hf z 1 b) = ∑ i ∈ range (2 ^ n), a (2 * i) * b (2 * i + 1) + z * ip (n + 1) a b + z ^ 2 * ∑ i ∈ range (2 ^ n), a (2 * i + 1) * b (2 * i) := by
        simp only [ip, sum_pow, hf, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [not_not, this] at e
      simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero]
      linear_combination e
    have ea : ha q.1 (fun e => dot nt (g.a e) ρ) 0 = dot nt (fun t => ha q.1 (g.a · t) 0) ρ := h_sum (fun _ => 1) id _ _ _ (fun t e => g.a e t) _
    have eb : hb q.1 (fun e => dot nt (g.b w e) ρ) 0 = dot nt (fun t => hb q.1 (g.b w · t) 0) ρ := h_sum id (fun _ => 1) _ _ _ (fun t e => g.b w e t) _
    have z1 := z.1; simp only [ip, pow_zero, sum_range_one, ea, eb] at z1
    refine safe_chal (hs.d 1) _ (pow_ne (n := 2) (a := ([q.2, dK a 0].getD · 0)) (b := ([dK a 0 * dot nt (fun t => hb q.1 (g.b w · t) 0) ρ + q.1.prod * (dot nt (g.lin w) ρ + mle p.1 T),
      dot nt (fun t => ha q.1 (g.a · t) 0) ρ].getD · 0)) (m := 1) ?_ (by norm_num)) fun r n => safe_check fun s0 => stages_add l _ _ _ (l1.trans e) (fun j l => (o j l).2 _ _ _) fun e => n ?_
    · by_contra n; push Not at n
      exact z1 ((n 0 (by norm_num)).trans (congrArg (· * _ + _) (n 1 (by norm_num))))
    · rw [mle, mle_add, ← mle, ← mle, dm, div_eq_iff s0] at e
      simp only [dot, Stage.next, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, sum_range_succ _ 1, sum_range_one, List.getD_cons_succ, List.getD_cons_zero, pow_zero, pow_one, one_mul] at e ⊢
      rw [e]; field_simp; ring
end
namespace RK
/-- point, row coefficients, first claim, added weights of In and Out bits -/
abbrev Pre (K : Type) := List K × (ℕ → K) × K × (ℕ → Ix → K) × (ℕ → Ix → K)
section
open Finset Classical
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] (R : RK K S Cell) (N : Core K Msg Cell S)
noncomputable def tail (x : S) (c : List K) (w : ℕ → K) (v : K) (Vi Vo : (ℕ → K) → ℕ → Ix → K) : IP Msg Cell ((ℕ → K) × K) := (stages N.dK N.s R.st c w v).bind fun g =>
  (qrounds N.dK (N.s.ch 1) R.ns (g.2.2 + mle g.1 (R.pub x g.2.1))).bind fun b => send 2 fun m =>
  (R.layers N R.dp (R.τ0 g.1 b.1) (R.o0 g.1 b.1) (R.r0 g.1 b.1) (fun y => mle b.1 (Vo g.2.1 · y)) (b.2 + N.dK m 0)).bind fun k =>
  batch N.dK ⟨fun g => N.s.ch (g % 3), N.s.chv⟩ N.sp N.TF 2 2 (fun i => if i = 0 then N.dK m 0 else k.v) fun i => if i = 0 then ⟨i, push IX (fun y => mle b.1 (Vi g.2.1 · y)) fun y => some (R.ui y),
    push (range (2 ^ R.ns) ×ˢ range (2 ^ R.ln)) (fun y => eqT b.1 y.1 * eqT g.1 y.2) fun y => R.pi y.2 y.1, 0⟩ else ⟨i, k.U, k.w, k.pb⟩
noncomputable def frontP (p : IP Msg Cell (Pre K)) (x : S) : IP Msg Cell ((ℕ → K) × K) := p.bind fun z =>
  R.tail N x z.1 (fun t => ∑ i ∈ range (2 ^ R.nr), z.2.1 i * R.Rw i t) z.2.2.1 (fun w s y => R.Vi w s y + z.2.2.2.1 s y) fun w s y => R.Vo w s y + z.2.2.2.2 s y
noncomputable def VF (fr : S → IP Msg Cell ((ℕ → K) × K)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  N.L0.com N.dK fun P => .commit 1 <| .read 1 0 fun x => (fr x).andThen fun b => (opn N.dK (N.s.ch 1) N.Ls N.L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
variable [Fintype Cell] {ε : ℝ}
/-- what the draws before the stages owe: a false row leaves a false first claim -/
def PreOk (ε : ℝ) (p : IP Msg Cell (Pre K)) : Prop := ∀ (F : ℕ → ℕ → K) (a b : ℕ → ℕ → Ix → K), (∃ j < 2 ^ R.ln, ∃ i < 2 ^ R.nr, F j i ≠ 0) → Safe ε (fun z => z.1.length = R.ln ∧
  z.2.2.1 ≠ mle z.1 fun j => ∑ i ∈ range (2 ^ R.nr), z.2.1 i * F j i + ∑ y ∈ IX, (ip R.ns (z.2.2.2.1 · y) (a j · y) + ip R.ns (z.2.2.2.2 · y) (b j · y))) p
variable {R N} (h : R.OK N ε) (g : N.OK ε)
include h g
theorem tailP_safe {f : ℕ → K} (hf : ∀ i, f i ^ 2 ^ 32 = f i) {x v} {c : List K} {Vi Vo : (ℕ → K) → ℕ → Ix → K} {u T : ℕ → K} (lc : c.length = R.ln) (hT : ∀ w j z, z = R.pub x w j + ∑ y ∈ IX, (ip R.ns (R.Vi w · y) (R.In N (N.bits f) j · y) + ip R.ns (R.Vo w · y) (R.Out N (N.bits f) j · y)) →
      z + T j = R.pub x w j + ∑ y ∈ IX, (ip R.ns (Vi w · y) (R.In N (N.bits f) j · y) + ip R.ns (Vo w · y) (R.Out N (N.bits f) j · y)))
    (n : v ≠ mle c fun j => dot R.nt (fun t => ∑ i ∈ range (2 ^ R.nr), u i * R.Rw i t) (R.val x j (R.In N (N.bits f) j) (R.Out N (N.bits f) j) R.st.length) + T j) :
    Safe ε (fun b => b.2 ≠ ip (6 + N.nJ) b.1 f) (R.tail N x c (fun t => ∑ i ∈ range (2 ^ R.nr), u i * R.Rw i t) v Vi Vo) := by
  have hW : ∀ J u, Bit (N.bits f J u) := fun _ _ => g.cd _ _
  refine (stages_add N.dK g.s (n := R.ln) _ _ _ _ lc (fun j _ => h.st x j (R.In N (N.bits f) j) (R.Out N (N.bits f) j) _ (fun _ _ => rd_bit hW _ _) fun _ _ => St_bit h hW ..) n).bind fun a y => ?_
  refine (qrounds_safe N.dK (g.s.d 1) (fun n rs => ∑ y ∈ IX, (ip n (folds rs (Vi a.2.1 · y)) (folds rs fun s => mle a.1 (R.In N (N.bits f) · s y)) +
    ip n (folds rs (Vo a.2.1 · y)) (folds rs fun s => mle a.1 (R.Out N (N.bits f) · s y)))) (fun n rs => Deg.sum _ fun u _ => by simpa using (ip_deg _ _ _).add (ip_deg _ _ _))
    (fun n rs => by simp only [folds_snoc, ip_succ n, sum_add_distrib]; ring) fun e => y.2.2 ?_).bind fun b z m => ?_
  · have fs := fun (F : Ix → ℕ → K) => folds_sum IX (fun _ => 1) F a.1 0
    simp only [one_mul] at fs
    rw [mle_congr fun j l => hT _ j _ (y.2.1 j (y.1 ▸ l)), mle, mle_add, fs]
    simp only [folds_nil, ip, mle, mle_add, folds_sum] at e ⊢
    rw [← e]; linear_combination -folds a.1 (R.pub x a.2.1) 0 * two0 (K := K)
  refine Safe.bind (φ := fun k => N.dK m 0 = ∑ y ∈ IX, mle b.1 (Vi a.2.1 · y) * mle b.1 (fun s => mle a.1 (R.In N (N.bits f) · s y)) → k.False N.nJ (N.bits f)) ?_ fun k q =>
    batch_safe2 N.dK g.s _ _ g.TF le_rfl le_rfl (fun k l => by split_ifs <;> exact l) (B := fun J g c => N.cd (f (g + 64 * J)) c) (fun _ _ _ => g.cd _ _)
      (fun i => by rw [Nat.mod_add_div]; exact g.span _ (hf i)) ?_
  · by_cases e : N.dK m 0 = ∑ y ∈ IX, mle b.1 (Vi a.2.1 · y) * mle b.1 (fun s => mle a.1 (R.In N (N.bits f) · s y))
    · refine (layers_safe h g hW _ _ _ _ _ _ fun t => z.1 ?_).mono fun _ a _ => a
      simp only [← h.inst _ _ _ y.1 z.2] at t
      simp only [ip, pow_zero, sum_range_one, sum_add_distrib, ← mle.eq_1, ← e, Out, ← t]; linear_combination -N.dK m 0 * two0 (K := K)
    · exact safe_true g.s.1 _ fun _ t => absurd t e
  simp only [apply_ite Pair.c, ite_self, filter_eq']
  by_cases e : N.dK m 0 = ∑ y ∈ IX, mle b.1 (Vi a.2.1 · y) * mle b.1 (fun s => mle a.1 (R.In N (N.bits f) · s y))
  · exact ⟨1, by norm_num, by simp; exact q e⟩
  · refine ⟨0, by norm_num, fun t => e ?_⟩
    simp only [mem_range, Nat.ofNat_pos, if_true, sum_singleton, Pi.zero_apply, add_zero, Sf_push] at t
    rw [t, ip_push _ _ _ fun x m => (h.pk x m).1]
    refine sum_congr rfl fun u _ => congrArg _ ?_
    simp only [sum_product, mle_eq, ip, z.2, y.1, mul_sum, mul_assoc]; rfl
theorem frontP_safe {p} (o : R.PreOk ε p) (f : ℕ → K) (hf : ∀ i, f i ^ 2 ^ 32 = f i) (x) (n : ¬ R.Rel N (N.bits f) x) : Safe ε (fun b => b.2 ≠ ip (6 + N.nJ) b.1 f) (R.frontP N p x) := by
  simp only [Rel, not_forall] at n
  obtain ⟨j, hj, i, hi, n⟩ := n
  refine (o (fun j i => dot R.nt (R.Rw i) (R.val x j (R.In N (N.bits f) j) (R.Out N (N.bits f) j) R.st.length)) (R.In N (N.bits f)) (R.Out N (N.bits f)) ⟨j, hj, i, hi, n⟩).bind fun z y =>
    tailP_safe h g hf y.1 (fun w j _ e => ?_) fun e => y.2 (e.trans (congrArg _ (funext fun j => congrArg (· + _) ?_)))
  · simp only [e, ip, add_mul, sum_add_distrib]; ring
  · simp only [dot, sum_mul, mul_sum, mul_assoc]; exact sum_comm
omit h in
theorem soundF {fr} (hfr : ∀ f : ℕ → K, (∀ i, f i ^ 2 ^ 32 = f i) → ∀ x, ¬ R.Rel N (N.bits f) x → Safe ε (fun b => b.2 ≠ ip (6 + N.nJ) b.1 f) (fr x)) :
    IOP.Safe ε (fun T o => (T[1]?.bind fun t => t 0) = some o.1 ∧ R.Rel N (N.X T o) o.1) (VF N fr) [] := by
  obtain ⟨θ, o⟩ := g.L0
  refine Lv.com_safe _ o fun u P f hp t x e => ?_
  have op := opn_safe N.dK g.s.1 (g.s.d 1) N.Ls N.L0 o g.Ls (T := [] ++ [u] ++ [t]) (l := 0) (n := 2) ⟨rfl, two_pos⟩ hp
  refine Safe.andThen (φ := fun b => (∀ i, f i ^ 2 ^ 32 = f i) → ¬ R.Rel N (N.bits f) x → b.2 ≠ ip (6 + N.nJ) b.1 f) ?_
    fun b z => (IOP.safe_bind _ _ _).mpr (IOP.Safe.mono le_rfl (fun T a p y => ?_) (op _ _))
  · by_cases c : (∀ i, f i ^ 2 ^ 32 = f i) ∧ ¬ R.Rel N (N.bits f) x
    · exact (hfr _ c.1 _ c.2).mono fun _ a _ _ => a
    · exact safe_true g.s.1 _ fun _ a b => absurd ⟨a, b⟩ c
  · obtain ⟨_, rfl⟩ := p
    refine ⟨e, ?_⟩
    show R.Rel N (N.bits (ext _ a.2 N.Ls N.L0 0 2 a.1)) x
    rw [y.2.1]; by_contra n; exact z (Core.sub g (hp.sup o) y.2.2) n (g.nv ▸ y.1.symm)
end
open Finset IndexMaps
variable {K Msg Cell S : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] (R : RK K S Cell) (N : Core K Msg Cell S) (X : ℕ)
noncomputable def tailX (x : S) (c : List K) (w : ℕ → K) (v : K) (Vi Vo : (ℕ → K) → ℕ → Ix → K) : IP Msg Cell (Ev K × K) := (stages N.dK N.s R.st c w v).bind fun g =>
  (qr N.dK N.s X R.ns (g.2.2 + mle g.1 (R.pub x g.2.1))).bind fun b => send 2 fun m =>
  (R.layers N R.dp (R.τ0 g.1 b.1) (R.o0 g.1 b.1) (R.r0 g.1 b.1) (fun y => mle b.1 (Vo g.2.1 · y)) (b.2 + N.dK m 0)).bind fun k =>
  batchX N.dK ⟨fun g => N.s.ch (g % 3), N.s.chv⟩ X N.sp.xg N.sp.xc N.TF 2 fun i => if i = 0 then clX (N.dK m 0) (push IX (fun y => mle b.1 (Vi g.2.1 · y)) fun y => some (R.ui y))
    (push (range (2 ^ R.ns) ×ˢ range (2 ^ R.ln)) (fun y => eqT b.1 y.1 * eqT g.1 y.2) fun y => R.pi y.2 y.1) 0 else clX k.v k.U k.w k.pb
noncomputable def frontPX (p : IP Msg Cell (Pre K)) (x : S) : IP Msg Cell (Ev K × K) := p.bind fun z =>
  R.tailX N X x z.1 (fun t => ∑ i ∈ range (2 ^ R.nr), z.2.1 i * R.Rw i t) z.2.2.1 (fun w s y => R.Vi w s y + z.2.2.2.1 s y) fun w s y => R.Vo w s y + z.2.2.2.2 s y
noncomputable def VXP (p : IP Msg Cell (Pre K)) (L0 : LvX K Cell S) (Ls : List (LvX K Cell S)) : IOP Msg Cell S (S × List (List K) × (ℕ → K)) :=
  L0.comX N.dK fun P => .commit 1 <| .read 1 0 fun x => .send 256 fun _ => (R.frontPX N X p x).andThen fun b => (opnX N.dK N.s X Ls L0 0 2 P b.1 b.2).bind fun o => .ret (x, o)
theorem vxp_sim [Fintype Cell] {ε} {N : Core K Msg Cell S} (p) (h : N.OK ε) (hx : ∀ r, r.length = 11 → (N.sp.xg r).length = 6) {L0 : LvX K Cell S} {Ls} (e0 : N.L0 = L0.toLv) (e1 : N.Ls = Ls.map (·.toLv))
    (hL : ∀ L ∈ L0 :: Ls, L.Exact) : OSim (R.VXP N X p L0 Ls) (VF N (R.frontP N p)) := by
  have c := h.Ls; have nv := h.nv
  have rf : ∀ {α} (p : IP Msg Cell α), Sim Eq p p := fun p _ _ x => x.mono fun a y => ⟨a, rfl, y⟩
  unfold VXP VF frontPX frontP tailX tail; rw [e0, e1] at *
  refine LvX.com_sim (hL L0 (by simp)) fun P hP => osim_stmt fun x => osim_skip (Sim.andThen (R := fun a b => Ext (6 + N.nJ) a.1 b.1 ∧ a.2 = b.2) ((rf _).bind ?_) fun b b' rb => ?_)
  · rintro z _ rfl
    refine (rf _).bind ?_
    rintro g _ rfl
    refine sim_rounds fun b _ => sim_send fun m => (rf _).bind ?_
    rintro k _ rfl
    exact batch_sim hx fun i => by split_ifs <;> exact ⟨⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
  · rw [rb.2]; exact (opn_sim Ls L0 hL ‹_› hP (nv ▸ rb.1)).bind _
#print axioms frontP_safe
#print axioms soundF
#print axioms vxp_sim
end RK
end TowerProofs
