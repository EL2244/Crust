import IncrementalProofs.StreamBlocks
import IncrementalProofs.RootBatch
/-! Streamability of Batch's messages with depth and size. -/
open Classical Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
def TensTh {lam : ℕ} : ∀ j n, Th K lam j n → Prop
  | 0, n, th => Tens n th
  | j+1, n, th => TensTh j (n+1) th
namespace Sys
variable {S : Sys K Cf Cq} {I : Type} [Module.Finite K Cf] [MsgSpace K Cf] {j0 dk sk : ℕ} {c0 : I → Cf}

/-- circuits of depth dk, size sk for the extensions; D+2, 2^a* and L Del are ≤ NK, and D+2 ≤ |K| -/
structure HX (S : Sys K Cf Cq) (j0 dk sk NK : ℕ) : Prop where
  H : S.Hyp
  hn : S.HNum
  hj : j0 ≤ S.l
  kap : ∀ n < S.l, ∀ κ, (S.kapx n κ).X dk sk
  kinv : ∀ n < S.l, ∀ κ, (S.kinvx n κ).X dk sk
  hx : S.A < S.l → ∀ h, (S.hx h).X dk sk
  hK : S.D + 2 ≤ Fintype.card K
  n1 : S.D + 2 ≤ NK
  n2 : 2 ^ bits S.lam (S.A+1) ≤ NK
  n3 : S.L * S.Del ≤ NK
variable {NK : ℕ}
theorem clog2 (m : ℕ) : Nat.clog 2 (2 * m) ≤ Nat.clog 2 m + 1 :=
  Nat.clog_le_of_le_pow (by have := Nat.le_pow_clog (b := 2) (by norm_num) m; rw [pow_succ]; omega)
def HX.B (X : S.HX j0 dk sk NK) : Bd (bits S.lam j0) where
  N := S.L + 1
  d := S.l ^ 2 * dk
  s := S.l ^ 2 * sk
  km := 2 * bits S.lam j0
  NK := NK
  dw := dk + Nat.clog 2 (bits S.lam j0) + 1
  sw := sk + 3 * bits S.lam j0 + 1
  h := by have := clog2 (bits S.lam j0); omega
  h1 := le_trans (by omega) X.n1
abbrev HX.Fm (X : S.HX j0 dk sk NK) (c0 : I → Cf) {α : Type} := @Fam I α (X.B.C K S.qt (S.rowT j0 c0))
abbrev RTs (S : Sys K Cf Cq) (j0 dk sk : ℕ) (c0 : I → Cf) (N v : ℕ) {n} {M : Type} [AddCommGroup M]
  [Module K M] (u : I → S.R n → M) := RT K (S.rowT j0 c0) dk sk N v u
variable (X : S.HX j0 dk sk NK)
include X
section
variable {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M] [MsgSpace K M] {n v : ℕ} {u : I → S.R n → M}
theorem HX.rep (h : S.RTs j0 dk sk c0 (S.L+1) v u) (hv : v ≤ S.l ^ 2) :
    Rep K (S.rowT j0 c0) X.B.N (bR K n) X.B.d X.B.s (bits S.lam j0 - bits S.lam n) u :=
  h.2.mono le_rfl (Nat.mul_le_mul_right _ hv) (Nat.mul_le_mul_right _ hv) le_rfl
theorem HX.pf {T A : Type} [AddCommGroup A] [Module K A] {inp : T → A} {k} {f : T → K}
    (h : PF K inp 0 0 k f) (hk : k ≤ bits S.lam j0) :
    Nx K inp (Nat.clog 2 (bits S.lam j0)) (bits S.lam j0) f :=
  (h.mono le_rfl le_rfl hk).nx.mono (by omega) (by omega)
theorem HX.msg (h : S.RTs j0 dk sk c0 (S.L+1) v u) (hv : v ≤ S.l ^ 2) {J : Type} [Fintype J]
    (hJ : Fintype.card J ≤ NK) {ω : J → S.R n → K} {k} (hω : ∀ j, PF K (bR K n) 0 0 k (ω j))
    (hk : k ≤ bits S.lam j0) : SX K (S.rowT j0 c0) X.B.DD X.B.SS X.B.NN fun i j => ip (ω j) (u i) :=
  (X.rep h hv).msg hJ (by simp only [HX.B]; omega) fun j =>
    (X.pf (hω j) hk).mono (by simp only [HX.B]; omega) (by simp only [HX.B]; omega)
/-- a whole table on at most a* bits -/
theorem HX.table (h : S.RTs j0 dk sk c0 (S.L+1) v u) (hv : v ≤ S.l ^ 2) (hA : n ≤ S.A + 1) :
    X.B.C K S.qt (S.rowT j0 c0) _ u := by
  refine .lin _ _ ?_
  convert X.msg h hv (J := S.R n) (le_trans (by
    rw [Fintype.card_congr (eB Bool S.lam n)]
    simpa using Nat.pow_le_pow_right (by norm_num) (bits_mono hA)) X.n2)
    (fun y => pf_tens (tens_eqn n (bvn n y))) h.1 using 3 with i y
  rw [ip_eqn, toB_bvn, ext_bv, of_to]
theorem HX.lin {k} (h : Rep K (S.rowT j0 c0) X.B.N (bR K n) X.B.d X.B.s k u)
    (hk : k + bits S.lam n ≤ 2 * bits S.lam j0) {V V'} (a : S.Adm V V')
    (hV : Nx K (toB n) (dk + Nat.clog 2 (bits S.lam j0)) (sk + 3 * bits S.lam j0) V) {z : I → M}
    (hz : ∀ i, ip V' (u i) = z i) : X.Fm c0 (PostEq u) fun i => linR S.D n V (z i) :=
  linR_famX X.hK X.n1 le_rfl le_rfl a hV h hk hz
theorem HX.lin' (h : S.RTs j0 dk sk c0 (S.L+1) v u) (hv : v ≤ S.l ^ 2) {V V'} (a : S.Adm V V')
    (hV : Nx K (toB n) (dk + Nat.clog 2 (bits S.lam j0)) (sk + 3 * bits S.lam j0) V) {z : I → M}
    (hz : ∀ i, ip V' (u i) = z i) : X.Fm c0 (PostEq u) fun i => linR S.D n V (z i) :=
  X.lin (X.rep h hv) (by have := h.1; omega) a hV hz
end
theorem HX.lg {n} (hA : S.A < n) : S.lgD ≤ bits S.lam n :=
  X.H.hlg.trans (by rw [bits_eq]; exact Nat.mul_le_mul_right _ hA)
theorem HX.mle {n} (hn : n ≤ j0) {W : S.R n → K} (h : Tens n W) :
    Nx K (toB n) (Nat.clog 2 (bits S.lam j0)) (bits S.lam j0) (mle W) := X.pf (pf_mle h) (bits_mono hn)
theorem HX.mlec {n' n} (hn : n ≤ j0) {W : S.R n → K} (h : Tens n W) {f : S.R n' → S.R n}
    {φ : PM K S.dx f} (x : φ.X dk sk) : Nx K (toB n') (dk + Nat.clog 2 (bits S.lam j0))
      (sk + bits S.lam j0) fun p => IncrementalProofs.mle W (φ.fx p) := Nx.comp x ((X.mle hn h).pull φ.fx)
theorem HX.synx {n} (hA : S.A < n) (hn : n ≤ j0) (μ : K) :
    Nx K (toB n) (Nat.clog 2 (bits S.lam j0)) (bits S.lam j0) (S.synx n μ) :=
  X.pf (PF.prod (range S.lgD) fun i _ => (Nx.const (s := 0) 1).add ((nx_lc (toB n) _ i).smul _))
    (by rw [card_range]; exact (X.lg hA).trans (bits_mono hn))
omit X in
theorem pf_pow (n) (b : Fin S.Del) : PF K (bR K n) 0 0 S.lgD fun y => S.α n y ^ (b : ℕ) := by
  obtain ⟨t, ht⟩ := num_surj _ b b.2
  have := PF.prod (K := K) (inp := bR K n) (d := 0) (s := 0) univ
    (f := fun i y => if t i then S.α n y ^ 2 ^ (i : ℕ) else 1) fun i _ => by
      split_ifs
      · exact (nx_lc (bR K n) _ i).of_eq fun y => by rw [bR, toB_bvn, lc_bv]; rfl
      · exact Nx.const 1
  simp only [card_univ, Fintype.card_fin] at this
  exact this.of_eq fun y => by rw [← ht, pow_num]

/-- block selectors -/
theorem HX.top_M {j t} (h : S.RTs j0 dk sk c0 1 0 (fun i y => (tab c0 (.nil (t := t+1)) j i y).1) ∧
    S.RTs j0 dk sk c0 1 0 fun i y => (tab c0 (.nil (t := t+1)) j i y).2) (k : Fin (S.L+1)) :
    S.RTs j0 dk sk c0 1 0 fun i y => S.Mrow j (tab c0 (.nil (t := t)) (j+1) i y) k := by
  have e := tab_plus (c0 := c0) X.H X.hn (j := j) (.nil (t := t))
  refine Fin.cases ?_ (fun k => ?_) k
  · refine (h.1.undo (undo_blk (S.num.symm ⟨0, by have := X.H.hL; omega⟩))).of_eq fun i y => ?_
    refine (congrArg Prod.fst (congrFun (e i) _)).trans ?_
    simp [plusT, blk]
  · refine (h.2.undo (undo_blk (S.num.symm k))).of_eq fun i y => ?_
    refine (congrArg Prod.snd (congrFun (e i) _)).trans ?_
    simp [plusT, blk]
theorem HX.top (j) : ∀ t, t + j = j0 → S.RTs j0 dk sk c0 1 0 (fun i y => (tab c0 (.nil (t := t)) j i y).1) ∧
    S.RTs j0 dk sk c0 1 0 fun i y => (tab c0 (.nil (t := t)) j i y).2 := by
  induction j with
  | zero =>
    rintro t rfl
    exact ⟨((rt_base.map (LinearMap.snd K _ _)).map (LinearMap.fst K _ _)).of_eq fun i y => by
        simp [tab, rowT, Ch.io], ((rt_base.map (LinearMap.snd K _ _)).map (LinearMap.snd K _ _)).of_eq
      fun i y => by simp [tab, rowT, Ch.io, Function.iterate_succ_apply']⟩
  | succ j ih =>
    intro t ht
    have := X.top_M (ih (t+1) (by omega))
    exact ⟨(this 0).of_eq fun i y => congrArg Prod.fst (dd_M X.H j _),
      (this (Fin.last _)).of_eq fun i y => congrArg Prod.snd (dd_M X.H j _)⟩
theorem HX.rtM {j t n} (ht : t + (j+1) = j0) {c : Ch K S.dx S.lam t n} (x : c.X dk sk) :
    S.RTs j0 dk sk c0 (S.L+1) c.len fun i y => S.Mrow j (tab c0 c (j+1) i y) := by
  have := X.top_M (c0 := c0) (X.top j (t+1) (by omega))
  have h : S.RTs j0 dk sk c0 (S.L+1) 0 fun i y => S.Mrow j (tab c0 (.nil (t := t)) (j+1) i y) :=
    ⟨(this 0).1, (Rep.pi fun k => (this k).2).mono (by simp) le_rfl le_rfl le_rfl⟩
  exact h.chain x
theorem HX.rtx {j t n} (ht : t + (j+1) = j0) {c : Ch K S.dx S.lam t n} (x : c.X dk sk) :
    S.RTs j0 dk sk c0 (S.L+1) c.len (tab c0 c (j+1)) :=
  ((X.rtM ht x).map ((LinearMap.proj 0).prod (LinearMap.proj (Fin.last _)))).of_eq fun _ _ => dd_M X.H j _

theorem HX.baseCh {n} (c : Ch K S.dx S.lam j0 n) : c.X dk sk → ∀ (B : S.R n → K) v k, c.len + v ≤ S.l ^ 2 →
    PF K (bR K n) (v * dk) (v * sk) k B → k ≤ bits S.lam n →
    ∀ (u : I → S.R n → K × Cf × Cf) (_ : ∀ i y, u i y = B y • S.rowT j0 c0 i (toB j0 (c.io y)))
    (_ : ∀ i y, S.qt (u i y) = 0), X.Fm c0 (PostEq u) fun _ => S.baseCh c := by
  have rp : ∀ {n} (c : Ch K S.dx S.lam j0 n), c.X dk sk → ∀ (B : S.R n → K) v k, c.len + v ≤ S.l ^ 2 →
      PF K (bR K n) (v * dk) (v * sk) k B → k ≤ bits S.lam n →
      ∀ (u : I → S.R n → K × Cf × Cf) (_ : ∀ i y, u i y = B y • S.rowT j0 c0 i (toB j0 (c.io y))),
      Rep K (S.rowT j0 c0) X.B.N (bR K n) X.B.d X.B.s (bits S.lam j0) u := fun c x B v k hv hB hk u h1 => by
    have r := (rt_base (K := K) (dk := dk) (sk := sk) (row := S.rowT j0 c0)).chain x
    have := r.1
    exact (r.2.op (g := id) ⟨Nx.refl, hB⟩ fun i y => by simp [h1]).mono (Nat.le_add_left _ _)
      (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hv) (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hv)
      (by omega)
  induction c with
  | nil =>
    intro x B v k hv hB hk u h1 h2
    have r := rp .nil x B v k hv hB hk u h1
    refine .coin _ (fun _ ρ => scR S.qt j0 ρ) fun ρ => Fam.bind (sc0_famC X.H.q2 _ _
      (fun i t => u i (ofB j0 t)) (fun p => .lin _ _ ?_) (fun b th x hx => .line (fun t => B (ofB j0 t)) b th x ?_ ?_)
      (fun _ => 0) fun i => by simp [tsum', h2]) ?_
    · rintro _ ⟨r, rfl⟩
      exact .ret _ ⟨ofB j0 r, funext fun i => by simp only [ip_eqn, to_of]⟩
    · have := r.msg1 (by simp only [HX.B]; omega) ((X.pf (pf_tens (tens_eqn j0 (ofB j0 p))) le_rfl).mono
        (by simp only [HX.B]; omega) (by simp only [HX.B]; omega))
      simpa only [ip_eqn, to_of] using this
    · have hv' : v ≤ S.l ^ 2 := le_trans (Nat.le_add_left _ _) hv
      have a := Nat.mul_le_mul_right dk hv'
      have b := Nat.mul_le_mul_right sk hv'
      refine ((hB.comp (ofB j0) (Nx.refl (d := 0) (s := 0) |>.of_eq fun t => by
        rw [bR, toB_bvn, to_of])).mono (d' := X.B.d) (s' := X.B.s) (k' := X.B.km) ((Nat.zero_add _).trans_le a)
        ((Nat.zero_add _).trans_le b) (by simp only [HX.B]; omega)).nx.mono
        (by have := X.B.h; unfold Bd.DD; omega) ?_
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) X.B.h1))
    · simpa only [h1, Ch.io, to_of] using hx
  | snoc c hn ph φ ih =>
    intro x B v k hv hB hk u h1 h2
    have r := rp _ x B v k hv hB hk u h1
    obtain ⟨x1, x2, g, fac, ⟨kg, hg, o1, o2⟩, e⟩ := x
    refine Fam.bind (ih x1 (fun y => fac y * B (g y)) (1 + v) (kg + k) (by simp only [Ch.len] at hv; omega)
      (by rw [add_mul, add_mul]; exact (o2.mono (by omega) (by omega) le_rfl).mul (hB.comp g o1)) (by omega)
      (fun i => Function.extend ph (u i) 0) (fun i y => ?_) fun i y => ?_) ?_
    · by_cases hy : ∃ y', ph y' = y
      · obtain ⟨y', rfl⟩ := hy
        have := e (ph y') y'
        rw [if_pos rfl] at this
        split_ifs at this with h
        · simp only [ph.injective.extend_apply, this, h, one_mul]; exact h1 i y'
        · exact absurd this zero_ne_one
      · have := e y (g y)
        rw [if_pos rfl, if_neg fun h => hy ⟨_, h.symm⟩] at this
        simp only [Function.extend_apply' _ _ _ hy]; simp [this]
    · by_cases hy : ∃ y', ph y' = y
      · obtain ⟨y', rfl⟩ := hy; simp only [ph.injective.extend_apply]; exact h2 i y'
      · simp only [Function.extend_apply' _ _ _ hy]; exact X.H.q0
    · rintro _ ⟨ρ, rfl⟩
      exact X.lin r (by have := bits_mono (lam := S.lam) (hn.trans c.le); omega)
        (X.H.adm_c (c.le.trans X.hj) φ (eqn _ ρ))
        ((X.mlec c.le (tens_eqn _ ρ) x2).mono le_rfl (by omega)) fun i => ip_extend ph _ _

def HX.BF (c0 : I → Cf) {j n : ℕ} (b : S.BatchT j n) : Prop :=
  ∀ t c W (z : I → S.Mv) Γ x, tab c0 c j = x → t + j = j0 → c.X dk sk → c.len ≤ (t - n) * S.l → Tens n W →
    (∀ g, Γ = some g → TensTh j n g.1) → (∀ i, S.Good j n (W, z i) (gam Γ i) (x i)) →
    X.Fm c0 (PostEq x) fun i => b t c (W, z i) (gam Γ i)
theorem HX.len {t n j a : ℕ} (ht : t + j = j0) (h : a ≤ (t - n) * S.l) : a ≤ S.l ^ 2 :=
  h.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by have := X.hj; omega))

theorem HX.base (n : ℕ) : X.BF c0 (S.base n) := by
  intro t c W z Γ x hx ht hc hl _ hΓ hg
  have hl := X.len ht hl
  obtain rfl : t = j0 := ht
  subst hx
  have fin : ∀ o : I → S.P n × K × Cf × Cf, PostEq (fun i y => ((1:K), tab c0 c 0 i y)) o →
      X.Fm c0 (PostEq (K := K) (tab c0 c 0)) fun i => check ((o i).2.1 = 1) (ret ((o i).1, (o i).2.2)) := by
    rintro _ ⟨r, rfl⟩
    simp only [ip_pair, sum_eqn]
    exact Fam.check (fun _ => trivial) (.ret _ ⟨r, rfl⟩)
  have hu : ∀ i y, ((1:K), tab c0 c 0 i y) = (1:K) • S.rowT t c0 i (toB t (c.io y)) := fun i y => by
    simp [tab, rowT, Function.iterate_succ_apply']
  refine Fam.bind (X.baseCh c hc (fun _ => 1) 0 0 hl (PF.const 1) (Nat.zero_le _) _ hu
    fun i y => (X.H.q1 _ _).2 rfl) ?_
  rintro _ ⟨r, rfl⟩
  refine Fam.bind ?_ fin
  cases Γ with
  | none => exact .ret _ ⟨r, rfl⟩
  | some g =>
    have rt := ((rt_base (K := K) (dk := dk) (sk := sk) (row := S.rowT t c0)).chain hc).of_eq
      (u' := fun i y => ((1:K), tab c0 c 0 i y)) fun i y => by rw [hu, one_smul]
    refine .coin K _ fun μ => X.lin' ⟨rt.1, rt.2.mono (by omega) le_rfl le_rfl le_rfl⟩ hl
      (X.H.adm_gam (c.le.trans X.hj) (eqn n r) g.1 μ)
      (((X.mle c.le (tens_eqn n r)).add ((X.mle c.le (hΓ g rfl)).smul μ)).mono (by omega) (by omega))
      fun i => ?_
    obtain ⟨th, z⟩ := g
    change S.R n → K at th
    have : ip th (tab c0 c 0 i) = z i := (hg i).2 _ rfl
    simp only []
    rw [ip_add, ip_smul, ip_pair th, this]; simp [ip]

theorem HX.prev {j n t : ℕ} {prev : S.BatchT j (n+1)} (hp : X.BF c0 prev)
    (ht : t + (j+1) = j0) (c : Ch K S.dx S.lam t n) (hc : c.X dk sk) (hl : c.len ≤ (t - n) * S.l) (Γ)
    (hΓ : ∀ g, Γ = some g → TensTh (j+1) n g.1)
    (hg : ∀ i, S.GamOk (j+1) n (gam Γ i) (tab c0 c (j+1) i)) :
    X.Fm c0 (PostEq fun i => S.plusT fun y => S.Mrow j (tab c0 c (j+1) i y))
      fun i => prev (t+1) c.plus 0 (gam Γ i) :=
  hp (t+1) c.plus 0 (fun _ => 0) Γ _ (funext (tab_plus X.H X.hn c)) (by omega) hc.plus
    (by rwa [Ch.len_plus, Nat.add_sub_add_right]) (tens_zero _) hΓ fun i =>
    (star (funext fun y => dd_M X.H j _) _).2 ⟨fun _ => rfl, hg i, rfl⟩

theorem HX.small {j n : ℕ} (hA : n ≤ S.A + 1) {prev : S.BatchT j (n+1)} (hp : X.BF c0 prev) :
    X.BF c0 (S.small prev) := by
  intro t c W z Γ x hx ht hc hl _ hΓ hg
  subst hx
  refine Fam.msg _ _ (fun i y => S.Mrow j (tab c0 c (j+1) i y)) (X.table (X.rtM ht hc) (X.len ht hl) hA)
    (Fam.check (fun i => (hg i).2.2) (Fam.bind (X.prev hp ht c hc hl Γ hΓ fun i => (hg i).2.1) ?_))
  rintro _ ⟨r, rfl⟩
  refine Fam.check (fun i => rfl) (.coin _ _ fun ρ => .ret _ ⟨ρ, ?_⟩)
  simp only [dd_M X.H]
#print axioms HX.base
#print axioms HX.small
end Sys
end IncrementalProofs
