import IncrementalProofs.MultilinearTables
/-! LIN and Mix as concrete fragments. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {a : ℕ}

/-- f is a V-valued polynomial function of degree ≤ d -/
def PD (d : ℕ) (f : K → V) : Prop := ∃ p : Fin (d+1) → V, ∀ X, f X = ev p X

theorem PD.mon {d k : ℕ} (h : k ≤ d) (v : V) : PD d (fun X : K => X ^ k • v) :=
  ⟨Pi.single ⟨k, Nat.lt_succ_iff.2 h⟩ v, fun X => by
    unfold ev; rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_iff.2 h⟩] <;> simp +contextual⟩
theorem PD.const {d : ℕ} (v : V) : PD d (fun _ : K => v) := by
  simpa using PD.mon (K := K) (Nat.zero_le d) v
theorem PD.add {d : ℕ} {f g : K → V} : PD d f → PD d g → PD d (fun X => f X + g X)
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨p + q, fun X => by simp [hp, hq, ev, Finset.sum_add_distrib]⟩
theorem PD.sum {ι : Type} {d : ℕ} (s : Finset ι) {f : ι → K → V} (h : ∀ i ∈ s, PD d (f i)) :
    PD d (fun X => ∑ i ∈ s, f i X) := by
  induction s using Finset.induction_on with
  | empty => simpa using PD.const (K := K) (0 : V)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem PD.smul {d e : ℕ} {g : K → K} {f : K → V} :
    PD d g → PD e f → PD (d+e) (fun X => g X • f X)
  | ⟨p, hp⟩, ⟨q, hq⟩ => by
    have : (fun X => g X • f X) = fun X => ∑ i : Fin (d+1), ∑ j : Fin (e+1),
        X ^ ((i:ℕ) + j) • (p i • q j) := by
      funext X
      rw [hp, hq, ev, ev, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_smul, smul_eq_mul, pow_add]; congr 1; ring
    rw [this]
    exact PD.sum _ fun i _ => PD.sum _ fun j _ => PD.mon (by omega) _
theorem PD.mono {d e : ℕ} (h : d ≤ e) {f : K → V} (hf : PD d f) : PD e f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  simpa using (PD.const (d := k) (1:K)).smul hf
theorem PD.line (v w : V) : PD 1 (fun X : K => (1 - X) • v + X • w) := by
  have := (PD.const (K := K) (d := 1) v).add (PD.mon (K := K) (le_refl 1) (w - v))
  convert this using 2; module

/-- W has degree ≤ D in each variable -/
def IndDeg (D : ℕ) (W : (Fin a → K) → K) : Prop :=
  ∀ i x, PD D (fun X => W (Function.update x i X))

/-- a polynomial of total degree ≤ D gives IndDeg -/
theorem indDeg_of_totalDegree {D : ℕ} (P : MvPolynomial (Fin a) K) (h : P.totalDegree ≤ D) :
    IndDeg D (fun x => MvPolynomial.eval x P) := by
  intro i x
  simp only [MvPolynomial.eval_eq']
  refine PD.sum _ fun s hs => ?_
  have hk : s i ≤ D := (MvPolynomial.monomial_le_degreeOf i hs).trans
    ((MvPolynomial.degreeOf_le_totalDegree P i).trans h)
  convert PD.mon (K := K) hk (P.coeff s * ∏ j ∈ Finset.univ.erase i, x j ^ s j) using 2 with X
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Finset.prod_congr rfl (g := fun j => x j ^ s j) fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  simp; ring

theorem IndDeg.head {D : ℕ} {W : (Fin (a+1) → K) → K} (h : IndDeg D W) (x : Fin a → K) :
    PD D (fun X => W (Fin.cons X x)) := by
  simpa using h 0 (Fin.cons 0 x)
theorem IndDeg.tail {D : ℕ} {W : (Fin (a+1) → K) → K} (h : IndDeg D W) (r : K) :
    IndDeg D (fun x => W (Fin.cons r x)) := by
  intro i x
  simpa [Fin.cons_update] using h i.succ (Fin.cons r x)

/-- sum_y W(y) u(y) -/
def wsum (W : (Fin a → K) → K) (u : (Fin a → Bool) → V) : V := ∑ y, W (bv y) • u y

variable [Fintype K] {ε : ℝ}

/-- one sumcheck round: a message of degree ≤ d, a check, a coin. -/
theorem round_tight {α : Type} {d : ℕ} (hε : (d:ℝ) / Fintype.card K ≤ ε) {pt : K → V} (hp : PD d pt)
    (t0 t1 : K) (z : V) (k : K → V → Frag α) (Tr : α → Prop)
    (hk : ∀ r z', TightAt ε (k r z') (pt r = z') Tr) :
    TightAt ε (msg (Fin (d+1) → V) fun p => check (t0 • ev p (0:K) + t1 • ev p (1:K) = z)
      (coin K fun r => k r (ev p r))) (t0 • pt 0 + t1 • pt 1 = z) Tr := by
  obtain ⟨p, hp⟩ := hp
  have dev : ∀ q, q ≠ p → Dm ε (fun a => ¬ Tr a) (coin K fun r => k r (ev q r)) := fun q hq =>
    dm_coin_of_bad (fun r => ev p r = ev q r) ((dens_ev_eq hq.symm).trans hε)
      fun r hr => (hk r _).2 (by rwa [hp])
  constructor
  · intro h
    refine ⟨p, ok_check.2 ⟨by rw [← hp, ← hp, h], fun r => (hk r _).1 (hp r)⟩,
      fun q hq => dm_check.2 fun _ => dev q hq⟩
  · intro h q
    refine dm_check.2 fun hc => dev q ?_
    rintro rfl
    exact h (by rw [hp, hp, hc])

/-- a last message G with a check; the claim is 'G = the true value' -/
theorem last_tight {α M : Type} (G0 : M) (chk : M → Prop) (out : M → α) (Tr : α → Prop)
    (ht : ∀ G, Tr (out G) ↔ G = G0) :
    TightAt ε (msg M fun G => check (chk G) (ret (out G))) (chk G0) Tr :=
  ⟨fun h => ⟨G0, ok_check.2 ⟨h, (ht _).2 rfl⟩, fun G hG => dm_check.2 fun _ e => hG ((ht G).1 e)⟩,
   fun h G => dm_check.2 fun hc e => h ((ht G).1 e ▸ hc)⟩

theorem Frag.TightAt.map {α β : Type} {f : Frag α} {G : Prop} (g : α → β) {Tr : β → Prop}
    (h : TightAt ε f G (fun o => Tr (g o))) : TightAt ε (f.bind fun o => ret (g o)) G Tr :=
  h.bind fun _ => ⟨id, id⟩

/-- LIN(.,W,z): V's side -/
noncomputable def lin (D : ℕ) : (a : ℕ) → ((Fin a → K) → K) → V → Frag ((Fin a → K) × V)
  | 0, W, z => msg V fun z' => check (W ![] • z' = z) (ret (![], z'))
  | a+1, W, z => msg (Fin (D+2) → V) fun p => check (ev p (0:K) + ev p (1:K) = z)
      (coin K fun r => (lin D a (fun x => W (Fin.cons r x)) (ev p r)).bind
        fun o => ret (Fin.cons r o.1, o.2))

/-- LIN is tight for 'sum_y W(y)u(y) = z', claim u^(r) = z' -/
theorem lin_tight {D : ℕ} (hε : ((D:ℝ)+1) / Fintype.card K ≤ ε) :
    ∀ (a : ℕ) (W : (Fin a → K) → K) (_ : IndDeg D W) (z : V) (u : (Fin a → Bool) → V),
      TightAt ε (lin D a W z) (wsum W u = z) (fun o => ext u o.1 = o.2)
  | 0, W, _, z, u => by
      have := last_tight (ε := ε) (u ![]) (fun z' => W ![] • z' = z)
        (fun z' => ((![] : Fin 0 → K), z')) (fun o => ext u o.1 = o.2)
        (fun G => by simp only [ext_zero_dim u _ ![]]; exact eq_comm)
      unfold lin
      convert this using 2
      simp only [wsum, Finset.univ_unique, Finset.sum_singleton]
      congr <;> exact Subsingleton.elim _ _
  | a+1, W, hW, z, u => by
      have hp : PD (D+1) (fun X => wsum (fun x => W (Fin.cons X x)) (fold1 X u)) :=
        PD.sum _ fun y _ => (hW.head _).smul (PD.line _ _)
      have := round_tight (ε := ε) (by exact_mod_cast hε) hp 1 1 z
        (fun r z' => (lin D a (fun x => W (Fin.cons r x)) z').bind
          fun o => ret ((Fin.cons r o.1 : Fin (a+1) → K), o.2)) (fun o => ext u o.1 = o.2)
        (fun r z' => TightAt.map _ (by
          simpa only [ext_cons] using lin_tight hε a _ (hW.tail r) z' (fold1 r u)))
      simp only [one_smul] at this
      unfold lin
      convert this using 2
      simp [wsum, sum_cons, bv_cons, fold1, Finset.sum_add_distrib]

/-- 'only the coins matter': a game on a coins in K, each with its own Bad set -/
def CoinDm (ε : ℝ) : (a : ℕ) → ((Fin a → K) → Prop) → Prop
  | 0, Q => Q ![]
  | a+1, Q => dens (fun r : K => ¬ CoinDm ε a (fun x => Q (Fin.cons r x))) ≤ ε

theorem coinDm_true (hε : 0 ≤ ε) : ∀ (a : ℕ) (Q : (Fin a → K) → Prop), (∀ x, Q x) → CoinDm ε a Q
  | 0, _, h => h _
  | a+1, Q, h => by
      unfold CoinDm; rw [dens_false]; · exact hε
      exact fun r => not_not.2 (coinDm_true hε a _ fun x => h _)

theorem lin_coins {D : ℕ} : ∀ (a : ℕ) (W : (Fin a → K) → K) (z : V) (Q : (Fin a → K) → Prop),
    CoinDm ε a Q → Dm ε (fun o => Q o.1) (lin D a W z)
  | 0, _, _, _, h => fun _ => dm_check.2 fun _ => h
  | a+1, _, _, _, h => fun _ => dm_check.2 fun _ => dm_coin_of_bad _ h fun _ hr =>
      Dm.bind (fun _ ho => ho) (lin_coins a _ _ _ (not_not.1 hr))

/-- Mix: claims s_b = z_b, b ≤ n, become one after a coin mu -/
theorem mix_tight {α : Type} {n : ℕ} (hε : (n:ℝ) / Fintype.card K ≤ ε) (s z : Fin (n+1) → V)
    (k : K → Frag α) (Tr : α → Prop) (hk : ∀ mu : K, TightAt ε (k mu) (ev s mu = ev z mu) Tr) :
    TightAt ε (coin K k) (s = z) Tr :=
  ⟨fun h mu => (hk mu).1 (by rw [h]),
   fun h => dm_coin_of_bad _ ((dens_ev_eq h).trans hε) fun mu hm => (hk mu).2 hm⟩

theorem wsum_ev {n : ℕ} (W : Fin n → (Fin a → K) → K) (u : (Fin a → Bool) → V) (mu : K) :
    wsum (fun x => ev (fun b => W b x) mu) u = ev (fun b => wsum (W b) u) mu := by
  simp only [wsum, ev, Finset.sum_smul, Finset.smul_sum, smul_eq_mul, mul_smul]
  exact Finset.sum_comm

/-- Mix then LIN; Wmu need only agree with sum mu^b W_b on Boolean rows (as Syn_mu does) -/
theorem mix_lin_tight {D n : ℕ} (h1 : ((D:ℝ)+1) / Fintype.card K ≤ ε)
    (h2 : (n:ℝ) / Fintype.card K ≤ ε) (W : Fin (n+1) → (Fin a → K) → K) (z : Fin (n+1) → V)
    (Wmu : K → (Fin a → K) → K) (hd : ∀ mu, IndDeg D (Wmu mu))
    (hW : ∀ mu y, Wmu mu (bv y) = ev (fun b => W b (bv y)) mu) (u : (Fin a → Bool) → V) :
    TightAt ε (coin K fun mu => lin D a (Wmu mu) (ev z mu)) (∀ b, wsum (W b) u = z b)
      (fun o => ext u o.1 = o.2) := by
  rw [← funext_iff]
  refine mix_tight h2 _ z _ _ fun mu => ?_
  convert lin_tight h1 a _ (hd mu) (ev z mu) u using 2
  rw [← wsum_ev]; simp only [wsum, hW]

/-- non-vacuity: K = ZMod 5, D = 1, ε = 2/5 < 1 -/
example : haveI := Fact.mk (by norm_num : Nat.Prime 5)
    ((1:ℕ) + 1 : ℝ) / Fintype.card (ZMod 5) < 1 ∧ IndDeg 1 (fun x : Fin 2 → ZMod 5 => x 0) := by
  haveI := Fact.mk (by norm_num : Nat.Prime 5)
  refine ⟨by norm_num, ?_⟩
  simpa using indDeg_of_totalDegree (K := ZMod 5) (MvPolynomial.X (0 : Fin 2)) (by simp)

#print axioms lin_tight
#print axioms lin_coins
#print axioms mix_lin_tight
#print axioms indDeg_of_totalDegree
end IncrementalProofs
