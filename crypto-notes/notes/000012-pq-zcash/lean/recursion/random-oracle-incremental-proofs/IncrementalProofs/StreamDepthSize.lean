import IncrementalProofs.ArithmeticCircuits
import IncrementalProofs.BlockCube
import IncrementalProofs.RunFamilies
/-! Stream forms with depth and size: tables u(y) = sum_(t: y(t)=y) A(t) Λ(1,row_t); LIN and SC messages. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] {I W Cq : Type} [AddCommGroup W] [Module K W]
  [AddCommGroup Cq] [Module K Cq] {m : ℕ} {row : I → (Fin m → Bool) → W}
  {M M' E E' : Type} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E']

/-- x_i = sum_t sum_(a<N) G(t)_a Λ_a(row_t): G has a circuit on the bits of t, Λ_a are fixed -/
def SX (K : Type) [Field K] [Module K W] [Module K M] (row : I → (Fin m → Bool) → W) (d s N : ℕ)
    (x : I → M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : (Fin m → Bool) → ι → K) (Λ : ι → W →ₗ[K] M), Fintype.card ι ≤ N ∧
    Nx K (bv : _ → _ → K) d s G ∧ ∀ i, x i = ∑ t, ∑ a, G t a • Λ a (row i t)
/-- the two stream forms, with bounds -/
inductive StrmX (K : Type) [Field K] [Module K W] [Module K Cq] (q : W → Cq)
    (row : I → (Fin m → Bool) → W) (d s N : ℕ) : ∀ M : Type, (I → M) → Prop
  | lin (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] [MsgSpace K M] (x : I → M) :
      SX K row d s N x → StrmX K q row d s N M x
  | line (A : (Fin m → Bool) → K) (b : Fin m) (th : Ten K m) (x : I → Fin 3 → Cq) :
      Nx K (bv : _ → _ → K) d s A →
      (∀ i X, ev (x i) X = S q m (b+1) (fun t => A t • row i t) (Function.update th b (ln X))) →
      StrmX K q row d s N (Fin 3 → Cq) x
theorem SX.map {d s N} {x : I → M} (φ : M →ₗ[K] M') : SX K row d s N x → SX K row d s N fun i => φ (x i)
  | ⟨ι, f, G, Λ, a, b, c⟩ => ⟨ι, f, G, fun a => φ.comp (Λ a), a, b, fun i => by simp [c]⟩

variable {Y Y' : Type} [Fintype Y] [Fintype Y'] {emb : Y → E} {emb' : Y' → E'} {N N' d s k : ℕ}
def Rep (K : Type) [Field K] [Module K W] [Module K M] [Module K E] (row : I → (Fin m → Bool) → W)
    (N : ℕ) (emb : Y → E) (d s k : ℕ) (u : I → Y → M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (yy : ι → (Fin m → Bool) → Y) (G : ι → (Fin m → Bool) → K)
    (Λ : ι → W →ₗ[K] M), Fintype.card ι ≤ N ∧
    (∀ a, Nx K (bv : _ → _ → K) d s (fun t => emb (yy a t)) ∧ PF K (bv : _ → _ → K) d s k (G a)) ∧
    ∀ i y, u i y = ∑ a, ∑ t, (if yy a t = y then G a t else 0) • Λ a (row i t)
/-- one move of the index: y ↦ g(y), with a factor -/
def Op (K : Type) [Field K] [Module K E] [Module K E'] (emb : Y → E) (emb' : Y' → E') (d s k : ℕ)
    (g : Y → Y') (fac : Y → K) : Prop := Nx K emb d s (fun y => emb' (g y)) ∧ PF K emb d s k fac

theorem rep_sum {ι : Type} [Fintype ι] (yy : ι → (Fin m → Bool) → Y) (G : ι → (Fin m → Bool) → K)
    (v : ι → (Fin m → Bool) → M) (w : Y → K) :
    ∑ y, w y • ∑ a, ∑ t, (if yy a t = y then G a t else 0) • v a t =
      ∑ a, ∑ t, (G a t * w (yy a t)) • v a t := by
  simp only [smul_sum]
  rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun t _ => ?_
  simp [smul_smul, mul_comm]

namespace Rep
theorem op {u : I → Y → M} {u' : I → Y' → M} {dg sg kg g fac} (o : Op K emb emb' dg sg kg g fac)
    (hu : ∀ i y', u' i y' = ∑ y, (if g y = y' then fac y else 0) • u i y) :
    Rep K row N emb d s k u → Rep K row N emb' (d + dg) (s + sg) (k + kg) u'
  | ⟨ι, f, yy, G, Λ, a, b, c⟩ => ⟨ι, f, fun a t => g (yy a t), fun a t => G a t * fac (yy a t), Λ, a,
      fun a => ⟨(b a).1.comp (o.1.pull (yy a)),
        ((b a).2.mono (by omega) (by omega) le_rfl).mul (o.2.comp (yy a) (b a).1)⟩,
      fun i y => by simp only [hu, c, rep_sum, mul_ite, mul_zero]⟩
theorem mono {u : I → Y → M} {d' s' k'} (hN : N ≤ N') (hd : d ≤ d') (hs : s ≤ s') (hk : k ≤ k') :
    Rep K row N emb d s k u → Rep K row N' emb d' s' k' u
  | ⟨ι, f, yy, G, Λ, a, b, c⟩ => ⟨ι, f, yy, G, Λ, a.trans hN,
      fun a => ⟨(b a).1.mono hd hs, (b a).2.mono hd hs hk⟩, c⟩
theorem map {u : I → Y → M} (φ : M →ₗ[K] M') :
    Rep K row N emb d s k u → Rep K row N emb d s k fun i y => φ (u i y)
  | ⟨ι, f, yy, G, Λ, a, b, c⟩ => ⟨ι, f, yy, G, fun a => φ.comp (Λ a), a, b, fun i y => by
      simp only [c, map_sum, map_smul, LinearMap.comp_apply]⟩
theorem of_eq {u u' : I → Y → M} (h : Rep K row N emb d s k u) (e : ∀ i y, u i y = u' i y) :
    Rep K row N emb d s k u' := (funext fun i => funext (e i) : u = u') ▸ h
theorem pi {J : Type} [Fintype J] {u : I → Y → J → M} (h : ∀ j, Rep K row 1 emb d s k fun i y => u i y j) :
    Rep K row (Fintype.card J) emb d s k u := by
  choose ι f yy G Λ a b c using h
  simp only [] at c
  refine ⟨Σ j, ι j, inferInstance, fun x => yy x.1 x.2, fun x => G x.1 x.2,
    fun x => (LinearMap.single K (fun _ => M) x.1).comp (Λ x.1 x.2), ?_, fun x => b x.1 x.2, fun i y => ?_⟩
  · rw [Fintype.card_sigma]; simpa using sum_le_card_nsmul univ _ 1 fun j _ => a j
  · funext j
    rw [Fintype.sum_sigma, Finset.sum_apply, sum_eq_single j, c]
    · simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.comp_apply, LinearMap.single_apply,
        Pi.single_eq_same]
    · intro j' _ h
      simp only [Finset.sum_apply, Pi.smul_apply, LinearMap.comp_apply, LinearMap.single_apply,
        Pi.single_eq_of_ne h.symm, smul_zero, sum_const_zero]
    · simp
theorem base (e : (Fin m → Bool) ≃ Y) (h : Nx K (bv : _ → _ → K) 0 0 fun t => emb (e t)) :
    Rep K row 1 emb 0 0 0 fun i y => row i (e.symm y) :=
  ⟨Unit, inferInstance, fun _ => e, fun _ _ => 1, fun _ => LinearMap.id, by simp,
    fun _ => ⟨h, PF.const 1⟩, fun i y => by simp [← e.eq_symm_apply]⟩
end Rep

/-- uniform bounds: tables (N terms, depth d, size s, ≤ km factors), weights (≤ NK, depth dw, size sw) -/
structure Bd (m : ℕ) where
  (N d s km NK dw sw : ℕ)
  h : Nat.clog 2 km ≤ dw
  h1 : 1 ≤ NK
def Bd.DD (B : Bd m) := B.d + B.dw + 1
def Bd.SS (B : Bd m) := B.N * B.NK * (B.km * B.s + B.km + (B.s + B.sw) + 1)
def Bd.NN (B : Bd m) := B.N * B.NK
abbrev Bd.C (B : Bd m) (K : Type) [Field K] [Module K W] [Module K Cq] (q : W → Cq)
  (row : I → (Fin m → Bool) → W) := StrmX K q row B.DD B.SS B.NN
variable {B : Bd m}

theorem Rep.msg {u : I → Y → M} {J : Type} [Fintype J] (hJ : Fintype.card J ≤ B.NK) (hk : k ≤ B.km)
    {ω : J → Y → K} (hω : ∀ j, Nx K emb B.dw B.sw (ω j)) :
    Rep K row B.N emb B.d B.s k u → SX K row B.DD B.SS B.NN fun i j => ip (ω j) (u i)
  | ⟨ι, f, yy, G, Λ, a, b, c⟩ => by
    have hc : Fintype.card (ι × J) ≤ B.N * B.NK := by rw [Fintype.card_prod]; gcongr
    refine ⟨ι × J, inferInstance, fun t x => G x.1 t * ω x.2 (yy x.1 t),
      fun x => (LinearMap.single K (fun _ => M) x.2).comp (Λ x.1), hc,
      (Nx.pi (f := fun t (x : ι × J) => G x.1 t * ω x.2 (yy x.1 t)) fun x => (((b x.1).2.mono le_rfl le_rfl hk).nx.mono (Nat.add_le_add_left B.h _) le_rfl).mul
        ((b x.1).1.comp ((hω x.2).pull (yy x.1)))).mono le_rfl (Nat.mul_le_mul_right _ hc), fun i => ?_⟩
    funext j
    simp only [ip, c, rep_sum, Finset.sum_apply, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
    simp [Pi.single_apply]
theorem Rep.msg1 {u : I → Y → M} (hk : k ≤ B.km) {ω : Y → K} (hω : Nx K emb B.dw B.sw ω)
    (h : Rep K row B.N emb B.d B.s k u) : SX K row B.DD B.SS B.NN fun i => ip ω (u i) :=
  (h.msg (J := Unit) B.h1 hk fun _ => hω).map (LinearMap.proj ())

theorem nx_bit {a : ℕ} (i : Fin a) (x y : K) :
    Nx K (bv : _ → Fin a → K) 0 0 fun t => if t i then x else y :=
  (((Nx.refl.app i).smul (x - y)).add (Nx.const (s := 0) y)).of_eq fun t => by
    unfold bv; split_ifs <;> simp
theorem Rep.fold1 {a : ℕ} {u : I → (Fin (a+1) → Bool) → M} (r : K)
    (h : Rep K row N (bv : _ → _ → K) d s k u) :
    Rep K row N (bv : _ → _ → K) d s (k+1) fun i => fold1 r (u i) :=
  h.op (dg := 0) (sg := 0) (g := Fin.tail) (fac := fun y => if y 0 then r else 1 - r)
    ⟨Nx.pi0 fun i => Nx.refl.app i.succ, PF.one (nx_bit 0 _ _)⟩ fun i y => by
      simp [sum_cons, IncrementalProofs.fold1, sum_add_distrib]
theorem Rep.last {u : I → (Fin 0 → Bool) → M} (hk : k ≤ B.km)
    (h : Rep K row B.N (bv : _ → _ → K) B.d B.s k u) : SX K row B.DD B.SS B.NN fun i => u i ![] := by
  convert h.msg1 hk (Nx.const (1:K)) using 2
  simp only [ip, univ_unique, sum_singleton, one_smul]; congr

theorem interp {D : ℕ} (hK : D + 1 ≤ Fintype.card K) : ∃ (X : Fin (D+1) → K)
    (φ : (Fin (D+1) → M) →ₗ[K] (Fin (D+1) → M)), ∀ p, φ (fun j => ev p (X j)) = p := by
  obtain ⟨X⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (D+1)) (β := K) (by simpa using hK)
  let e : (Fin (D+1) → M) →ₗ[K] (Fin (D+1) → M) :=
    LinearMap.pi fun j => ∑ i : Fin (D+1), X j ^ (i : ℕ) • LinearMap.proj i
  have he : ∀ p, e p = fun j => ev p (X j) := fun p => by funext j; simp [e, ev]
  obtain ⟨φ, hφ⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun p q h => by
    by_contra hn
    have a := card_ev_eq (K := K) hn
    have b : (univ.map X).card ≤ _ := le_trans (card_le_card fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_map.1 hx
      rw [he, he] at h
      exact mem_filter.2 ⟨mem_univ _, congrFun h j⟩) a
    simp at b)
  exact ⟨X, φ, fun p => by rw [← he]; exact LinearMap.congr_fun hφ p⟩

variable {q : W → Cq} [Module.Finite K M] [MsgSpace K M]
theorem lin_famX {D dV sV : ℕ} (hK : D + 2 ≤ Fintype.card K) (hD : D + 2 ≤ B.NK) (h1 : dV + 1 ≤ B.dw)
    (h2 : sV + 1 ≤ B.sw) (a : ℕ) : ∀ (V : (Fin a → K) → K) (_ : IndDeg D V) (_ : Nx K id dV sV V) (k)
    (u : I → (Fin a → Bool) → M) (_ : Rep K row B.N (bv : _ → _ → K) B.d B.s k u) (_ : k + a ≤ B.km)
    (z : I → M) (_ : ∀ i, wsum V (u i) = z i),
    Fam (B.C K q row) (fun o => ∃ r, o = fun i => (r, ext (u i) r)) (fun i => lin D a V (z i)) := by
  induction a with
  | zero =>
      intro V _ _ k u hu hk z hz
      refine Fam.msg M (fun i z' => check (V ![] • z' = z i) (ret (![], z'))) (fun i => u i ![])
        (.lin _ _ (hu.last hk)) (Fam.check (fun i => ?_) (.ret _ ⟨![], funext fun i => ?_⟩))
      · rw [← hz i]; simp only [wsum, univ_unique, sum_singleton]
        congr; exact Subsingleton.elim _ _
      · rw [ext_zero_dim _ _ ![]]
  | succ a ih =>
      intro V hV hX k u hu hk z hz
      have hp : ∀ i, PD (D+1) (fun X => wsum (fun x => V (Fin.cons X x)) (fold1 X (u i))) := fun i =>
        PD.sum _ fun y _ => (hV.head _).smul (PD.line _ _)
      choose p hp using hp
      have hc : ∀ r : K, Nx K id dV sV fun x : Fin a → K => V (Fin.cons r x) := fun r =>
        Nx.comp0 (Nx.pi0 fun i => Fin.cases (Nx.const r) (fun i => Nx.refl.app i) i)
          (hX.pull fun x : Fin a → K => Fin.cons r x)
      obtain ⟨X, φ, hφ⟩ := interp (M := M) hK
      have hm := (hu.msg (J := Fin (D+2)) (by simpa using hD) (by omega)
        (ω := fun j y => V (Fin.cons (X j) (bv (Fin.tail y))) * if y 0 then X j else 1 - X j) fun j =>
          ((Nx.comp0 (Nx.pi0 (f := fun y : Fin (a+1) → Bool => (bv (Fin.tail y) : Fin a → K))
            fun i => Nx.refl.app i.succ)
            ((hc (X j)).pull fun y : Fin (a+1) → Bool => bv (Fin.tail y))).mul
            ((nx_bit 0 _ _).mono (Nat.zero_le _) le_rfl)).mono h1 h2).map φ
      refine Fam.msg _ (fun i p => check (ev p (0:K) + ev p (1:K) = z i)
        (coin K fun r => (lin D a (fun x => V (Fin.cons r x)) (ev p r)).bind
          fun o => ret ((Fin.cons r o.1 : Fin (a+1) → K), o.2))) p (.lin _ _ ?_)
        (Fam.check (fun i => ?_) (.coin K _ fun r => ?_))
      · convert hm using 2 with i
        rw [← hφ (p i)]; congr 1; funext j
        rw [← hp]; simp [ip, wsum, sum_cons, fold1, smul_smul]
      · rw [← hp, ← hp, ← hz]; simp [wsum, sum_cons, bv_cons, fold1, sum_add_distrib]
      · refine Fam.bind (ih _ (hV.tail r) (hc r) _ _ (hu.fold1 r) (by omega) _ fun i => hp i r) ?_
        rintro _ ⟨ρ, rfl⟩
        exact .ret _ ⟨Fin.cons r ρ, funext fun i => by rw [ext_cons]⟩

theorem sc0_famC {C : ∀ M : Type, (I → M) → Prop} (hq : Quad K q) (a : ℕ) : ∀ (th : Ten K a)
    (U : I → (Fin a → Bool) → W) (_ : ∀ r : Fin a → K, C W fun i => ext (U i) r)
    (_ : ∀ (b : Fin a) th (x : I → Fin 3 → Cq),
      (∀ i (X : K), ev (x i) X = S q a (b+1) (U i) (Function.update th b (ln X))) → C _ x)
    (y : I → Cq) (_ : ∀ i, tsum' th (fun t => q (U i t)) = y i),
    Fam C (fun o => ∃ r, o = fun i => (r, ext (U i) r)) (fun i => sc0 q a th (y i)) := by
  induction a with
  | zero =>
      intro th U hU _ y hy
      refine Fam.msg W (fun i G => check (q G = y i) (ret (![], G))) _ (hU ![])
        (Fam.check (fun i => ?_) (.ret _ ⟨![], rfl⟩))
      rw [← hy, tsum_zero, ext_zero_dim _ _ ![]]
  | succ a ih =>
      intro th U hU hL y hy
      have := fun i => pd_line hq (a+1) 0 (U i) th
      choose p hp using this
      have hp' : ∀ i (X : K), ev (p i) X = tsum' (Fin.tail th) fun t => q (fold1 X (U i) t) := fun i X => by
        rw [← hp]; simp only [Fin.val_zero, S, Function.update_self, Fin.tail_update_zero]; rfl
      refine Fam.msg _ (fun i p => check (th 0 false • ev p (0:K) + th 0 true • ev p (1:K) = y i)
        (coin K fun r => (sc0 q a (Fin.tail th) (ev p r)).bind
          fun o => ret ((Fin.cons r o.1 : Fin (a+1) → K), o.2))) p (hL 0 th p fun i X => (hp i X).symm)
        (Fam.check (fun i => ?_) (.coin K _ fun r => ?_))
      · rw [hp', hp', ← hy, tsum_succ]
        simp [tsum', foldT, fold1, smul_sum, sum_add_distrib, smul_smul, mul_comm]
      · refine Fam.bind (ih _ (fun i => fold1 r (U i))
          (fun ρ => by simpa only [ext_cons] using hU (Fin.cons r ρ)) (fun b th' x hx => ?_) _
          fun i => (hp' i r).symm) ?_
        · refine hL b.succ (Fin.cons (ln r) th') x fun i X => ?_
          rw [hx, ← Fin.cons_update, Fin.val_succ, S]; rfl
        · rintro _ ⟨ρ, rfl⟩
          exact .ret _ ⟨Fin.cons r ρ, funext fun i => by rw [ext_cons]⟩
#print axioms lin_famX
end IncrementalProofs
