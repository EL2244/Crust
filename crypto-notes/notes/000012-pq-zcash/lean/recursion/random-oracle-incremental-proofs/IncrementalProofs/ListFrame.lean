import IncrementalProofs.CheaterMixture
import IncrementalProofs.FreshPointHit
/-! The list frame, with S = 2KM and b = v/K. -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option synthInstance.maxSize 4096
namespace IncrementalProofs
open Law Real Rev
attribute [local irreducible] Law.pr Law.prod Law.unif Law.pi in
/-- decoy_miss_core for the columns, with run (i,a) holding its own V coins -/
theorem decoy_miss_coins {Mu Gc P : Type} [Fintype Gc] {K M : ℕ} [NeZero K] [Fintype Mu] (ν : Fin K → Law Mu)
    (γ : Law Gc) (pts : Fin K → Fin M → (Fin K → Mu) → Gc → Finset P) (vp : (Fin K → Mu) → Gc → Finset P)
    {v : ℕ} (hv : ∀ m g, (vp m g).card ≤ v) (as : Fin M) :
    ((unif (Fin K)).prod ((Law.pi ν).prod (Law.pi fun _ : Fin M => (Law.pi ν).prod γ))).pr (fun x =>
      ∃ y ∈ vp (upTo x.1 x.2.1 (x.2.2 as).1) (x.2.2 as).2,
        (∃ a < as, y ∈ pts x.1 a (upTo x.1 x.2.1 (x.2.2 a).1) (x.2.2 a).2) ∧
        ∀ i < x.1, ∀ a, y ∉ pts i a (upTo i x.2.1 (x.2.2 a).1) (x.2.2 a).2) ≤ v / K := by
  have core := decoy_miss_core (K := K)
    (((Law.pi ν).prod γ).prod (Law.pi fun _ : Fin M => (Law.pi ν).prod γ))
    (fun w => vp w.1.1 w.1.2) v (fun _ => hv _ _)
    (fun w i => {y | ∃ a < as, y ∈ pts i a (upTo i w.1.1 (w.2 a).1) (w.2 a).2})
    (fun w j => {y | ∃ i < j, ∃ a < as, y ∈ pts i a (upTo i w.1.1 (w.2 a).1) (w.2 a).2})
    fun _ _ k hk _ hy => ⟨k, hk, hy⟩
  have p1 := Push.right (unif (Fin K)) fun j =>
    (((Push.assoc (Law.pi ν) _ _).trans (Push.right (Law.pi ν) fun _ =>
      push_split (fun _ : Fin M => (Law.pi ν).prod γ) as)).trans (re1 _ _ _ _)).trans
      (Push.left _ (Push.left γ (push_upTo ν j)))
  dsimp only at p1
  have p0 := Push.right (unif (Fin K)) fun _ => Push.fst
    ((Law.pi ν).prod (Law.pi fun _ : Fin M => (Law.pi ν).prod γ)) ((Law.pi ν).prod γ)
  refine (p0 _).symm.trans_le (le_trans (pr_mono _ ?_) ((p1 _).trans_le core))
  rintro ⟨j, ⟨mu, nu⟩, r⟩ ⟨y, hy, ⟨a, ha, h1⟩, h2⟩
  clear p0 p1 core
  dsimp only at *
  have e : ∀ i ≤ j, ∀ n, upTo i (upTo j mu (nu as).1) n = upTo i mu n := by
    intro i hi n; funext k
    by_cases h : k ≤ i <;> simp [upTo, h]
    exact fun h' => absurd (h.trans hi) (not_le.2 h')
  refine ⟨y, hy, ⟨a, ha, ?_⟩, ?_⟩
  · simp only [Function.update_of_ne ha.ne]
    rwa [e j le_rfl]
  · rintro ⟨i, hi, b, hb, h3⟩
    simp only [Function.update_of_ne hb.ne] at h3
    refine h2 i hi b ?_
    rwa [e i hi.le] at h3

theorem pr_prod_le2 {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B) (p : A → B → Prop) {δ : ℝ}
    (h : ∀ x, ν.pr (p x) ≤ δ) : (μ.prod ν).pr (fun z => p z.1 z.2) ≤ δ := pr_prod_le _ _ _ h
theorem Comp.pi {D β ι : Type} {Ω : D → Type} [Fintype ι] [Nonempty β] {g : ι → (∀ y, Ω y) → β} {v}
    (h : ∀ i, Comp (g i) v) : Comp (fun O i => g i O) (Fintype.card ι * v) := by
  have : ∀ s : Finset ι, Comp (fun O i => if i ∈ s then g i O else Classical.arbitrary β) (s.card * v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (Comp.const (fun _ => Classical.arbitrary β) _).of le_rfl fun _ => by simp
    | insert a s ha ih =>
      refine (ih.bind fun f => (h a).map (Function.update f a)).of
        (by rw [Finset.card_insert_of_notMem ha, add_mul]; omega) fun O => funext fun i => ?_
      by_cases e : i = a
      · subst e; simp
      · simp [e]
  exact (this Finset.univ).of le_rfl fun _ => by simp
theorem Loc.Tree.all {D Ω α ι : Type} [Fintype ι] {A : ι → Loc D Ω α} {t} (h : ∀ i, (A i).Tree t) :
    (Loc.all A).Tree (Fintype.card ι * t) :=
  (Cov.ex (P := fun n O p => ∃ hn : n < Fintype.card ι, p ∈ (A ((Fintype.equivFin ι).symm ⟨n, hn⟩)).pts O) _
    fun n hn => (h ((Fintype.equivFin ι).symm ⟨n, hn⟩)).mono le_rfl fun _ _ g => g.2).mono le_rfl
    fun _ _ g => by
      obtain ⟨i, _, g⟩ := Finset.mem_biUnion.1 g
      exact ⟨_, (Fintype.equivFin ι i).2, (Fintype.equivFin ι i).2, by simpa using g⟩

/-- the model, list form; w(x) is inside mak -/
structure Mrg (X Co Pi Gc Vc Z D Ω : Type) (K m t v : ℕ) where
  mak : Fin K → X → Co → (D → Ω) → Pi
  glue : (Fin K → X × Pi) → Gc → Loc D Ω Z
  V : (Fin K → X) → Z → Vc → Loc D Ω Prop
  hm : ∀ i x c, Comp (Ω := fun _ => Ω) (mak i x c) m
  hg : ∀ μ g, (glue μ g).Tree t
  hV : ∀ xs z c, (V xs z c).Tree t
  hr : ∀ μ g xs c, ((glue μ g).bind fun z => V xs z c).Tree t
  hv : ∀ xs z c O, ((V xs z c).pts O).card ≤ v
namespace Mrg
variable {X Co Pi Gc Vc Z D Ω : Type} {K m t v : ℕ} [Fintype X] [Fintype Co] [Fintype Pi] [Nonempty Pi]
  [Fintype Gc] [Fintype Vc] [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero K] (G : Mrg X Co Pi Gc Vc Z D Ω K m t v)
  (ξ : Law X) (κ : Law Co) (γ : Law Gc) (β : Law Vc) (Fl : Finset X) (ne : Fl.Nonempty) (M : ℕ) [NeZero M]
noncomputable def run (μ : Fin K → X × Pi) (g c) := (G.glue μ g).bind fun z => G.V (fun i => (μ i).1) z c
def msg (O : D → Ω) (u : Fin K → X × Co) (i : Fin K) : X × Pi := ((u i).1, G.mak i (u i).1 (u i).2 O)
noncomputable def frm : Frm (Fin K × (Fin K → X) × (Fin M → (Fin K → X) × Gc) × (Fin K → Fin M → Vc))
    ((Fin K → Co) × (Fin M → Fin K → Co)) ((Fin K → Pi) × (Fin M → Fin K → Pi)) X Co Pi Vc Z D Ω M t where
  ζ := (unif _).prod ((Law.pi fun _ => ξ).prod ((Law.pi fun _ => (Law.pi fun _ => ξ).prod γ).prod
    (Law.pi fun _ => Law.pi fun _ => β)))
  κ0 := (Law.pi fun _ => κ).prod (Law.pi fun _ => Law.pi fun _ => κ)
  y w := (fun i => G.mak i (w.1.2.1 i) (w.2.1.1 i) w.2.2,
    fun a i => G.mak i ((w.1.2.2.1 a).1 i) (w.2.1.2 a i) w.2.2)
  T ρ := Loc.all fun q : {q : Fin K × Fin M // q.1 < ρ.1.1.1} =>
    G.run (upTo q.1.1 (fun i => (ρ.1.1.2.1 i, ρ.2.1 i)) fun i => ((ρ.1.1.2.2.1 q.1.2).1 i, ρ.2.2 q.1.2 i))
      (ρ.1.1.2.2.1 q.1.2).2 (ρ.1.1.2.2.2 q.1.1 q.1.2)
  ξ := ξ
  κ := κ
  β := β
  mak z := G.mak z.1
  glue f a x pf := G.glue (upTo f.1.1 (Function.update (fun i => (f.1.2.1 i, f.2.1 i)) f.1.1 (x, pf))
    fun i => ((f.1.2.2.1 a).1 i, f.2.2 a i)) (f.1.2.2.1 a).2
  V z a x := G.V (upTo z.1 (Function.update z.2.1 z.1 x) (z.2.2.1 a).1)
  tree _ _ _ _ _ := G.hr _ _ _ _
  Fl := Fl
  ne := ne
theorem cost : (G.frm ξ κ γ β Fl ne M).Cost (2 * K * M) m where
  y z c := ((Comp.pi fun i => G.hm i (z.2.1 i) (c.1 i)).bind fun f => (Comp.pi fun a => Comp.pi fun i =>
    G.hm i ((z.2.2.1 a).1 i) (c.2 a i)).map (f, ·)).of (by
      have := Nat.mul_le_mul_right (K * m) (NeZero.one_le (n := M)); simp; nlinarith) fun _ => rfl
  T ρ := (Loc.Tree.all fun _ => G.hr _ _ _ _).mono (Nat.mul_le_mul_right _
    ((Fintype.card_subtype_le _).trans (by simp; nlinarith))) fun _ _ => id
  mak z := G.hm z.1
  glue _ _ _ _ := G.hg _ _
  V _ _ _ _ _ := G.hV _ _ _

variable {F : Type} {n : ℕ} [Field F] [Fintype F] (e : F ≃ (Fin (M * t) → Ω)) (ι : Fin (2 ^ n) ↪ F)
theorem good_ge {g : ℝ} (hγ : ((β.prod (RO D Ω)).prod ((Law.pi fun _ => ξ.prod κ).prod γ)).pr
      (fun z => ¬ (G.run (G.msg z.1.2 z.2.1) z.2.2 z.1.1).run z.1.2) ≤ g) (as : Fin M) :
    let P := (G.frm ξ κ γ β Fl ne M).cfg e ι
    1 - (g + v / K) ≤ ((P.lc.prod P.ξ).prod (P.κ.prod P.μ0)).pr (P.good as) := by
  intro P
  let lu := Law.pi fun _ : Fin K => ξ.prod κ
  let lc := Law.pi fun _ : Fin M => β
  let lcol := Law.pi fun _ : Fin M => lu.prod γ
  let lpc := Law.pi fun _ : Fin K => lc
  have p1 := Push.left (κ.prod P.μ0) (Push.left ξ (push_update (fun _ : Fin M => β) as))
  have p2 : Push (((lc.prod β).prod ξ).prod (κ.prod P.μ0)) ((β.prod (RO D Ω)).prod ((unif (Fin K)).prod
      ((lpc.prod lc).prod ((lu.prod (ξ.prod κ)).prod lcol)))) fun z =>
      ((z.1.1.2, z.2.2.2.2), z.2.2.1.1, (z.2.2.1.2.2.2, z.1.1.1),
        (fun i => (z.2.2.1.2.1 i, z.2.2.2.1.1 i), z.1.2, z.2.1),
        fun a => (fun i => ((z.2.2.1.2.2.1 a).1 i, z.2.2.2.1.2 a i), (z.2.2.1.2.2.1 a).2)) :=
    Push.equiv ⟨_, fun y => (((y.2.2.1.2, y.1.1), y.2.2.2.1.2.1), y.2.2.2.1.2.2,
      (y.2.1, fun i => (y.2.2.2.1.1 i).1, fun a => (fun i => ((y.2.2.2.2 a).1 i).1, (y.2.2.2.2 a).2), y.2.2.1.1),
      (fun i => (y.2.2.2.1.1 i).2, fun a i => ((y.2.2.2.2 a).1 i).2), y.1.2), fun _ => rfl, fun _ => rfl⟩
      fun z => by
        simp only [P, Frm.cfg, Frm.cfg0, frm, lu, lc, lcol, lpc, Law.prod, Law.pi, Equiv.coe_fn_mk,
          Finset.prod_mul_distrib]
        ring
  have p3 := p2.trans (Push.right (β.prod (RO D Ω)) fun _ => Push.right (unif (Fin K)) fun j =>
    (push_update (fun _ : Fin K => lc) j).both (Push.left lcol (push_update (fun _ => ξ.prod κ) j)))
  have p4 : Push ((β.prod (RO D Ω)).prod ((unif (Fin K)).prod (lpc.prod (lu.prod lcol))))
      (((β.prod (RO D Ω)).prod lpc).prod ((unif (Fin K)).prod (lu.prod lcol)))
      fun z => ((z.1, z.2.2.1), z.2.1, z.2.2.2) :=
    Push.equiv ⟨_, fun y => (y.1.1, y.2.1, y.1.2, y.2.2), fun _ => rfl, fun _ => rfl⟩ fun z => by
      simp only [Law.prod, Equiv.coe_fn_mk]; ring
  have miss := ((p3.trans p4) _).trans_le (pr_prod_le2 _ _ _ fun y => decoy_miss_coins (fun _ => ξ.prod κ) γ
    (fun i a u g => (G.run (G.msg y.1.2 u) g (y.2 i a)).pts y.1.2)
    (fun u g => (G.V (fun i => (u i).1) ((G.glue (G.msg y.1.2 u) g).run y.1.2) y.1.1).pts y.1.2)
    (fun _ _ => G.hv _ _ _ _) as)
  have p5 : Push (lu.prod (lu.prod γ)) ((lu.prod lu).prod γ) fun z => ((z.1, z.2.1), z.2.2) :=
    Push.equiv (Equiv.prodAssoc _ _ _).symm fun _ => mul_assoc _ _ _
  have rej := ((p3.trans (Push.right (β.prod (RO D Ω)) fun _ => (Push.right (unif (Fin K)) fun j =>
    (((Push.snd lpc _).trans (Push.right lu fun _ => push_eval (fun _ => lu.prod γ) as)).trans p5).trans
      (Push.left γ (push_upTo _ j))).trans (Push.snd _ _))) _).trans_le hγ
  have := (p1 fun z => ¬ P.good as z).symm.trans_le
    (le_trans (pr_mono _ ?_) ((pr_or _ _ _).trans (add_le_add rej miss)))
  · rw [pr_not] at this
    exact sub_le_comm.1 this
  clear p1 p2 p3 p4 p5 miss rej hγ
  rintro ⟨⟨⟨c, vc⟩, x⟩, co, ⟨j, xs, col, pc⟩, ⟨cs, css⟩, O⟩ h
  dsimp only
  have e1 : ∀ a, G.msg O (upTo j (Function.update (fun i => (xs i, cs i)) j (x, co))
      fun i => ((col a).1 i, css a i)) = upTo j (Function.update
        (fun i => (xs i, G.mak i (xs i) (cs i) O)) j (x, G.mak j x co O))
        fun i => ((col a).1 i, G.mak i ((col a).1 i) (css a i) O) := by
    intro a; funext k
    by_cases h1 : k = j
    · subst h1; simp [msg, upTo]
    · by_cases h2 : k ≤ j <;> simp [msg, upTo, h1, h2]
  have e2 : ∀ {T} (b : Fin K → T) (b' : T) (b'' : Fin K → T) a, (fun k => (upTo j (Function.update
      (fun i => (xs i, b i)) j (x, b')) (fun i => ((col a).1 i, b'' i)) k).1) =
      upTo j (Function.update xs j x) (col a).1 := by
    intro T b b' b'' a; funext k
    by_cases h1 : k = j
    · subst h1; simp [upTo]
    · by_cases h2 : k ≤ j <;> simp [upTo, h1, h2]
  have e3 : ∀ i < j, ∀ a, G.msg O (upTo i (Function.update (fun i => (xs i, cs i)) j (x, co))
      fun i => ((col a).1 i, css a i)) = upTo i (fun i => (xs i, G.mak i (xs i) (cs i) O))
        fun i => ((col a).1 i, G.mak i ((col a).1 i) (css a i) O) := by
    intro i hi a; funext k
    by_cases h2 : k ≤ i
    · simp [msg, upTo, h2, (h2.trans_lt hi).ne]
    · simp [msg, upTo, h2]
  by_contra hc
  rw [not_or, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [run, e1, e2, Function.update_self] at h1 h2
  refine h ⟨?_, fun y hy hp => by_contra fun ht => h2 ⟨y, ?_, ?_, fun i hi a hq => ht ?_⟩⟩
  · simp only [Cfg.colm, Function.update_self]; exact h1
  · simp only [Function.update_self] at hy; exact hy
  · obtain ⟨a, ha, hp⟩ := (mem_pre _ _ _ _).1 hp
    have ha : a < as := ha
    simp only [Cfg.colm, Function.update_of_ne ha.ne] at hp
    exact ⟨a, ha, hp⟩
  · rw [e3 i hi, Function.update_of_ne hi.ne] at hq
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    refine Option.isSome_iff_exists.2 ⟨_, if_pos (Finset.mem_biUnion.2 ⟨⟨(i, a), hi⟩, Finset.mem_univ _, hq⟩)⟩

/-- up to the circuit: val is high on average over ξ, low on each false x (x ∈ Fl) -/
theorem value_gap {p : ℕ} {δ g ε : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5) (hM : (p + 1) / δ ^ 2 ≤ M) (ht : 3 ≤ t)
    (hp : Fintype.card Pi ≤ 2 ^ (p+1)) (hn : (2 * (p + 1) / δ + 1) / δ + logb 2 (1 / δ) ≤ n)
    (hγ : ((β.prod (RO D Ω)).prod ((Law.pi fun _ => ξ.prod κ).prod γ)).pr
      (fun z => ¬ (G.run (G.msg z.1.2 z.2.1) z.2.2 z.1.1).run z.1.2) ≤ g) (h0 : 0 ≤ ε)
    (hε : ∀ xs j, xs j ∈ Fl → ∀ A : Alg D (fun _ => Ω) Z,
      A.Depth (4 * (2*K*M) * m + (2*K*M) * t + 5 * (2*K*M) * M * t) →
      (β.prod (RO D Ω)).pr (fun y => (G.V xs (A.run y.2) y.1).run y.2) ≤ ε) :
    let P := (G.frm ξ κ γ β Fl ne M).cfg e ι
    1 - (g + v / K) - 5 * δ ≤ ∑ x, ξ.w x * P.val (2*K*M) x ∧ ∀ x ∈ Fl, P.val (2*K*M) x ≤ ε + 2 * δ := by
  have k1 := NeZero.one_le (n := K)
  have m1 := NeZero.one_le (n := M)
  have hS : M ≤ 2 * K * M := Nat.le_mul_of_pos_left _ (by omega)
  have hB : Fintype.card ((Fin K → Pi) × (Fin M → Fin K → Pi)) ≤ (2 ^ (p+1)) ^ (2*K*M) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by positivity) (by nlinarith))
  refine ⟨((G.frm ξ κ γ β Fl ne M).cut_cheat_bound e ι hδ h5 hM ht hS hp hB hn).1 ?_, fun x hx =>
    Frm.cut_soundness_bound e ι (G.cost ξ κ γ β Fl ne M) hδ h5 hM ht hS hp hB hn hx h0 fun z a =>
      hε _ z.1 (by simpa [upTo] using hx)⟩
  have M0 : (0:ℝ) < M := by exact_mod_cast m1
  rw [le_div_iff₀ M0]
  refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ _ fun a _ => G.good_ge ξ κ γ β Fl ne M e ι hγ a)
  simp [mul_comm]
/-- non-vacuity: V checks the list itself -/
example : Mrg Bool Unit Unit Unit Unit Unit Unit Bool 2 0 3 0 where
  mak _ _ _ _ := ()
  glue _ _ := .ret ()
  V xs _ _ := .ret (∀ i, xs i = true)
  hm _ _ _ := Comp.const _ _
  hg _ _ := Cov.none (by simp [Loc.ret])
  hV _ _ _ := Cov.none (by simp [Loc.ret])
  hr _ _ _ _ := Cov.none (by simp [Loc.ret, Loc.bind])
  hv _ _ _ _ := by simp [Loc.ret]
end Mrg
#print axioms Mrg.value_gap
end IncrementalProofs
