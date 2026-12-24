import Aggregate.Outer.Proof.Fold.Join
import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Proof.Opening.Weights
import Aggregate.Outer.Proof.Opening.Word
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace Complete

section Frame

variable {S T : Type} {δ : ℚ}

theorem nd_bind {κ : ENNReal} {R : S → Prop} {R' : T → Prop} {q : S → Prot T}
    (hq : ∀ s, R s → ¬ Doomed κ R' (q s)) : ∀ {p : Prot S}, ¬ Doomed κ R p → ¬ Doomed κ R' (p.bind q)
  | .done none, h => absurd trivial h
  | .done (some s), h => by
      simp only [Prot.bind]
      exact hq s (by simpa using h)
  | .send M k, h => by
      simp only [doomed_send, not_forall] at h
      obtain ⟨m, hm⟩ := h
      simp only [Prot.bind, doomed_send, not_forall]
      exact ⟨m, nd_bind hq hm⟩
  | .chal C μ k, h => by
      simp only [doomed_chal, not_le] at h
      simp only [Prot.bind, doomed_chal, not_le]
      exact lt_of_lt_of_le h (MeasureTheory.measure_mono fun c hc => nd_bind hq hc)

theorem nd_send {κ : ENNReal} {R : S → Prop} {M : Type} {k : M → Prot S} (m : M)
    (h : ¬ Doomed κ R (k m)) : ¬ Doomed κ R (send M k) := by
  simp only [doomed_send, not_forall]; exact ⟨m, h⟩

theorem nd_check {κ : ENNReal} {R : S → Prop} {b : Prop} [Decidable b] {k : Prot S} (hb : b)
    (h : ¬ Doomed κ R k) : ¬ Doomed κ R (check b k) := by
  rw [doomed_check]; exact fun h' => h (h' hb)

theorem nd_ret_true {κ : ENNReal} : ¬ Doomed κ (fun _ : Unit => True) (ret ()) := by
  simp [doomed_ret]

theorem nd_draw {C : Type} [Fintype C] [Nonempty C] {R : S → Prop} {k : C → Prot S} (G : Set C)
    (hδ : 0 ≤ δ) (hG : δ < chance G) (h : ∀ c ∈ G, ¬ Doomed (ENNReal.ofReal δ) R (k c)) :
    ¬ Doomed (ENNReal.ofReal δ) R (draw C k) := by
  intro hd
  have h1 : Pr (PMF.uniformOfFintype C) {c | ¬ Doomed (ENNReal.ofReal δ) R (k c)} ≤
      ENNReal.ofReal δ := hd
  rw [Pr_uniform_eq_chance] at h1
  have h2 : chance G ≤ chance {c | ¬ Doomed (ENNReal.ofReal δ) R (k c)} :=
    chance_mono fun c hc => h c hc
  have h3 : ((chance {c | ¬ Doomed (ENNReal.ofReal δ) R (k c)} : ℚ) : ℝ) ≤ (δ : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hδ)).1 h1
  have h4 : (chance {c | ¬ Doomed (ENNReal.ofReal δ) R (k c)} : ℚ) ≤ δ := by exact_mod_cast h3
  linarith

theorem chance_prod_mem {A B : Type} [Fintype A] [Fintype B] (U : Set A) (V : Set B) :
    chance {d : A × B | d.1 ∈ U ∧ d.2 ∈ V} = chance U * chance V := by
  have e : {d : A × B | d.1 ∈ U ∧ d.2 ∈ V} = U ×ˢ V := rfl
  simp only [chance, e, Set.ncard_prod, Fintype.card_prod, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card A) with hA | hA
  · simp [hA]
  rcases Nat.eq_zero_or_pos (Fintype.card B) with hB | hB
  · simp [hB]
  field_simp

theorem nd_ground {C : Type} [Fintype C] [Nonempty C] {R : S → Prop} {k : C → Prot S} {gv : ℕ}
    (hg : gv % 64 ≤ 56) (G : Set C) (hδ : 0 ≤ δ) (hG : δ < pass gv * chance G)
    (h : ∀ c ∈ G, ¬ Doomed (ENNReal.ofReal δ) R (k c)) :
    ¬ Doomed (ENNReal.ofReal δ) R (ground gv C k) := by
  unfold ground
  refine nd_draw {d : Fin (2 ^ 64) × C | d.1 ∈ {w : Fin (2 ^ 64) | passes gv w} ∧ d.2 ∈ G} hδ ?_ ?_
  · rw [chance_prod_mem, chance_passes hg]; exact hG
  · rintro ⟨w, c⟩ ⟨hw, hc⟩
    exact nd_check hw (h c hc)

end Frame

section Counts

variable {E : Type} [Field E] [Fintype E]

theorem chance_univ {Ω : Type} [Fintype Ω] [Nonempty Ω] : chance (Set.univ : Set Ω) = 1 := by
  have : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp [chance, Set.ncard_univ, Nat.card_eq_fintype_card, this.ne']

theorem chance_compl {Ω : Type} [Fintype Ω] [Nonempty Ω] (U : Set Ω) :
    chance Uᶜ = 1 - chance U := by
  have hpos : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := Set.ncard_add_ncard_compl U
  rw [Nat.card_eq_fintype_card] at h
  unfold chance
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hpos.ne']
  exact_mod_cast (by omega : Uᶜ.ncard + U.ncard = Fintype.card Ω)

theorem chance_eq_one : chance {r : E | r = 1} = 1 / (Fintype.card E : ℚ) := by
  simp [chance, Set.ncard_singleton]

theorem chance_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (U : Set B) :
    chance (e ⁻¹' U) = chance U := by
  have h : e ⁻¹' U = e.symm '' U := by
    ext a
    constructor
    · intro ha; exact ⟨e a, ha, e.symm_apply_apply a⟩
    · rintro ⟨b, hb, rfl⟩; simpa using hb
  unfold chance
  rw [h, Set.ncard_image_of_injective _ e.symm.injective, Fintype.card_congr e]

theorem chance_firsts {nz : ℕ} (U : Set (Fin nz → E)) :
    chance {pt : Fin nz → E × E | (fun s => (pt s).1) ∈ U} = chance U := by
  let e : (Fin nz → E × E) ≃ (Fin nz → E) × (Fin nz → E) :=
    ⟨fun pt => (fun s => (pt s).1, fun s => (pt s).2), fun d s => (d.1 s, d.2 s), fun _ => rfl,
      fun _ => rfl⟩
  rw [← chance_fst (B := Fin nz → E) U, ← chance_equiv e]
  rfl

variable [CharP E 2]

theorem chance_not_distinct (nz : ℕ) :
    chance {pt : Fin nz → E × E | ¬ Distinct pt} ≤
      (nz.choose 2 : ℚ) / (Fintype.card E : ℚ) := by
  have h := chance_le_card_mul (Ω := Fin nz → E × E) (powersetCard 2 (univ : Finset (Fin nz)))
    (fun I => {pt | (fun s => (pt s).1) ∈
      {η : Fin nz → E | (0 : E) + ∑ i, η i * (if i ∈ I then 1 else 0) = 0}})
    (B := {pt | ¬ Distinct pt}) (p := 1 / (Fintype.card E : ℚ)) ?_ ?_
  · rw [card_powersetCard, card_univ, Fintype.card_fin] at h
    simpa [div_eq_mul_inv] using h
  · intro pt hpt
    simp only [Set.mem_ofPred_eq, Distinct, Function.Injective, not_forall] at hpt
    obtain ⟨s, s', he, hne⟩ := hpt
    refine ⟨{s, s'}, by simp [mem_powersetCard, card_pair hne], ?_⟩
    simp only [Set.mem_ofPred_eq, zero_add, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, univ_inter, sum_pair hne, he]
    exact CharTwo.add_self_eq_zero _
  · intro I hI
    rw [chance_firsts]
    obtain ⟨i, hi⟩ : I.Nonempty := by
      rw [← card_pos, (mem_powersetCard.1 hI).2]; norm_num
    exact chance_affine 0 _ (Or.inr ⟨i, by simp [hi]⟩)

theorem chance_distinct (nz : ℕ) :
    1 - (nz.choose 2 : ℚ) / (Fintype.card E : ℚ) ≤
      chance {pt : Fin nz → E × E | Distinct pt} := by
  have h := chance_compl {pt : Fin nz → E × E | Distinct pt}
  have h' := chance_not_distinct (E := E) nz
  have e : {pt : Fin nz → E × E | Distinct pt}ᶜ = {pt | ¬ Distinct pt} := rfl
  rw [e] at h
  linarith

omit [CharP E 2] in
theorem chance_ne_one : chance {d : E × E | d.1 ≠ 1} = 1 - 1 / (Fintype.card E : ℚ) := by
  have h := chance_compl {r : E | r = 1}
  rw [chance_eq_one] at h
  rw [← h]
  exact chance_fst (B := E) {r : E | r = 1}ᶜ

theorem chance_fold_passes (nz : ℕ) :
    1 - (1 + (nz.choose 2 : ℚ)) / (Fintype.card E : ℚ) ≤
      chance {d : (E × E) × (Fin nz → E × E) | d.1.1 ≠ 1 ∧ Distinct d.2} := by
  have h := chance_prod_mem {d : E × E | d.1 ≠ 1} {pt : Fin nz → E × E | Distinct pt}
  have e : {d : (E × E) × (Fin nz → E × E) | d.1.1 ≠ 1 ∧ Distinct d.2} =
      {d | d.1 ∈ {d : E × E | d.1 ≠ 1} ∧ d.2 ∈ {pt : Fin nz → E × E | Distinct pt}} := rfl
  rw [e, h, chance_ne_one]
  have h1 := chance_distinct (E := E) nz
  have h2 := JoinProof.chance_le_one {pt : Fin nz → E × E | Distinct pt}
  have h3 : (0 : ℚ) ≤ 1 / (Fintype.card E : ℚ) := by positivity
  rw [add_div]
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

end Counts

structure Room (q nz : ℕ) (δ : ℚ) : Prop where
  nonneg : 0 ≤ δ
  fold : δ < pass (powG 4) * (1 - (1 + (nz.choose 2 : ℚ)) / q)
  last : δ < pass (powG 4) * (1 - 1 / q)
  points : δ < 1 - (nz.choose 2 : ℚ) / q
  merge : δ < pass (powG 1)
  final : δ < pass (powG 2)

theorem room_of {q nz : ℕ} {δ : ℚ} (h0 : 0 ≤ δ)
    (h : δ < pass (powG 4) * (1 - (1 + (nz.choose 2 : ℚ)) / q)) : Room q nz δ := by
  have p4 : pass (powG 4) = 1 / 2 ^ 16 := by decide +kernel
  have p2 : pass (powG 2) = 1 / 2 ^ 15 := by decide +kernel
  have p1 : pass (powG 1) = 1 / 2 ^ 14 := by decide +kernel
  have a : (0 : ℚ) ≤ 1 / q := by positivity
  have b : (0 : ℚ) ≤ (nz.choose 2 : ℚ) / q := by positivity
  have h' := h
  rw [p4, add_div] at h'
  refine ⟨h0, h, ?_, ?_, ?_, ?_⟩
  · rw [p4]; linarith
  · linarith
  · rw [p1]; linarith
  · rw [p2]; linarith

section Honest

variable {E : Type} [Field E] {nz n : ℕ} {l : Lv} {cm : ℕ → E} {om0 : (ℕ → E) → E}
  {f : ℕ → ℕ → E} {δ : ℚ}

def Holds (cm : ℕ → E) (om0 : (ℕ → E) → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ)
    (st : St E nz) (P : Fin (cols c) → E[X]) : Prop :=
  CfOk st ∧ (∀ t, (P t).natDegree ≤ 2 ^ n - 1 + (l.k - c)) ∧
    (∀ (x : Fin (l.rows n)) t,
      (P t).eval (pts cm (l.rows n) x) = word cm f (l.rows n) l.k c st.cf t x) ∧
    value (runW om0 n c st) P = st.claim

def HonF (cm : ℕ → E) (om0 : (ℕ → E) → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ)
    (st : St E nz) : Prop :=
  ∃ P : Fin (cols (c + 1)) → E[X], Holds cm om0 n l f (c + 1) st P ∧
    ∀ s, sumAt (st.pt s) (lo (T := cols c) P) = (st.hv s).1 ∧
      sumAt (st.pt s) (hi (T := cols c) P) = (st.hv s).2

def HonM (cm : ℕ → E) (om0 : (ℕ → E) → E) (n : ℕ) (l : Lv) (f : ℕ → ℕ → E) (c : ℕ)
    (st : St E nz) : Prop :=
  ∃ P : Fin (cols c) → E[X], Holds cm om0 n l f c st P ∧ ∀ s, sumAt (st.old s) P = st.V s

theorem natDegree_foldTuple {T d : ℕ} (r β : E) {W : Fin (T + T) → E[X]}
    (h : ∀ t, (W t).natDegree ≤ d) (t : Fin T) : (foldTuple r β W t).natDegree ≤ d + 1 := by
  unfold foldTuple lo hi
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans ((h _).trans (Nat.le_succ d))
  · refine natDegree_mul_le.trans ?_
    have h1 : (C r + C β * X : E[X]).natDegree ≤ 1 := by
      rw [add_comm]; exact natDegree_linear_le
    have h2 := h (Fin.natAdd T t)
    omega

variable [CharP E 2]

theorem fold_step (hA : Affine om0) {c : ℕ} (hc : c + 1 ≤ l.k) {st : St E nz}
    (h : HonF cm om0 n l f c st) :
    ∃ m, ∀ r β next, r ≠ 1 → HonM cm om0 n l f c (st.fold c m r β next) := by
  obtain ⟨P, ⟨hcf, hdeg, hrow, hval⟩, hhv⟩ := h
  obtain ⟨m, hj⟩ : ∃ m : E × E × E × E, ∀ r β,
      value (foldWeight (T := cols c) r (runW om0 n (c + 1) st)) (foldTuple (T := cols c) r β P) =
        newClaim st.claim m.1 m.2.1 m.2.2.1 m.2.2.2 r β :=
    ⟨(_, _, _, _), fun r β => join_value E (cols c) _ P st.claim r β hval⟩
  refine ⟨m, fun r β next hr => ⟨foldTuple (T := cols c) r β P, ⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  rotate_left 3
  · rw [runW_fold hA]; exact hj r β
  · exact join_meets E (cols c) nz st.pt (fun s => (st.hv s).1) (fun s => (st.hv s).2) P r β hhv
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hr
    · exact hcf d hd
  · intro t
    have := natDegree_foldTuple (T := cols c) r β hdeg t
    omega
  · intro x t
    show _ = word cm f (l.rows n) l.k c ((r, β) :: st.cf) t x
    rw [word_fold hc]
    exact join_row E _ (cols c) _ _ P r β x (hrow x) t

theorem merge_step {c : ℕ} {st : St E nz} (h : HonM cm om0 n l f (c + 1) st) :
    ∃ hv, ∀ η, HonF cm om0 n l f c (St.merge { st with hv := hv } η) := by
  obtain ⟨P, ⟨hcf, hdeg, hrow, hval⟩, hV⟩ := h
  refine ⟨fun s => (sumAt (st.pt s) (lo (T := cols c) P), sumAt (st.pt s) (hi (T := cols c) P)),
    fun η => ⟨P, ⟨hcf, hdeg, hrow, ?_⟩, fun s => ⟨rfl, rfl⟩⟩⟩
  rw [value_merge]
  show value (runW om0 n (c + 1) st) P + ∑ s, η s * sumAt (st.old s) P =
    st.claim + ∑ s, η s * st.V s
  rw [hval]
  simp only [hV]

theorem close_step (hk : l.k ≤ 2 ^ n) {st : St E nz} (h : HonM cm om0 n l f 0 st) :
    ∃ T o : ℕ → E, CfOk st ∧ (∀ x : Fin (l.rows n),
      ∑ j ∈ range (2 ^ l.k), cj l.k st.cf (cm x) j * f x j =
        enc n T (cm x) + above n l.k o (cm x)) ∧
      ∀ γ, tableValue om0 ((st.merge γ).close n l.k o).out n st.ro T =
        ((st.merge γ).close n l.k o).claim := by
  obtain ⟨P, ⟨hcf, hdeg, hrow, hval⟩, hV⟩ := h
  let t0 : Fin (cols 0) := ⟨0, Nat.one_pos⟩
  have hP : P t0 = _ := eq_encP_add_overP hk (hdeg t0)
  have hall : P = fun _ => P t0 := by
    funext t
    have : t = t0 := Subsingleton.elim (α := Fin 1) t t0
    rw [this]
  refine ⟨fun j => coord j (P t0), fun u => coord (2 ^ n + u) (P t0), hcf, fun x => ?_, fun γ => ?_⟩
  · rw [← word_end st.cf t0 x, ← hrow x t0, ← eval_encP, ← eval_overP, ← eval_add, ← hP]
    rfl
  · have h1 := value_close (om0 := om0) hk (st.merge γ) (fun j => coord j (P t0))
      (fun u => coord (2 ^ n + u) (P t0))
    rw [← hP, ← hall, value_merge, hval] at h1
    simp only [hV] at h1
    have h2 : (st.merge γ).claim = st.claim + ∑ s, γ s * st.V s := rfl
    rw [h2, CharTwo.add_self_eq_zero] at h1
    exact CharTwo.add_eq_zero.1 h1.symm

theorem start_step {c : ℕ} (hc : c + 1 = l.k) (T : ℕ → E)
    (hf : ∀ x < l.rows n, ∀ t < 2 ^ l.k, f x t = enc n (fun j => T (t * 2 ^ n + j)) (cm x))
    (pt : Fin nz → E × E) :
    ∃ hv, ∀ (om0 : (ℕ → E) → E) (st : St E nz), st.pt = pt → st.hv = hv → st.mer = [] →
      st.cf = [] → tableValue om0 st.out (n + l.k) st.ro T = st.claim →
        HonF cm om0 n l f c st := by
  let P : Fin (cols (c + 1)) → E[X] := fun t => encP n fun j => T (t * 2 ^ n + j)
  have h0 : ∀ a : ℕ → E, encP n a = encP n a + overP n 0 (fun _ => 0) := fun a => by
    simp [overP]
  refine ⟨fun s => (sumAt (pt s) (lo (T := cols c) P), sumAt (pt s) (hi (T := cols c) P)),
    fun om0 st hpt hhv hmer hcf hval => ⟨P, ⟨?_, fun t => ?_, fun x t => ?_, ?_⟩, fun s => ?_⟩⟩
  · intro d hd
    rw [hcf] at hd
    cases hd
  · show (encP n _).natDegree ≤ _
    rw [h0]
    exact (natDegree_encP_add_overP (Nat.zero_le _) _ _).trans (by omega)
  · have ht : (t : ℕ) < 2 ^ l.k := by rw [← hc, ← cols_eq]; exact t.2
    rw [word_start hc, hf x x.2 t ht]
    exact eval_encP _ _ _
  · rw [value_start n (c + 1) st hmer, ← hval, show n + (c + 1) = n + l.k by omega]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hpos : 0 < 2 ^ n := by positivity
    have hlt : u / 2 ^ n < cols (c + 1) := by
      rw [cols_eq, hc, Nat.div_lt_iff_lt_mul hpos, ← pow_add, add_comm]
      exact mem_range.1 hu
    congr 1
    rw [tableOf, dif_pos hlt]
    show coord _ (encP n _) = _
    rw [h0, coord_encP_add_overP (Nat.zero_le _) (Nat.mod_lt _ hpos)]
    show T (u / 2 ^ n * 2 ^ n + u % 2 ^ n) = T u
    rw [Nat.div_add_mod']
  · rw [hpt, hhv]
    exact ⟨rfl, rfl⟩

theorem final_step (hA : Affine om0) {G : ℕ → E} {i : ℕ} (hi : i + 1 ≤ n) {out ro} {claim : E}
    (h : tableValue om0 out (i + 1) ro (gcur G (n - (i + 1)) (i + 1) ro) = claim) :
    ∃ m : E × E, ∀ r, tableValue om0 out i (r :: ro) (gcur G (n - i) i (r :: ro)) =
      m.1 + r * (claim + m.2 + r * m.2) := by
  set a := baseW om0 out (i + 1) ro
  set g := gcur G (n - (i + 1)) (i + 1) ro
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  have hs : claim = ∑ u ∈ range (2 ^ i), (a u * g u + a (u + 2 ^ i) * g (u + 2 ^ i)) := by
    rw [← h, tableValue, pow_succ, mul_two, sum_range_add, sum_add_distrib]
    simp only [add_comm (2 ^ i), a]
  refine ⟨(∑ u ∈ range (2 ^ i), a u * g u,
    ∑ u ∈ range (2 ^ i), (a u + a (u + 2 ^ i)) * (g u + g (u + 2 ^ i))), fun r => ?_⟩
  rw [hs, tableValue]
  simp only [mul_sum, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [baseW_fold hA out (mem_range.1 hu), gcur_fold hi]
  show ((1 + r) * a u + r * a (u + 2 ^ i)) * ((1 + r) * g u + r * g (u + 2 ^ i)) = _
  linear_combination (-r * (a (u + 2 ^ i) * g (u + 2 ^ i))) * h2

variable [Fintype E]

theorem folds_nd (hA : Affine om0) (hR : Room (Fintype.card E) nz δ) :
    ∀ (c : ℕ) (st : St E nz), c + 1 ≤ l.k → HonF cm om0 n l f c st →
      ¬ Doomed (ENNReal.ofReal δ) (HonM cm om0 n l f 0) (folds c st)
  | 0, st, hc, h => by
      obtain ⟨m, hm⟩ := fold_step hA hc h
      rw [folds]
      refine nd_send m (nd_ground powG_small.2.2 {d : E × E | d.1 ≠ 1} hR.nonneg ?_ fun d hd => ?_)
      · rw [chance_ne_one]; exact hR.last
      · exact nd_check hd fun hn => doomed_ret.1 hn (hm _ _ _ hd)
  | c + 1, st, hc, h => by
      obtain ⟨m, hm⟩ := fold_step hA hc h
      rw [folds]
      refine nd_send m (nd_ground powG_small.2.2
        {d : (E × E) × (Fin nz → E × E) | d.1.1 ≠ 1 ∧ Distinct d.2} hR.nonneg ?_ fun d hd => ?_)
      · refine hR.fold.trans_le (mul_le_mul_of_nonneg_left (chance_fold_passes nz) ?_)
        unfold pass; positivity
      · obtain ⟨hv, hη⟩ := merge_step (hm d.1.1 d.1.2 d.2 hd.1)
        refine nd_check hd (nd_send hv (nd_ground powG_small.1 Set.univ hR.nonneg ?_ fun η _ => ?_))
        · rw [chance_univ, mul_one]; exact hR.merge
        · exact folds_nd hA hR c _ (by omega) (hη η)

theorem final_nd (hA : Affine om0) (hR : Room (Fintype.card E) nz δ) {G : ℕ → E} :
    ∀ (i : ℕ) (st : St E nz), i ≤ n →
      tableValue om0 st.out i st.ro (gcur G (n - i) i st.ro) = st.claim →
      ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (final om0 n G i st)
  | 0, st, _, h => by
      rw [final]
      refine nd_check ?_ nd_ret_true
      rw [tableValue_last] at h
      simpa [wfun, gcur] using h
  | i + 1, st, hi, h => by
      obtain ⟨m, hm⟩ := final_step hA hi h
      rw [final]
      refine nd_send m (nd_ground powG_small.2.1 Set.univ hR.nonneg ?_ fun r _ => ?_)
      · rw [chance_univ, mul_one]; exact hR.final
      · exact final_nd hA hR i _ (by omega) (hm r)

theorem levels_nd {κ : ℚ} (hA : Affine om0) (hR : Room (Fintype.card E) nz δ) :
    ∀ (rest : List Lv) (l : Lv) (before : ℕ) (f : ℕ → ℕ → E) (st : St E nz),
      levelsOk (Fintype.card E) nz κ before (l :: rest) → (∀ l' ∈ l :: rest, δ < pass l'.gq) →
      HonF cm om0 (before - l.k) l f (l.k - 1) st →
      ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (levels cm om0 before (l :: rest) f st)
  | [], l, before, f, st, hok, hq, h => by
      obtain ⟨-, ⟨h1, h2, -, h4, -⟩, -⟩ := hok
      rw [levels]
      refine nd_bind (fun s hs => ?_) (folds_nd hA hR _ st (by omega) h)
      obtain ⟨T, o, hcf, hrow, hval⟩ := close_step h2 hs
      refine nd_send (T, o) (nd_ground h4 Set.univ hR.nonneg ?_ fun d _ => ?_)
      · rw [chance_univ, mul_one]; exact hq l List.mem_cons_self
      · refine nd_check (fun h => ?_) (final_nd hA hR _ _ le_rfl ?_)
        · exact (row_solved_iff (c := cj l.k s.cf (cm (d.1 h))) (row := f (d.1 h))
            (cj_zero_ne hcf _ _)).2 (hrow (d.1 h))
        · rw [gcur_start]; exact hval d.2
  | l' :: rest, l, before, f, st, hok, hq, h => by
      obtain ⟨-, ⟨h1, h2, -, h4, -⟩, hok'⟩ := hok
      have hle : l'.k ≤ before - l.k := hok'.1
      have h1' : 1 ≤ l'.k := hok'.2.1.1
      rw [levels]
      refine nd_bind (fun s hs => ?_) (folds_nd hA hR _ st (by omega) h)
      obtain ⟨T, o, hcf, hrow, hval⟩ := close_step h2 hs
      let g : ℕ → ℕ → E := fun x t =>
        enc (before - l.k - l'.k) (fun j => T (t * 2 ^ (before - l.k - l'.k) + j)) (cm x)
      refine nd_send (g, o) (nd_draw {pt | Distinct pt} hR.nonneg
        (hR.points.trans_le (chance_distinct nz)) fun pt hpt => ?_)
      obtain ⟨hv, hst⟩ := start_step (cm := cm) (f := g) (n := before - l.k - l'.k) (l := l')
        (c := l'.k - 1) (by omega) T (fun _ _ _ _ => rfl) pt
      refine nd_check hpt (nd_send hv (nd_ground h4 Set.univ hR.nonneg ?_ fun d _ => ?_))
      · rw [chance_univ, mul_one]; exact hq l List.mem_cons_self
      · refine levels_nd hA hR rest l' _ g
          (s.next cm (before - l.k) l f o pt hv d.1 d.2.1 d.2.2) hok'
          (fun x hx => hq x (List.mem_cons_of_mem _ hx)) (hst om0 _ rfl rfl rfl rfl ?_)
        rw [Nat.sub_add_cancel hle]
        show tableValue om0 (_ ++ List.ofFn fun h => (before - l.k, d.2.2 h, cm (d.1 h)))
          (before - l.k) s.ro T = _ + _
        rw [tableValue_queries, hval]
        congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [hrow (d.1 h)]
        have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
        linear_combination (-d.2.2 h * above (before - l.k) l.k o (cm (d.1 h))) * h2

end Honest

end Complete

open Aggregate.Iop.Complete in
theorem opening_complete : OpeningCompleteStmt := by
  intro K E _ _ _ _ _ nz κ δ cm kd l rest front W f hl hok hon h0 h4 hq hfront
  have hR := room_of h0 h4
  rw [hl] at hok hq
  have hle : l.k ≤ kd.mu := hok.1
  have h1 : 1 ≤ l.k := hok.2.1.1
  rw [outerCheck, hl]
  refine nd_draw {pt | Distinct pt} h0 (hR.points.trans_le (chance_distinct nz)) fun pt hpt => ?_
  obtain ⟨hv, hst⟩ := start_step (cm := fun x => algebraMap K E (cm x))
    (f := fun x t => algebraMap K E (f x t)) (n := kd.mu - l.k) (l := l) (c := l.k - 1) (by omega)
    (fun y => algebraMap K E (W y))
    (fun x hx t ht => by rw [hon.2 x hx t ht]; exact (enc_map _ _ _ _).symm) pt
  refine nd_check hpt (nd_send hv (nd_bind (fun o ho => ?_) hfront))
  refine levels_nd (affine_extOf kd.mu o.2) hR rest l _ _ _ hok hq (hst _ _ rfl rfl rfl rfl ?_)
  rw [Nat.sub_add_cancel hle]
  exact (tableValue_first kd.mu o.2 _).trans ho

end Aggregate.Iop
