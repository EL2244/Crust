import Aggregate.Circuit.Proof.Fidelity.OpenAlg
import Aggregate.Circuit.Statement.Fidelity.Joint
import Aggregate.Circuit.Statement.Fidelity.Opening
import Aggregate.Circuit.Statement.Fidelity.Value
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Open

open Finset hiding val

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Top (Weights PcsClaim)

variable {K R E : Type} [Field K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K}

theorem eqv_take (r : List (Lc R)) (j : ℕ) :
    eqv (min r.length 4) (vals φ σ (r.take 4)) j = eqv (min r.length 4) (vals φ σ r) j :=
  eqv_congr (fun b hb => by rw [V.vals_take, if_pos (by omega)]) j

theorem spec_low (r : List (Lc R)) : Spec X σ (low X.O r) fun t =>
    TabV φ σ t (2 ^ min r.length 4) (eqv (min r.length 4) (vals φ σ r)) := by
  have hl : (r.take 4).length = min r.length 4 := by rw [List.length_take, min_comm]
  exact (V.eqFirst φ (r.take 4) _).mono fun t _ h => h.2.congr fun j _ => by
    rw [hl]; exact eqv_take φ r j

theorem spec_fold (H : RoundClaims X σ) (g r lo : List (Lc R)) :
    Spec X σ (foldListWith X.O g r lo) fun c => g.length = 2 ^ r.length ∧
      (TabV φ σ lo (2 ^ min r.length 4) (eqv (min r.length 4) (vals φ σ r)) →
        val φ σ c = Open.ext r.length (vals φ σ g) (vals φ σ r)) :=
  (H.foldListWith g r lo).mono fun c _ h => ⟨h.1, fun hl => by
    have e := h.2.2 fun i hi => V.inj φ (by
      rw [V.map_evs φ, V.map_eqv_evs φ, hl.2 i (by rw [← h.2.1]; exact hi)])
    rw [val, e, map_sum, Open.ext]
    exact sum_congr rfl fun j _ => by rw [map_mul, V.map_eqv_evs φ, V.map_evs φ]⟩

theorem horner_rev (U A : E) (l : List E) :
    l.reverse.foldl (fun b v => b * U + v) A =
      ∑ t ∈ range l.length, U ^ t * l.getD t 0 + U ^ l.length * A := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.length_cons, sum_range_succ']
    simp only [List.foldl_cons, List.foldl_nil, List.getD_cons_succ, List.getD_cons_zero, pow_zero,
      one_mul, pow_succ]
    rw [add_mul, sum_mul]
    ring_nf

theorem vals_concat (l : List (Lc R)) (a : Lc R) (t : ℕ) :
    vals φ σ (l ++ [a]) t = ((l.map (val φ σ)) ++ [val φ σ a]).getD t 0 := by
  simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_map,
    List.length_map]
  split_ifs <;> cases (l ++ [a])[t]? <;> simp_all [List.getElem?_singleton] <;> split_ifs <;> simp

theorem spec_batch (u : Lc R) (x : List (Lc R)) : Spec X σ (batch X.O u x) fun c =>
    val φ σ c = ∑ t ∈ range x.length, val φ σ u ^ t * vals φ σ x t := by
  refine (spec_eachFold_val (val φ σ) (fun b v => b * val φ σ u + val φ σ v) _ _ _
    fun b v _ => (V.mulAdd φ b u v)).mono fun c _ h => ?_
  rw [h]
  rcases List.eq_nil_or_concat x with hx | ⟨l, a, rfl⟩
  · subst hx; simp
  · simp only [List.concat_eq_append, List.dropLast_concat, List.getLastD_concat]
    rw [show ∀ A, l.reverse.foldl (fun b v => b * val φ σ u + val φ σ v) A =
        (l.map (val φ σ)).reverse.foldl (fun b v => b * val φ σ u + v) A from fun A => by
      rw [← List.map_reverse, List.foldl_map], horner_rev, List.length_append, List.length_singleton,
      sum_range_succ]
    simp only [List.length_map]
    congr 1
    · exact sum_congr rfl fun t ht => by
        rw [vals_concat, List.getD_append _ _ _ _ (by simp; exact mem_range.1 ht)]
    · rw [vals_concat, List.getD_append_right _ _ _ _ (by simp)]; simp

theorem spec_aligned (H : RoundClaims X σ) (s pbit : List (Lc R)) (v : Lc R) :
    Spec X σ (aligned X.O s pbit v) fun _ => pbit.length = 6 →
      ∑ b : Fin 64, eqv 6 (vals φ σ pbit) b * vals φ σ s b = val φ σ v := by
  refine (spec_low φ pbit).bind fun lo => (spec_fold φ H s pbit lo).bind fun a =>
    (V.assertEq φ a v).mono fun _ _ h3 h2 h1 hp => ?_
  have e := h2.2 (by rw [hp] at h1 ⊢; exact h1)
  rw [← h3, e, hp, Open.ext]
  exact (Fin.sum_univ_eq_sum_range (fun j => eqv 6 (vals φ σ pbit) j * vals φ σ s j) 64).symm

theorem sample_rev (Z L : E) (l : List E) :
    l.reverse.foldl (fun (x : E × E) o => (x.1 ^ 2, x.2 * (x.1 ^ 2 + o))) (Z, Z + L) =
      (Z ^ 2 ^ l.length, ∏ b ∈ range (l.length + 1), ((l ++ [L]).getD b 0 + Z ^ 2 ^ (l.length - b))) := by
  induction l with
  | nil => simp [add_comm]
  | cons c l ih =>
    rw [List.reverse_cons, List.foldl_append, ih, List.length_cons]
    simp only [List.foldl_cons, List.foldl_nil]
    refine Prod.ext (by simp [← pow_mul, ← pow_succ]) ?_
    simp only
    rw [prod_range_succ' _ (l.length + 1)]
    congr 1
    · exact prod_congr rfl fun b hb => by
        rw [List.cons_append, List.getD_cons_succ, show l.length + 1 - (b + 1) = l.length - b by omega]
    · rw [List.cons_append, List.getD_cons_zero, Nat.sub_zero, ← pow_mul, ← pow_succ, add_comm]

theorem spec_sample (z : Lc R) (own : List (Lc R)) : Spec X σ (sample X.O z own) fun e =>
    own ≠ [] → val φ σ e =
      ∏ b ∈ range own.length, (vals φ σ own b + val φ σ z ^ 2 ^ (own.length - 1 - b)) := by
  unfold sample
  refine (spec_scope (spec_turns_val (fun x : Lc R × Lc R => (val φ σ x.1, val φ σ x.2))
    (fun (x : E × E) (o : Lc R) => (x.1 ^ 2, x.2 * (x.1 ^ 2 + val φ σ o))) _ _ _ fun b o _ => ?_)).bind
      fun r => Spec.pure fun _ h hne => ?_
  · exact (V.sq φ b.1).bind fun y => (V.mul φ b.2 (add X.O y o)).bind fun e =>
      Spec.pure fun _ he hy => by simp [he, hy, V.val_add]
  · obtain ⟨l, a, rfl⟩ := (List.eq_nil_or_concat own).resolve_left hne
    simp only [List.concat_eq_append, List.dropLast_concat, List.getLastD_concat] at h ⊢
    have e2 := congrArg Prod.snd h
    simp only at e2
    rw [show l.reverse.foldl (fun (x : E × E) (o : Lc R) => (x.1 ^ 2, x.2 * (x.1 ^ 2 + val φ σ o)))
        (val φ σ z, val φ σ (add X.O z a)) = (l.map (val φ σ)).reverse.foldl
          (fun (x : E × E) o => (x.1 ^ 2, x.2 * (x.1 ^ 2 + o))) (val φ σ z, val φ σ z + val φ σ a) from by
      rw [← List.map_reverse, List.foldl_map, V.val_add], sample_rev] at e2
    rw [e2, List.length_append, List.length_singleton]
    simp only [List.length_map]
    exact prod_congr rfl fun b hb => by rw [vals_concat, Nat.add_sub_cancel, add_comm]

theorem sum_zip (c : ℕ → E) (s : List (Lc R)) (ks : List ℕ) (h : s.length = ks.length) :
    (List.zipWith (fun x k => val φ σ x * c k) s ks).sum =
      ∑ i ∈ range s.length, vals φ σ s i * c (ks.getD i 0) := by
  induction s generalizing ks with
  | nil => simp
  | cons a s ih =>
    obtain _ | ⟨k, ks⟩ := ks
    · simp at h
    · rw [List.zipWith_cons_cons, List.sum_cons, ih ks (by simpa using h), List.length_cons,
        sum_range_succ', add_comm]
      simp only [V.vals_cons_succ, V.vals_cons_zero, List.getD_cons_succ, List.getD_cons_zero]

theorem spec_target [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K) (tab : ℕ → List ℕ)
    (ch s : List (Lc R))
    (ht : ∀ i < 64, (tab i).length = 64 ∧ ∀ z : Fin 64, X.wd ((tab i).getD z 0) ^ 2 ^ i = β z) :
    Spec X σ (rsTarget X.O 32 tab ch s) fun c => s.length = 64 →
      val φ σ c = ringClaim β (vals φ σ ch 0, vals φ σ ch 1) fun z => vals φ σ s z := by
  refine (V.rsTarget φ 32 tab ch s).mono fun c _ h hs => ?_
  have two := V.two φ X
  rw [h, ← target_claim two β (vals φ σ ch) (fun z => vals φ σ s z)
    (fun i z => X.wd ((tab i).getD z 0)) fun i hi => (ht i hi).2, twisted_xi two, twisted_xi two]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_zip φ (fun k => algebraMap K E (X.wd k)) s _ (by rw [hs, (ht i (mem_range.1 hi)).1]), hs,
    Fin.sum_univ_eq_sum_range (fun z => vals φ σ s z * algebraMap K E (X.wd ((tab i).getD z 0))) 64]

theorem eqPt_congr {n : ℕ} {a a' b b' : ℕ → E} (ha : ∀ k < n, a k = a' k) (hb : ∀ k < n, b k = b' k) :
    eqPt n a b = eqPt n a' b' :=
  prod_congr rfl fun k hk => by rw [ha k (mem_range.1 hk), hb k (mem_range.1 hk)]

def Term (σ : ℕ → K) (u rho : List (Lc R)) (h : Hx R) : Prop :=
  ∀ i (P : ℕ → E), 0 < rho.length → rho.length ≤ u.length →
    (∀ k < rho.length, vals φ σ u k ^ 2 ^ i = 1 + P k) →
    φ (h.val σ) ^ 2 ^ i = eqPt rho.length (fun b => vals φ σ rho b ^ 2 ^ i) P

theorem spec_term (s rho : List (Lc R)) (n at' : ℕ) :
    Spec X σ (term X.O s rho n at') (Term φ σ (s.take n ++ s.drop at') rho) := by
  unfold term
  generalize s.take n ++ s.drop at' = u
  refine (V.prodList φ _).bind fun p => Spec.pure fun _ hp i P h0 hl hu => ?_
  have := V.charP φ X
  have hf : (List.zipWith (add X.O) u rho).length = rho.length := by simp; omega
  have hv : ∀ k < rho.length, vals φ σ (List.zipWith (add X.O) u rho) k =
      vals φ σ u k + vals φ σ rho k := fun k hk => by
    rw [V.vals_zipWith φ _ _ _ k (by omega) hk, V.val_add, V.vals_getElem φ (by omega : k < u.length),
      V.vals_getElem φ hk]
  generalize List.zipWith (add X.O) u rho = f at hp hf hv
  obtain ⟨l, a, rfl⟩ := (List.eq_nil_or_concat f).resolve_left (by rintro rfl; simp at hf; omega)
  rw [List.concat_eq_append] at hp hf hv ⊢
  rw [List.dropLast_concat] at hp
  have e : φ ((Hx.prod p ((l ++ [a]).getLastD [])).val σ) = ((l ++ [a]).map (val φ σ)).prod := by
    rw [List.getLastD_concat, List.map_append, List.prod_append, ← hp, Hx.val, map_mul]
    simp [val]
  rw [e, V.prod_vals, hf, ← prod_pow, eqPt]
  exact prod_congr rfl fun k hk => by
    rw [hv k (mem_range.1 hk), add_pow_char_pow, hu k (mem_range.1 hk)]; ring

theorem spec_rung (rho0 rho1 : List (Lc R)) (n0 n1 k0 : ℕ) (x0 x1 : List (Hx R)) (s : List (Lc R)) :
    Spec X σ (rung X.O rho0 rho1 n0 n1 k0 x0 x1 s) fun r => ∃ a b, r = ⟨s, x0 ++ [a], x1 ++ [b]⟩ ∧
      Term φ σ s rho0 a ∧ Term φ σ (s.take n1 ++ s.drop (n0 + k0)) rho1 b :=
  (spec_term φ s rho0 n0 n0).bind fun a => (spec_term φ s rho1 n1 _).bind fun b =>
    Spec.pure fun _ hb ha => ⟨a, b, rfl, by rwa [List.take_append_drop] at ha, hb⟩

def Terms (σ : ℕ → K) (i m : ℕ) (rho P : ℕ → E) (xs : List (Hx R)) : Prop :=
  xs.length = i ∧ ∀ j < i, φ ((xs.getD j (.lin [])).val σ) ^ 2 ^ j = eqPt m (fun b => rho b ^ 2 ^ j) P

theorem Terms.snoc {i m : ℕ} {rho P : ℕ → E} {xs : List (Hx R)} {a : Hx R} (h : Terms φ σ i m rho P xs)
    (ha : φ (a.val σ) ^ 2 ^ i = eqPt m (fun b => rho b ^ 2 ^ i) P) :
    Terms φ σ (i + 1) m rho P (xs ++ [a]) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases e : j < i
  · rw [List.getD_append _ _ _ _ (by rw [h.1]; exact e)]; exact h.2 j e
  · obtain rfl : j = i := by omega
    rw [List.getD_append_right _ _ _ _ h.1.le, h.1, Nat.sub_self]; exact ha

theorem Terms.weight [Algebra (ZMod 2) K] (X : Model K R) {m : ℕ} {rho P : ℕ → E} {xs : List (Hx R)}
    (h : Terms φ σ 64 m rho P xs) (g : ℕ → E) :
    twisted 32 g (fun i => φ ((xs.getD i (.lin [])).val σ)) = ringWeight m (g 0, g 1) rho P := by
  rw [twisted_xi (V.two φ X), ringWeight]
  exact sum_congr rfl fun i hi => by rw [h.2 i (mem_range.1 hi)]

theorem spec_ladders [Algebra (ZMod 2) K] (r0 r1 : Red R) (n1 : ℕ) (p col0 col1 : List (Lc R)) :
    Spec X σ (ladders X.O r0 r1 n1 p col0 col1) fun w =>
      r0.rho.length = p.length + col0.length → r1.rho.length = n1 + col1.length → n1 ≤ p.length →
      0 < col0.length → 0 < col1.length →
      val φ σ w.1 = ringWeight (p.length + col0.length) (vals φ σ r0.ch 0, vals φ σ r0.ch 1)
        (vals φ σ r0.rho) (vals φ σ (p ++ col0)) ∧
      val φ σ w.2 = ringWeight (n1 + col1.length) (vals φ σ r1.ch 0, vals φ σ r1.ch 1)
        (vals φ σ r1.rho) (vals φ σ (p.take n1 ++ col1)) := by
  unfold ladders
  refine spec_flush.bind fun _ => (V.eachList φ [] (r0.rho ++ r1.rho) _ (val φ σ)
    fun x _ => V.fix φ x).bind fun tab => ?_
  let C : Prop := TabV φ σ tab (r0.rho ++ r1.rho).length
      (fun i => val φ σ ((r0.rho ++ r1.rho).getD i [])) ∧ r0.rho.length = p.length + col0.length ∧
    r1.rho.length = n1 + col1.length ∧ n1 ≤ p.length ∧ 0 < col0.length ∧ 0 < col1.length
  let Roots (i : ℕ) (s : List (Lc R)) : Prop := s.length = (p ++ col0 ++ col1).length ∧
    ∀ k < s.length, vals φ σ s k ^ 2 ^ i = 1 + vals φ σ (p ++ col0 ++ col1) k
  let T0 (i : ℕ) := Terms φ σ i (p.length + col0.length) (vals φ σ r0.rho) (vals φ σ (p ++ col0))
  let T1 (i : ℕ) := Terms φ σ i (n1 + col1.length) (vals φ σ r1.rho) (vals φ σ (p.take n1 ++ col1))
  have step : ∀ i x0 x1 s, Spec X σ (rung X.O (tab.take r0.rho.length) (tab.drop r0.rho.length)
      p.length n1 col0.length x0 x1 s) fun r => C → Roots i s → T0 i x0 → T1 i x1 →
      Roots i r.s ∧ T0 (i + 1) r.x0 ∧ T1 (i + 1) r.x1 := by
    intro i x0 x1 s
    refine (spec_rung φ _ _ _ _ _ x0 x1 s).mono ?_
    rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨⟨ht, hv⟩, h0, h1, hn, c0, c1⟩ ⟨hs, hr⟩ t0 t1
    simp only [List.length_append] at ht hv hs
    have l0 : (tab.take r0.rho.length).length = p.length + col0.length := by simp; omega
    have l1 : (tab.drop r0.rho.length).length = n1 + col1.length := by simp; omega
    refine ⟨⟨by simpa only [List.length_append] using hs, hr⟩, t0.snoc φ ?_, t1.snoc φ ?_⟩
    · rw [ha i (vals φ σ (p ++ col0)) (by omega) (by omega) fun k hk => by
        rw [hr k (by omega), V.vals_append φ (p ++ col0), if_pos (by simp; omega)], l0]
      refine eqPt_congr (fun k hk => ?_) fun _ _ => rfl
      rw [V.vals_take, if_pos (by omega), hv k (by omega), V.val_getD, V.vals_append, if_pos (by omega)]
    · have lt : (s.take n1).length = n1 := by simp; omega
      have lp : (p.take n1).length = n1 := by simp; omega
      rw [hb i (vals φ σ (p.take n1 ++ col1)) (by omega) (by simp; omega) fun k hk => ?_, l1]
      · refine eqPt_congr (fun k hk => ?_) fun _ _ => rfl
        rw [V.vals_drop, hv _ (by omega), V.val_getD, V.vals_append, if_neg (by omega),
          Nat.add_sub_cancel_left]
      · rw [V.vals_append, V.vals_append φ (p.take n1), lt, lp]
        split_ifs with hk1
        · rw [V.vals_take, V.vals_take, if_pos hk1, if_pos hk1, hr k (by omega), V.vals_append,
            if_pos (by simp; omega), V.vals_append, if_pos (by omega)]
        · rw [V.vals_drop, hr _ (by omega), V.vals_append, if_neg (by simp), List.length_append,
            Nat.add_sub_cancel_left]
  refine Spec.bind (Φ := fun r : Rung R => C → Roots 0 r.s ∧ T0 1 r.x0 ∧ T1 1 r.x1)
    ((step 0 [] [] _).mono fun r h1 h hC => h hC ⟨by simp, fun k hk => ?_⟩
      ⟨rfl, fun _ h => absurd h (by omega)⟩ ⟨rfl, fun _ h => absurd h (by omega)⟩) fun first => ?_
  · rw [pow_zero, pow_one, V.vals_map_val φ _ (fun x => 1 + x) (V.val_compl φ h1) _ k (by simpa using hk)]
  refine (spec_eachFold _ (fun done (r : Rung R) => C → Roots done.length r.s ∧
      T0 (done.length + 1) r.x0 ∧ T1 (done.length + 1) r.x1) _ first fun done i rest x _ =>
    (V.eachAt (sqrtHint X.O) (fun v r => val φ σ r ^ 2 = val φ σ v) x.s
      fun v _ => (V.sqrtHint φ v).mono fun _ _ h => h.1).bind fun s =>
      (step (done.length + 1) x.x0 x.x1 s).mono fun r _ h hs hI hC => ?_).bind fun all =>
    spec_flush.bind fun _ => (V.horner φ 32 r0.ch _).bind fun a => spec_flush.bind fun _ =>
    (V.horner φ 32 r1.ch _).bind fun b => spec_flush.bind fun _ =>
    Spec.pure fun _ _ hb _ ha _ hall hfirst htab _ h0 h1 hn c0 c1 => ?_
  · obtain ⟨⟨hl, hr⟩, t0, t1⟩ := hI hC
    rw [List.length_append, List.length_singleton]
    refine h hC ⟨hs.1.trans hl, fun k hk => ?_⟩ t0 t1
    have hk' : k < x.s.length := hs.1 ▸ hk
    rw [pow_succ', pow_mul, V.vals_getElem φ hk, hs.2 k hk' hk, ← V.vals_getElem φ hk', hr k hk']
  · have h := hall hfirst ⟨htab, h0, h1, hn, c0, c1⟩
    rw [List.length_range] at h
    exact ⟨ha.trans (h.2.1.weight φ X _), hb.trans (h.2.2.weight φ X _)⟩

theorem ext_eqv (two : (2 : E) = 0) (n : ℕ) (q r : ℕ → E) : Open.ext n (eqv n q) r = eqPt n q r := by
  induction n with
  | zero => simp [Open.ext, eqv, eqPt]
  | succ n ih =>
    rw [Open.ext, eqPt] at ih ⊢
    rw [prod_range_succ, ← ih, pow_succ, mul_two, sum_range_add, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.1 hj
    rw [eqv_low r h, eqv_low q h, eqv_high r h, eqv_high q h]
    linear_combination (eqv n r j * eqv n q j * r n * q n) * two

theorem ext_congr {n : ℕ} {f g : ℕ → E} (h : ∀ j < 2 ^ n, f j = g j) (r : ℕ → E) :
    Open.ext n f r = Open.ext n g r :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]

def ov (σ : ℕ → K) (a : Option (Lc R)) : E := a.elim 1 (val φ σ)

def asTable (σ : ℕ → K) (r : List (Lc R)) : Weights R → E
  | .eq _ => 1
  | .table v => Open.ext r.length (vals φ σ v) (vals φ σ r)
def asPoint (σ : ℕ → K) (r : List (Lc R)) (o : Option (List (Lc R))) : E :=
  o.elim 1 fun p => eqPt r.length (vals φ σ p) (vals φ σ r)

def Low (σ : ℕ → K) (r lo : List (Lc R)) : Prop :=
  TabV φ σ lo (2 ^ min r.length 4) (eqv (min r.length 4) (vals φ σ r))

theorem spec_tabled (H : RoundClaims X σ) (r lo : List (Lc R)) (w : Weights R) :
    Spec X σ (tabled X.O r lo w) fun x => Low φ σ r lo → (x.map (val φ σ)).prod = asTable φ σ r w := by
  cases w with
  | eq p => exact Spec.pure fun _ _ => rfl
  | table v =>
    exact (spec_fold φ H v r lo).bind fun x => Spec.pure fun _ h hl => by simp [asTable, h.2 hl]

theorem spec_tables (H : RoundClaims X σ) (pc ps lc ls : List (Lc R)) (c : PcsClaim R) :
    Spec X σ (tables X.O pc ps lc ls c) fun o => Low φ σ pc lc → Low φ σ ps ls →
      ov φ σ o = asTable φ σ pc c.wCol * asTable φ σ ps c.wBit := by
  refine (spec_tabled φ H pc lc _).bind fun x => (spec_tabled φ H ps ls _).bind fun y => ?_
  split_ifs with he
  · refine Spec.pure fun _ hy hx h1 h2 => ?_
    rw [← hx h1, ← hy h2, ← List.prod_append, ← List.map_append, List.isEmpty_iff.1 he]; rfl
  · exact (V.prodList φ _).bind fun p => Spec.pure fun _ hp hy hx h1 h2 => by
      rw [← hx h1, ← hy h2, ← List.prod_append, ← List.map_append, ← hp]; rfl

theorem spec_factorAt (r : List (Lc R)) (k : ℕ) (x : Option (Lc R) × Option (List (Lc R))) :
    Spec X σ (factorAt X.O r k x) fun o =>
      ov φ σ o = ov φ σ x.1 * x.2.elim 1 fun p => 1 + vals φ σ p k + vals φ σ r k := by
  obtain ⟨_ | a, _ | p⟩ := x
  · exact Spec.pure fun _ => by simp
  · exact Spec.pure fun h => by simp only [ov, Option.elim, V.val_eq1 φ h, V.val_getD, one_mul]
  · exact Spec.pure fun _ => by simp
  · exact (V.mul φ a _).bind fun y => Spec.pure fun h hy => by
      simp only [ov, Option.elim, hy, V.val_eq1 φ h, V.val_getD]

theorem spec_factors (r : List (Lc R)) (own : List (Option (List (Lc R)))) (a : List (Option (Lc R))) :
    Spec X σ (factors X.O r own a) fun b => a.length = own.length → b.length = own.length ∧
      ∀ t < own.length, ov φ σ (b.getD t none) =
        ov φ σ (a.getD t none) * asPoint φ σ r (own.getD t none) := by
  refine (spec_eachFold _ (fun done (b : List (Option (Lc R))) => a.length = own.length →
    b.length = own.length ∧ ∀ t < own.length, ov φ σ (b.getD t none) = ov φ σ (a.getD t none) *
      (own.getD t none).elim 1 fun p => (done.map fun k => 1 + vals φ σ p k + vals φ σ r k).prod)
    _ a fun done k rest b _ => (V.seqAt _ _ _ fun x _ => spec_factorAt φ r k x).mono
      fun c _ h hI ha => ?_).mono fun b _ h ha => ?_
  · obtain ⟨hb, hv⟩ := hI ha
    have hz : (b.zip own).length = own.length := by simp [hb]
    refine ⟨h.1.trans hz, fun t ht => ?_⟩
    have e := h.2 t (by omega) (by omega)
    have v := hv t ht
    rw [List.getD_eq_getElem _ _ (by omega : t < b.length)] at v
    rw [List.getD_eq_getElem _ _ (by omega : t < c.length), e, List.getElem_zip, v,
      List.getD_eq_getElem own _ ht]
    cases own[t] <;> simp [mul_assoc]
  · obtain ⟨hb, hv⟩ := h (fun ha => ⟨ha, fun t _ => by cases own.getD t none <;> simp⟩) ha
    refine ⟨hb, fun t ht => ?_⟩
    rw [hv t ht, asPoint]
    cases own.getD t none with
    | none => rfl
    | some p => simp only [Option.elim, List.map_reverse, List.prod_reverse, eqPt]; rfl

end Aggregate.Iop.Fidelity.Opening

namespace Aggregate.Iop.Fidelity.Opening

open Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner.Open
open Aggregate.Iop.Fidelity.Top (Weights PcsClaim)
open Aggregate.Iop.Fields (K E4)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} (φ : R →ₐ[K] E4) {σ : ℕ → K}

theorem weighs_ext (X : Model K R) {k : ℕ} {w : Weights R} {f : ℕ → E4} (h : Top.Weighs φ σ k w f)
    {r : List (Lc R)} (hr : r.length = k) :
    asTable φ σ r w * asPoint φ σ r (pointOf w) = Open.ext k f (vals φ σ r) := by
  cases w with
  | eq p =>
    obtain ⟨q, hq, hf⟩ := h
    rw [ext_congr hf, ext_eqv (V.two φ X), eqPt_congr hq.2 fun _ _ => rfl]
    simp only [asTable, asPoint, pointOf, Option.elim, one_mul, hr]; rfl
  | table v =>
    rw [ext_congr h.2]
    simp only [asTable, asPoint, pointOf, Option.elim, mul_one, hr]; rfl

theorem spec_alignment (H : RoundClaims X σ) (u h : Lc R) (pr pc ps s : List (Lc R))
    (cs : List (PcsClaim R)) (g : Inner.Group) :
    Spec X σ (alignment X.O u h pr pc ps s cs) fun _ => ∀ cl : Fin 9 → Inner.Claim E4,
      List.Forall₂ (Top.IsClaim φ σ g) cs (List.ofFn cl) → pr.length = g.logMsg →
      pc.length = g.kappa → ps.length = 6 →
      val φ σ h = (∑ t : Fin 9, val φ σ u ^ (t : ℕ) * eqPt g.logMsg (cl t).prow (vals φ σ pr) *
        Open.ext g.kappa (cl t).wcol (vals φ σ pc) * Open.ext 6 (cl t).wbit (vals φ σ ps)) *
        ∑ b : Fin 64, eqv 6 (vals φ σ ps) b * vals φ σ s b := by
  refine spec_flush.bind fun _ => (spec_low φ ps).bind fun ls => spec_flush.bind fun _ =>
    (spec_low φ pc).bind fun lc => spec_flush.bind fun _ => (spec_fold φ H s ps ls).bind fun f =>
    (V.eachAt _ _ cs fun c _ => spec_tables φ H pc ps lc ls c).bind fun a0 =>
    (spec_factors φ pr _ a0).bind fun a1 => (spec_factors φ pc _ a1).bind fun a2 =>
    (spec_factors φ ps _ a2).bind fun a3 => (spec_need _).bind fun _ =>
    (spec_batch φ u _).bind fun w => (V.assertMul φ w f h).mono
      fun _ _ hm hw hn h3 h2 h1 h0 hf _ hlc _ hls _ cl hcl hr hc hs => ?_
  obtain ⟨l9, hat⟩ := List.forall₂_iff_get.1 hcl
  rw [List.length_ofFn] at l9
  simp only [List.length_map, l9] at h1 h2 h3
  obtain ⟨l1, h1⟩ := h1 (h0.1.trans l9)
  obtain ⟨l2, h2⟩ := h2 l1
  obtain ⟨l3, h3⟩ := h3 l2
  rw [← hm, hw, hf.2 hls, hs, Open.ext, List.length_map, l3,
    ← Fin.sum_univ_eq_sum_range (fun t => val φ σ u ^ t * vals φ σ (a3.map fun x => x.getD []) t) 9]
  congr 1
  · refine sum_congr rfl fun t _ => ?_
    have ht := t.2
    have tc : t.1 < cs.length := by omega
    obtain ⟨w1, w2, w3, _⟩ : Top.IsClaim φ σ g cs[t.1] (cl t) := by
      have := hat t tc (by rw [List.length_ofFn]; exact ht)
      rwa [List.get_ofFn] at this
    have e3 : vals φ σ (a3.map fun x => x.getD []) t = ov φ σ (a3.getD t none) := by
      rw [V.vals_map φ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega : t.1 < a3.length)]
      have := List.all_eq_true.1 hn a3[t.1] (List.getElem_mem _)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
      rw [hx]; rfl
    have gm : ∀ F : PcsClaim R → Option (List (Lc R)), (cs.map F).getD t none = F cs[t.1] :=
      fun F => by rw [List.getD_eq_getElem _ _ (by simpa using tc), List.getElem_map]
    rw [e3, h3 t ht, h2 t ht, h1 t ht, gm, gm, gm,
      List.getD_eq_getElem _ _ (by omega : t.1 < a0.length), h0.2 t tc (by omega) hlc hls,
      ← weighs_ext φ X w1 hc, ← weighs_ext φ X w2 hs, eqPt_congr w3.2 fun _ _ => rfl]
    have ep : asPoint φ σ pr (some cs[t.1].pRow) = eqPt g.logMsg
        (fun i => val φ σ (cs[t.1].pRow.getD i [])) (vals φ σ pr) := by rw [← hr]; rfl
    rw [ep]; ring

end Aggregate.Iop.Fidelity.Opening
