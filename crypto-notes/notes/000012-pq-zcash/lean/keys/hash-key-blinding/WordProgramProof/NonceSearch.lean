import WordProgramProof.KeyProofInstance
import WordProgramProof.StepBounds
/-! With SHAKE128 a random function, the signer's search for a nonce runs out with probability at most 2^-184 a call, in any game. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.SlotPrograms
open FamilyFormats PT Function
section
variable {X Y Qy En Φ α : Type} [Fintype Y] [Nonempty Y] {T : Finset Y} {S : Finset (X → Y)} {n : ℕ} {pt : Φ → ℕ → X}
theorem fresh_one {x} (f : ∀ ω ∈ S, ∀ y, update ω x y ∈ S) : (#{ω ∈ S | ω x ∈ T} : ℝ) ≤ #T / Fintype.card Y * #S := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos), ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le, ← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun p => (p.1 x, update p.1 x p.2)) ?_ ?_
  · rintro ⟨ω, y⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_univ, and_true] at h ⊢
    exact ⟨h.2, f _ h.1 _⟩
  · rintro ⟨ω, y⟩ - ⟨ω', y'⟩ - e
    simp only [Prod.mk.injEq] at e ⊢
    refine ⟨funext fun z => ?_, by simpa using congrFun e.2 x⟩
    by_cases hz : z = x
    · exact hz ▸ e.1
    · simpa [update_of_ne hz] using congrFun e.2 z
/-- membership in S does not depend on the values at the points x 0, .., x (n - 1) -/
def Free (S : Finset (X → Y)) (n : ℕ) (x : ℕ → X) : Prop := ∀ ω ∈ S, ∀ i < n, ∀ y, update ω (x i) y ∈ S
theorem fresh_all {x} (j : ∀ i < n, ∀ k < i, x k ≠ x i) (f : Free S n x) : ∀ m ≤ n, (#{ω ∈ S | ∀ i < m, ω (x i) ∈ T} : ℝ) ≤ (#T / Fintype.card Y) ^ m * #S
  | 0, _ => by simp
  | m + 1, l => by
    have a := fresh_one (T := T) (S := {ω ∈ S | ∀ i < m, ω (x i) ∈ T}) (x := x m) fun ω h y =>
      mem_filter.2 ⟨f _ (mem_filter.1 h).1 _ l _, fun i u => by rw [update_of_ne (j m l i u)]; exact (mem_filter.1 h).2 i u⟩
    rw [filter_filter] at a
    simp only [Nat.forall_lt_succ_right, pow_succ', mul_assoc]
    exact a.trans (by gcongr; exact fresh_all j f m (by omega))
theorem dry_card {ans : (X → Y) → Qy → En} {cls : Qy → Φ} {ok : Φ → Prop} (j : ∀ φ, ok φ → ∀ i < n, ∀ k < i, pt φ k ≠ pt φ i)
    (loc : ∀ ω q φ, ok φ → φ ≠ cls q → ∀ i < n, ∀ y, ans (update ω (pt φ i) y) q = ans ω q) (p : OP Qy En α) :
    ∀ (Q : ℕ) (S : Finset (X → Y)) (U : Set Φ), (∀ φ ∉ U, ok φ → Free S n (pt φ)) → (∀ ω ∈ S, (p.calls (ans ω)).length ≤ Q) →
      (#{ω ∈ S | ∃ c ∈ p.calls (ans ω), cls c.1 ∉ U ∧ ok (cls c.1) ∧ ∀ i < n, ω (pt (cls c.1) i) ∈ T} : ℝ) ≤ Q * (#T / Fintype.card Y) ^ n * #S := by
  induction p with
  | ret => intro Q S U _ _; simp only [OP.calls, List.not_mem_nil, false_and, exists_false, filter_false, card_empty, Nat.cast_zero]; positivity
  | ask q k ih =>
    rintro (_ | Q) S U f l
    · rw [filter_false_of_mem fun ω m _ => nomatch l ω m]; simp
    have mp : ∀ ω ∈ S, ans ω q ∈ S.image (ans · q) := fun ω m => mem_image_of_mem _ m
    have a : (#{ω ∈ S | cls q ∉ U ∧ ok (cls q) ∧ ∀ i < n, ω (pt (cls q) i) ∈ T} : ℝ) ≤ (#T / Fintype.card Y) ^ n * #S := by
      by_cases c : cls q ∉ U ∧ ok (cls q)
      · simpa only [c, not_false_eq_true, true_and] using fresh_all (j _ c.2) (f _ c.1 c.2) n le_rfl
      · rw [filter_false_of_mem fun ω _ h => c ⟨h.1, h.2.1⟩, card_empty, Nat.cast_zero]; positivity
    have b : (#{ω ∈ S | ∃ c ∈ (k (ans ω q)).calls (ans ω), cls c.1 ∉ insert (cls q) U ∧ ok (cls c.1) ∧ ∀ i < n, ω (pt (cls c.1) i) ∈ T} : ℝ) ≤ Q * (#T / Fintype.card Y) ^ n * #S := by
      rw [card_eq_sum_card_fiberwise (f := (ans · q)) (t := S.image (ans · q)) (fun ω m => mp ω (mem_filter.1 m).1), card_eq_sum_card_fiberwise (s := S) mp, Nat.cast_sum, Nat.cast_sum, mul_sum]
      refine sum_le_sum fun e _ => le_trans (Nat.cast_le.2 (card_le_card fun ω m => ?_)) (ih e Q _ (insert (cls q) U) (fun φ u o ω m i h y => ?_) fun ω m => ?_)
      · simp only [mem_filter] at m ⊢; exact ⟨⟨m.1.1, m.2⟩, m.2 ▸ m.1.2⟩
      · rw [Set.mem_insert_iff, not_or] at u; rw [mem_filter] at m ⊢
        exact ⟨f φ u.2 o ω m.1 i h y, (loc ω q φ o u.1 i h y).trans m.2⟩
      · rw [mem_filter] at m; exact m.2 ▸ Nat.le_of_succ_le_succ (l ω m.1)
    refine le_trans (Nat.cast_le.2 ((card_le_card fun ω m => ?_).trans (card_union_le _ _))) ((Nat.cast_add _ _).trans_le ((add_le_add a b).trans_eq (by push_cast; ring)))
    obtain ⟨m, c, u, v⟩ := mem_filter.1 m
    simp only [mem_union, mem_filter, m, true_and]
    by_cases e : cls c.1 = cls q
    · exact .inl (e ▸ v)
    · exact .inr ⟨c, (List.mem_cons.1 u).resolve_left fun x => e (x ▸ rfl), fun x => (Set.mem_insert_iff.1 x).elim e v.1, v.2⟩
/-- Each call q names a family cls q of n points, and its answer reads no other family. A program of Q calls names a family with all values in T with probability at most Q (|T| / |Y|)^n. -/
theorem dry_rare {_ : Fintype (X → Y)} {ans : (X → Y) → Qy → En} {cls : Qy → Φ} {ok : Φ → Prop} (j : ∀ φ, ok φ → ∀ i < n, ∀ k < i, pt φ k ≠ pt φ i)
    (loc : ∀ ω q φ, ok φ → φ ≠ cls q → ∀ i < n, ∀ y, ans (update ω (pt φ i) y) q = ans ω q) {p : OP Qy En α} {Q : ℕ} (l : ∀ ω, (p.calls (ans ω)).length ≤ Q) {E}
    (e : ∀ ω, E ω → ∃ c ∈ p.calls (ans ω), ok (cls c.1) ∧ ∀ i < n, ω (pt (cls c.1) i) ∈ T) : pr E ≤ Q * (#T / Fintype.card Y) ^ n :=
  div_le_of_le_mul₀ (by positivity) (by positivity) ((Nat.cast_le.2 (card_le_card fun ω m => (@mem_filter _ _ (_) _ _).2 ⟨mem_univ _, (e ω ((@mem_filter _ _ (_) _ _).1 m).2).imp fun _ x => ⟨x.1, id, x.2⟩⟩)).trans
    (dry_card j loc p Q univ ∅ (fun _ _ _ _ _ _ _ _ => mem_univ _) fun ω _ => l ω))
end
variable {π : Par} {α : Type} {b : ℕ}
theorem miss_one (l : b ≤ 64) : (#{y : Bn π | ¬ (y 0 20).toNat % 2 ^ b = 0} : ℝ) / Fintype.card (Bn π) ≤ 1 - 1 / 2 ^ b := by
  have e := unif_add (fun y : Bn π => y 0 20) (fun _ _ => rfl) (fun x => ⟨fun _ _ => x, rfl⟩) fun x => ¬ x.toNat % 2 ^ b = 0
  have p : 2 ^ (64 - b) * 2 ^ b = 2 ^ 64 := by rw [← pow_add, Nat.sub_add_cancel l]
  have g : 2 ^ (64 - b) ≤ #{x : TowerField.K | x.toNat % 2 ^ b = 0} := by
    have : ∀ i < 2 ^ (64 - b), (BitVec.ofNat 64 (i * 2 ^ b)).toNat = i * 2 ^ b := fun i h => Nat.mod_eq_of_lt (p ▸ Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos b))
    rw [← card_range (2 ^ _)]
    refine card_le_card_of_injOn (fun i => .ofNat 64 (i * 2 ^ b)) (fun i h => by simp [-BitVec.toNat_ofNat, this i (by simpa using h)]) fun i h k u e => ?_
    have e := congrArg BitVec.toNat e; rw [this i (by simpa using h), this k (by simpa using u)] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b) e
  have s := card_filter_add_card_filter_not (s := (univ : Finset TowerField.K)) fun x => x.toNat % 2 ^ b = 0
  rw [card_univ, BlakeCipher.card_K] at s
  refine le_trans (le_of_eq ?_) (e.trans_le ((@pr_card _ _ _ inferInstance (2 ^ 64 - 2 ^ (64 - b)) ?_).trans_eq ?_))
  · unfold pr; congr!
  · rw [le_sub_iff_add_le]; exact_mod_cast (show _ + 2 ^ (64 - b) ≤ 2 ^ 64 by omega)
  · have : (2 : ℝ) ^ (64 - b) * 2 ^ b = 2 ^ 64 := by exact_mod_cast p
    rw [BlakeCipher.card_K, Nat.cast_pow, Nat.cast_ofNat, ← this]; field_simp
theorem miss_all : (1 - 1 / 2 ^ b : ℝ) ^ 2 ^ (b + 7) ≤ 1 / 2 ^ 184 := by
  have a : (1 / 2 ^ b : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
  refine (pow_le_pow_left₀ (sub_nonneg.2 a) (Real.one_sub_le_exp_neg _) _).trans ?_
  rw [← Real.exp_nat_mul, show ((2 ^ (b + 7) : ℕ) : ℝ) * -(1 / 2 ^ b) = -((128 : ℕ) * 1) by push_cast; field_simp; ring, Real.exp_neg, Real.exp_nat_mul, one_div]
  exact inv_anti₀ (by positivity) (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 128))
/-- the point z with the nonce i -/
def nonce (z : FamilyFormats.St) (i : ℕ) : FamilyFormats.St := update z 20 (.ofNat 64 ((z 20).toNat / 2 ^ 32 * 2 ^ 32 + i))
theorem nonce_lane (z) {i} (h : i < 2 ^ 32) : (nonce z i 20).toNat = (z 20).toNat / 2 ^ 32 * 2 ^ 32 + i := by
  have := (z 20).isLt; rw [nonce, update_self, BitVec.toNat_ofNat]; omega
theorem nonce_nonce (z) {i} (h : i < 2 ^ 32) : nonce (nonce z i) 0 = nonce z 0 := by
  rw [nonce, nonce_lane z h, nonce, update_idem, nonce, show ((z 20).toNat / 2 ^ 32 * 2 ^ 32 + i) / 2 ^ 32 = (z 20).toNat / 2 ^ 32 by omega]
theorem nonce_stp (c : Cell0 π) (l i z) {k} (h : k < 2 ^ 32) : nonce (stp c l i z 0) k = stp c l i z k := funext fun j => by
  by_cases e : j = 20
  · subst e; refine BitVec.eq_of_toNat_eq ?_
    rw [nonce_lane _ h]; simp only [stp, pt3, pnt, show (20 : Fin 25).1 = 20 from rfl, if_true, BitVec.toNat_ofNat]; omega
  · rw [nonce, update_of_ne e]; simp only [stp, pt3, pnt, if_neg (show ¬ j.1 = 20 from fun x => e (Fin.ext x))]
theorem srch_out (h z) : ∀ n i, ¬ (((srch (π := π) z b n i).run h).1 20).toNat % 2 ^ b = 0 → ∀ k < n + 1, ¬ ((h (z (i + k))).2.1 0 20).toNat % 2 ^ b = 0
  | 0, _, e, 0, _ => e
  | n + 1, i, e, k, l => by
    simp only [srch, ask1, OP.bind, OP.run] at e; split at e
    · exact absurd ‹_› e
    · cases k with
      | zero => assumption
      | succ k => rw [add_comm k, ← add_assoc]; exact srch_out h z n _ e k (by omega)
/-- A calls the first point of a search for b zero bits that runs out -/
def RunsOut (b : ℕ) (A : OP FamilyFormats.St (Ent π) α) (ω : (ro π).Ω) : Prop := ∃ (c : Cell0 π) (l : List W) (i z : ℕ), stp c l i z 0 ∈ (A.calls ((ro π).ans ω)).map (·.1) ∧
  ¬ (((srch (stp c l i z) b (2 ^ (b + 7) - 1) 0).run ((ro π).ans ω)).1 20).toNat % 2 ^ b = 0
/-- That covers every message that the signer absorbs in a run of A. -/
theorem absorb_out {A : OP FamilyFormats.St (Ent π) α} {ω l} : ∀ r i z c, (absorb l b r i z c).calls ((ro π).ans ω) ⊆ A.calls ((ro π).ans ω) →
    ¬ (((absorb l b r i z c).run ((ro π).ans ω)).1 20).toNat % 2 ^ b = 0 → RunsOut b A ω
  | 0, i, z, c, s, o => ⟨c, l, i, z, List.mem_map_of_mem (f := (·.1)) (s (a := (_, _)) (by rw [absorb]; cases 2 ^ (b + 7) - 1 <;> exact .head _)), o⟩
  | r + 1, _, _, _, s, o => absorb_out r _ _ _ (fun _ m => s (.tail _ m)) o
/-- For any program of at most Q calls, which may choose the words and call the points first. -/
theorem srch_rare (kf : π.kf = false) (l : b ≤ 25) {Q : ℕ} {A : OP FamilyFormats.St (Ent π) α} (h : ∀ ω, (A.calls ((ro π).ans ω)).length ≤ Q) : pr (RunsOut b A) ≤ Q / 2 ^ 184 := by
  have n : 2 ^ (b + 7) ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos (by omega)
  have kd : ∀ z i, i < 2 ^ 32 → kind π (nonce z i) = kind π z := fun z i u => by
    have := nonce_lane z u; simp only [kind, TL, kf, Bool.false_eq_true, if_false]; omega
  refine (dry_rare (T := {y : Bn π | ¬ (y 0 20).toNat % 2 ^ b = 0}) (n := 2 ^ (b + 7)) (pt := fun z i => (.inl (nonce z i) : _ ⊕ FamilyFormats.St)) (cls := (nonce · 0)) (ok := fun z => kind π z = 1 ∧ nonce z 0 = z)
    (fun z _ i u k v e => by have := nonce_lane z (i := i) (by omega); rw [← Sum.inl.inj e, nonce_lane z (by omega)] at this; omega) (fun ω q φ o e i u y => ?_) h fun ω r => ?_).trans ?_
  · have k1 := (kd φ i (by omega)).trans o.1
    have a : (.inl (own π q).1 : _ ⊕ FamilyFormats.St) ≠ .inl (nonce φ i) := fun x => by
      have x := Sum.inl.inj x
      by_cases c : kind π q = 4
      · rw [← x, own] at k1; split at k1
        · rw [(setJ_spec π q (by omega)).1] at k1; omega
        · exact absurd (c.symm.trans k1) (by omega)
      · rw [own_plain π c] at x; exact e (by rw [show q = _ from x, nonce_nonce φ (by omega), o.2])
    have s : ∀ u v, FamilyFormats.sq π u v ≠ .inl (nonce φ i) := fun u v x => by
      unfold FamilyFormats.sq at x; split at x
      · rw [← Sum.inl.inj x, (seed_spec π _ (by omega)).1] at k1; omega
      · cases x
    exact Prod.ext rfl (Prod.ext (update_of_ne a _ _) ((update_of_ne (s _ _) _ _).trans (congrArg (ω <| FamilyFormats.sq π _ ·) (update_of_ne a _ _))))
  · obtain ⟨c, w, i, z, m, o⟩ := r
    obtain ⟨x, m, e⟩ := List.mem_map.1 m
    have k1 := fun k => (pt3_tag kf ((d4 c.1 0).l ++ (w.drop (16 * i)).take 16) (show 1 < 256 by omega) z k).1
    refine ⟨x, m, ?_⟩
    rw [e, nonce_stp c w i z (by omega)]
    refine ⟨⟨k1 0, nonce_stp c w i z (by omega)⟩, fun k u => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have := srch_out _ _ _ _ o k (by omega)
    rwa [zero_add, show ((ro π).ans ω (stp c w i z k)).2.1 = ω (.inl (stp c w i z k)) from congrArg (fun x : _ × _ => ω (.inl x.1)) (own_plain π ((k1 k).trans_ne (by omega))), ← nonce_stp c w i z (k := k) (by omega)] at this
  · rw [div_eq_mul_one_div (Q : ℝ)]; gcongr
    exact (pow_le_pow_left₀ (by positivity) (miss_one (by omega)) _).trans miss_all
/-- In the game of key_euf, where no round asks for more than 9 zero bits, some search runs out with probability at most Q / 2^180. -/
theorem key_search (cid) {ι α} [Fintype ι] {m q Q : ℕ} {A : _ → GmN _ ι _ _ _ α} : let G := keyG cid; let F := tkD 1 chainId; G.Cap F A m q Q →
    (∀ k, chainShape.bits k ≤ 9) ∧ pr (fun z : (ι → (Rows.D × Rows.D) × (Fin m → Rows.D × Rows.D)) × (ro (keyR cid).κ).Ω => ∃ b ≤ 9, RunsOut b (G.play F A z.1) z.2) ≤ Q / 2 ^ 180 := fun h =>
  ⟨fun k => by unfold Sh.bits; split_ifs <;> decide, pr_prod (by positivity) fun z => (pr_mono fun _ => .imp fun _ => .imp_left Nat.lt_succ_of_le).trans ((pr_ex 10).trans
    ((sum_le_card_nsmul _ _ _ fun b u => srch_rare rfl (by have := mem_range.1 u; omega) (h z).2).trans (by
      rw [card_range, nsmul_eq_mul]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) Q])))⟩
#print axioms absorb_out
#print axioms srch_rare
#print axioms key_search
end TowerProofs.SlotPrograms
