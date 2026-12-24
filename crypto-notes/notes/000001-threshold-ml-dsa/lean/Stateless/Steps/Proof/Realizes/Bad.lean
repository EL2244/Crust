import Stateless.Steps.Proof.Realizes.BadCount
import Stateless.Steps.Proof.Realizes.BadChain
/-! # Old values and false proofs

A counted point adds at most eight values to those that the table gave or named, so among `Q` counted points each gives an old value
with chance at most `8 Q / 2^512`. Otherwise it takes a chain on a false statement out of a doomed state with the chance of one round. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)

variable {P : Setup} {T : Table P} {x : Pt P}

/-! ## Old values -/
theorem card_B64 : (Fintype.card B64 : ℝ≥0∞) = 2 ^ 512 := by
  have : Fintype.card B64 = 2 ^ 512 := by simp only [B64, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [this, Nat.cast_pow, Nat.cast_ofNat]
theorem encard_slots (slots : Slots) : {h | ∃ x y, x ≠ y ∧ slots x y = some h}.encard ≤ 6 := by
  have : {h | ∃ x y, x ≠ y ∧ slots x y = some h} ⊆
      (fun p : Place × Place => (slots p.1 p.2).getD 0) '' ↑(univ.filter fun p : Place × Place => p.1 ≠ p.2) :=
    fun h ⟨x, y, n, e⟩ => ⟨(x, y), by simpa using n, by simp [e]⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (by decide)
theorem encard_names (x : Pt P) : x.names.encard ≤ 7 * x.counts.toNat := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
  case pub.next V slots => exact (Set.encard_insert_le _ _).trans ((add_le_add (encard_slots slots) le_rfl).trans (by rfl))
  case pub.weights => exact (Set.encard_insert_le _ _).trans (by simp [Pt.counts]; norm_num)
  all_goals simp [Pt.names, Pt.counts]
theorem encard_out (x : Pt P) (v : Pt.Reply P x) : {h | x.out v = some h}.encard ≤ x.counts.toNat := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> simp [Pt.out, Pt.counts]
theorem names_step {r : Pt.Reply P x × Table P} (a : r ∈ (lawWith (ro (Pt.law P)) x.step T).support) :
    (Names r.2).encard ≤ (Names T).encard + 8 * x.counts.toNat := by
  have : Names r.2 ⊆ Names T ∪ (x.names ∪ {h | x.out r.1 = some h}) := by
    rcases mem_after (mem_step a).2 with ⟨-, e⟩ | ⟨y, u, c, e, -⟩ <;> rw [e]
    · exact names_update ..
    · obtain ⟨h, o, -, s, n, -⟩ := Pt.coin_spec c
      refine (names_update ..).trans (Set.union_subset (names_update ..) (Set.union_subset (s.trans ?_) ?_))
      · exact Set.insert_subset (.inr (.inr o)) fun _ k => .inr (.inl k)
      · simp [(n u).1]
  refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (Set.encard_union_le _ _).trans ((add_le_add (encard_names x) (encard_out x r.1)).trans_eq ?_)
  ring
theorem mean_out (x : Pt P) (S : Set B64) {k : ℕ} (h : x.counts → S.encard ≤ k) :
    mean (Pt.law P x) (fun v => ind (∃ h, x.out v = some h ∧ h ∈ S)) ≤ x.counts.toNat * (k / 2 ^ 512) := by
  have key (h : S.encard ≤ k) : mean (unif B64) (fun v => ind (∃ h, some v = some h ∧ h ∈ S)) ≤ (1 : ℕ) * (k / 2 ^ 512) := by
    rw [Nat.cast_one, one_mul, ← card_B64]
    exact (mean_ind_mono _ fun v _ ⟨_, e, m⟩ => Option.some.inj e ▸ m).trans (mean_unif_set S k h)
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _
  case pub.point | pub.weights | u | zk | vh | tag => simp [Pt.out]
  all_goals exact key (h rfl)
theorem mean_dup {k : ℕ} (h : x.counts → (Names T ∪ x.names).encard ≤ k) :
    mean (lawWith (ro (Pt.law P)) x.step T) (fun r => ind (Dup T x r.1)) ≤ x.counts.toNat * (k / 2 ^ 512) := by
  rw [law_step, mean_bind]
  simp only [mean_map, mean_const]
  rcases e : T x with _ | v
  · rw [ro_none _ e, mean_map]
    exact (mean_ind_mono _ fun v _ d => d.2).trans (mean_out x _ h)
  · simp [Dup, e]

/-! ## False proofs -/
/-- The coin of a new hash that is no old value is drawn afresh. -/
theorem mean_coin {y : Pt.Reply P x → Pt P} (hy : ∀ v, x.coin v = some (y v)) (n : T x = none)
    (E : ∀ v, Pt.Reply P (y v) → Prop) {ε : ℝ≥0∞} (hE : ∀ v, mean (Pt.law P (y v)) (fun u => ind (E v u)) ≤ ε) :
    mean (lawWith (ro (Pt.law P)) x.step T) (fun r => ind (¬ Dup T x r.1 ∧ ∃ u, r.2 (y r.1) = some u ∧ E r.1 u)) ≤ ε := by
  rw [law_step, ro_none _ n, mean_bind, mean_map]
  refine mean_le _ fun v _ => ?_
  by_cases d : Dup T x v
  · simp [d]
  obtain ⟨h, o, m, -, -, ne, -⟩ := Pt.coin_spec (hy v)
  have fresh : update T x (some v) (y v) = none := by
    rw [update_of_ne ne]
    by_contra k
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 k
    exact d ⟨n, h, o, .inl (mem_names hu m)⟩
  simp only [Pt.after, hy v, Option.elim, ro_none _ fresh, mean_map, update_self, Option.some.injEq, exists_eq_left']
  exact (mean_ind_mono _ fun u _ k => k.2).trans (hE v)
variable {Cl : Table P → B64 → Inst P → Prop}
theorem mean_unsafe (D : Decodes Cl) (k : Closed T) (i : Inj T) (safe : Safe Cl T) (x : Pt P) :
    mean (lawWith (ro (Pt.law P)) x.step T) (fun r => ind (¬ Dup T x r.1 ∧ ¬ Safe Cl r.2)) ≤
      x.counts.toNat * (1 / Fintype.card P.F.E + 64 / (Fintype.card P.F.E - 2 ^ 16 : ℕ)) := by
  rcases n : T x with _ | v
  swap
  · rw [step_held k n, mean_pure, ind_neg fun b => b.2 safe]; exact zero_le
  have key {r} (a : r ∈ (lawWith (ro (Pt.law P)) x.step T).support) (b : ¬ Dup T x r.1 ∧ ¬ Safe Cl r.2) :
      ∃ VP z s hs w ms pts j, Chain r.2 s VP hs w ms pts j ∧ ¬ Holds z.T₁ z.T₂ ∧ ¬ z.Doomed w ms pts j ∧ Cl T VP z ∧
        ((x = .pub (.start s VP) ∧ j = 0) ∨
          ∃ i : Fin 5, j = i + 1 ∧ x = .pub (.chain s (hs i) (ms i)) ∧ Chain T s VP hs w ms pts i) := by
    have := b.2
    simp only [Safe, not_forall] at this
    obtain ⟨VP, z, s, hs, w, ms, pts, j, l, cl, c, f, u⟩ := this
    exact ⟨VP, z, s, hs, w, ms, pts, j, c, f, u, leaves_doom D k safe a n b.1 cl c l f u⟩
  by_cases h₁ : ∃ s VP, x = .pub (.start s VP)
  · obtain ⟨s, VP, rfl⟩ := h₁
    refine le_trans (mean_ind_mono _ fun r a b => ⟨b.1, ?_⟩) ((mean_coin (y := fun h => .pub (.weights VP h)) (fun _ => rfl) n
      (fun _ w => ∃ z ms pts, Cl T VP z ∧ ¬ Holds z.T₁ z.T₂ ∧ ¬ z.Doomed w ms pts 0) fun _ => mean_start D i VP).trans ?_)
    · simp only [Pt.counts, Bool.toNat_true, Nat.cast_one, one_mul, le_self_add]
    · obtain ⟨VP', z, s', hs, w, ms, pts, j, c, f, u, cl, ⟨e, rfl⟩ | ⟨_, -, e, -⟩⟩ := key a b <;> cases e
      obtain e : r.1 = hs 0 := Option.some.inj ((step_holds a).symm.trans c.1)
      exact ⟨w, e ▸ c.2.1, z, ms, pts, cl, f, u⟩
  by_cases h₂ : ∃ s h m, x = .pub (.chain s h m)
  · obtain ⟨s, h, m, rfl⟩ := h₂
    refine le_trans (mean_ind_mono _ fun r a b => ⟨b.1, ?_⟩) ((mean_coin (y := fun h => .pub (.point h)) (fun _ => rfl) n
      _ fun _ => mean_chain D i safe s h m).trans ?_)
    · simp only [Pt.counts, Bool.toNat_true, Nat.cast_one, one_mul, le_add_self]
    · obtain ⟨VP, z, s', hs, w, ms, pts, j, c, f, u, cl, ⟨e, -⟩ | ⟨j, rfl, e, c₀⟩⟩ := key a b <;> cases e
      obtain ⟨c₁, p, c₂, c₃⟩ := c.2.2 j (Nat.lt_succ_self _)
      obtain e : r.1 = hs (j + 1) := Option.some.inj ((step_holds a).symm.trans c₁)
      exact ⟨p, e ▸ c₂, VP, z, hs, w, ms, pts, j, cl, f, c₀, rfl, rfl, c₃.symm, u⟩
  refine mean_le _ fun r a => (ind_neg fun b => ?_).trans_le zero_le
  obtain ⟨VP, z, s, hs, w, ms, pts, j, -, -, -, -, ⟨e, -⟩ | ⟨_, -, e, -⟩⟩ := key a b
  exacts [h₁ ⟨_, _, e⟩, h₂ ⟨_, _, _, e⟩]

/-- **Old values and false proofs.** -/
theorem badBound : BadBound := by
  intro P J held Cl D Memo τ α e p t Q hp
  have := mean_ideal_le (J := J) (held := held) (Cl := Cl) e (Ψ := fun β => ind β.bad)
    (δ := 1 / Fintype.card P.F.E + 64 / (Fintype.card P.F.E - 2 ^ 16 : ℕ) + (8 * Q : ℕ) / 2 ^ 512)
    (Inv := fun n β => β.Good Cl ∧ (Names β.T).encard + 8 * n ≤ 8 * Q) (fun m n β l i => ⟨i.1, le_trans (by gcongr) i.2⟩)
    (fun z β n l i r a => ⟨base_good a i.1, le_trans ?_ i.2⟩) (fun z β n l i => ?_) hp (σ := St.init)
    ⟨good_init, by simp [St.init, Names]⟩ t
  · refine this.trans_eq ?_
    simp only [St.init, ind_false, zero_add, mul_add _ (_ + _), Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc]
    congr 2; ring
  · rcases z with x | z
    · have := names_step (mem_base_pt a).1
      calc _ ≤ (Names β.T).encard + 8 * x.counts.toNat + 8 * (n - x.counts.toNat : ℕ) := by gcongr; rfl
        _ = _ := by rw [add_assoc, ← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' (show x.counts.toNat ≤ n from l)]
    · rw [(mem_base_side a).1]; rfl
  · by_cases b : β.bad
    · exact (mean_ind_le_one _ _).trans ((ind_pos b).ge.trans le_self_add)
    rcases z with x | z
    · obtain ⟨inj, safe⟩ := i.1.2 b
      have dup := mean_dup (T := β.T) (x := x) (k := 8 * Q) fun c => by
        have l : 1 ≤ n := by simpa [Base.counts, c] using l
        refine (Set.encard_union_le _ _).trans (le_trans ?_ (i.2.trans_eq (by push_cast; rfl)))
        refine add_le_add le_rfl ((encard_names x).trans ?_)
        simp only [c, Bool.toNat_true]
        exact_mod_cast (by omega)
      simp only [base, mean_map, ind_neg b, zero_add, mul_add _ (_ + _)]
      refine le_trans (mean_ind_mono _ fun r _ k => ?_) ((mean_ind_or_le _ _ _).trans
        (add_le_add (mean_unsafe D i.1.1 inj safe x) dup))
      tauto
    · exact mean_le _ fun r a => le_trans (by rw [(mem_base_side a).2]) le_self_add
end Stateless.Steps.Ops
