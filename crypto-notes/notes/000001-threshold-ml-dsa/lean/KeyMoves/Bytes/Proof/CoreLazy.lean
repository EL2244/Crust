import KeyMoves.Bytes.Proof.CoreKem

/-! # A ciphertext is rarely touched before its slot is read, and a slot may be drawn at its first read -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links (mean_unif_entry)
variable {T : Sorts} {F : Frame T} {α : Type} {keys : Keys F} (links : Links F) {t : Caps F} {γ : ℝ}

theorem touch_le (hγ : F.suite.Spread γ) (ek : ℕ) (L : List ℕ) :
    mean (unif (F.suite.Coins × GyreHelped.Links.Key)) (fun a => ind ((F.suite.enc ek a.1).1 ∈ L)) ≤ L.length * .ofReal γ := by
  simp only [mean_unif_prod, mean_const]
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.mem_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine (mean_ind_or_le ..).trans ((add_comm ..).trans_le (add_le_add ih ?_))
    rw [← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), mean_unif_share]
    exact ENNReal.ofReal_le_ofReal (hγ ek c)
/-- A call reads the draw of a slot only if it is the first read of this slot. -/
theorem semi_update {x : F.Slot} (a) {c : Call F} {u : Sigs × Tbl F × Ghost F} (h : c ≠ .kem (.link x) ∨ u.2.2.1 x ≠ none) {i : DecidableEq F.Slot} :
    semiHost keys links (@update _ _ i t x a) c u = semiHost keys links t c u := by
  rcases c with _ | _ | _ | (y | _) | _ | _ | _
  case kem.link =>
    simp only [semiHost, answers, semiKem]
    by_cases e : y = x
    · subst e; obtain ⟨_, e⟩ := Option.ne_none_iff_exists'.1 (h.resolve_left fun h => h rfl); simp only [e]
    · simp only [ctOf, update_of_ne e]
  all_goals rfl
theorem semi_read {x : F.Slot} (c : Call F) (u : Sigs × Tbl F × Ghost F) (h : u.2.2.1 x ≠ none) (r) (hr : r ∈ (semiHost keys links t c u).support) :
    r.2.2.2.1 x ≠ none ∧ (r.2.2.2.2.2 x → u.2.2.2.2 x) := by
  obtain e | ⟨a, -, e⟩ := semi_ghost links hr <;> rw [e]
  · exact ⟨h, id⟩
  cases a
  case «open» => exact ⟨h, id⟩
  rename_i z; simp only [semiKem]; split; · exact ⟨h, id⟩
  have : x ≠ z := by rintro rfl; contradiction
  exact ⟨by simpa [this] using h, fun f => f.resolve_right fun f => this f.1⟩
theorem hit_le (hγ : F.suite.Spread γ) (x : F.Slot) {i : DecidableEq F.Slot} {p : Prog (Call F) Call.Ans α} {m} (hp : p.Calls Call.isOracle m)
    {u : Sigs × Tbl F × Ghost F} (h : u.2.2.1 x = none ∧ ¬ u.2.2.2.2 x) : mean (unif (F.suite.Coins × GyreHelped.Links.Key)) (fun a =>
      mean (lawWith (semiHost keys links (@update _ _ i t x a)) p u) fun r => ind (Hit keys (@update _ _ i t x a) x r.2.2.2)) ≤
      (u.2.2.2.1.length + m : ℕ) * .ofReal γ := by
  have base := (touch_le hγ (keys x.host).1 u.2.2.2.1).trans (show _ ≤ ((u.2.2.2.1.length + m : ℕ) : ℝ≥0∞) * .ofReal γ by gcongr; exact Nat.le_add_right ..)
  induction p generalizing u m with
  | ret b =>
    refine le_trans (mean_mono _ fun a _ => (mean_pure ..).trans_le (ind_mono fun f => ?_)) base
    simpa [ctOf] using (f.resolve_left h.2).2
  | draw l k ih =>
    simp only [lawWith, mean_bind]; rw [mean_comm]
    exact mean_le _ fun b _ => ih b (hp b) h base
  | ask c k ih =>
    by_cases e : c = .kem (.link x)
    · subst e
      refine le_trans (mean_mono _ fun a _ => mean_le _ fun r hr => ind_mono fun f => ?_) base
      simp only [lawWith, semiHost, answers, semiKem, h.1, PMF.pure_map, PMF.pure_bind] at hr
      by_contra n
      have := lawWith_inv (Inv := fun u : Sigs × Tbl F × Ghost F => u.2.2.1 x ≠ none ∧ ¬ u.2.2.2.2 x)
        (fun c u a r b => ⟨(semi_read links c u a.1 r b).1, fun f => a.2 ((semi_read links c u a.1 r b).2 f)⟩) _ (by simpa [ctOf, n] using h.2) r hr
      exact f.elim this.2 fun f => this.1 f.1
    simp only [lawWith, mean_bind, semi_update links _ (.inl e)]; rw [mean_comm]
    refine mean_le _ fun r hr => ?_
    have : (r.2.2.2.1 x = none ∧ ¬ r.2.2.2.2.2 x) ∧ r.2.2.2.2.1.length ≤ u.2.2.2.1.length + c.isOracle.toNat := by
      obtain f | ⟨a, rfl, f⟩ := semi_ghost links hr <;> rw [f]
      · exact ⟨h, Nat.le_add_right ..⟩
      cases a
      case «open» => exact ⟨h, le_rfl⟩
      rename_i z; simp only [semiKem]; split; · exact ⟨h, Nat.le_add_right ..⟩
      have : x ≠ z := fun f => e (f ▸ rfl)
      exact ⟨⟨by simpa [this] using h.1, fun f => f.elim h.2 fun f => this f.1⟩, le_rfl⟩
    have le : ((r.2.2.2.2.1.length + (m - c.isOracle.toNat) : ℕ) : ℝ≥0∞) * .ofReal γ ≤ (u.2.2.2.1.length + m : ℕ) * .ofReal γ := by
      have a := hp.1; have b := this.2; gcongr ?_ * _; exact Nat.cast_le.2 (by omega)
    exact (ih r.1 (hp.2 _) this.1 ((touch_le hγ _ _).trans (by gcongr; exact Nat.le_add_right ..))).trans le
theorem hits_le (hγ : F.suite.Spread γ) {p : Prog (Call F) Call.Ans α} {m} (hp : p.Calls Call.isOracle m) : mean (unif (Caps F)) (fun t =>
    mean (lawWith (semiHost keys links t) p (blank F)) fun r => ind (∃ x, Hit keys t x r.2.2.2)) ≤ Fintype.card F.Slot * (m * .ofReal γ) := by
  refine (mean_mono _ fun t _ => (mean_ind_mono _ fun r _ ⟨x, h⟩ => ⟨x, mem_univ x, h⟩).trans (mean_ind_exists_le ..)).trans ?_
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ ((m : ℝ≥0∞) * .ofReal γ) fun x _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
  rw [mean_unif_entry x, mean_comm]
  exact mean_le _ fun t _ => (hit_le links hγ x hp ⟨rfl, id⟩).trans_eq (by simp [blank])

variable (G : Scene F)
theorem strict_eq (s : Sigs) (vk d σ) : (F.suite.verify vk (F.suite.message d) σ && (!true || (forged F G.P s vk d σ).isEmpty)) = G.strict s.1 vk d σ := by
  unfold Scene.strict
  cases e : F.suite.verify vk (F.suite.message d) σ; · rfl
  rw [Bool.eq_iff_iff]; simp [forged, e]
theorem semi_lazy (p : Prog (Call F) Call.Ans α) (φ : α → ℝ≥0∞) (u : Sigs × Tbl F × Ghost F) :
    mean (unif (Caps F)) (fun t => mean (lawWith (semiHost G.keys G.links t) p u) fun r => φ r.1) =
      mean (lawWith (lazyHost G) p (u.1.1, u.2.1, u.2.2.1)) fun r => φ r.1 := by
  induction p generalizing u with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih]
  | ask c k ih =>
    by_cases e : ∃ x, c = .kem (.link x) ∧ u.2.2.1 x = none
    · obtain ⟨x, rfl, e⟩ := e
      rw [mean_unif_entry x]
      simp only [lawWith, lazyHost, e, mean_bind, mean_map]
      refine congrArg _ (funext fun a => (mean_congr _ fun t _ => ?_).trans (ih _ (u.1, u.2.1, update u.2.2.1 x (some _),
        (F.suite.enc (G.keys x.host).1 a.1).1 :: u.2.2.2.1, fun y => u.2.2.2.2 y ∨ y = x ∧ (F.suite.enc (G.keys x.host).1 a.1).1 ∈ u.2.2.2.1)))
      rw [semiHost, answers]
      simp only [semiKem, e, ctOf, update_self, PMF.pure_map, mean_pure]
      exact congrArg (mean · _) (lawWith_congr (h := semiHost G.keys G.links _) (h' := semiHost G.keys G.links t)
        (Inv := fun u => u.2.2.1 x ≠ none) (fun c u h => semi_update G.links a (.inr h)) (fun c u h r hr => (semi_read G.links c u h r hr).1) _ (by simp))
    have same (t) : semiHost G.keys G.links t c u = semiHost G.keys G.links (Classical.arbitrary _) c u := by
      rcases c with _ | _ | _ | (y | _) | _ | _ | _
      case kem.link => obtain ⟨_, f⟩ := Option.ne_none_iff_exists'.1 fun f => e ⟨y, rfl, f⟩; simp only [semiHost, answers, semiKem, f]
      all_goals rfl
    simp only [lawWith, mean_bind, same]; rw [mean_comm]; simp only [ih]
    rcases c with _ | _ | _ | (y | _) | _ | _ | _
    case kem.link => obtain ⟨_, f⟩ := Option.ne_none_iff_exists'.1 fun f => e ⟨y, rfl, f⟩; simp only [semiHost, answers, semiKem, lazyHost, f, PMF.pure_map, mean_pure]
    case check => simp only [semiHost, answers, lazyHost, mean_pure, ← strict_eq]; rfl
    all_goals simp only [semiHost, answers, semiKem, lazyHost, mean_map, mean_pure]
    rfl
variable (hγ : F.suite.Spread γ) {p : Prog (Call F) Call.Ans α} {m : ℕ} (hp : p.Calls Call.isOracle m) {φ : α → ℝ≥0∞} (hφ : ∀ a, φ a ≤ 1)
include hγ hp hφ
theorem eager_le : eager G.keys G.links p φ ≤ lazily G p φ + Fintype.card F.Slot * (m * .ofReal γ) := by
  refine (mean_mono _ fun t _ => eager_semi G.keys G.links t p hφ).trans ?_
  rw [mean_add, semi_lazy]; exact add_le_add_right (hits_le _ hγ hp) _
theorem lazily_le : lazily G p φ ≤ eager G.keys G.links p φ + Fintype.card F.Slot * (m * .ofReal γ) := by
  refine (semi_lazy G p φ (blank F)).ge.trans ((mean_mono _ fun t _ => semi_eager G.keys G.links t p hφ).trans ?_)
  rw [mean_add]; exact add_le_add_right (hits_le _ hγ hp) _

end KeyMoves.Bytes
