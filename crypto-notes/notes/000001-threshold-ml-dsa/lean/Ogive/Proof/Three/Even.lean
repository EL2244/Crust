import Ogive.Proof.Three.EvenMask
import Ogive.Proof.Three.BaseCalls
import Ogive.Proof.Three.TidyShapeStep
/-! # Shut masks and hidden common masks become uniform -/
noncomputable section
namespace Ogive.Three.Proof
namespace EvenStep
open Classical Finset Function Common Common.Hop Three.Front Real
open scoped ENNReal
variable {Γ : Setting} {α β : Type} {A : Mat} {n m : ℕ}

def isMask : Cell Γ → Bool | .msk .. | .bld .. => true | _ => false
theorem calls_within {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} (h : Within (¬ c · = true) p) (n : ℕ) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b) n
  | ask z k ih => exact ⟨by rw [Bool.eq_false_iff.2 h.1]; exact Nat.zero_le _, fun r => ih r (h.2 r) _⟩
theorem spends_both {Z : Type} {V : Z → Type} {c : Z → Bool} {P : α → Prop} {p : Prog Z V α} {k : ℕ} (h : Law.Calls c p k) (l : Leaves P p) (le : k ≤ n) :
    Law.Spends c p n fun a m => P a ∧ n ≤ m + k := by
  induction p generalizing n k with
  | ret a => exact ⟨l, Nat.le_add_right ..⟩
  | draw q f ih => exact fun b hb => ih b (h b hb) (l b) le
  | ask z f ih => exact ⟨h.1.trans le, fun r => (ih r (h.2 r) (l r) (Nat.sub_le_sub_right le _)).imp fun a m e => ⟨e.1, by have := h.1; omega⟩⟩
theorem usual (A : Mat) : Usual (Calm (isMask (Γ := Γ) · = true) .late A) late := usual_calm nofun fun z h => by
  cases z <;> first | exact .inl ⟨_, _, _, _, rfl⟩ | exact .inr ⟨_, _, _, rfl⟩ | exact absurd h nofun
/-- The code reads at most n cells of masks. -/
def Cost (A : Mat) (p : C Γ α) (n : ℕ) : Prop := ∀ w, Law.Calls isMask (under .late A w p) n
theorem cost_calm {p : C Γ α} (h : Within (Calm (isMask · = true) .late A) p) : Cost A p n := fun _ => calls_within (within_under h) n
theorem cost_bind {p : C Γ α} {f : α → C Γ β} (h : Cost A p n) (h' : ∀ a, Cost A (f a) m) : Cost A (p >>= f) (n + m) := fun w => by
  rw [under_bind]; exact calls_add (h w) fun y => h' y.1 y.2
theorem cost_run {p : Three.Code Γ α} {f : α → C Γ β} (h' : ∀ a, Cost A (f a) m) : Cost A (run p >>= f) m :=
  Nat.zero_add m ▸ cost_bind (cost_calm ((usual A).run p)) h'
theorem cost_ite {c : Prop} {_ : Decidable c} {p q : C Γ α} (h : c → Cost A p n) (h' : ¬ c → Cost A q n) : Cost A (if c then p else q) n := by
  split_ifs with e; exacts [h e, h' e]
theorem cost_halves (P pid r x₀ x c lb) : Cost A (realHalves (Γ := Γ) A P pid r x₀ x c lb) 1 :=
  cost_run fun _ => cost_ite (fun _ => cost_run fun _ _ => trivial) fun _ => cost_bind (m := 0) (fun w => by
    rw [under_sec]; exact Law.calls_map.2 (calls_one _)) fun _ _ => trivial
theorem calls_mapM {ι : Type} {l : List ι} {f : ι → L Γ α} (h : ∀ i, Law.Calls isMask (f i) 1) : Law.Calls isMask (l.mapM f) l.length := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact calls_le (h i) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp; omega)
theorem cost_unmask (S lb) (l : List (Hash × Fin 3)) (h : l.length ≤ 2) : Cost A (sec (Γ := Γ) (.unmask S lb l)) 2 := fun w => by
  rw [under_sec]
  refine calls_le (n := 0) (m := 2) (calls_within (only_low (only_of_noDraw (noDraw_each fun _ => (only_sealOf (U := fun _ => True) fun _ => trivial).noDraw)
    (clear_all (fun _ => nofun) fun _ _ _ => nofun))).within 0) (fun _ => Law.calls_map.2 ?_) le_rfl
  exact Law.calls_map.2 (Law.calls_mono (calls_mapM fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial) h)
theorem others_le (S : Seats Γ) (p : Fin 3) : ((honest S).filter (· ≠ p)).length ≤ 2 :=
  ((List.filter_sublist.filter _).length_le).trans (by revert p; decide)
theorem cost_release (β e i P r x₀ d₁ l k told) : Cost A (release (Γ := Γ) late A β e i P r x₀ d₁ l k told) 3 := by
  refine cost_run fun _ => cost_ite nofun fun _ => ?_
  unfold releaseByDigest
  cases ((β.stages (i, d₁)).getLast?.bind fun y => (e.digs (i, d₁)).getLast?.bind fun z => y.st.places[k - 1]?.map (y, z, ·.2)) with
  | none => exact fun _ => trivial
  | some y =>
    refine cost_run fun _ => cost_run fun _ => cost_ite (fun _ w => ?_) fun _ _ => trivial
    rw [under_map, Law.calls_map]; revert w
    refine cost_ite nofun fun _ => cost_run fun _ => cost_ite (fun _ => cost_bind (m := 2) (cost_halves _ _ _ _ _ _ _) fun _ => cost_ite nofun fun _ =>
      cost_bind (m := 0) (cost_unmask _ _ _ ((List.length_filterMap_le ..).trans (others_le ..))) fun _ => cost_calm (within_bind ((usual A).open _) fun _ => within_pure _))
      fun _ => cost_ite nofun fun _ => cost_bind (m := 2) (cost_halves _ _ _ _ _ _ _) fun _ => cost_bind (n := 1) (m := 1) (fun w => ?_) fun _ _ => trivial
    rw [under_sec]; exact Law.calls_map.2 (calls_one _)
theorem next_gives {v a x₀} {b b' : Books Γ} {e e' : Extra Γ} {x r} (h : Next v a x₀ b e x r b' e') (f : e'.Fine) :
    e.gives ≤ e'.gives ∧ ∀ i d k told, x = .release i d k told → b.key ≠ none → b.at i d ≠ none → e'.gives = e.gives + 1 := by
  cases h with
  | dead h => exact absurd f h
  | idle h => exact ⟨le_rfl, fun _ _ _ _ e a b => by subst e; exact (h.elim a b).elim⟩
  | releaseDigest | releaseLast | releaseName | releaseEvent => exact ⟨Nat.le_succ _, fun _ _ _ _ _ _ _ => rfl⟩
  | _ => exact ⟨le_rfl, nofun⟩
/-- What is left for a state. -/
def left (s : All Γ) : ℕ := 3 * (3 * Γ.Qa - s.2.2.2.1.gives)
theorem host_cost (x : Op Γ) {s : All Γ} (f : s.2.2.2.1.Fine) :
    ∃ k ≤ left s, Law.Calls isMask (host late x s) k ∧ Leaves (fun y => y.2.2.2.2.1.Fine → left y.2 + k ≤ left s) (host late x s) := by
  have lv {k} (h : ∀ y : Both Γ x.Reply, y.2.2.Fine → Ends late s.1 s.2.1 s.2.2.1 s.2.2.2.1 x y → 3 * (3 * Γ.Qa - y.2.2.gives) + k ≤ left s) :
      Leaves (fun y => y.2.2.2.2.1.Fine → left y.2 + k ≤ left s) (host late x s) :=
    leaves_bind (leaves_serve _ (lv_answer late s.1 s.2.1 x s.2.2.1 s.2.2.2.1) _) fun y hy fy => h y.1 fy (hy fy).2.2
  have easy (c : Cost s.1.2 (answer late s.1 s.2.1 x s.2.2.1 s.2.2.2.1) 0) :=
    (⟨0, Nat.zero_le _, Law.calls_map.2 (c _), lv fun y fy hy => by have := (next_gives hy fy).1; unfold left; omega⟩ :
      ∃ k ≤ left s, Law.Calls isMask (host late x s) k ∧ Leaves (fun y => y.2.2.2.2.1.Fine → left y.2 + k ≤ left s) (host late x s))
  by_cases r : ∃ i d k told, x = .release i d k told
  · obtain ⟨i, d, k, told, rfl⟩ := r
    by_cases al : Allowed s.2.2.1 s.2.2.2.1 late.level (.release i d k told)
    · have few : s.2.2.2.1.gives < 3 * Γ.Qa := al.2.1 le_rfl
      cases hk : s.2.2.1.key with
      | none => exact easy fun w => by rw [answer_fine _ _ _ _ _ f, if_pos al]; simp only [step, hk]; trivial
      | some key =>
        cases ha : s.2.2.1.at i d with
        | none => exact easy fun w => by rw [answer_fine _ _ _ _ _ f, if_pos al]; simp only [step, hk, ha]; trivial
        | some y =>
          refine ⟨3, by unfold left; omega, Law.calls_map.2 ?_, lv fun y fy hy => ?_⟩
          · rw [answer_fine _ _ _ _ _ f, if_pos al]; simp only [step, hk, ha]; exact cost_release _ _ _ _ _ _ _ _ _ _ _
          · have := (next_gives hy fy).2 _ _ _ _ rfl (by simp [hk]) (by simp [ha]); unfold left; omega
    · exact easy fun w => by rw [answer_fine _ _ _ _ _ f, if_neg al]; trivial
  · exact easy (cost_calm ((usual _).answer _ _ x (fun i d k told e => absurd ⟨i, d, k, told, e⟩ r) _ _))
theorem calls_after (p : Prog (Op Γ) Op.Reply Forgery) : ∀ (s : All Γ) n, (s.2.2.2.1.Fine → left s ≤ n) →
    Law.Calls isMask (p.serve (host late) s >>= fun r => final late r.1 r.2) n := by
  induction p with
  | ret o => exact fun s n _ => Law.calls_map.2 (cost_calm ((usual _).verdict ..) _)
  | draw q k ih => exact fun s n h b _ => ih b s n h
  | ask x k ih =>
    intro s n h
    show Law.Calls isMask ((host late x s >>= fun r => (k r.1).serve (host late) r.2) >>= fun r => final late r.1 r.2) n
    rw [LawfulMonad.bind_assoc]
    refine Law.calls_bind.2 ?_
    by_cases f : s.2.2.2.1.Fine
    · obtain ⟨c, le, calls, lv⟩ := host_cost x f
      exact (spends_both calls lv (le.trans (h f))).imp fun y m e => ih y.1 y.2 m fun fy => by have := e.1 fy; have := h f; omega
    · rw [host_dead late x f]; exact ih (junk x) s n h
theorem play_renyi (B : Caller Γ) : renyi (2 ^ 24) (lazy (Cell.law false) (play start (host late) (final late) B) fun _ => none)
    (lazy (Cell.law true) (play start (host late) (final late) B) fun _ => none) ≤ .ofReal (exp (640 / 2 ^ 72)) ^ (9 * Γ.Qa) := by
  refine renyi_lazy (c := isMask) (by norm_num) (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))) (fun z h => ?_) (fun z h => ?_) _ _ _
    fun a _ x _ => calls_after (B a) (first a x) _ fun _ => by show 3 * (3 * Γ.Qa - 0) ≤ _; omega
  · cases z with
    | msk | bld => exact mask_renyi
    | _ => exact absurd h nofun
  · cases z with
    | msk | bld => exact absurd h nofun
    | _ => rfl
end EvenStep
open Common Common.Hop Real in
theorem evens : Evens := fun Γ B => by
  have h := EvenStep.play_renyi B
  rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul] at h
  have k := toReal_apply_le_renyi (by norm_num) (exp_pos _).le h true
  rw [vaultGame, vaultGame, chance_on, chance_on]
  refine k.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg ENNReal.toReal_nonneg _))
  rw [← exp_mul, exp_le_exp, maskLoss]
  have : (0 : ℝ) ≤ Γ.Qa := Nat.cast_nonneg _
  push_cast; nlinarith
end Ogive.Three.Proof
