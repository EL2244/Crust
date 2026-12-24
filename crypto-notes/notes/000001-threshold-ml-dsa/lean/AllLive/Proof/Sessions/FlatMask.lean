import AllLive.Proof.Sessions.FlatCalm
/-! # One Respond, with masks and with sums -/
noncomputable section
namespace AllLive.Proof.Mk
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
variable {G : Setting} {α β : Type} (g : Tbl G) (b : Fixed G) (K : Kept G)
variable {Lab : Dig → Dig → Prop} {i : G.Party} {a lb : Dig}

theorem run_inner (k v T) : run g (inner false b i a lb k v K) T =
    (lazyT (fun _ => unif _) (readAll (fun j => j ≠ i ∧ j ∉ G.C) fun j => pairAt i j lb k) T).map
      fun r => ((v + ∑ j, sgn i j (r.1 j), K), r.2) := by
  rw [inner, run_map, run, Common.via_each]
  congr 3; funext j; split_ifs
  · exact Common.via_call ..
  · rfl
theorem mask_le {T : Tb G} {σ : Sent G} {k} (v) (t : Tie Lab T σ) (f : Fit Lab a lb) (hi : i ∉ G.C) (new : σ (a, k) i = none)
    {F : _ → ℝ≥0∞} {F' : _ → ℝ≥0∞}
    (l : ∀ z T', Tie Lab T' (put σ a k i (z, v)) → F ((z, K), T') ≤ F' (z, K.put (put σ a k i (z, v)))) :
    avg (run g (inner false b i a lb k v K) T) F ≤ avg (fixed g (summed b i a lb k v (K.put σ))) F' := by
  let c (j : G.Party) : Prop := j ≠ i ∧ j ∉ G.C
  have cH (j) : c j ↔ j ∈ G.Cᶜ.erase i := by simp only [c, mem_erase, mem_compl]
  let E (z : Vec 5 Fq) := F' (z, K.put (put σ a k i (z, v)))
  have drop (m : G.Party → Vec 5 Fq) (two : ∀ j, ¬ c j → m j = 0) : ∑ j, sgn i j (m j) = ∑ j ∈ G.Cᶜ.erase i, sgn i j (m j) :=
    (sum_subset (subset_univ _) fun j _ hj => by simp [sgn, two j fun y => hj ((cH j).1 y)]).symm
  have left : avg (run g (inner false b i a lb k v K) T) F ≤ mean (each G.r.N fun _ => unif (Vec 5 Fq)) fun u =>
      E (v + ∑ j, sgn i j (if c j then (T (pairAt i j lb k)).getD (u j) else 0)) := by
    rw [run_inner, avg_map]
    refine (avg_le_avg (F' := fun r => E (v + ∑ j, sgn i j (r.1 j))) fun r hr => ?_).trans_eq ?_
    · obtain ⟨one, two, three⟩ := read_support c _ T r hr
      have e : ∑ j, sgn i j (r.1 j) = ∑ j ∈ G.Cᶜ.erase i, sgn i j ((r.2 (pairAt i j lb k)).getD 0) :=
        (drop _ two).trans (sum_congr rfl fun j hj => by rw [one j ((cH j).2 hj)]; rfl)
      exact l _ r.2 (e ▸ t.step f hi (grows _ _ r hr) (fun y hy => (three y hy).imp fun _ h => h.2)
        (fun j hj => by rw [one j ((cH j).2 hj)]; rfl) v)
    · have := congrArg (avg · fun m => E (v + ∑ j, sgn i j (m j)))
        ((lazy_eq_map ..).symm.trans (read_law c (fun j => pairAt i j lb k) (fun _ _ _ _ => pairAt_inj) T))
      simp only [avg_map] at this
      exact this
  refine left.trans ?_
  rw [summed, fixed_map, avg_map]
  split_ifs with all
  · obtain ⟨d, e⟩ := t.last f hi all v
    rw [fixed_pure, avg_pure]
    refine (mean_mono _ fun u _ => le_of_eq (congrArg E (.trans ?_ e))).trans_eq (mean_const ..)
    rw [drop _ fun j hj => if_neg hj]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (d j hj)
    rw [if_pos ((cH j).2 hj), hw]; rfl
  · push Not at all
    obtain ⟨j₀, h₀, n₀⟩ := all
    have T₀ := t.unread f new (j := j₀) (by simpa [Kept.put] using n₀)
    rw [mean_each_update _ j₀, mean_comm]
    refine (mean_mono _ fun u _ => le_of_eq ?_).trans_eq ((mean_const _ (mean (unif _) E)).trans ?_)
    · refine .trans (congrArg _ (funext fun w => congrArg E ?_))
        (avg_shift i j₀ (v + ∑ j ∈ univ.erase j₀, sgn i j (if c j then (T (pairAt i j lb k)).getD (u j) else 0)) E)
      rw [← sum_erase_add _ _ (mem_univ j₀), if_pos ((cH j₀).2 h₀), T₀, update_self, add_assoc]
      exact congrArg (v + · + _) (sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.1 hj).1]) |>.trans (add_assoc ..) |>
        ((add_assoc ..).symm.trans ·)
    · rw [show fixed g (sample (unif (Vec 5 Fq)) : L G _) = unif _ from PMF.bind_pure _]; rfl

/-- A judgement on code that runs with masks and with sums, from the records `K`. -/
def Judge (P : Tb G → Sent G → Prop) (p p' : LK G α) (Q : α → Tb G → Sent G → Prop) : Prop :=
  ∀ T σ (F : (α × Kept G) × Tb G → ℝ≥0∞) (F' : α × Kept G → ℝ≥0∞), P T σ →
    (∀ x T σ, Q x T σ → F ((x, K), T) ≤ F' (x, K.put σ)) → avg (run g (p K) T) F ≤ avg (fixed g (p' (K.put σ))) F'
variable {g K} {P : Tb G → Sent G → Prop} {Q : α → Tb G → Sent G → Prop}
theorem Judge.pure (x : α) (h : ∀ T σ, P T σ → Q x T σ) : Judge g K P (pure x) (pure x) Q := fun T σ F F' p l =>
  (avg_pure _ F).trans_le ((l x T σ (h T σ p)).trans_eq (avg_pure _ F').symm)
theorem Judge.bind {p p' : LK G α} {f f' : α → LK G β} {S : β → Tb G → Sent G → Prop} (h : Judge g K P p p' Q)
    (h' : ∀ x, Judge g K (Q x) (f x) (f' x) S) : Judge g K P (p >>= f) (p' >>= f') S := fun T σ F F' x l => by
  rw [fixed_then, show (p >>= f) K = p K >>= fun y => f y.1 y.2 from rfl, run_bind, avg_bind, avg_bind]
  exact h T σ (fun r => avg (run g (f r.1.1 r.1.2) r.2) F) (fun r => avg (fixed g (f' r.1 r.2)) F') x
    fun y T σ q => h' y T σ F F' q l
theorem Judge.map {p p' : LK G α} {S : Tb G → Sent G → Prop} (f : α → β) (h : Judge g K P p p' fun _ => S) :
    Judge g K P (f <$> p) (f <$> p') fun _ => S :=
  Judge.bind (f := fun x => Pure.pure (f x)) (f' := fun x => Pure.pure (f x)) h fun _ => .pure _ fun _ _ x => x
theorem Judge.each {n : ℕ} {f f' : Fin n → LK G α} (I : ℕ → Tb G → Sent G → Prop)
    (h : ∀ j : Fin n, Judge g K (I j) (f j) (f' j) fun _ => I (j + 1)) : Judge g K (I 0) (each n f) (each n f') fun _ => I n := by
  induction n generalizing I with
  | zero => exact .pure _ fun _ _ x => x
  | succ n ih => exact (h 0).bind fun _ => (ih (fun m => I (m + 1)) fun j => h j.succ).bind fun _ => .pure _ fun _ _ x => x
variable (Lab i a) in
/-- Inside a Respond of party `i` on the session `a`, before attempt `n`. -/
def Inside (σ₀ : Sent G) (n : ℕ) (T : Tb G) (σ : Sent G) : Prop := Tie Lab T σ ∧ (∀ m : Fin G.r.K, n ≤ m → σ (a, m) i = none) ∧
  ∀ x j, (σ x j).isSome → (σ₀ x j).isSome ∨ x.1 = a ∧ j = i
theorem judge_answers (hi : i ∉ G.C) {t : Tok G.r} {e : Session G.r} (f : Fit Lab e.ssid lb) (picks want σ₀) :
    Judge g K (Inside Lab i e.ssid σ₀ 0) (each G.r.K (answers (inner false) b i t e lb picks want))
      (each G.r.K (answers summed b i t e lb picks want)) fun _ => Inside Lab i e.ssid σ₀ G.r.K := by
  refine .each _ fun k => ?_
  have skip : Judge g K (Inside Lab i e.ssid σ₀ k) (pure (none : Option (Vec 5 Fq))) (pure none)
      fun _ => Inside Lab i e.ssid σ₀ (k + 1) := .pure _ fun T σ x => ⟨x.1, fun m h => x.2.1 m (by omega), x.2.2⟩
  unfold answers; split
  · split_ifs
    · refine Judge.bind (Q := fun _ => Inside Lab i e.ssid σ₀ k) (fun T σ F F' x l => ?_) fun w =>
        Judge.map _ fun T σ F F' x l => ?_
      · rw [run_quiet g ((calm_known _ b ..).calls K), fixed_known, fixed_known, PMF.pure_map, avg_pure, avg_pure]
        exact l _ T σ x
      · refine mask_le g b K _ x.1 f hi (x.2.1 k le_rfl) fun z T' y => l z T' _ ⟨y, fun m h => ?_, fun u j h => ?_⟩
        · rw [put, update_of_ne fun q => by have := congrArg (·.2.val) q; dsimp only at this; omega]
          exact x.2.1 m (by omega)
        · by_cases q : u = (e.ssid, k)
          · subst q
            by_cases q' : j = i
            · exact .inr ⟨rfl, q'⟩
            · rw [put, update_self, update_of_ne q'] at h; exact x.2.2 _ j h
          · rw [put, update_of_ne q] at h; exact x.2.2 u j h
    · exact skip
  · exact skip
end AllLive.Proof.Mk
