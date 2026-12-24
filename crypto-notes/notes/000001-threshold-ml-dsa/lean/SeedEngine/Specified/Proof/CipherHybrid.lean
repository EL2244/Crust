import SeedEngine.Specified.Proof.CipherBase
import SeedEngine.Keyed.Proof.Counter
/-! The chain of games over long labels, with a price for each label. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
open SeedEngine.Setting (Few)
open Keyed (Counter expanded expanding toLabel prf prp prg answering Distinct)
open Keyed.Proof Keyed.Proof.LongRun
open scoped ENNReal
namespace Weighed

section Counts
variable {Q α β : Type} {R : Q → Type} {f : (c : Q) → R c → Option β}

theorem few_le (inh : ∀ c, Nonempty (R c)) {n : ℕ} {D : Prog Q R α} {s : Finset β} (h : Few f n D s) : #s ≤ n := by
  induction D generalizing s with
  | ret a => exact h
  | draw p k ih => obtain ⟨b, -⟩ := p.support_nonempty; exact ih b (h b)
  | ask c k ih => obtain ⟨r⟩ := inh c; exact (card_le_card subset_union_left).trans (ih r (h r))

theorem sums_le (inh : ∀ c, Nonempty (R c)) {w : β → ℝ} (hw : ∀ b, 0 ≤ w b) {W : ℝ} {D : Prog Q R α} {s : Finset β} (h : Sums f w W D s) :
    ∑ b ∈ s, w b ≤ W := by
  induction D generalizing s with
  | ret a => exact h
  | draw p k ih => obtain ⟨b, -⟩ := p.support_nonempty; exact ih b (h b)
  | ask c k ih =>
    obtain ⟨r⟩ := inh c
    exact (sum_le_sum_of_subset_of_nonneg subset_union_left fun b _ _ => hw b).trans (ih r (h r))
end Counts

variable {O L Blk α σ : Type} {RO : O → Type} {Y : L → Type} {long : L → Prop}

theorem asked_left (s : Finset L) (y : O) (r : RO y) : s ∪ (longAsked (RO := RO) (Y := Y) long (.inl y) r).toFinset = s := by
  simp [longAsked]
theorem asked_right (s : Finset L) (l : L) (r : Y l) :
    s ∪ (longAsked (RO := RO) (Y := Y) long (.inr l) r).toFinset = if long l then insert l s else s := by
  by_cases h : long l
  · simp only [longAsked, if_pos h, Option.toFinset_some]; rw [union_comm]; exact (insert_eq _ _).symm
  · simp [longAsked, h]

theorem distinct_of_few (inh : ∀ c, Nonempty (Two RO Y c)) {n : ℕ} {D : Prog (O ⊕ L) (Two RO Y) α} {s : Finset L}
    (h : Few (longAsked long) n D s) : Distinct long n D s := by
  induction D generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask c k ih =>
    rcases c with y | l
    · exact fun r => ih r (asked_left s y r ▸ h r)
    · obtain ⟨r⟩ := inh (.inr l)
      exact ⟨asked_right (RO := RO) s l r ▸ few_le inh (h r), fun r => ih r (asked_right (RO := RO) s l r ▸ h r)⟩

variable {C : Counter {l // long l} (fun l => Y l) Blk} (N : Probes C)

theorem agree_refl (l : L) (v : Y l) : N.Agree l v v := by
  unfold Probes.Agree
  split_ifs
  exacts [fun _ _ => rfl, rfl]

/-- The stream with a fixed block at all places that the rule does not ask for. -/
def cut [Nonempty Blk] (l : L) (v : Y l) : Y l :=
  if h : long l then C.join ⟨l, h⟩ ((N.probe ⟨l, h⟩).trim ((C.join ⟨l, h⟩).symm v)) else v

theorem agree_cut [Nonempty Blk] (l : L) (v : Y l) : N.Agree l v (cut N l v) := by
  unfold Probes.Agree cut
  split_ifs with h
  · intro i hi
    rw [Equiv.symm_apply_apply]
    exact Probe.trim_agrees _ _ i hi
  · rfl

theorem cost_nonneg [Fintype Blk] [Nonempty Blk] (rare : N.Rare) (l : L) : 0 ≤ N.cost l := by
  unfold Probes.cost
  split_ifs with h
  · have b : 0 ≤ N.beyond := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (rare ⟨l, h⟩)) (Nat.cast_pos.2 (@Fintype.card_pos _ (_) _))
    rw [← Nat.cast_choose_two]
    positivity
  · rfl

/-- Tables that agree entry by entry give one program. -/
theorem tables (law : ℕ → (l : L) → PMF (Y l)) {D : Prog (O ⊕ L) (Two RO Y) α} (hD : Heeds N.Unseen D) (c : ℕ)
    {T T' : (l : L) → Option (Y l)} (hT : ∀ l, Option.Rel (N.Agree l) (T l) (T' l)) :
    Prod.fst <$> D.serve (counting long law) (c, T) = Prod.fst <$> D.serve (counting long law) (c, T') := by
  induction D generalizing c T T' with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b (hD b) c hT)
  | ask x k ih =>
    rw [ask_serve, ask_serve, map_bind, map_bind]
    rcases x with y | l
    · simp only [counting, bind_map_left]
      exact congrArg _ (funext fun r => ih r (hD.2 r) c hT)
    · have r := hT l
      rcases a : T l with _ | v <;> rcases b : T' l with _ | v' <;> rw [a, b] at r
      · simp only [counting, a, b, bind_map_left]
        refine congrArg _ (funext fun v => ih v (hD.2 v) _ fun l' => ?_)
        by_cases e : l' = l
        · subst e; simp only [update_self]; exact .some (agree_refl N _ v)
        · simp only [update_of_ne e]; exact hT l'
      · cases r
      · cases r
      · simp only [counting, a, b, pure_bind]
        cases r with
        | some r => rw [hD.1 v v' r]; exact ih v' (hD.2 v') c hT

section Run
variable (h : (c : O) → σ → PMF (RO c × σ)) (φ : α × σ → ℝ≥0∞)

variable (long) in
/-- The mean of a value over the run with a table that counts long labels. -/
def run (law : ℕ → (l : L) → PMF (Y l)) (D : Prog (O ⊕ L) (Two RO Y) α) (c : ℕ) (T : (l : L) → Option (Y l)) (s : σ) : ℝ≥0∞ :=
  mean (lawWith h (Prod.fst <$> D.serve (counting long law) (c, T)) s) φ

variable (law : ℕ → (l : L) → PMF (Y l)) (c : ℕ) (T : (l : L) → Option (Y l)) (s : σ)
theorem run_ret (a : α) : run long h φ law (.ret a) c T s = φ (a, s) := mean_pure _ _
theorem run_draw {β : Type} (p : PMF β) (k) : run long h φ law (.draw p k) c T s = mean p fun b => run long h φ law (k b) c T s :=
  mean_bind _ _ _
theorem run_left (y : O) (k) : run long h φ law (.ask (.inl y) k) c T s = mean (h y s) fun r => run long h φ law (k r.1) c T r.2 :=
  mean_bind _ _ _
variable {T}
theorem run_old {l : L} {v} (e : T l = some v) (k) : run long h φ law (.ask (.inr l) k) c T s = run long h φ law (k v) c T s := by
  simp only [run, ask_serve, counting, e, pure_bind]
theorem run_new {l : L} (e : T l = none) (k) : run long h φ law (.ask (.inr l) k) c T s =
    mean (law c l) fun v => run long h φ law (k v) (if long l then c + 1 else c) (update T l (some v)) s := by
  simp only [run, ask_serve, counting, e, bind_map_left, map_bind, mean_lawWith_sample_seq]

variable [Nonempty Blk]
theorem run_cut {l : L} {k : Y l → Prog (O ⊕ L) (Two RO Y) α} (hD : Heeds N.Unseen (.ask (.inr l) k : Prog (O ⊕ L) (Two RO Y) α)) (v : Y l) :
    run long h φ law (k (cut N l v)) c (update T l (some (cut N l v))) s = run long h φ law (k v) c (update T l (some v)) s := by
  rw [run, run, ← hD.1 v _ (agree_cut N l v), tables N law (hD.2 v) c (T := update T l (some v)) (T' := update T l (some (cut N l v))) fun l' => ?_]
  by_cases e : l' = l
  · subst e; simp only [update_self]; exact .some (agree_cut N _ v)
  · simp only [update_of_ne e]
    cases T l'
    exacts [.none, .some (agree_refl N _ _)]

/-- Laws that agree from the count on, on the blocks that are asked, give one mean. -/
theorem run_congr {law law' : ℕ → (l : L) → PMF (Y l)} {D : Prog (O ⊕ L) (Two RO Y) α} (hD : Heeds N.Unseen D) {c : ℕ}
    (e : ∀ c', c ≤ c' → ∀ l (ψ : Y l → ℝ≥0∞), (∀ v, ψ (cut N l v) = ψ v) → mean (law c' l) ψ = mean (law' c' l) ψ)
    (T : (l : L) → Option (Y l)) (s : σ) : run long h φ law D c T s = run long h φ law' D c T s := by
  induction D generalizing c T s with
  | ret a => rfl
  | draw p k ih => simp only [run_draw, fun b => ih b (hD b) e]
  | ask x k ih =>
    rcases x with y | l
    · simp only [run_left, fun r => ih r (hD.2 r) e]
    · rcases a : T l with _ | v
      · rw [run_new h φ law c s a, run_new h φ law' c s a, ← e c le_rfl l _ (run_cut N h φ law' _ s hD)]
        exact mean_congr _ fun v _ => ih v (hD.2 v) (fun c' i => e c' (le_trans (by split_ifs <;> omega) i)) _ _
      · rw [run_old h φ law c s a, run_old h φ law' c s a, ih v (hD.2 v) e]
end Run

section Sum
variable (h : (c : O) → σ → PMF (RO c × σ)) {φ : α × σ → ℝ≥0∞} [Fintype Blk] [Nonempty Blk] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]

/-- Each new long label pays its price once in the sum over all games. -/
theorem weighed (hφ : ∀ r, φ r ≤ 1) (rare : N.Rare) (a b : ℕ → ℕ → (l : L) → PMF (Y l))
    (early : ∀ m c l, ¬ long l ∨ c < m → a m c l = unif (Y l) ∧ b m c l = unif (Y l)) (late : ∀ m c l, m < c → a m c l = b m c l)
    (now : ∀ m l, long l → ∀ ψ : Y l → ℝ≥0∞, (∀ v, ψ v ≤ 1) → (∀ v, ψ (cut N l v) = ψ v) →
      mean (a m m l) ψ ≤ mean (b m m l) ψ + .ofReal (N.cost l))
    (n : ℕ) {W : ℝ} {D : Prog (O ⊕ L) (Two RO Y) α} (hD : Heeds N.Unseen D) {s : Finset L} (hW : Sums (longAsked long) N.cost W D s) (c : ℕ)
    (T : (l : L) → Option (Y l)) (hT : ∀ l, T l = none → l ∉ s) (hs : ∀ l v, long l → T l = some v → l ∈ s) (t : σ) :
    ∑ m ∈ Ico c n, run long h φ (a m) D c T t + ∑ l ∈ s, ENNReal.ofReal (N.cost l) ≤
      ∑ m ∈ Ico c n, run long h φ (b m) D c T t + .ofReal W := by
  induction D generalizing s c T t with
  | ret x =>
    rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => cost_nonneg N rare l]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hW)
  | draw p k ih =>
    simp only [run_draw, ← mean_sum]
    rw [← mean_add_const, ← mean_add_const]
    exact mean_mono _ fun x _ => ih x (hD x) (hW x) c T hT hs t
  | ask x k ih =>
    rcases x with y | l
    · simp only [run_left, ← mean_sum]
      rw [← mean_add_const, ← mean_add_const]
      exact mean_mono _ fun r _ => ih r.1 (hD.2 _) (asked_left s y r.1 ▸ hW r.1) c T hT hs r.2
    · have hW' (v : Y l) : Sums (longAsked long) N.cost W (k v) (if long l then insert l s else s) := asked_right (RO := RO) s l v ▸ hW v
      rcases e : T l with _ | v
      · simp only [run_new h φ _ c t e]
        have ih' (v : Y l) (c' : ℕ) := ih v (hD.2 v) (hW' v) c' (update T l (some v)) (fun l' h' => by
            by_cases d : l' = l
            · subst d; simp at h'
            · rw [update_of_ne d] at h'
              split_ifs
              exacts [by simp [d, hT l' h'], hT l' h']) (fun l' v' hl' h' => by
            by_cases d : l' = l
            · subst d; simp [hl']
            · rw [update_of_ne d] at h'
              split_ifs
              exacts [mem_insert_of_mem (hs l' v' hl' h'), hs l' v' hl' h']) t
        have flat {c₀ c' : ℕ} (g : ℕ → ℕ → (l : L) → PMF (Y l)) (hg : ∀ m ∈ Ico c₀ n, g m c l = unif (Y l)) :
            ∑ m ∈ Ico c₀ n, (mean (g m c l) fun v => run long h φ (g m) (k v) c' (update T l (some v)) t) =
              mean (unif (Y l)) fun v => ∑ m ∈ Ico c₀ n, run long h φ (g m) (k v) c' (update T l (some v)) t := by
          rw [mean_sum]
          exact sum_congr rfl fun m hm => by rw [hg m hm]
        by_cases hl : long l
        · simp only [if_pos hl, sum_insert (hT l e)] at ih' ⊢
          have more := mean_mono (unif (Y l)) fun v _ => ih' v (c + 1)
          rw [mean_add_const, mean_add_const, ← flat a fun m hm => (early m c l (.inr (mem_Ico.1 hm).1)).1,
            ← flat b fun m hm => (early m c l (.inr (mem_Ico.1 hm).1)).2] at more
          by_cases hc : c < n
          · rw [sum_eq_sum_Ico_succ_bot hc, sum_eq_sum_Ico_succ_bot hc]
            have one := now c l hl (fun v => run long h φ (b c) (k v) (c + 1) (update T l (some v)) t)
              (fun v => mean_le_one _ hφ) (run_cut N h φ (b c) _ t hD)
            rw [mean_congr (a c c l) fun v _ => run_congr N h φ (law := a c) (law' := b c) (hD.2 v) (c := c + 1)
              (fun c' i l ψ _ => by rw [late c c' l i]) _ t]
            calc _ ≤ _ + ENNReal.ofReal (N.cost l) + _ + _ := add_le_add (add_le_add one le_rfl) le_rfl
              _ = _ + (_ + (ENNReal.ofReal (N.cost l) + _)) := by ring
              _ ≤ _ + (_ + _) := add_le_add le_rfl more
              _ = _ := (add_assoc ..).symm
          · rw [Ico_eq_empty (by omega), sum_empty, sum_empty] at more ⊢
            exact (add_le_add le_rfl le_add_self).trans more
        · simp only [if_neg hl] at ih' ⊢
          rw [flat a fun m _ => (early m c l (.inl hl)).1, flat b fun m _ => (early m c l (.inl hl)).2, ← mean_add_const, ← mean_add_const]
          exact mean_mono _ fun v _ => ih' v c
      · simp only [run_old h φ _ c t e]
        have same : (if long l then insert l s else s) = s := by
          split_ifs with hl
          exacts [insert_eq_of_mem (hs l v hl e), rfl]
        exact ih v (hD.2 v) (same ▸ hW' v) c T hT hs t
end Sum
end Weighed
open Weighed

theorem inBlocksRead_of (sw : Switch) : InBlocksRead := by
  intro O L K Blk κ RO Y Y₀ _ _ _ _ _ _ _ _ _ _ _ E F₀ gen enc long C N rare short cipher D n W hD few sums
  have inh (c : O ⊕ L) : Nonempty (Two RO Y c) := by cases c <;> infer_instance
  have pos : 0 ≤ W := by simpa using sums_le inh (cost_nonneg N rare) sums
  let g (π : Equiv.Perm Blk) (l : L) : Y l :=
    if h : long l then C.join ⟨l, h⟩ ((N.probe ⟨l, h⟩).trim fun i => π (C.ctr ⟨l, h⟩ i)) else Classical.arbitrary _
  have via (B : Prog (O ⊕ L) (Two RO Y) Prop) (π : Equiv.Perm Blk) : (B.via N.asking).via (answering π) = B.via (answering (g π)) := by
    rw [via_via]
    congr 1
    funext c
    rcases c with y | l
    · rfl
    · simp only [Probes.asking, g, answering]
      split_ifs with h
      · rw [via_map, Probe.run_via (t := fun i => π (C.ctr ⟨l, h⟩ i)) (fun i => rfl) _ _ (fun _ _ e => by simp at e), map_pure]
        congr 2
        funext i
        unfold Probe.trim
        beta_reduce
        split_ifs <;> rfl
      · rfl
  let mid (ν : (l : L) → PMF (Y l)) (m c : ℕ) (l : L) : PMF (Y l) :=
    if ¬ long l ∨ c < m then unif (Y l) else if c = m then ν l else expanded gen l
  let R (ν : (l : L) → PMF (Y l)) (m : ℕ) : ℝ≥0∞ := mean E.start fun s => run long E.answer (fun r => ind r.1) (mid ν m) D 0 (fun _ => none) s
  have pr (ν : (l : L) → PMF (Y l)) (m : ℕ) : E.Pr (aside ν (toLabel gen long m D)) = (R ν m).toReal := by
    rw [aside_toLabel, Env.pr_eq_mean]; rfl
  have law {Z : Type} (μ : PMF Z) (f : Z → Equiv.Perm Blk) (m : ℕ) :
      E.Pr (do let z ← sample μ; ((toLabel gen long m D).via N.asking).via (answering (f z))) = (R (fun l => μ.map fun z => g (f z) l) m).toReal := by
    have k := longCalls _ _ _ _ Y₀ gen long D m 0
    rw [← pr]
    simp only [Env.Pr, via, Env.law_true, mean_lawWith_sample_seq]
    exact congrArg _ (mean_congr _ fun s _ => (once E.answer _ μ (fun z => g (f z)) (fun _ _ => rfl) k.2.1 k.2.2.1 s _).symm)
  have real (m : ℕ) : R (fun l => (unif κ).map fun z => g (enc z) l) m = R (expanded gen) m := by
    refine mean_congr _ fun s _ => run_congr N _ _ hD (fun c _ l ψ hψ => ?_) _ s
    simp only [mid]
    split_ifs with a b
    · rfl
    · have hl : long l := by by_contra k; exact a (.inl k)
      rw [cipher ⟨l, hl⟩, mean_map, mean_map]
      refine mean_congr _ fun z _ => (congrArg ψ ?_).trans (hψ _)
      simp only [g, cut, dif_pos hl, Counter.gen, Equiv.symm_apply_apply]
    · rfl
  let ν (l : L) : PMF (Y l) := (unif (Equiv.Perm Blk)).map fun π => g π l
  have near (l : L) (hl : long l) : excess (ν l) ((unif (Y l)).map (cut N l)) ≤ .ofReal (N.cost l) := by
    have a : ν l = ((unif (Equiv.Perm Blk)).map fun π => (N.probe ⟨l, hl⟩).trim fun i => π (C.ctr ⟨l, hl⟩ i)).map (C.join ⟨l, hl⟩) := by
      simp only [ν, g, dif_pos hl, PMF.map_comp]; rfl
    have b : (unif (Y l)).map (cut N l) = ((unif (Fin (C.len ⟨l, hl⟩) → Blk)).map (N.probe ⟨l, hl⟩).trim).map (C.join ⟨l, hl⟩) := by
      rw [← unif_map_equiv (C.join ⟨l, hl⟩), PMF.map_comp, PMF.map_comp]
      congr 1
      funext t
      simp only [comp, cut, dif_pos hl, Equiv.symm_apply_apply]
    rw [a, b, Probes.cost, if_pos hl]
    exact (excess_map _ _ _).trans (excess_le_ofReal (sw Blk _ _ _ _ _ (rare ⟨l, hl⟩)))
  have side (a b : (l : L) → PMF (Y l)) (e : ∀ l, long l → ∀ ψ : Y l → ℝ≥0∞, (∀ v, ψ v ≤ 1) → (∀ v, ψ (cut N l v) = ψ v) →
      mean (a l) ψ ≤ mean (b l) ψ + .ofReal (N.cost l)) : ∑ m ∈ range n, (R a m).toReal ≤ ∑ m ∈ range n, (R b m).toReal + W := by
    have fin (x : (l : L) → PMF (Y l)) (m) (_ : m ∈ range n) : R x m ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _
    rw [← ENNReal.toReal_sum (fin a), ← ENNReal.toReal_sum (fin b)]
    refine toReal_le_add_ofReal (ENNReal.sum_ne_top.2 (fin b)) pos ?_
    simp only [R, ← mean_sum, range_eq_Ico]
    rw [← mean_add_const]
    refine mean_mono _ fun s _ => le_self_add.trans (weighed N E.answer (fun _ => ind_le_one _) rare (mid a) (mid b)
      (fun m c l i => ⟨if_pos i, if_pos i⟩) (fun m c l i => by simp only [mid, if_neg i.ne']) (fun m l hl ψ x y => ?_) n hD sums 0 _
      (by simp) (by simp) s)
    simpa only [mid, hl, not_true, lt_irrefl, or_self, if_false, if_true] using e l hl ψ x y
  have cutMean (l : L) (ψ : Y l → ℝ≥0∞) (y : ∀ v, ψ (cut N l v) = ψ v) : mean ((unif (Y l)).map (cut N l)) ψ = mean (unif (Y l)) ψ := by
    simp only [mean_map, y]
  have up := side ν (fun l => unif (Y l)) fun l hl ψ x y =>
    (mean_le_add_excess _ _ x).trans (add_le_add (cutMean l ψ y).le (near l hl))
  have down := side (fun l => unif (Y l)) ν fun l hl ψ x y =>
    (cutMean l ψ y).symm.trans_le ((mean_le_add_excess _ _ x).trans (add_le_add le_rfl (excess_comm _ _ ▸ near l hl)))
  rw [longStreams _ _ _ _ _ _ E F₀ gen long D n short (distinct_of_few inh few), add_sub_add_left_eq_sub]
  simp only [prg, prp, pr, law (unif κ) enc, law (unif (Equiv.Perm Blk)) fun π => π, real, sum_sub_distrib, sub_sub_sub_cancel_left]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 up, sub_le_iff_le_add'.2 down⟩

end SeedEngine.Specified.Proof
