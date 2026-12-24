import RobustTables.Proof.Rate.Plan

/-! # Means of values that are read from a random table -/
noncomputable section
namespace RobustTables.Rate.Mean
open Common Common.KeyOnly MoulinTables Finset Function Classical
open scoped ENNReal

section General
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
theorem mean_lazy (c : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) : mean (lazy ν c T) φ = mean (lawWith (ro ν) c T) fun r => φ r.1 := by
  rw [lazy_eq_lawWith, mean_map]; rfl
theorem lazy_seq (c : Prog Z V α) (k : α → Prog Z V β) (T : Tab V) (φ : β → ℝ≥0∞) :
    mean (lazy ν (c >>= k) T) φ = mean (lawWith (ro ν) c T) fun r => mean (lazy ν (k r.1) r.2) φ := by
  simp only [mean_lazy, mean_lawWith_seq]
theorem lazy_pure (a : α) (T : Tab V) (φ : α → ℝ≥0∞) : mean (lazy ν (pure a) T) φ = φ a := mean_pure _ _
theorem lazy_map (f : α → β) (c : Prog Z V α) (T : Tab V) (φ : β → ℝ≥0∞) : mean (lazy ν (f <$> c) T) φ = mean (lazy ν c T) fun a => φ (f a) := by
  simp only [mean_lazy, mean_lawWith_map]
/-- The mean of a sum of values that are read one after the other. -/
theorem lazy_add (t : Touch) (c : Prog Z V α) (d : Prog Z V β) (T : Tab V) (φ : α → ℝ≥0∞) (ψ : β → ℝ≥0∞) :
    (mean (lawWith (ro ν) c T) fun r => mean (lazy ν d r.2) fun b => φ r.1 + ψ b) = mean (lazy ν c T) φ + mean (lazy ν d T) ψ := by
  rw [mean_lazy ν c, ← t Z β V ν α c d T ψ, ← mean_add]
  refine mean_congr _ fun r _ => ?_
  rw [mean_add, mean_const]
theorem lazy_mapM (t : Touch) (f : α → Prog Z V ℝ≥0∞) (l : List α) (T : Tab V) :
    mean (lazy ν (l.mapM f) T) List.sum = (l.map fun a => mean (lazy ν (f a) T) id).sum := by
  induction l generalizing T with
  | nil => exact lazy_pure ν _ _ _
  | cons a l ih =>
    rw [List.mapM_cons, lazy_seq, List.map_cons, List.sum_cons, ← ih, ← lazy_add ν t]
    refine mean_congr _ fun r _ => ?_
    rw [bind_pure_comp, lazy_map]
    rfl
theorem via_mapM {Q : Type} {R : Q → Type} (h : (x : Q) → Prog Z V (R x)) (f : α → Prog Q R β) (l : List α) :
    (l.mapM f).via h = l.mapM fun a => (f a).via h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, via_pure, ih]
theorem via_only {Q : Type} {R : Q → Type} {t : Q → Prop} {h h' : (x : Q) → Prog Z V (R x)} (e : ∀ x, t x → h x = h' x) {c : Prog Q R α} (o : Only t c) :
    c.via h = c.via h' := by
  induction c with
  | ret a => rfl
  | draw μ k ih => exact congrArg _ (funext fun b => ih b (o b))
  | ask x k ih =>
    show (h x).bind _ = (h' x).bind _
    rw [e x o.1]; exact congrArg _ (funext fun r => ih r (o.2 r))
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {c : Prog Z V α} {k : α → Prog Z V β} (h : Leaves P c) (e : ∀ a, P a → Leaves P' (k a)) :
    Leaves P' (c >>= k) := by
  induction c with
  | ret a => exact e a h
  | draw μ f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun b => ih b (h b)
theorem leaves_true (c : Prog Z V α) : Leaves (fun _ => True) c := by
  induction c with
  | ret a => trivial
  | draw μ f ih => exact ih
  | ask x f ih => exact ih
theorem leaves_via {Q : Type} {R : Q → Type} {P : α → Prop} (h : (x : Q) → Prog Z V (R x)) {c : Prog Q R α} (l : Leaves P c) : Leaves P (c.via h) := by
  induction c with
  | ret a => exact l
  | draw μ k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_bind (leaves_true (h x)) fun r _ => ih r (l r)
theorem lazy_le {c : Prog Z V ℝ≥0∞} {b : ℝ≥0∞} (l : Leaves (· ≤ b) c) (T : Tab V) : mean (lazy ν c T) id ≤ b := by
  rw [mean_lazy]; exact mean_le _ (lawWith_leaves l T)
/-- The program makes at most `n` calls, each meets `t`, and each result meets `P`. -/
def Small (t : Z → Prop) (P : α → Prop) : Prog Z V α → ℕ → Prop
  | .ret a, _ => P a | .draw _ k, n => ∀ b, Small t P (k b) n | .ask x k, n => t x ∧ 0 < n ∧ ∀ r, Small t P (k r) (n - 1)
variable {t : Z → Prop}
theorem Small.mono {P : α → Prop} {c : Prog Z V α} {n m : ℕ} (h : Small t P c n) (e : n ≤ m) : Small t P c m := by
  induction c generalizing n m with
  | ret a => exact h
  | draw μ f ih => exact fun b => ih b (h b) e
  | ask x f ih => exact ⟨h.1, h.2.1.trans_le e, fun r => ih r (h.2.2 r) (by omega)⟩
theorem Small.bind {P : α → Prop} {P' : β → Prop} {c : Prog Z V α} {k : α → Prog Z V β} {n m : ℕ} (h : Small t P c n)
    (e : ∀ a, P a → Small t P' (k a) m) : Small t P' (c >>= k) (n + m) := by
  induction c generalizing n with
  | ret a => exact (e a h).mono le_add_self
  | draw μ f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, by have := h.2.1; omega, fun r => (ih r (h.2.2 r)).mono (by have := h.2.1; omega)⟩
theorem Small.map {P : α → Prop} {P' : β → Prop} {c : Prog Z V α} {f : α → β} {n : ℕ} (h : Small t P c n) (e : ∀ a, P a → P' (f a)) :
    Small t P' (f <$> c) n := Small.bind (m := 0) (k := fun a => pure (f a)) h e
theorem Small.mem {P : α → Prop} {c : Prog Z V α} {n : ℕ} (h : Small t P c n) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) c T).support,
    P r.1 ∧ Tab.size r.2 ≤ Tab.size T + n ∧ ∀ z, r.2 z ≠ none → T z ≠ none ∨ t z := by
  induction c generalizing n T with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨h, le_self_add, fun _ => .inl⟩
  | draw μ f ih =>
    intro r hr
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b) T r hr
  | ask x f ih =>
    intro r hr
    obtain ⟨o, ho, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨a, b, c⟩ := ih o.1 (h.2.2 o.1) o.2 r hr
    refine ⟨a, b.trans ((add_le_add_left (ro_size ν ho) _).trans (le_of_eq ?_)), fun z hz => (c z hz).elim (fun e => ?_) .inr⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.2.1.ne'
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; push_cast; ring
    · rw [(mem_ro ν ho).1] at e
      by_cases y : z = x
      · exact .inr (y ▸ h.1)
      · exact .inl (by rwa [update_of_ne y] at e)
end General

variable {p : Profile} (key : Key) (G : Gauge p) (Q : ℕ)
/-- The cost of one attempt. -/
def one (a : Name) : Reader p ℝ≥0∞ := (fun n : Nonce p.seeds => G.cost n.x) <$> see (.nonce a)
/-- The sums over the committed attempts and the complete lists. -/
def sums (S : Finset Name) (L : Finset (Listing p)) (s : Faces p) (T : Tab (Cell.Val (p := p))) : ℝ≥0∞ :=
  ∑ a ∈ S, expect key s T (one G a) + G.a * (Q - #S : ℕ) + ∑ l ∈ L, expect key s T (G.val l) + G.b * (Q - #L : ℕ)
theorem expect_total (t : Touch) (S : Finset Name) (L : Finset (Listing p)) (s : Faces p) (T) :
    expect key s T (G.total Q S L) = if #S ≤ Q ∧ #L ≤ Q then sums key G Q S L s T else 0 := by
  simp only [Gauge.total, Set.ncard_coe_finset, S.finite_toSet, L.finite_toSet, true_and]
  split_ifs with h
  · simp only [Finset.finite_toSet_toFinset, expect, via_bind, via_pure, via_mapM]
    have e := lazy_add Cell.law t (S.toList.mapM fun a => (one G a).via (fromCells key s)) (L.toList.mapM fun l => (G.val l).via (fromCells key s)) T
      (fun u => u.sum + G.a * (Q - #S : ℕ)) fun v => v.sum + G.b * (Q - #L : ℕ)
    rw [mean_add_const, mean_add_const, lazy_mapM _ t, lazy_mapM _ t, Finset.sum_map_toList, Finset.sum_map_toList] at e
    rw [lazy_seq, sums, add_assoc]
    refine Eq.trans (mean_congr _ fun r _ => ?_) e
    rw [bind_pure_comp, lazy_map]
    simp only [id, add_assoc]
  · exact lazy_pure _ _ _ _
/-- A read of cells keeps the mean of the sums. -/
theorem sums_touch (t : Touch) {β : Type} (c : OnCells p β) (S L s T) :
    mean (lawWith (ro Cell.law) c T) (fun r => sums key G Q S L s r.2) = sums key G Q S L s T := by
  simp only [sums, mean_add, mean_sum, mean_const, expect, t _ _ _ Cell.law _ c]
variable {key G Q}
theorem one_le {N} (ok : G.Ok key N) (s T a) : expect key s T (one G a) ≤ 1 :=
  lazy_le _ (leaves_via _ (show Leaves (· ≤ 1) (one G a) from fun _ => ok.cost.1 _)) T
theorem sums_le {N} (ok : G.Ok key N) {S : Finset Name} {L : Finset (Listing p)} (hS : #S ≤ Q) (hL : #L ≤ Q) (len : ∀ l ∈ L, l.positions.length ≤ 16) (s T) :
    sums key G Q S L s T ≤ 18 * Q := by
  have a : ∑ a ∈ S, expect key s T (one G a) ≤ #S • 1 := sum_le_card_nsmul _ _ _ fun a _ => one_le ok s T a
  have b : ∑ l ∈ L, expect key s T (G.val l) ≤ #L • 17 := sum_le_card_nsmul _ _ _ fun l hl => lazy_le _ (leaves_via _ (ok.top.2 l (len l hl))) T
  have c : (#S : ℝ≥0∞) + (Q - #S : ℕ) = Q := by rw [← Nat.cast_add, Nat.add_sub_cancel' hS]
  have d : (#L : ℝ≥0∞) + (Q - #L : ℕ) = Q := by rw [← Nat.cast_add, Nat.add_sub_cancel' hL]
  calc _ ≤ #S • 1 + 1 * ((Q - #S : ℕ) : ℝ≥0∞) + #L • 17 + 17 * ((Q - #L : ℕ) : ℝ≥0∞) := by
        unfold sums; gcongr; exacts [ok.cost.2.1, ok.top.1]
    _ = (#S + (Q - #S : ℕ)) + 17 * (#L + (Q - #L : ℕ)) := by simp only [nsmul_eq_mul]; ring
    _ = _ := by rw [c, d]; ring
/-- A nonce that was not read costs at most the bound in the mean. -/
theorem one_fresh {N} (ok : G.Ok key N) {s : Faces p} {T : Tab (Cell.Val (p := p))} {a} (h : s.covers a ≠ none) (hT : T (.nonce a) = none) :
    expect key s T (one G a) ≤ G.a := by
  obtain ⟨r, e⟩ := Option.ne_none_iff_exists'.1 h
  refine le_trans (le_of_eq ?_) ok.cost.2.2
  simp only [expect, one, see, via_map, via_call, fromCells, e, Option.elim, lazy_map, id, nonceOf]
  rw [mean_lazy, cell, lawWith_call, ro_none _ hT, mean_map]
  simp only [Cell.law, Hidden.law, mean_bind', mean_pure', mean_const]

end RobustTables.Rate.Mean
