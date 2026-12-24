import ExactSeeds.Proof.ReduceGuard
import ExactSeeds.Proof.ReduceCells
import Common.Tools.Same
/-! # Tables that are filled as they are read

A read whose value nothing uses may be left out. A cell that a run reads at most once is a fresh draw. -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
open scoped ENNReal
variable {Z α β γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- Draws in order are one draw. -/
theorem same_each {Q : Type} {R : Q → Type} {n : ℕ} {f : Fin n → Prog Q R α} {l : Fin n → PMF α}
    (h : ∀ i, (f i).Same (sample (l i))) : (each n f).Same (sample (each n l)) := by
  induction n with
  | zero => exact (Prog.Same.sample_pure _ pure).symm
  | succ n ih =>
    rw [each_succ, each_succ]
    refine ((h 0).bind fun a => (ih fun i => h i.succ).left _).trans ?_
    refine .trans ?_ (Prog.Same.sample_bind _ _ pure).symm
    refine Prog.Same.right _ fun a => .trans ?_ (Prog.Same.sample_bind _ _ pure).symm
    exact Prog.Same.right _ fun v => (Prog.Same.sample_pure _ pure).symm
/-- A value with no draw is a draw from a point mass. -/
theorem same_pure {Q : Type} {R : Q → Type} (a : α) : (pure a : Prog Q R α).Same (sample (pure a)) :=
  (Prog.Same.sample_pure a pure).symm

/-! ## Reads that nothing uses -/

/-- Two programs that no later program tells apart, if the table stays out of sight. -/
def Twin (p p' : Prog Z V α) : Prop := ∀ (β : Type) (k : α → Prog Z V β) (T : Tab V) (φ : β → ℝ≥0∞),
  mean (lawWith (ro ν) (p >>= k) T) (fun r => φ r.1) = mean (lawWith (ro ν) (p' >>= k) T) fun r => φ r.1
variable {ν}
theorem Twin.refl (p : Prog Z V α) : Twin ν p p := fun _ _ _ _ => rfl
theorem Twin.symm {p p' : Prog Z V α} (h : Twin ν p p') : Twin ν p' p := fun β k T φ => (h β k T φ).symm
theorem Twin.trans {p p' p'' : Prog Z V α} (h : Twin ν p p') (h' : Twin ν p' p'') : Twin ν p p'' :=
  fun β k T φ => (h β k T φ).trans (h' β k T φ)
theorem Twin.of_same {p p' : Prog Z V α} (h : p.Same p') : Twin ν p p' := fun β k T φ => by
  rw [(h.left k) _ (ro ν) T]
theorem Twin.bind {p p' : Prog Z V α} {f f' : α → Prog Z V β} (h : Twin ν p p') (h' : ∀ a, Twin ν (f a) (f' a)) :
    Twin ν (p >>= f) (p' >>= f') := fun γ k T φ => by
  rw [bind_assoc, bind_assoc, h γ _ T φ, mean_lawWith_seq, mean_lawWith_seq]
  exact congrArg _ (funext fun r => h' r.1 γ k r.2 φ)
theorem mean_skip (q : Prog Z V γ) (p : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν) (q >>= fun _ => p) T) (fun r => φ r.1) = mean (lawWith (ro ν) p T) fun r => φ r.1 := by
  induction q using Prog.induction_do generalizing T with
  | hp a => rw [pure_bind]
  | hs _ l k ih => simp only [bind_assoc, mean_lawWith_sample_seq, ih, mean_const]
  | hc z k ih =>
    simp only [bind_assoc, mean_lawWith_call_seq, ih]
    rcases h : T z with _ | v
    · rw [ro_none ν h, mean_map, ro_early ν z p T h fun _ _ _ => rfl]
    · rw [ro_some ν h, mean_pure]
/-- A program whose result nothing uses may be left out. -/
theorem Twin.skip (q : Prog Z V γ) (p : Prog Z V α) : Twin ν (q >>= fun _ => p) p := fun β k T φ => by
  rw [bind_assoc]
  exact mean_skip q (p >>= k) T φ
theorem Twin.mean_eq {p p' : Prog Z V α} (h : Twin ν p p') (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun r => φ r.1) = mean (lawWith (ro ν) p' T) fun r => φ r.1 := by
  simpa only [bind_pure] using h α pure T φ
/-- The host that answers admitted calls by programs on cells. -/
def guardT {X : Ctx} {τ : Type} (p : (x : VCall X) → Ledger X → τ → Prog Z V (x.Ans × τ)) (x : VCall X) (s : Ledger X × τ) :
    Prog Z V (Ledger X × Ledger X × τ) :=
  if s.1.Allowed x then (fun r => (s.1.record x r.1, s.1.record x r.1, r.2)) <$> p x s.1 s.2 else pure (s.1, s)
theorem serve_guardT {X : Ctx} {τ : Type} (p : (x : VCall X) → Ledger X → τ → Prog Z V (x.Ans × τ)) (x : VCall X)
    (k : Ledger X → Reader X α) (L : Ledger X) (t : τ) : (call x >>= k : Reader X α).serve (guardT p) (L, t) =
      if L.Allowed x then p x L t >>= fun r => (k (L.record x r.1)).serve (guardT p) (L.record x r.1, r.2)
      else (k L).serve (guardT p) (L, t) := by
  rw [serve_seq, serve_call, guardT]
  split_ifs
  · rw [bind_map_left]
  · rw [pure_bind]
/-- The worth of a way to answer from cells is the mean of one program on cells. -/
theorem worth_taped {X : Ctx} {τ : Type} (p : (x : VCall X) → Ledger X → τ → Prog Z V (x.Ans × τ)) (t : τ) (T : Tab V)
    (D : Reader X α) (φ : α → ℝ≥0∞) : worth (taped ν p) (t, T) D φ =
      mean (lawWith (ro ν) (D.serve (guardT p) (Ledger.empty X, t)) T) fun r => φ r.1.1 := by
  unfold worth
  generalize Ledger.empty X = L
  induction D using Prog.induction_do generalizing L t T with
  | hp a => simp only [serve_pure, mean_lawWith_pure]
  | hs _ l k ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, ih]
  | hc x k ih =>
    rw [serve_guardT, mean_lawWith_call_seq, guard]
    split_ifs
    · simp only [taped, mean_map, mean_lawWith_seq, ih]
    · simp only [mean_pure, ih]
/-- Ways to answer that are twins on admitted calls have one worth. -/
theorem worth_twin (hK : Orderly) {X : Ctx} {τ : Type} {p p' : (x : VCall X) → Ledger X → τ → Prog Z V (x.Ans × τ)}
    (h : ∀ x L t, L.Wf → L.Allowed x → Twin ν (p x L t) (p' x L t)) (t : τ) (T : Tab V) (D : Reader X α) (φ : α → ℝ≥0∞) :
    worth (taped ν p) (t, T) D φ = worth (taped ν p') (t, T) D φ := by
  have key : ∀ L t, L.Wf → Twin ν (D.serve (guardT p) (L, t)) (D.serve (guardT p') (L, t)) := by
    induction D using Prog.induction_do with
    | hp a => exact fun _ _ _ => .refl _
    | hs _ l k ih =>
      intro L t w
      simp only [serve_seq, serve_sample, bind_map_left]
      exact (Twin.refl _).bind fun b => ih b L t w
    | hc x k ih =>
      intro L t w
      rw [serve_guardT, serve_guardT]
      split_ifs with a
      · exact (h x L t w a).bind fun r => ih _ _ _ ((hK X).2 L x _ w a)
      · exact ih L L t w
  rw [worth_taped, worth_taped]
  exact (key _ t (hK X).1).mean_eq T fun r => φ r.1

/-! ## Cells that are read once -/

/-- On each path the program reads cells of the class `K` only in `U`, each at most once, and reads none of those in `post` of its
result. -/
def Once (K : Z → Prop) : Prog Z V α → Set Z → (α → Set Z) → Prop
  | .ret a, U, post => post a ⊆ U
  | .draw _ k, U, post => ∀ b, Once K (k b) U post
  | .ask z k, U, post => if K z then z ∈ U ∧ ∀ v, Once K (k v) (U \ {z}) post else ∀ v, Once K (k v) U post
variable {K : Z → Prop}
theorem Once.mono {p : Prog Z V α} {U U' : Set Z} {post post' : α → Set Z} (h : Once K p U post) (hU : U ⊆ U')
    (hp : ∀ a, post' a ⊆ post a) : Once K p U' post' := by
  induction p generalizing U U' with
  | ret a => exact (hp a).trans (Set.Subset.trans h hU)
  | draw l k ih => exact fun b => ih b (h b) hU
  | ask z k ih =>
    unfold Once at h ⊢
    split_ifs at h ⊢
    · exact ⟨hU h.1, fun v => ih v (h.2 v) (Set.sdiff_subset_sdiff_left hU)⟩
    · exact fun v => ih v (h v) hU
theorem Once.pure {a : α} {U : Set Z} {post : α → Set Z} (h : post a ⊆ U) : Once K (pure a : Prog Z V α) U post := h
theorem Once.bind {p : Prog Z V α} {f : α → Prog Z V β} {U : Set Z} {post : α → Set Z} {post' : β → Set Z}
    (h : Once K p U post) (h' : ∀ a, Once K (f a) (post a) post') : Once K (p >>= f) U post' := by
  induction p generalizing U with
  | ret a => exact (h' a).mono h fun _ => le_rfl
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih =>
    rw [Prog.ask_seq]
    unfold Once at h ⊢
    split_ifs at h ⊢
    · exact ⟨h.1, fun v => ih v (h.2 v)⟩
    · exact fun v => ih v (h v)
theorem Once.map {p : Prog Z V α} {f : α → β} {U : Set Z} {post : β → Set Z} (h : Once K p U fun a => post (f a)) :
    Once K (f <$> p) U post := by
  rw [← bind_pure_comp]
  exact h.bind fun _ => Once.pure le_rfl
theorem Once.sample (l : PMF α) (U : Set Z) : Once K (sample l : Prog Z V α) U fun _ => U := fun _ => Set.Subset.rfl
theorem Once.call_out {z : Z} (h : ¬ K z) (U : Set Z) : Once K (call z : Prog Z V (V z)) U fun _ => U := by
  unfold Common.call Once
  rw [if_neg h]
  exact fun _ => Set.Subset.rfl
theorem Once.call_in {z : Z} {U : Set Z} (h : z ∈ U) : Once K (call z : Prog Z V (V z)) U fun _ => U \ {z} := by
  unfold Common.call Once
  split_ifs
  · exact ⟨h, fun _ => Set.Subset.rfl⟩
  · exact fun _ => Set.sdiff_subset
/-- Programs in order, each of which takes cells from a set of its own. -/
theorem Once.each {n : ℕ} {f : Fin n → Prog Z V α} (S : Fin n → Set Z) (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (h : ∀ i U, S i ⊆ U → Once K (f i) U fun _ => U \ S i) {U : Set Z} (hU : ∀ i, S i ⊆ U) :
    Once K (each n f) U fun _ => U \ ⋃ i, S i := by
  induction n generalizing U with
  | zero => exact Once.pure Set.sdiff_subset
  | succ n ih =>
    rw [each_succ]
    refine (h 0 U (hU 0)).bind fun a => (ih (fun i => S i.succ) (fun i j e => hS _ _ fun e' => e (Fin.succ_injective _ e'))
      (fun i => h i.succ) (U := U \ S 0) fun i => ?_).bind fun v => Once.pure ?_
    · exact Set.subset_sdiff.2 ⟨hU _, hS _ _ (Fin.succ_ne_zero i)⟩
    · rintro z ⟨hz, hn⟩
      simp only [Set.mem_iUnion, not_exists] at hn
      exact ⟨⟨hz, hn 0⟩, by simpa only [Set.mem_iUnion, not_exists] using fun i : Fin n => hn i.succ⟩
variable (ν K) in
/-- A draw in place of each read of a cell of the class `K`. -/
def drawn (z : Z) : Prog Z V (V z) := if K z then sample (ν z) else call z
/-- Reads of empty cells, once each, are draws. -/
theorem Once.mean_eq {p : Prog Z V α} {U : Set Z} {post : α → Set Z} (h : Once K p U post) {T T' : Tab V}
    (hT : ∀ z ∈ U, K z → T z = none) (hE : ∀ z, ¬ K z → T z = T' z) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν) p T) (fun r => φ r.1) = mean (lawWith (ro ν) (p.via (drawn ν K)) T') fun r => φ r.1 := by
  induction p generalizing U T T' with
  | ret a => simp only [Prog.via, lawWith, mean_pure]
  | draw l k ih => simp only [Prog.via, lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b (h b) hT hE)
  | ask z k ih =>
    unfold Once at h
    rw [Prog.ask_eq, via_bind, via_call, mean_lawWith_call_seq, drawn]
    split_ifs at h ⊢ with hz
    · rw [ro_none ν (hT z h.1 hz), mean_map, mean_lawWith_sample_seq]
      refine congrArg _ (funext fun v => ih v (T := update T z (some v)) (h.2 v) (fun y hy ky => ?_) fun y ky => ?_)
      · rw [update_of_ne hy.2]; exact hT y hy.1 ky
      · rw [update_of_ne (fun e : y = z => ky (e ▸ hz))]; exact hE y ky
    · rw [mean_lawWith_call_seq]
      rcases e : T z with _ | v
      · rw [ro_none ν e, ro_none ν ((hE z hz).symm.trans e), mean_map, mean_map]
        refine congrArg _ (funext fun v => ih v (T := update T z (some v)) (T' := update T' z (some v)) (h v)
          (fun y hy ky => ?_) fun y ky => ?_)
        · rw [update_of_ne (fun e : y = z => hz (e ▸ ky))]; exact hT y hy ky
        · by_cases e' : y = z
          · subst e'; rw [update_self, update_self]
          · rw [update_of_ne e', update_of_ne e']; exact hE y ky
      · rw [ro_some ν e, ro_some ν ((hE z hz).symm.trans e), mean_pure, mean_pure]
        exact ih v (h v) hT hE
/-- If each admitted call reads only cells of `K` that are not dead, once, and they are dead after it, then these reads are draws. -/
theorem worth_once (hK : Orderly) {X : Ctx} {τ : Type} {p : (x : VCall X) → Ledger X → τ → Prog Z V (x.Ans × τ)}
    (Dead : Ledger X → Z → Prop)
    (h : ∀ x L t, L.Wf → L.Allowed x → Once K (p x L t) {z | ¬ Dead L z} fun r => {z | ¬ Dead (L.record x r.1) z})
    (t : τ) (D : Reader X α) (φ : α → ℝ≥0∞) :
    worth (taped ν p) (t, fun _ => none) D φ =
      worth (taped ν fun x L t => (p x L t).via (drawn ν K)) (t, fun _ => none) D φ := by
  have key : ∀ L t, L.Wf → Once K (D.serve (guardT p) (L, t)) {z | ¬ Dead L z} fun _ => ∅ := by
    induction D using Prog.induction_do with
    | hp a => exact fun _ _ _ => Once.pure (Set.empty_subset _)
    | hs _ l k ih =>
      intro L t w
      simp only [serve_seq, serve_sample, bind_map_left]
      exact (Once.sample l _).bind fun b => ih b L t w
    | hc x k ih =>
      intro L t w
      rw [serve_guardT]
      split_ifs with a
      · exact (h x L t w a).bind fun r => ih _ _ _ ((hK X).2 L x _ w a)
      · exact ih L L t w
  have e : (fun x s => (guardT p x s).via (drawn ν K)) = guardT fun x L t => (p x L t).via (drawn ν K) := by
    funext x s
    unfold guardT
    split_ifs
    · rw [via_map]
    · rfl
  rw [worth_taped, worth_taped, ← e, ← via_serve]
  exact (key _ t (hK X).1).mean_eq (fun _ _ _ => rfl) (fun _ _ => rfl) fun r => φ r.1
/-- A way to answer that reads no cell. -/
theorem worth_untaped {X : Ctx} {τ : Type} (op : Op X τ) (t : τ) (T : Tab V) (D : Reader X α) (φ : α → ℝ≥0∞) :
    worth (taped ν fun x L t => sample (op x L t)) (t, T) D φ = worth op t D φ := by
  unfold worth
  generalize Ledger.empty X = L
  induction D using Prog.induction_do generalizing L t with
  | hp a => simp only [mean_lawWith_pure]
  | hs _ l k ih => simp only [mean_lawWith_sample_seq, ih]
  | hc x k ih =>
    rw [mean_lawWith_call_seq, mean_lawWith_call_seq, guard, guard]
    split_ifs
    · simp only [taped, mean_map, mean_lawWith_sample, ih]
    · simp only [mean_pure, ih]
end ExactSeeds.Proof.Reduce
