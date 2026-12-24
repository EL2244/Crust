import RecursiveVerifier.KeyedHashStep
/-! Transcripts without tables whose verifier depends on data that the first segment fixes in the log, through at most n late pointers and then windows; a finite family of formats. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveVerifier.WholeMessageStep
open TowerProofs TowerField Rows
open ChildLayoutSteps (Cell)
attribute [-instance] instDecidableEqD instDecidableEqOut
structure Lr (δ : Type) where
  key : D
  I : Finset ℕ
  en : ℕ → ℕ → Bool
  n : ℕ
  Dat : ℕ → Log Wi Cell → List K → δ → Prop
  Top : ℕ → Log Wi Cell → List K → ℕ → D → Prop
  uniq : ∀ {i B m a b}, ¬ sig.Col B → (∀ e, B e → dg e ≠ key) → Dat i B m a → Dat i B m b → a = b
  one : ∀ {i B m j a b}, ¬ sig.Col B → Top i B m j a → Top i B m j b → a = b
  stab : ∀ {i B C m a e}, i ∈ I → (∀ u, B u → u = e ∨ C u) → (∀ u, B u → ¬ sig.W u.1 () (dg e)) → (∀ j < n, ¬ Top i C m j (dg e)) → Dat i B m a → Dat i C m a
namespace Lr
variable {α δ : Type} (N : Lr δ)
@[reducible] def lay (i : ℕ) : Lay := ⟨Unit, fun _ => (), N.key, fun _ => N.en i, fun _ _ => false, fun _ _ _ => [], fun _ _ => 0⟩
variable (p : ℕ → δ → IOP (List K) Cell (List K) α) (Φ : ℕ → δ → α → Prop) (ε : ℝ)
def Good (B : Log Wi Cell) : Prop := ¬ sig.Col B ∧ ∀ i ∈ N.I, ∀ o d G a, N.Dat i B (wds o) d → (N.lay i).Ex B () (p i d) 0 N.key o (wds o) [] false G a → Φ i d a
def Bi (C : Log Wi Cell) (z : Wi) (i : ℕ) (y : Cell) : Prop := ∃ o t d, (N.lay i).fmt.Chain C () (.msg o :: t) z ∧ N.Dat i C (wds o) d ∧ (N.lay i).fmt.badAt ε (fun _ => Φ i d) (fun _ _ _ => none) y (norm (p i d) (wds o)) t []
def Bad (C : Log Wi Cell) (n : Wi × Cell) : Prop := (∃ i ∈ N.I, N.Bi p Φ ε C n.1 i n.2) ∨ dg n = N.key
/-- the bad event on logs -/
def R (D : Finset (Wi × Cell)) : Prop := sig.Col (· ∈ D) ∨ ∃ n ∈ D, N.Bad p Φ ε (· ∈ D) n
def Late (C : Log Wi Cell) (z : Wi) (i j : ℕ) (a : D) : Prop := ∃ o t, (N.lay i).fmt.Chain C () (.msg o :: t) z ∧ N.Top i C (wds o) j a
variable {N p Φ ε} {D : Finset (Wi × Cell)} {n : Wi × Cell}
theorem st0 {i} : ∀ L, roots ((N.lay i).st () L).1 = []
  | [] => rfl
  | e :: L => by rw [Lay.st]; split <;> simp [roots_append, st0 L, seg, roots]
theorem flip (hy : dg n ∉ sig.L1 D n.1) (hl : ∀ u ∈ insert n D, ∀ i ∈ N.I, ∀ j < N.n, ¬ N.Late (· ∈ D) u.1 i j (dg n)) (h : N.R p Φ ε (insert n D)) : N.R p Φ ε D ∨ N.Bad p Φ ε (· ∈ D) n := by
  rcases h with h | ⟨u, m, b⟩; exact .inl (.inl (Sig.col_insert hy h))
  have no : ∀ u ∈ insert n D, ¬ sig.W u.1 () (dg n) := fun u hu w => hy <| by
    rcases mem_insert.mp hu with rfl | hu
    exacts [mem_union_left _ w, mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_union_right _ w⟩)]
  have : N.Bad p Φ ε (· ∈ D) u := b.imp_left fun ⟨i, v, o, t, d, c, k, b⟩ =>
    have c' := (N.lay i).fmt.chain_mono (B' := (· ∈ D)) (fun e r => (mem_insert.1 r.mem).resolve_left fun z => by subst z; cases r with | base _ w => exact no u m w | step r _ w => exact no _ r.mem w) ((N.lay i).fmt.chain_cl c)
    ⟨i, v, o, t, d, c', N.stab v (fun _ => mem_insert.1) no (fun j l q => hl u m i v j l ⟨o, t, c', q⟩) k, b⟩
  rcases mem_insert.1 m with rfl | m; exacts [.inr this, .inl (.inr ⟨u, m, this⟩)]
/-- one more answer -/
theorem fwd (e0 : 0 ≤ ε) (z) (h : ¬ N.R p Φ ε D) : (#{c | N.R p Φ ε (insert (z, c) D)} : ℝ) ≤ (#N.I * ε + (2049 + #N.I * N.n) / 2 ^ 256 + (2049 + #N.I * N.n) / 2 ^ 256 * #D) * Fintype.card Cell := by
  have hc : ¬ sig.Col (· ∈ D) := fun c => h (.inl c)
  let S := sig.L1 D z ∪ (insert z (D.image (·.1)) ×ˢ N.I ×ˢ range N.n).image fun u => epsilon (N.Late (· ∈ D) u.1 u.2.1 u.2.2)
  have a : (#S : ℝ) ≤ 2048 + 2049 * #D + (#D + 1) * (#N.I * N.n) := by
    have := (card_insert_le z (D.image (·.1))).trans (Nat.succ_le_succ card_image_le)
    exact_mod_cast (card_union_le _ _).trans (add_le_add (Sig.L1_card wt.hw wt.h0 D z) (card_image_le.trans (by rw [card_product, card_product, card_range]; exact Nat.mul_le_mul_right _ this)))
  have b : (#{c | N.Bad p Φ ε (· ∈ D) (z, c)} : ℝ) ≤ (#N.I * ε + 1 / 2 ^ 256) * Fintype.card Cell := by
    unfold Bad; convert Lay.or_key (q := fun y => ∃ i ∈ N.I, N.Bi p Φ ε (· ∈ D) z i y) z N.key ?_
    refine le_trans (Nat.cast_le.2 ((card_le_card (t := N.I.biUnion fun i => {y | N.Bi p Φ ε (· ∈ D) z i y}) fun y m => by simpa only [mem_biUnion, mf, mem_univ, true_and] using m).trans card_biUnion_le)) ?_
    rw [Nat.cast_sum, mul_assoc, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ => Fmt.card_of_ex e0 fun _ ⟨o, t, d, c, k, _⟩ => le_trans (Fmt.card_mono fun y ⟨_, _, _, c', k', b⟩ => by
      cases ((N.lay i).fmt.chain_uniq hc c c').2; cases N.uniq hc (fun e m q => h (.inr ⟨e, m, .inr q⟩)) k k'; exact b) ((N.lay i).fmt.badAt_density e0 (fun _ => Φ i d) (fun _ _ _ => none) (norm (p i d) (wds o)) t [])
  have h3 := add_le_add b ((Sig.hit_card wt.hp z S).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)))
  rw [← Nat.cast_add] at h3
  refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by ring)))
  simp only [mem_union (s := filter _ _), mf, mem_univ, true_and] at m ⊢
  refine or_iff_not_imp_right.2 fun g => (flip (n := (z, c)) (fun y => g (mem_union_left _ y)) (fun u v i w j x l => g (mem_union_right _ (mem_image.2 ⟨(u.1, i, j), mem_product.2 ⟨?_, mem_product.2 ⟨w, mem_range.2 x⟩⟩, ?_⟩))) m).resolve_left h
  · rcases mem_insert.1 v with rfl | v; exacts [mem_insert_self _ _, mem_insert_of_mem (mem_image_of_mem _ v)]
  · obtain ⟨_, _, c', k'⟩ := epsilon_spec ⟨_, l⟩; obtain ⟨_, _, c, k⟩ := l
    cases ((N.lay i).fmt.chain_uniq hc c c').2; exact N.one hc k' k
theorem good (s : ∀ i ∈ N.I, ∀ B m d, N.Dat i B m d → (p i d).Safe ε (fun _ => Φ i d) []) (n : ¬ N.R p Φ ε D) : N.Good p Φ (· ∈ D) := ⟨fun k => n (.inl k), fun i v o d G a k t => by
  obtain ⟨suf, u, -⟩ := t.acc (fun e m q => n (.inr ⟨e, m, .inr q⟩)) [] rfl rfl rfl fun _ k => .start rfl k.1
  exact ((N.lay i).fmt.acc_split (Φ := fun _ => Φ i d) (fun c => n (.inl c)) u (norm_safe _ (s i v _ _ d k))).elim id fun ⟨t, z, y, c, m, b⟩ => (n (.inr ⟨(z, y), m, .inl ⟨i, v, o, t, d, c, k, (N.lay i).fmt.badAt_congr (fun _ _ y => by
    obtain ⟨L, -, e⟩ := c; have := congrArg roots e; simp only [roots_append, st0, seg, roots, Bool.false_eq_true, if_false, List.nil_append] at this; rw [this] at y; cases y) b⟩⟩)).elim⟩
theorem rare (e0 : 0 ≤ ε) (Q : ℕ) : (rf Wi Cell).Rare (N.R p Φ ε) ∅ Q (Q * (#N.I * ε) + (2049 + #N.I * N.n) * (Q + Q ^ 2 / 2) / 2 ^ 256) := Ideal.rare _ (fun _ => id) fun A a =>
  ((rf Wi Cell).bound (u := #N.I * ε + (2049 + #N.I * N.n) / 2 ^ 256) (v := (2049 + #N.I * N.n) / 2 ^ 256) (by positivity) (by positivity) (rf_Step (by positivity) (by positivity) (fun D x n => by convert fwd e0 x n) Q) (by simp [R, Sig.Col]) (by simp) A a).trans (le_of_eq (by simp; ring))
end Lr
variable {B C : Log Wi Cell} {e : Wi × Cell} {N : Lay}
theorem Pa.off (s : ∀ u, B u → u = e ∨ C u) {w d} (h : Pa B [] w d) (n : dg e ≠ d) : Pa C [] w d := by cases h with | nil m => exact .nil ((s _ m).resolve_left fun z => n (z ▸ rfl))
theorem Lay.Walk.off (s : ∀ u, B u → u = e ∨ C u) (w : ∀ u, B u → ¬ sig.W u.1 () (dg e)) {u d} (h : N.Walk B u d) (n : dg e ≠ d) : N.Walk C u d := by
  induction h with | nil => exact .nil | cons _ m i => exact .cons (i fun z => w _ m (z ▸ win _ (by omega))) ((s _ m).resolve_left fun z => n (z ▸ rfl))
theorem Lay.Walk.uniq (hc : ¬ sig.Col B) (np : ∀ e, B e → dg e ≠ N.key) {u v d} (h : N.Walk B u d) : ∀ {d'}, N.Walk B v d' → d = d' → u = v := by
  induction h generalizing v with
  | nil => intro _ g e; cases g with | nil => rfl | cons _ m => exact (np _ m e.symm).elim
  | cons _ m i => intro _ g e; cases g with | nil => exact (np _ m e).elim | cons g m' => cases Sig.uniq hc m m' rfl e; rw [i g rfl]
theorem Lay.Walk.mem {u d} (h : N.Walk B u d) : ∀ e ∈ u, B e := by induction h with | nil => nofun | cons _ m i => exact List.forall_mem_cons.2 ⟨m, i⟩
theorem view0 {en} (h : en 0 = true) (e) : ∀ u, ((view en (u ++ [e])).1.headD default).1 = (ms e.1).drop 4 ∧ (view en (u ++ [e])).1 ≠ []
  | [] => by simp [view, h]
  | a :: u => by have := view0 h e u; rw [List.cons_append, view]; split; swap; exact this; cases v : (view en (u ++ [e])).1 <;> simp_all
namespace Lay
variable {α : Type} (N) (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop) (ε : ℝ)
/-- the step's bad event on logs, its step bound, and what its absence gives -/
def R : Finset (Wi × Cell) → Prop := sig.Rb fun B e => N.fmt.Bad ε (fun x => ver (p x)) Φ B e ∨ dg e = N.key
variable {N p Φ ε} {D : Finset (Wi × Cell)}
theorem fwd (e0 : 0 ≤ ε) (z) (h : ¬ N.R p Φ ε D) : (#{c | N.R p Φ ε (insert (z, c) D)} : ℝ) ≤ (ε + 2049 / 2 ^ 256 + 2049 / 2 ^ 256 * #D) * Fintype.card Cell := by
  exact (wt.fwd (ε := ε + 1 / 2 ^ 256) (fun B z => by convert or_key z N.key (N.fmt.bad_density _ _ e0 B z)) D z h).trans (le_of_eq (by push_cast; ring))
theorem good (s : ∀ x, (p x).Safe ε (Φ x) []) (n : ¬ N.R p Φ ε D) : N.Good p Φ D :=
  ⟨fun k => n (.inl k), fun e m k => n (.inr ⟨e, m, .inr k⟩), fun x _ _ k => N.fmt.readout (ver := fun x => ver (p x)) (fun _ _ => .inl) n (fun _ => norm_safe _ (s x)) k⟩
end Lay
#print axioms Lr.rare
end RecursiveVerifier.WholeMessageStep
