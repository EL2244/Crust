import RecursiveVerifier.KeyedHashStep
/-! A transcript whose first segment leads to calls that are opened in turn: each pointer is any function of the segment's words and the earlier calls (the fold: children's steps, headers, pad commitment, pads). -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveVerifier.WholeMessageStep
open TowerProofs TowerField Rows
open ChildLayoutSteps (Cell)
attribute [-instance] instDecidableEqD instDecidableEqOut
/-- one format without tables; more m ds = the next pointer (ds newest first), at most n of them -/
structure Lt where
  key : D
  en : ℕ → Bool
  n : ℕ
  more : List K → List (Wi × Cell) → Option D
  fin : ∀ m ds, n ≤ ds.length → more m ds = none
namespace Lt
variable (N : Lt) {α : Type}
@[reducible] def lay : Lay := ⟨Unit, fun _ => (), N.key, fun _ => N.en, fun _ _ => false, fun _ _ _ => [], fun _ _ => 0⟩
inductive Dd (B : Log Wi Cell) (m : List K) : List (Wi × Cell) → Prop
  | nil : Dd B m []
  | cons {e ds} : Dd B m ds → B e → N.more m ds = some (dg e) → Dd B m (e :: ds)
/-- all strings are open -/
def All (B : Log Wi Cell) (m : List K) (ds : List (Wi × Cell)) : Prop := N.Dd B m ds ∧ N.more m ds = none
variable (p : List (Wi × Cell) → IOP (List K) Cell (List K) α) (Φ : List (Wi × Cell) → α → Prop) (ε : ℝ)
/-- The good event: no two calls with one digest (headers bind), and every run on calls of B, its strings opened in B, has its conclusion -/
def Good (B : Log Wi Cell) : Prop := ¬ sig.Col B ∧ ∀ o ds G a, N.All B (wds o) ds → N.lay.Ex B () (p ds) 0 N.key o (wds o) [] false G a → Φ ds a
def Bad (C : Log Wi Cell) (n : Wi × Cell) : Prop := (∃ o t ds, N.lay.fmt.Chain C () (.msg o :: t) n.1 ∧ N.All C (wds o) ds ∧ N.lay.fmt.badAt ε (fun _ => Φ ds) (fun _ _ _ => none) n.2 (norm (p ds) (wds o)) t []) ∨ dg n = N.key
def R (D : Finset (Wi × Cell)) : Prop := sig.Col (· ∈ D) ∨ ∃ n ∈ D, N.Bad p Φ ε (· ∈ D) n
def Late (C : Log Wi Cell) (z : Wi) (j : ℕ) (a : D) : Prop := ∃ o t ds, N.lay.fmt.Chain C () (.msg o :: t) z ∧ N.Dd C (wds o) ds ∧ ds.length = j ∧ N.more (wds o) ds = some a
variable {N p Φ ε} {C C' : Log Wi Cell} {m : List K}
theorem Dd.mono (s : ∀ e, C e → C' e) {ds} (h : N.Dd C m ds) : N.Dd C' m ds := by induction h with | nil => exact .nil | cons _ b e i => exact .cons i (s _ b) e
theorem Good.anti (s : ∀ e, C e → C' e) (g : N.Good p Φ C') : N.Good p Φ C := ⟨fun c => g.1 (c.mono s), fun o ds G a u v => g.2 o ds G a ⟨u.1.mono s, u.2⟩ (v.mono s)⟩
theorem Dd.pre (hc : ¬ sig.Col C) {ds ds'} (h : N.Dd C m ds) (h' : N.Dd C m ds') (l : ds'.length ≤ ds.length) : ds' = ds ∨ ds'.length < ds.length ∧ N.more m ds' ≠ none := by
  induction h generalizing ds' with
  | nil => exact .inl (List.length_eq_zero_iff.1 (Nat.le_zero.1 l))
  | @cons e ds _ b q i =>
    rcases l.eq_or_lt with l | l
    · cases h' with
      | nil => cases l
      | cons t b' q' => cases (i t (Nat.succ.inj l).le).resolve_right fun z => z.1.ne (Nat.succ.inj l); rw [Sig.uniq hc b b' rfl (Option.some.inj (q.symm.trans q'))]; exact .inl rfl
    · exact .inr ⟨l, (i h' (Nat.le_of_lt_succ l)).elim (fun z => by rw [z, q]; nofun) (·.2)⟩
theorem All.uniq (hc : ¬ sig.Col C) {ds ds'} (a : N.All C m ds) (b : N.All C m ds') : ds = ds' :=
  (le_total ds.length ds'.length).elim (fun l => (b.1.pre hc a.1 l).resolve_right fun z => z.2 a.2) fun l => ((a.1.pre hc b.1 l).resolve_right fun z => z.2 b.2).symm
theorem st0 : ∀ L, roots (N.lay.st () L).1 = []
  | [] => rfl
  | e :: L => by rw [Lay.st]; split <;> simp [roots_append, st0 L, seg, roots]
variable {D : Finset (Wi × Cell)} {n : Wi × Cell}
theorem flip (hy : dg n ∉ sig.L1 D n.1) (hl : ∀ u ∈ insert n D, ∀ j, ¬ N.Late (· ∈ D) u.1 j (dg n)) (h : N.R p Φ ε (insert n D)) : N.R p Φ ε D ∨ N.Bad p Φ ε (· ∈ D) n := by
  rcases h with h | ⟨u, m, b⟩; exact .inl (.inl (Sig.col_insert hy h))
  have no : ∀ u ∈ insert n D, ¬ sig.W u.1 () (dg n) := fun u hu w => hy <| by
    rcases mem_insert.mp hu with rfl | hu
    exacts [mem_union_left _ w, mem_union_right _ (mem_biUnion.mpr ⟨u, hu, mem_union_right _ w⟩)]
  have : N.Bad p Φ ε (· ∈ D) u := b.imp_left fun ⟨o, t, ds, c, k, b⟩ => by
    have c' := N.lay.fmt.chain_mono (B' := (· ∈ D)) (fun e r => (mem_insert.1 r.mem).resolve_left fun z => by subst z; cases r with | base _ w => exact no u m w | step r _ w => exact no _ r.mem w) (N.lay.fmt.chain_cl c)
    refine ⟨o, t, ds, c', ⟨?_, k.2⟩, b⟩
    have k := k.1; clear b ‹All _ _ _ _›
    induction k with
    | nil => exact .nil
    | cons _ v q i => exact .cons i ((mem_insert.1 v).resolve_left fun z => hl u m _ ⟨o, t, _, c', i, rfl, z ▸ q⟩) q
  rcases mem_insert.1 m with rfl | m; exacts [.inr this, .inl (.inr ⟨u, m, this⟩)]
theorem fwd (e0 : 0 ≤ ε) (z) (h : ¬ N.R p Φ ε D) : (#{c | N.R p Φ ε (insert (z, c) D)} : ℝ) ≤ (ε + (2049 + N.n) / 2 ^ 256 + (2049 + N.n) / 2 ^ 256 * #D) * Fintype.card Cell := by
  have hc : ¬ sig.Col (· ∈ D) := fun c => h (.inl c)
  let S := sig.L1 D z ∪ (insert z (D.image (·.1)) ×ˢ range N.n).image fun u => epsilon (N.Late (· ∈ D) u.1 u.2)
  have a : (#S : ℝ) ≤ 2048 + 2049 * #D + (#D + 1) * N.n := by
    have := (card_insert_le z (D.image (·.1))).trans (Nat.succ_le_succ card_image_le)
    exact_mod_cast (card_union_le _ _).trans (add_le_add (Sig.L1_card wt.hw wt.h0 D z) (card_image_le.trans (by rw [card_product, card_range]; exact Nat.mul_le_mul_right _ this)))
  have b : (#{c | N.Bad p Φ ε (· ∈ D) (z, c)} : ℝ) ≤ (ε + 1 / 2 ^ 256) * Fintype.card Cell := by
    unfold Bad; convert Lay.or_key (q := fun y => ∃ o t ds, N.lay.fmt.Chain (· ∈ D) () (.msg o :: t) z ∧ N.All (· ∈ D) (wds o) ds ∧ N.lay.fmt.badAt ε (fun _ => Φ ds) (fun _ _ _ => none) y (norm (p ds) (wds o)) t []) z N.key (Fmt.card_of_ex e0 fun _ ⟨o, t, d, c, k, _⟩ => le_trans (Fmt.card_mono fun y ⟨_, _, _, c', k', b⟩ => by
      cases (N.lay.fmt.chain_uniq hc c c').2; cases k.uniq hc k'; exact b) (N.lay.fmt.badAt_density e0 (fun _ => Φ d) (fun _ _ _ => none) (norm (p d) (wds o)) t []))
  have h3 := add_le_add b ((Sig.hit_card wt.hp z S).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)))
  rw [← Nat.cast_add] at h3
  refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by ring)))
  simp only [mem_union (s := filter _ _), mf, mem_univ, true_and] at m ⊢
  refine or_iff_not_imp_right.2 fun g => (flip (n := (z, c)) (fun y => g (mem_union_left _ y)) (fun u v j l => g (mem_union_right _ (mem_image.2 ⟨(u.1, j), mem_product.2 ⟨?_, ?_⟩, ?_⟩))) m).resolve_left h
  · rcases mem_insert.1 v with rfl | v; exacts [mem_insert_self _ _, mem_insert_of_mem (mem_image_of_mem _ v)]
  · obtain ⟨_, _, _, -, -, rfl, e⟩ := l; exact mem_range.2 (not_le.1 fun y => by rw [N.fin _ _ y] at e; cases e)
  · obtain ⟨_, _, _, c', k', l', e'⟩ := epsilon_spec ⟨_, l⟩; obtain ⟨_, _, _, c, k, l, e⟩ := l
    cases (N.lay.fmt.chain_uniq hc c c').2; cases (k.pre hc k' (by omega)).resolve_right (by omega); exact Option.some.inj (e'.symm.trans e)
/-- The fold's step, any Q -/
theorem rare (s : ∀ ds, (p ds).Safe ε (fun _ => Φ ds) []) (e0 : 0 ≤ ε) (Q : ℕ) : (rf Wi Cell).Rare (fun D => ¬ N.Good p Φ (· ∈ D)) ∅ Q (Q * ε + (2049 + N.n) * (Q + Q ^ 2 / 2) / 2 ^ 256) := Ideal.rare (R' := N.R p Φ ε) _ (fun D c => by_contra fun n =>
    c ⟨fun k => n (.inl k), fun o ds G a k t => by
      obtain ⟨suf, u, -⟩ := t.acc (fun e m q => n (.inr ⟨e, m, .inr q⟩)) [] rfl rfl rfl fun _ k => .start rfl k.1
      exact (N.lay.fmt.acc_split (Φ := fun _ => Φ ds) (fun c => n (.inl c)) u (norm_safe _ (s ds))).elim id fun ⟨t, z, y, c, m, b⟩ => (n (.inr ⟨(z, y), m, .inl ⟨o, t, ds, c, k, N.lay.fmt.badAt_congr (fun _ _ y => by
        obtain ⟨L, -, e⟩ := c; have := congrArg roots e; simp only [roots_append, st0, seg, roots, Bool.false_eq_true, if_false, List.nil_append] at this; rw [this] at y; cases y) b⟩⟩)).elim⟩) fun A a =>
  ((rf Wi Cell).bound (u := ε + (2049 + N.n) / 2 ^ 256) (v := (2049 + N.n) / 2 ^ 256) (by positivity) (by positivity) (rf_Step (by positivity) (by positivity) (fun D x n => by convert fwd e0 x n) Q) (by simp [R, Sig.Col]) (by simp) A a).trans (le_of_eq (by simp; ring))
#print axioms rare
end Lt
end RecursiveVerifier.WholeMessageStep
