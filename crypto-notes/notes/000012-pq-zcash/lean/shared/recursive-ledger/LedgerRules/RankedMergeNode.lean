import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Sort
/-! The ranked merge node on extracted rows. Items are elements of a field F (GF(2^256) in the instance), 0 is the empty slot. -/
open Polynomial
set_option linter.unusedSectionVars false
namespace LedgerRules.Merge
variable {F : Type} [Field F] [DecidableEq F]

def fp (γ : F) (M : Multiset F) : F := (M.map (γ - ·)).prod
/-- Fingerprint: two different multisets of n slots agree at fewer than n + 1 coins. -/
theorem fp_card {M L : Multiset F} {n} (hM : M.card = n) (hL : L.card = n) (ne : M ≠ L) (S : Finset F)
    (h : ∀ γ ∈ S, fp γ M = fp γ L) : S.card ≤ n := by
  let p (M : Multiset F) : F[X] := (M.map fun a => X - C a).prod
  have ev (γ M) : (p M).eval γ = fp γ M := by simp [p, fp, eval_multiset_prod]
  have nz : p M - p L ≠ 0 := fun e => ne (by
    rw [← roots_multiset_prod_X_sub_C M, ← roots_multiset_prod_X_sub_C L]; exact congrArg roots (sub_eq_zero.1 e))
  have dg : (p M - p L).natDegree ≤ n := (natDegree_sub_le _ _).trans (by
    simp [p, natDegree_multiset_prod_X_sub_C_eq_card, hM, hL])
  refine (card_le_degree_of_subset_roots (p := p M - p L) fun γ g => ?_).trans dg
  exact (mem_roots nz).2 (by simp [IsRoot, ev, h γ g])

/-- a list padded with empty slots; live slots under bits -/
def pad (n : ℕ) (L : List F) : Multiset F := (L : Multiset F) + Multiset.replicate (n - L.length) 0
def live (s : List (Bool × F)) : Multiset F := (s.map fun x => if x.1 then x.2 else 0 : List F)
theorem mem_live {s : List (Bool × F)} {n L D} (e : live s = pad n L) (m : D ∈ L) (nz : D ≠ 0) : (true, D) ∈ s := by
  have : D ∈ live s := e ▸ Multiset.mem_add.2 (.inl (by simpa))
  obtain ⟨⟨b, x⟩, hx, q⟩ := List.mem_map.1 (Multiset.mem_coe.1 this)
  cases b <;> simp at q
  · exact absurd q.symm nz
  · exact q ▸ hx

variable {A : Type} (Leaf : F → A → Prop) (Up : A → A → Prop) (Acc : List F → A → ℕ → Prop) (n : ℕ)
/-- chains of at most k lifts -/
inductive Le : ℕ → A → A → Prop
  | refl k a : Le k a a
  | step {k a b c} : Le k a b → Up b c → Le (k + 1) a c
theorem Le.mono {k j a b} (h : Le Up k a b) (l : k ≤ j) : Le Up j a b := by
  induction h generalizing j with
  | refl => exact .refl ..
  | step _ u ih => obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt l); exact .step (ih (by omega)) u
/-- What one opening of an accepted node gives, off a lucky coin (so the products are equal multisets).
    Base: a live slot holds a leaf at this anchor or one lift below. Merge: a live slot sits in the list of an
    accepted child of lower rank, at this anchor or one lift below. Dead slots and dead children owe nothing. -/
def Rows (L : List F) (a : A) (r : ℕ) : Prop := ∃ s, live s = pad n L ∧
  ((∀ D, (true, D) ∈ s → ∃ b, Leaf D b ∧ (b = a ∨ Up b a)) ∨
   ∀ D, (true, D) ∈ s → ∃ L' b r', Acc L' b r' ∧ r' < r ∧ D ∈ L' ∧ (b = a ∨ Up b a))
/-- Every listed item has a leaf, at most r + 1 lifts and r + 1 openings below. -/
theorem sound (row : ∀ L a r, Acc L a r → Rows Leaf Up Acc n L a r) :
    ∀ r L a, Acc L a r → ∀ D ∈ L, D ≠ 0 → ∃ b, Leaf D b ∧ Le Up (r + 1) b a := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro L a h D m nz
    obtain ⟨s, e, h | h⟩ := row L a r h
    · obtain ⟨b, l, rfl | u⟩ := h D (mem_live e m nz)
      exacts [⟨_, l, .refl ..⟩, ⟨_, l, .step (.refl ..) u⟩]
    · obtain ⟨L', b, r', c, lt, m', u⟩ := h D (mem_live e m nz)
      obtain ⟨d, l, q⟩ := ih r' lt L' b c D m' nz
      obtain rfl | u := u
      exacts [⟨d, l, q.mono Up (by omega)⟩, ⟨d, l, .step (q.mono Up (by omega)) u⟩]
/-- Control: with the rank test deleted the rows are met by a node that is its own child, and nothing has a leaf. -/
theorem needs_rank (a : A) : ∃ Acc : List F → A → Prop, Acc [1] a ∧ ∀ L b, Acc L b →
    ∃ s, live s = pad 1 L ∧ ∀ D, (true, D) ∈ s → ∃ L' c, Acc L' c ∧ D ∈ L' ∧ c = b :=
  ⟨fun L b => L = [1] ∧ b = a, ⟨rfl, rfl⟩, by
    rintro _ _ ⟨rfl, rfl⟩; exact ⟨[(true, 1)], by simp [live, pad], fun D h => ⟨[1], _, ⟨rfl, rfl⟩, by simpa using h, rfl⟩⟩⟩
/-- Completeness of the container: any list without repeats drawn from n slots has bits (merge, cut, overlap at once). -/
theorem bits : ∀ (t L : List F), L.Nodup → L ⊆ t → ∃ s : List (Bool × F), s.map (·.2) = t ∧ live s = pad t.length L
  | [], L, _, h => ⟨[], rfl, by simp [List.subset_nil.1 h, live, pad]⟩
  | x :: t, L, nd, h => by
    by_cases m : x ∈ L
    · obtain ⟨s, a, b⟩ := bits t (L.erase x) (nd.erase x) fun y hy => by
        have := nd.mem_erase_iff.1 hy; exact (List.mem_cons.1 (h this.2)).resolve_left this.1
      refine ⟨(true, x) :: s, by simp [a], ?_⟩
      have l := List.length_erase_of_mem m; have p := List.length_pos_of_mem m
      have : (L : Multiset F) = x ::ₘ (L.erase x : List F) := Multiset.coe_eq_coe.2 (List.perm_cons_erase m)
      show x ::ₘ live s = _
      rw [b, pad, pad, this, l, Multiset.cons_add, List.length_cons]; congr 3; omega
    · have sub : L ⊆ t := fun y hy => (List.mem_cons.1 (h hy)).resolve_left fun e => m (e ▸ hy)
      obtain ⟨s, a, b⟩ := bits t L nd sub
      refine ⟨(false, x) :: s, by simp [a], ?_⟩
      have := (List.subperm_of_subset nd sub).length_le
      show (0 : F) ::ₘ live s = _
      rw [b, pad, pad, List.length_cons, show t.length + 1 - L.length = t.length - L.length + 1 by omega,
        Multiset.replicate_succ, Multiset.add_cons]
/-- One reading. H t a d: the record holds dig(a; t) = d, no collision. The coin's input (h, cm) fixes the list and all slots. -/
def Reads (H : ℕ → List F → F → Prop) (bit : List F → List Bool) (h cm : F) (L : List F) (s : List (Bool × F)) : Prop :=
  H 8 L h ∧ ∃ cd salt, ∃ ks : List (F × F × List F × List F), H 2 (cd :: salt) cm ∧ H 4 (ks.map (·.1)) cd ∧
    (∀ k ∈ ks, H 1 (k.2.1 :: k.2.2.1) k.1 ∧ H 7 k.2.2.2 k.2.1) ∧ s = ks.flatMap fun k => (bit k.2.2.1).zip k.2.2.2
theorem one {H : ℕ → List F → F → Prop} (inj : ∀ {t a b d}, H t a d → H t b d → a = b) {bit h cm L L' s s'}
    (a : Reads H bit h cm L s) (b : Reads H bit h cm L' s') : L = L' ∧ s = s' := by
  obtain ⟨l, _, _, ks, c, d, e, rfl⟩ := a; obtain ⟨l', _, _, ks', c', d', e', rfl⟩ := b
  cases inj c c'; have m := inj d d'; refine ⟨inj l l', congrArg _ ?_⟩
  clear d d'
  induction ks generalizing ks' with
  | nil => cases ks' <;> simp_all
  | cons k t ih =>
    obtain _ | ⟨k', t'⟩ := ks'
    · simp at m
    obtain ⟨u, v⟩ := List.cons.inj m
    obtain ⟨k1, k2, k3, k4⟩ := k; obtain ⟨j1, j2, j3, j4⟩ := k'; cases u
    have x := e _ (.head _); have y := e' _ (.head _)
    cases inj x.1 y.1; cases inj x.2 y.2
    rw [ih (fun k m => e k (.tail _ m)) t' (fun k m => e' k (.tail _ m)) v]
/-- Two-way merges of stamps with the given ranks end in one stamp of rank at most R. -/
inductive Reach (R : ℕ) : List ℕ → Prop
  | done {r} : r ≤ R → Reach R [r]
  | step {l a b c t} : l.Perm (a :: b :: t) → a < c → b < c → Reach R (c :: t) → Reach R l
def wt (l : List ℕ) : ℕ := (l.map (2 ^ ·)).sum
theorem wt_perm {l m : List ℕ} (p : l.Perm m) : wt l = wt m := (p.map _).sum_eq
theorem Reach.le {R l} (h : Reach R l) : wt l ≤ 2 ^ R := by
  induction h with
  | done h => simpa [wt] using Nat.pow_le_pow_right two_pos h
  | @step l a b c t p x y _ ih =>
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt x)
    have := Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ x); have := Nat.pow_le_pow_right two_pos (Nat.le_of_lt_succ y)
    rw [wt_perm p]; simp [wt, pow_succ] at ih ⊢; omega
/-- Kraft: a rank r weighs 2^r; a nonempty family whose weight fits under 2^R merges under the cap (merge the two lowest first). The converse is Reach.le. -/
theorem kraft (R : ℕ) : ∀ n (l : List ℕ), l.length = n + 1 → wt l ≤ 2 ^ R → Reach R l
  | 0, l, e, h => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 e
    exact .done ((Nat.pow_le_pow_iff_right one_lt_two).1 (by simpa [wt] using h))
  | n + 1, l, e, h => by
    have p := (l.perm_insertionSort (· ≤ ·)).symm; have s := l.pairwise_insertionSort (· ≤ ·)
    generalize l.insertionSort (· ≤ ·) = m at p s
    have e' := p.length_eq; rw [wt_perm p] at h
    obtain _ | ⟨a, _ | ⟨b, t⟩⟩ := m <;> simp [e] at e'
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at s
    refine .step p (Nat.lt_succ_of_le s.1.1) (Nat.lt_succ_self b) (kraft R n _ (by simp; omega) ?_)
    have d : 2 ^ b ∣ wt t := List.dvd_sum fun x m => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact pow_dvd_pow 2 (s.2.1 y hy)
    have z : 2 ^ a + (2 ^ b + wt t) ≤ 2 ^ R := by simpa [wt] using h
    have pa : 0 < 2 ^ a := by positivity
    have d' : 2 ^ b ∣ 2 ^ R := pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).1 (by omega : 2 ^ b ≤ 2 ^ R))
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d' (dvd_add (dvd_refl _) d))
    show 2 ^ (b + 1) + wt t ≤ _
    rw [pow_succ]; omega
/-- Two of three: if a step is always possible on what Check accepts and Check accepts its result, no cap bounds the depth. -/
theorem no_cap {O : Type} (Check : O → Prop) (dep : O → ℕ) (step : ∀ o, Check o → ∃ o', Check o' ∧ dep o < dep o')
    (o : O) (h : Check o) : ∀ c, ∃ o, Check o ∧ c ≤ dep o
  | 0 => ⟨o, h, Nat.zero_le _⟩
  | c + 1 => let ⟨a, x, y⟩ := no_cap Check dep step o h c; let ⟨b, u, v⟩ := step a x; ⟨b, u, by omega⟩
end LedgerRules.Merge
