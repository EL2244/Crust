import LedgerRules.TermsToBytesLemmas
import LedgerRules.OrderKeepingRelation
/-! From the games' equivalence of views (OEq) to a bound on bytes, for one pair of views, classical, the hash a random function. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Priv.GapFileSlot
open Classical Finset LedgerRules.Criterion
variable {W G : Type} {a : Nat} [Inhabited W] [Fintype W] [Fintype G] (e : Enc W G)
/-- what the adversary is given: shape and numbers, the public key of the hash, the bytes of every word -/
def see {N} (z : Fin N) (i : Term → Fin N) (d : Doc Term) (ω : Om W G (a + 1) N) : Doc Unit × W × List W :=
  (d.skel, ω.2 z, d.words.map fun x => (ev e ω.1 (ω.2 z) (ω.2 ∘ i) x).1)
/-- atoms and key are independent uniform words -/
def Sep {N} (z : Fin N) (i : Term → Fin N) (d : Doc Term) : Prop :=
  ∀ x ∈ d.words.flatMap sub, cst x = false → i x ≠ z ∧ ∀ y ∈ d.words.flatMap sub, cst y = false → i x = i y → x = y
variable (a) in
/-- any adversary with k calls says yes on d at most 2 ((2N + n + k)(a + 1) N + N²) / |W| more often than on d'; N ≤ 2 (s + s') + 1, where s and s' are the numbers of distinct subterms of d and of d', each counted separately, and n is the number of words of d -/
def Bytes (d d' : Doc Term) : Prop := ∃ (N : Nat) (z : Fin N) (i i' : Term → Fin N),
  N ≤ 2 * ((d.words.flatMap sub).dedup.length + (d'.words.flatMap sub).dedup.length) + 1 ∧ Sep z i d ∧ Sep z i' d' ∧
  ∀ (B : Doc Unit × W × List W → List W → Pt W G (a + 1)) (k : Nat) (U : Doc Unit × W × List W → List W → Prop),
    #{ω : Om W G (a + 1) N | U (see e z i d ω) (play (B (see e z i d ω)) ω.1 [] k)} * Fintype.card W ≤
    #{ω : Om W G (a + 1) N | U (see e z i' d' ω) (play (B (see e z i' d' ω)) ω.1 [] k)} * Fintype.card W +
      2 * (((2 * N + d.words.length + k) * (a + 1) * N + N * N) * Fintype.card (Om W G (a + 1) N))
theorem play_ctx {b} (B : List W → List W → Pt W G b) (F : Pt W G b → W) (x : List W) {m} (l : x.length = m) :
    ∀ k, play (fun v => B (v.drop (v.length - m)) (v.take (v.length - m))) F x k = play (B x) F [] k ++ x
  | 0 => rfl
  | k + 1 => by simp [play, play_ctx B F x l k, l]
theorem dedup_le {l m : List Term} (n : l.Nodup) (h : l ⊆ m) : l.length ≤ m.dedup.length := (List.subperm_of_subset n fun _ u => List.mem_dedup.2 (h u)).length_le
theorem sub_len {α} (f : α → Term) (p : α → Bool) (l : List α) : ((l.filter p).flatMap fun x => sub (f x)).dedup.length ≤ ((l.map f).flatMap sub).dedup.length :=
  dedup_le (List.nodup_dedup _) fun x m => by
    obtain ⟨y, u, v⟩ := List.mem_flatMap.1 (List.mem_dedup.1 m); exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (List.mem_filter.1 u).1, v⟩
variable {e}
theorem bytes_of_oeq {lt lt' d d'} (h : OEq lt lt' d d') (pu : ∀ x ∈ d.words ++ d'.words, Pu a e false x) : Bytes a e d d' := by
  obtain ⟨sk, u, _⟩ := oeq_iff.1 h; have ln := skel_len sk; unfold Z at u
  have m1 : (d.words.zip d'.words).map (·.1) = d.words := List.map_fst_zip (Nat.le_of_eq ln)
  have m2 : (d.words.zip d'.words).map (·.2) = d'.words := List.map_snd_zip (Nat.le_of_eq ln.symm)
  unfold Bytes Sep see; rw [← sk]; generalize d.words.zip d'.words = D at u m1 m2; rw [← m1, ← m2] at pu ⊢
  have cc : ∀ p ∈ D, cst p.1 = true → p.2 = p.1 := fun p m k => (u _ _ _ _ (.base m) (cst_self k)).1 rfl
  obtain ⟨N, z, i, i', hN, s, s', k⟩ := bytes_of_terms (e := e) (a := a) (D.filter (!cst ·.1)) (u.mono fun _ _ m => .base (List.mem_filter.1 m).1) fun p m =>
    let q := List.mem_filter.1 m; ⟨by simpa using q.2, pu _ (List.mem_append_left _ (List.mem_map_of_mem q.1)), pu _ (List.mem_append_right _ (List.mem_map_of_mem q.1))⟩
  have sb : ∀ {c x}, cst c = true → x ∈ sub c → cst x = true := fun {c x} k m => by cases c <;> first | cases k; done | cases List.mem_singleton.1 m; rfl
  have up : ∀ (f : Term × Term → Term), (∀ p ∈ D, cst p.1 = true → cst (f p) = true) → ∀ x ∈ (D.map f).flatMap sub, cst x = false →
      x ∈ ((D.filter (!cst ·.1)).flatMap fun p => sub (f p)).dedup := fun f hf x m c => by
    obtain ⟨_, q0, r⟩ := List.mem_flatMap.1 m; obtain ⟨p, q, rfl⟩ := List.mem_map.1 q0
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨p, List.mem_filter.2 ⟨q, ?_⟩, r⟩)
    cases b : cst p.1; rfl; rw [sb (hf p q b) r] at c; cases c
  have u1 := up (·.1) fun _ _ => id; have u2 := up (·.2) fun p m k => by rw [cc p m k]; exact k
  refine ⟨N, z, i, i', by have := sub_len (·.1) (!cst ·.1) D; have := sub_len (·.2) (!cst ·.1) D; omega,
    fun x m c => ⟨(s x (u1 x m c) c).1, fun y m' c' => (s x (u1 x m c) c).2 y (u1 y m' c') c'⟩,
    fun x m c => ⟨(s' x (u2 x m c) c).1, fun y m' c' => (s' x (u2 x m c) c).2 y (u2 y m' c') c'⟩, fun B n U => ?_⟩
  generalize hf : D.filter (!cst ·.1) = fr at k
  let ρ : List W → Doc Unit × W × List W := fun v => (d.skel, v.reverse.headD default, D.map fun p => if cst p.1 then e.c p.1 else v.reverse.tail.getD (fr.idxOf p) default)
  have hρ : ∀ (y : W) (f : Term × Term → Term) (g : Term → W), (∀ p ∈ D, cst p.1 = true → g (f p) = e.c p.1) →
      ρ (y :: fr.map fun p => g (f p)).reverse = (d.skel, y, (D.map f).map g) := fun y f g hg => by
    simp only [ρ, List.reverse_reverse, List.headD_cons, List.tail_cons, List.map_map]
    refine congrArg _ (congrArg _ (List.map_congr_left fun p m => ?_))
    split; exact (hg p m ‹_›).symm
    have : p ∈ fr := hf ▸ List.mem_filter.2 ⟨m, congrArg not (Bool.eq_false_iff.2 ‹¬cst p.1 = true›)⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf this]
  have ec : ∀ {F : Pt W G (a + 1) → W} {y t c}, cst c = true → (ev e F y t c).1 = e.c c := fun {_ _ _ c} k => by cases c <;> first | cases k; done | rfl
  have := k (fun v => B (ρ (v.drop (v.length - (fr.length + 1)))) (v.take (v.length - (fr.length + 1)))) n
    fun v => U (ρ (v.drop (v.length - (fr.length + 1)))) (v.take (v.length - (fr.length + 1)))
  have pp : ∀ (F : Pt W G (a + 1) → W) (x : List W), x.length = fr.length + 1 → (fun v : List W => U (ρ (v.drop (v.length - (fr.length + 1)))) (v.take (v.length - (fr.length + 1))))
      (play (fun v => B (ρ (v.drop (v.length - (fr.length + 1)))) (v.take (v.length - (fr.length + 1)))) F x n) = U (ρ x) (play (B (ρ x)) F [] n) := fun F x l => by
    rw [play_ctx (fun x => B (ρ x)) F x l]; simp [l]
  have q1 := fun ω : Om W G (a + 1) N => (pp ω.1 _ (by simp)).trans (congrArg (fun x => U x (play (B x) ω.1 [] n))
    (hρ (ω.2 z) (·.1) (fun x => (ev e ω.1 (ω.2 z) (ω.2 ∘ i) x).1) fun p m c => ec c))
  have q2 := fun ω : Om W G (a + 1) N => (pp ω.1 _ (by simp)).trans (congrArg (fun x => U x (play (B x) ω.1 [] n))
    (hρ (ω.2 z) (·.2) (fun x => (ev e ω.1 (ω.2 z) (ω.2 ∘ i') x).1) fun p m c => by rw [cc p m c]; exact ec c))
  simp only [q1, q2] at this
  have lf : fr.length ≤ (D.map (·.1)).length := by rw [← hf, List.length_map]; exact List.length_filter_le ..
  refine le_trans (by convert this) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) _))) _)
#print axioms bytes_of_oeq
end LedgerRules.Priv.GapFileSlot
