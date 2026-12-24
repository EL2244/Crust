import Refine.Aggregate.Proof.Rounds.WordsWords
import Aggregate.Flat.Statement.Digest
/-! # An accepted proof at category 1 has a bounded count of words -/
namespace Refine.Flat
open Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.WordReading Aggregate.Reader Refine.Aggregate Aggregate.Flat
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (E2)

/-- The words of the rows and siblings of the levels, and of the last table, as the code bounds them. -/
def levelBound : ℕ → List Lv → ℕ
  | n, [] => 2 * 2 ^ n
  | n, l :: ls => l.t * (2 * 2 ^ l.k + 4 * (n - l.k + l.rate)) + levelBound (n - l.k) ls
/-- The most words of a proof that the code reads. -/
def mostWords (y : ℕ × ℕ × List Lv) : ℕ := 14 * 2 ^ y.2.1 + 2 ^ 13 + 2 ^ 12 + levelBound (y.1 + 13) y.2.2

variable {A B : Type}
/-- Each run that gives a value takes n proof words at most, and the value meets Q. -/
def Uses (a : Act A) (n : ℕ) (Q : A → Prop) : Prop :=
  ∀ g t x t', a.on g t = some (x, t') → t.rest.length ≤ t'.rest.length + n ∧ Q x

namespace Uses
variable {a : Act A} {k : A → Act B} {m n : ℕ} {Q Q₂ : A → Prop} {Q' : B → Prop}

theorem bind (h : Uses a m Q) (hk : ∀ x, Q x → Uses (k x) n Q') : Uses (a >>= k) (m + n) Q' := fun g t x t' e => by
  rw [Act.on_bind] at e
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  have h1 := h g t y.1 y.2 hy
  have h2 := hk _ h1.2 g _ x t' e
  exact ⟨by omega, h2.2⟩
theorem mono (h : Uses a m Q) (hm : m ≤ n) (hq : ∀ x, Q x → Q₂ x) : Uses a n Q₂ := fun g t x t' e =>
  ⟨(h g t x t' e).1.trans (by omega), hq _ (h g t x t' e).2⟩
theorem le (h : Uses a m Q) (hm : m ≤ n) : Uses a n Q := h.mono hm fun _ h => h
theorem pure {x : A} (h : Q x) : Uses (pure x) 0 Q := fun _ _ _ _ e => by cases e; exact ⟨le_rfl, h⟩
theorem refuse : Uses (refuse : Act A) n Q := fun _ _ _ _ e => nomatch e
theorem need (p : Prop) : Uses (need p) 0 fun _ => True := fun g t x t' e => by
  rw [on_need] at e
  split at e
  · cases e; exact ⟨le_rfl, trivial⟩
  · cases e
theorem hint (n : ℕ) : Uses (hint n) n fun _ => True := fun g t x t' e => by
  rw [on_hint] at e
  split at e
  · cases e; exact ⟨by simp only [List.length_drop]; omega, trivial⟩
  · cases e
theorem recv {M : Type} (d : Decode M) : Uses (recv d) d.w fun _ => True := fun g t x t' e => by
  rw [on_recv] at e
  split at e
  · cases e; exact ⟨by simp only [Tx.took, List.length_drop]; omega, trivial⟩
  · cases e
theorem draws {C : Type} (gv : ℕ) (d : Decode C) : Uses (draws gv d) 0 fun _ => True := fun g t x t' e => by
  by_cases hs : t.short gv
  · rw [Act.on, draws_short d hs] at e; cases e
  · by_cases hd : d.w ≤ 102
    · rw [Act.on, draws_fits hs hd] at e; cases e; exact ⟨le_rfl, trivial⟩
    · have : Aggregate.Reader.draws gv d t = .ret none := (bind_of_ret (nonce_fits hs) _).trans (dif_neg hd)
      rw [Act.on, this] at e; cases e
theorem mapM {f : A → Act B} (hf : ∀ x, Uses (f x) m fun _ => True) :
    ∀ l : List A, Uses (l.mapM f) (l.length * m) fun o => o.length = l.length
  | [] => by rw [List.mapM_nil]; exact (pure (Q := fun o : List B => o.length = 0) rfl).le (Nat.zero_le _)
  | x :: l => by
    rw [List.mapM_cons]
    exact ((hf x).bind fun _ _ => (mapM hf l).bind fun o ho => pure (by simp [ho])).le (by simp [Nat.succ_mul]; omega)

end Uses

/-- The words that the messages of the steps take. -/
def sent : List Step → ℕ
  | [] => 0
  | .msg d :: ss => d.w + sent ss
  | .draw _ :: ss => sent ss

theorem uses_walk : ∀ (p : Prot A) (ss : List Step) (gs : List ℕ), Uses (walk p ss gs) (sent ss) fun _ => True
  | .done none, _, _ => by rw [walk_none]; exact .refuse
  | .done (some a), ss, gs => by
    rw [← Aggregate.Circuit.Rounds.Prot.ret, walk_ret]; exact (Uses.pure trivial).le (Nat.zero_le _)
  | .send M k, .msg d :: ss, gs => by
    rw [walk]
    split
    · exact (Uses.recv d).bind fun _ _ => uses_walk _ ss gs
    · exact .refuse
  | .chal C μ k, .draw d :: ss, gv :: gs => by
    rw [walk]
    split
    · exact ((Uses.draws gv d).bind fun _ _ => uses_walk _ ss gs).le (by simp [sent])
    · exact .refuse
  | .send _ _, [], _ | .send _ _, .draw _ :: _, _ | .chal _ _ _, [], _ | .chal _ _ _, .msg _ :: _, _
  | .chal _ _ _, .draw _ :: _, [] => Uses.refuse

theorem uses_beside (a : ℕ × Dig) : Uses (beside a) 4 fun _ => True := (Uses.hint 4).bind fun _ _ => .pure trivial
theorem uses_paired : ∀ l, Uses (paired l) (4 * l.length) fun o => o.length ≤ l.length
  | [] => .pure le_rfl
  | [a] => (uses_beside a).bind fun _ _ => .pure (Q := fun o : List (ℕ × Dig × Dig) => o.length ≤ 1) le_rfl
  | a :: b :: l => by
    rw [paired]
    split
    · exact ((uses_paired l).bind fun o ho => .pure (by simp; omega)).le (by simp; omega)
    · exact ((uses_beside a).bind fun _ _ => (uses_paired (b :: l)).bind fun o ho =>
        .pure (by simpa using ho)).le (by simp; omega)
theorem uses_leaf (tree : Compile.Tree) (x) : Uses (hashLeaf tree x) 0 fun _ => True := fun _ _ _ _ e => by
  cases e; exact ⟨le_rfl, trivial⟩
theorem uses_node (tree : Compile.Tree) (h x) : Uses (hashNode tree h x) 0 fun _ => True := fun _ _ _ _ e => by
  cases e; exact ⟨le_rfl, trivial⟩
theorem uses_heights (tree : Compile.Tree) (c : ℕ) : ∀ (hs : List ℕ) (known : List (ℕ × Dig)), known.length ≤ c →
    Uses (hs.foldlM (fun known h => do (← paired known).mapM (hashNode tree h)) known) (c * (4 * hs.length)) fun _ => True
  | [], _, _ => by rw [List.foldlM_nil]; exact (Uses.pure trivial).le (Nat.zero_le _)
  | h :: hs, known, hk => by
    rw [List.foldlM_cons]
    have one : Uses (do (← paired known).mapM (hashNode tree h)) (4 * known.length + 0) fun o => o.length ≤ c :=
      (uses_paired known).bind fun o ho => (Uses.mapM (uses_node tree h) o).mono (by simp) fun _ e => by omega
    refine (one.bind fun o ho => uses_heights tree c hs o ho).le ?_
    rw [List.length_cons, Nat.mul_succ, Nat.mul_add]
    omega
theorem uses_climb (tree : Compile.Tree) (depth : ℕ) {rows : List (ℕ × List Word)} {c : ℕ} (h : rows.length ≤ c) (root) :
    Uses (climb tree depth rows root) (c * (4 * depth)) fun _ => True :=
  ((Uses.mapM (uses_leaf tree) rows).bind fun o ho =>
    (uses_heights tree c _ o (ho ▸ h)).bind fun _ _ => Uses.need _).le (by simp)
theorem length_distinct {t n : ℕ} (x : Fin t → Fin n) : (distinct x).length ≤ t := by
  rw [distinct, Finset.length_sort]
  exact Finset.card_image_le.trans (by simp)

/-- The words of the levels, where a row of level 0 has 64 words at most. -/
def levelWords : ℕ → ℕ → List Lv → ℕ
  | _, _, [] => 0
  | _, before, [lv] => let n := before - lv.k
    28 * lv.k + 8 + (2 * 2 ^ n + 2 * lv.k) + lv.t * (2 * 2 ^ lv.k - 2) + lv.t * (4 * (n + lv.rate)) + 4 * n
  | i, before, lv :: lv' :: more => let n := before - lv.k
    28 * lv.k + 8 + (4 + 2 * lv.k) + 20 + lv.t * (if i = 0 then 64 else 2 * 2 ^ lv.k) + lv.t * (4 * (n + lv.rate)) +
      levelWords (i + 1) n (lv' :: more)
theorem sent_folds : ∀ c, sent (foldSteps e2 5 c) = 28 * c + 8
  | 0 => rfl
  | c + 1 => by
    show 8 + (20 + sent (foldSteps e2 5 c)) = _
    rw [sent_folds c]; omega
theorem sent_finals : ∀ n, sent ((List.range n).flatMap fun _ => WordReading.round e2 (two e2)) = 4 * n
  | 0 => rfl
  | n + 1 => by
    rw [flatMap_const_succ]
    show 4 + sent ((List.range n).flatMap fun _ => WordReading.round e2 (two e2)) = _
    rw [sent_finals n]; omega

theorem uses_levels {cols : ℕ} (hc : cols ≤ 64) (om0) : ∀ (lvs : List Lv) (i before : ℕ) (root : Dig) (st : St E2 5),
    Uses (Aggregate.Reader.levels cols om0 i before lvs root st) (levelWords i before lvs) fun _ => True
  | [], _, _, _, _ => by rw [Aggregate.Reader.levels]; exact .refuse
  | [lv], i, before, root, st => by
    rw [Aggregate.Reader.levels]
    refine ((uses_walk _ _ _).bind fun _ _ => (Uses.recv _).bind fun _ _ => (Uses.draws _ _).bind fun d _ =>
      (Uses.need _).bind fun _ _ => (((Uses.mapM (m := 2 * 2 ^ lv.k - 2 + 0) (fun _ => (Uses.hint _).bind fun _ _ =>
        .pure trivial) _).mono (Nat.mul_le_mul_right _ (length_distinct d.2.1))
        fun o ho => ho.trans_le (length_distinct d.2.1))).bind fun _ ho =>
      (uses_climb _ _ ho _).bind fun _ _ => uses_walk _ _ _).le ?_
    simp only [sent_folds, sent_finals, levelWords, w_pair, w_map, w_list, w_reads, Nat.add_zero]
    omega
  | lv :: lv' :: more, i, before, root, st => by
    rw [Aggregate.Reader.levels]
    have hw : (if i = 0 then cols else 2 * 2 ^ lv.k) + 0 ≤ if i = 0 then 64 else 2 * 2 ^ lv.k := by split <;> omega
    refine ((uses_walk _ _ _).bind fun _ _ => (Uses.recv _).bind fun _ _ => (Uses.draws _ _).bind fun _ _ =>
      (Uses.need _).bind fun _ _ => (Uses.recv _).bind fun _ _ => (Uses.draws _ _).bind fun d _ =>
      (Uses.need _).bind fun _ _ => (((Uses.mapM (fun _ => ((Uses.hint _).bind fun _ _ =>
        .pure trivial).le hw) _).mono (Nat.mul_le_mul_right _ (length_distinct d.2.1))
        fun o ho => ho.trans_le (length_distinct d.2.1))).bind fun _ ho =>
      (uses_climb _ _ ho _).bind fun _ _ => uses_levels hc om0 (lv' :: more) (i + 1) _ _ _).le ?_
    have hq : quad.w = 4 := rfl
    simp only [sent_folds, levelWords, w_pair, w_points, w_reads, hq]
    omega

/-- Each run that gives a value starts with n proof words at most. -/
def Ends (a : Act A) (n : ℕ) : Prop := ∀ g t, a.on g t ≠ none → t.rest.length ≤ n
theorem Uses.ends {a : Act A} {k : A → Act B} {m n : ℕ} {Q : A → Prop} (h : Uses a m Q) (hk : ∀ x, Ends (k x) n) :
    Ends (a >>= k) (m + n) := fun g t e => by
  rw [Act.on_bind] at e
  cases hy : a.on g t with
  | none => rw [hy] at e; exact (e rfl).elim
  | some y =>
    rw [hy] at e
    have h1 := (h g t y.1 y.2 hy).1
    have h2 := hk _ g _ e
    omega
theorem ends_last (bits : ℕ) : Ends (fun t => need (t.taken = bits ∧ t.rest = []) t) 0 := fun g t e => by
  have e : (need (t.taken = bits ∧ t.rest = [])).on g t ≠ none := e
  rw [on_need] at e
  split at e
  · rename_i h; rw [h.2]; rfl
  · exact (e rfl).elim

theorem afterKnown_length {front steps grinds kd cols bits g t} (hc : cols ≤ 64)
    (h : (afterKnown front steps grinds kd cols bits).on g t ≠ none) :
    t.rest.length ≤ 25 + sent steps + levelWords 0 kd.mu kd.levels := by
  have := ((Uses.recv _).ends fun _ => (Uses.recv _).ends fun _ => (Uses.draws _ _).ends fun _ => (Uses.need _).ends fun _ =>
    (Uses.recv _).ends fun _ => (uses_walk _ _ _).ends fun _ => (uses_levels hc _ _ _ _ _ _).ends fun _ => ends_last bits) g t h
  have hq : quad.w = 4 := rfl
  simp only [w_word, w_points, hq] at this
  omega

/-- The numbers of each system keep the bound. -/
def Bounded (Z : Suite) : Prop := ∀ x ∈ Z.systems, 6 ≤ x.2.1 ∧
  (((Z.grinds x.2 ++ x.2.2.2.flatMap (fun l => l.gq :: foldGrinds (l.k - 1)) ++
    List.replicate (lastVars (x.2.1 + 13) x.2.2.2) (powG 2)).map width).sum + 63) / 64 +
    (25 + sent (Z.steps x.2) + levelWords 0 (x.2.1 + 13) x.2.2.2) ≤ mostWords x.2
instance (Z : Suite) : Decidable (Bounded Z) := by unfold Bounded; infer_instance

theorem run_length {Z : Suite} (hZ : Bounded Z) {b : Cls} {y} (hy : Z.systems.lookup b.val = some y) {slots : ℕ}
    (hs : slots ≤ 2 ^ y.1) {front known proof g} (h : (Z.run b front slots known proof).on g ≠ none) :
    proof.length ≤ mostWords y := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hy
  obtain ⟨h6, hb⟩ := hZ (b.val, y) (by rw [e]; simp)
  have h6 : 6 ≤ y.1 := h6
  have hc : (slots + 2 ^ (y.1 - 6) - 1) / 2 ^ (y.1 - 6) ≤ 64 := by
    have e : 2 ^ y.1 = 64 * 2 ^ (y.1 - 6) := by rw [show 64 = 2 ^ 6 from rfl, ← pow_add]; congr 1; omega
    have : 0 < 2 ^ (y.1 - 6) := by positivity
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul this).2 (by omega))
  rw [Suite.run, hy, Option.elim_some] at h
  dsimp only at h hb
  split at h
  · rw [Calls.on_bind] at h
    have := afterKnown_length hc (g := g) fun e => h (by rw [show Calls.on g _ = none from e]; rfl)
    rw [List.length_drop] at this
    exact le_trans (by simp only [kind] at this; omega) hb
  · exact (h rfl).elim

theorem plain_bounded : Bounded plain := by decide +kernel
theorem digest_bounded₀ : Bounded (withDigest 0) := by decide +kernel
theorem bounded_mk {a b c d e f} (h : Bounded ⟨a, b, c, d, e, f⟩) (e' f') : Bounded ⟨a, b, c, d, e', f'⟩ := h
theorem digest_bounded (T : Table) : Bounded (withDigest T) := bounded_mk digest_bounded₀ _ _

theorem plain_length {b : Cls} {y} (hy : plain.systems.lookup b.val = some y) {slots : ℕ} (hs : slots ≤ 2 ^ y.1)
    {front known proof g} (h : (plain.run b front slots known proof).on g ≠ none) : proof.length ≤ mostWords y :=
  run_length plain_bounded hy hs h
theorem digest_length (T : Table) {b : Cls} {y} (hy : (withDigest T).systems.lookup b.val = some y) {slots : ℕ}
    (hs : slots ≤ 2 ^ y.1) {front known proof g} (h : ((withDigest T).run b front slots known proof).on g ≠ none) :
    proof.length ≤ mostWords y := run_length (digest_bounded T) hy hs h

end Refine.Flat
