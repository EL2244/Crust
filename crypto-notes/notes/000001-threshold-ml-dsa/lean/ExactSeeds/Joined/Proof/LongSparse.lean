import ExactSeeds.Joined.Proof.RelabelTools
import SeedEngine.Setup.Proof.SetLong
/-! Counts of distinct labels, through hosts. -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Long
open Classical Finset Function Common
open SeedEngine.Keyed (Distinct expanding)
open SeedEngine.Keyed.Proof (distinct_bind distinct_map IsFix Named calls_via_one)
open SeedEngine.Setup.Setting
open SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Sets SeedEngine.Setup.Proof.Gated
open Common.Prog (Calls)

section Sparse
variable {Q Q' α β γ δ σ : Type} {R : Q → Type} {R' : Q' → Type}
/-- On each path the calls name at most `n` values, with those in the set. -/
def Sparse (f : Q → Option β) (n : ℕ) : Prog Q R α → Finset β → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Sparse f n (k b) s
  | .ask c k, s => #(s ∪ (f c).toFinset) ≤ n ∧ ∀ r, Sparse f n (k r) (s ∪ (f c).toFinset)
variable {f : Q → Option β} {n : ℕ}
theorem sparse_map {p : Prog Q R α} (g : α → δ) {t} (h : Sparse f n p t) : Sparse f n (g <$> p) t := by
  induction p generalizing t with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem sparse_bind {p : Prog Q R α} {g : α → Prog Q R δ} {B : Finset β} (hB : #B ≤ n) {Z : α → Prop}
    (hp : p.Calls (fun c => ∃ b ∈ f c, b ∉ B) 0) (hZ : Leaves Z p) (hg : ∀ a, Z a → ∀ t ⊆ B, Sparse f n (g a) t) {t} (ht : t ⊆ B) :
    Sparse f n (p >>= g) t := by
  induction p generalizing t with
  | ret a => exact hg a hZ t ht
  | draw l k ih => exact fun b => ih b (hp b) (hZ b) ht
  | ask x k ih =>
    have z := hp.1
    have sub : t ∪ (f x).toFinset ⊆ B := union_subset ht fun b hb => by
      by_contra k
      have : ∃ b ∈ f x, b ∉ B := ⟨b, Option.mem_toFinset.1 hb, k⟩
      simp only [this, decide_true, Bool.toNat_true] at z
      omega
    exact ⟨(card_le_card sub).trans hB, fun r => ih r (by simpa using hp.2 r) (hZ r) sub⟩
/-- A set grows by at most one for each marked call. -/
def Grown (I : Finset γ → σ → Prop) (Z : Finset γ) (m : ℕ) (s : σ) : Prop := ∃ Z', Z ⊆ Z' ∧ #Z' ≤ #Z + m ∧ I Z' s
theorem grown_serve {I : Finset γ → σ → Prop} {o : Q' → Bool} {h : (x : Q') → σ → Prog Q R (R' x × σ)}
    (keep : ∀ x s Z, I Z s → Leaves (fun r => Grown I Z (o x).toNat r.2) (h x s)) {p : Prog Q' R' α} {m} (hp : p.Calls o m) {Z s}
    (i : I Z s) : Leaves (fun r => Grown I Z m r.2) (p.serve h s) := by
  induction p generalizing m Z s with
  | ret a => exact ⟨Z, Subset.rfl, le_self_add, i⟩
  | draw l k ih => exact fun b => ih b (hp b) i
  | ask x k ih =>
    refine Label.leaves_seq.2 (Label.leaves_mono (keep x s Z i) fun r ⟨Z', a, b, c⟩ =>
      Label.leaves_mono (ih r.1 (hp.2 _) c) fun _ ⟨Z'', a', b', c'⟩ => ⟨Z'', a.trans a', ?_, c'⟩)
    have := hp.1; omega
theorem sparse_serve {I : Finset γ → σ → Prop} {o : Q' → Bool} {h : (x : Q') → σ → Prog Q R (R' x × σ)} {may : Finset γ → Finset β}
    {k : ℕ} (mono : ∀ Z Z', Z ⊆ Z' → may Z ⊆ may Z') (few : ∀ Z, #(may Z) ≤ k * #Z)
    (only : ∀ x s Z, I Z s → (h x s).Calls (fun c => ∃ b ∈ f c, b ∉ may Z) 0)
    (keep : ∀ x s Z, I Z s → Leaves (fun r => Grown I Z (o x).toNat r.2) (h x s)) {p : Prog Q' R' α} {m} (hp : p.Calls o m) {Z s}
    (i : I Z s) (le : #Z + m ≤ n) {t} (ht : t ⊆ may Z) : Sparse f (k * n) (p.serve h s) t := by
  induction p generalizing m Z s t with
  | ret a => trivial
  | draw l g ih => exact fun b => ih b (hp b) i le ht
  | ask x g ih =>
    refine sparse_bind ((few Z).trans (Nat.mul_le_mul_left _ (by omega))) (only x s Z i) (keep x s Z i)
      (fun r ⟨Z', a, b, c⟩ t' sub => ih r.1 (hp.2 _) c ?_ (sub.trans (mono _ _ a))) ht
    have := hp.1; omega
theorem calls_within {I : σ → Prop} {o : Q' → Bool} {o' : Q → Bool} {h : (x : Q') → σ → Prog Q R (R' x × σ)}
    (step : ∀ x s, o x = false → I s → (h x s).Calls o' 0 ∧ Leaves (fun r => I r.2) (h x s)) {p : Prog Q' R' α} (hp : p.Calls o 0)
    {s} (i : I s) : (p.serve h s).Calls o' 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) i
  | ask x k ih =>
    have e : o x = false := by simpa using hp.1
    exact SeedEngine.Keyed.Proof.Ends.calls (b := 0) (step x s e i).2 (step x s e i).1 fun r hr => ih r.1 (by simpa using hp.2 _) hr
end Sparse

section Labels
variable {O L α : Type} {RO : O → Type} {Y Y₀ : L → Type}
theorem distinct_or {l₁ l₂ l : L → Prop} (e : ∀ x, l x → l₁ x ∨ l₂ x) {n₁ n₂ : ℕ} {D : Prog (O ⊕ L) (Two RO Y) α} {s₁ s₂ s : Finset L}
    (h₁ : Distinct l₁ n₁ D s₁) (h₂ : Distinct l₂ n₂ D s₂) (c₁ : #s₁ ≤ n₁) (c₂ : #s₂ ≤ n₂) (sub : s ⊆ s₁ ∪ s₂) :
    Distinct l (n₁ + n₂) D s := by
  induction D generalizing s₁ s₂ s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h₁ b) (h₂ b) c₁ c₂ sub
  | ask x k ih =>
    rcases x with y | x
    · exact fun r => ih r (h₁ r) (h₂ r) c₁ c₂ sub
    · have sub' : (if l x then insert x s else s) ⊆ (if l₁ x then insert x s₁ else s₁) ∪ if l₂ x then insert x s₂ else s₂ := by
        intro z hz
        have old (hz : z ∈ s) : z ∈ (if l₁ x then insert x s₁ else s₁) ∪ if l₂ x then insert x s₂ else s₂ := by
          rcases mem_union.1 (sub hz) with a | a
          · exact mem_union_left _ (by split_ifs; exacts [mem_insert_of_mem a, a])
          · exact mem_union_right _ (by split_ifs; exacts [mem_insert_of_mem a, a])
        split_ifs at hz with c
        · rcases mem_insert.1 hz with rfl | hz
          · rcases e _ c with a | a
            · exact mem_union_left _ (by rw [if_pos a]; exact mem_insert_self ..)
            · exact mem_union_right _ (by rw [if_pos a]; exact mem_insert_self ..)
          · exact old hz
        · exact old hz
      exact ⟨(card_le_card sub').trans ((card_union_le ..).trans (add_le_add h₁.1 h₂.1)),
        fun r => ih r (h₁.2 r) (h₂.2 r) h₁.1 h₂.1 sub'⟩
theorem distinct_expanding (gen : (l : L) → Y₀ l → Y l) {long : L → Prop} {n : ℕ} {D : Prog (O ⊕ L) (Two RO Y) α} {s}
    (h : Distinct long n D s) : Distinct long n (D.via (expanding gen)) s := by
  induction D generalizing s with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with y | x
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ih _ (h.2 _)⟩
end Labels

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : SeedEngine.Setup.Setting} (T : Serves E K P) (X : E.Profile)
  (F : P.Dg → K.Fn) {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB)
  (C : Finset E.Sets) (a : E.KeyName) (long : K.Other → Prop)
/-- The long label of another step that a call reads under the key `a`. -/
def reads : (B ⊕ P.Look) ⊕ Top K P → Option K.Other
  | .inr (.stream _ a' x) => if a' = a ∧ long x then some x else none
  | _ => none
theorem reads_some {j a' x b} (h : b ∈ reads (B := B) (P := P) a long (.inr (.stream j a' x))) : a' = a ∧ long x ∧ b = x := by
  simp only [reads, Option.mem_def] at h
  split_ifs at h with c
  exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
/-- The label is long and of another step. -/
def Other (z : P.Dg × K.Label) : Prop := ∃ a x, z.2 = .inr (a, x) ∧ long x
def may (o : Option P.Dg) (t : Finset K.Other) : Finset (P.Dg × K.Label) := o.toFinset ×ˢ t.image fun x => .inr (a, x)
theorem gate_other (c t) (u : (S.σ × P.Func) × E.Real) (ht : Held t u.1.2) (s : Finset K.Other) :
    ((open' (RB := RB) T c t).serve (onBoth T X F opens S C) u).Calls (Sum.elim (Sum.elim (fun _ => false) fun z =>
      (Other long z ∧ K.keyOf z.2 = a) ∧ z ∉ may a t.name (s ∪ (reads a long c).toFinset)) fun _ => false) 0 := by
  by_cases hc : ∃ i b x, c = .inr (.stream i b x)
  · obtain ⟨i, b, x, rfl⟩ := hc
    simp only [open', gate]
    split
    swap
    · trivial
    rename_i m e
    split_ifs
    swap
    · trivial
    obtain ⟨n, p, p'⟩ := ht i m e
    refine Calls.bind (a := 0) (b := 0) (p := onBoth T X F opens S C (.inr (.stream i m b x)) u) (Calls.map ?_) fun _ => trivial
    refine .ite (calls_ask (k := id) _ ?_)
      ((calls_fromRun T F (k := 0) (fun _ => calls_draws _ _ 0) (fun _ _ _ => calls_draws _ _ 0) ..).mono (by simp))
    simp only [Sum.elim_inl, Sum.elim_inr, p', Option.getD_some, Nat.le_zero, Bool.toNat_eq_zero, decide_eq_false_iff_not]
    rintro ⟨⟨⟨_, _, d, l⟩, k⟩, k'⟩
    cases d
    obtain rfl : b = a := k
    exact k' (mem_product.2 ⟨by simp [p], mem_image.2 ⟨x, mem_union_right _ (by simp [reads, l]), rfl⟩⟩)
  · have z := calls_gate (RB := RB) T (fun | .inr (.stream ..) => true | _ => false) (fun | .inr (.stream ..) => true | _ => false)
      (fun _ => rfl) (fun _ => rfl) (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ => rfl) c t
    refine serve_none (o := fun | .inr (.stream ..) => true | _ => false) ?_ (z.mono ?_) u
    · rintro (c | n | ⟨c, r⟩ | ⟨i, m, b, x⟩) s e
      · exact (calls_draws _ _ _).map
      · trivial
      · refine calls_run T X F opens S C (o := fun _ => false) (fun _ h => by cases h) (fun j p w n h => ?_) c r s (Calls.none ..)
        simp [Other] at h
      · cases e
    · rcases c with c | c | _ | ⟨i, b, x⟩
      exacts [le_rfl, le_rfl, le_rfl, absurd ⟨i, b, x, rfl⟩ hc]
theorem served_other {n : ℕ} (A : Joint K P B RB α) {s₀ : Finset K.Other} (hA : Sparse (reads a long) n A s₀) (t)
    (u : (S.σ × P.Func) × E.Real) (w) (ht : Held t u.1.2) {s : Finset (P.Dg × K.Label)} (sub : s ⊆ may a t.name s₀) :
    Distinct (fun z => Other long z ∧ K.keyOf z.2 = a) n
      (((A.serve (open' T) t).serve (onBoth T X F opens S C) u).serve (keeps (Draw.law P)) w) s := by
  induction A generalizing t u w s s₀ with
  | ret x => trivial
  | draw l k ih => exact fun b => ih b (hA b) t u w ht sub
  | ask c k ih =>
    rw [show (Prog.ask c k).serve (open' T) t = open' T c t >>= fun r => (k r.1).serve (open' T) r.2 from rfl, serve_seq, serve_seq]
    refine distinct_bind (B := may a t.name (s₀ ∪ (reads a long c).toFinset)) (le_trans ?_ hA.1)
      (serve_none (fun x w e => ?_) (gate_other T X F opens S C a long c t u ht s₀) w)
      (leaves_result (gate_leaves T X F opens S C c t u (Z := univ) ⟨fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩ ht) w)
      (fun r ⟨nm, ht', _⟩ s' sub' => ih r.1.1.1 (hA.2 _) _ _ _ ht' (sub'.trans (product_subset_product_left fun x hx => ?_)))
      (sub.trans (product_subset_product_right (image_subset_image subset_union_left)))
    · cases t.name <;> simp [may, card_image_le]
    · rcases x with x | z
      · exact (Calls.call_zero (by cases x; exacts [rfl, by simpa using e]) 0).map
      · exact calls_fetch (Draw.law P) z w _
    · exact Option.mem_toFinset.2 (nm x (Option.mem_toFinset.1 hx))
theorem solver_other {n : ℕ} {A : Joint K P B RB Prop} (hA : Sparse (reads a long) n A ∅) :
    Distinct (Other long) n (setSolver T X F opens S C a A) ∅ :=
  SeedEngine.Keyed.Proof.distinct_toKey _ (fun z : P.Dg × K.Label => K.keyOf z.2) _ _ a _ fun s => by
    refine distinct_map _ ?_
    rw [serve_map]
    exact distinct_map _ (served_other T X F opens S C a long A hA _ _ _ (fun _ _ h => by cases h) (empty_subset _))
end ExactSeeds.Joined.Proof.Long
