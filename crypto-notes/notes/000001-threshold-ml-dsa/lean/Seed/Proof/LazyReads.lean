import Seed.Proof.LazyRules
/-! # Rules for programs and values that read few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset
variable {D D' Q Q' α β γ ι : Type} {R : Q → Type} {R' : Q' → Type} {cells : Cells D} {a b c : ℕ}

theorem brief_call (x : Q) : Brief 1 (call x : Prog Q R (R x)) :=
  ⟨fun _ => trivial, Prog.Calls.call_one _⟩
theorem brief_pure (x : α) : Brief c (pure x : Prog Q R α) := ⟨trivial, trivial⟩
theorem Brief.mono {t : Prog Q R α} (h : Brief a t) (l : a ≤ b) : Brief b t :=
  ⟨h.1, h.2.mono l⟩
theorem brief_ite (A : Prop) [Decidable A] {t t' : Prog Q R α} (h : Brief c t)
    (h' : Brief c t') : Brief c (if A then t else t') := by split <;> assumption

theorem brief_ask (x : Q) (f : R x → α) (l : 1 ≤ a := by omega) : Brief a (f <$> (call x : Prog Q R (R x))) :=
  Brief.mono (brief_map (brief_call x) f) l
theorem Reads.mono {g : D → Prog Q R β} (h : Reads cells a g) (l : a ≤ b) : Reads cells b g :=
  let ⟨t, ht, e⟩ := h; ⟨t, ⟨ht.1, ht.2.mono l⟩, e⟩
theorem reads_pure (x : β) : Reads cells a fun _ => (pure x : Prog Q R β) := ⟨pure x, ⟨trivial, trivial⟩, fun _ => rfl⟩
theorem reads_call (y : Q) : Reads cells 1 fun _ => (call y : Prog Q R (R y)) :=
  ⟨.ask (Sum.inl y) .ret, ⟨fun _ => trivial, le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
theorem Reads.bind {g : D → Prog Q R α} {f : D → α → Prog Q R β} (hg : Reads cells a g)
    (hf : ∀ x, Reads cells b (f · x)) : Reads cells (a + b) fun d => g d >>= f d := by
  obtain ⟨t, ht, e⟩ := hg
  choose u hu eu using hf
  exact ⟨t >>= u, brief_bind ht hu, fun d => by rw [onTable_bind, ← e]; exact congrArg _ (funext fun x => eu x d)⟩
theorem Reads.map {g : D → Prog Q R α} (hg : Reads cells a g) (f : α → β) : Reads cells a fun d => f <$> g d :=
  Reads.bind (b := 0) (f := fun _ x => pure (f x)) hg fun _ => reads_pure _
/-- A program with no draw that reads no cell. -/
theorem reads_const {t : Prog Q R β} (ht : Brief a t) : Reads cells a fun _ => t := by
  induction t generalizing a with
  | ret x => exact reads_pure x
  | draw l k ih => exact ht.1.elim
  | ask y k ih =>
    exact Reads.mono (Reads.bind (f := fun _ => k) (reads_call y) fun r => ih r ⟨ht.1 r, ht.2.2 r⟩)
      (by have := ht.2.1; simp at this ⊢; omega)
/-- A reduction that always serves the adversary. -/
theorem local_of {draw : Prog Q' R' D} {c : Q → ℕ} {e : ℕ} {B : Prog Q R α → Prog Q' R' β}
    (h : ∃ (σ : Type) (first : D → Prog Q' R' σ) (h : D → (x : Q) → σ → Prog Q' R' (R x × σ))
      (last : D → α × σ → Prog Q' R' β) (I : σ → Prop),
      (∀ 𝒜, B 𝒜 = draw >>= fun d => first d >>= fun s => 𝒜.serve (h d) s >>= last d) ∧ (∃ s, I s) ∧
      (∀ d, Leaves I (first d)) ∧ (∀ d x s, I s → Leaves (fun r => I r.2) (h d x s)) ∧
      Reads cells e first ∧ (∀ x s, I s → Reads cells (c x) (h · x s)) ∧ ∀ r, Reads cells e (last · r)) :
    Local cells draw c e B :=
  let ⟨σ, first, h, last, I, hB, h0, h1, h2, h3, h4⟩ := h
  ⟨σ, fun d => .inl <$> first d, h, last, I, fun 𝒜 => by simp only [hB, bind_map_left, Sum.elim_inl], h0,
    fun d => leaves_bind (h1 d) fun _ hs => hs, h2, Reads.map h3 _, h4⟩
theorem reads_ite (A : Prop) [Decidable A] {g g' : D → Prog Q R β} (h : Reads cells a g) (h' : Reads cells a g') :
    Reads cells a fun d => if A then g d else g' d := by split <;> assumption

/-- The value g d is known after a reads of cells. -/
def Knows (cells : Cells D) (a : ℕ) (g : D → β) : Prop :=
  ∀ (Q : Type) (R : Q → Type), Reads cells a fun d => (pure (g d) : Prog Q R β)
theorem Knows.mono {g : D → β} (h : Knows cells a g) (l : a ≤ b) : Knows cells b g := fun Q R => Reads.mono (h Q R) l
theorem knows_const (x : β) : Knows cells a fun _ => x := fun _ _ => reads_pure x
theorem knows_cell (z : cells.Z) : Knows cells 1 (cells.get · z) := fun _ _ =>
  ⟨.ask (Sum.inr z) .ret, ⟨fun _ => trivial, le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
/-- A program may use a known value. -/
theorem Knows.use {g : D → α} {f : α → D → Prog Q R β} (hg : Knows cells a g) (hf : ∀ x, Reads cells b (f x)) :
    Reads cells (a + b) fun d => f (g d) d := Reads.bind (f := fun d x => f x d) (hg Q R) hf
theorem Knows.bind {g : D → α} {f : α → D → β} (hg : Knows cells a g) (hf : ∀ x, Knows cells b (f x)) :
    Knows cells (a + b) fun d => f (g d) d := fun Q R => hg.use (f := fun x d => pure (f x d)) fun x => hf x Q R
theorem Knows.map {g : D → α} (hg : Knows cells a g) (f : α → β) : Knows cells a fun d => f (g d) :=
  Knows.bind (b := 0) (f := fun x _ => f x) hg fun _ => knows_const _
theorem Knows.pair {g : D → α} {g' : D → β} (hg : Knows cells a g) (hg' : Knows cells b g') :
    Knows cells (a + b) fun d => (g d, g' d) := hg.bind (f := fun x d => (x, g' d)) fun x => hg'.map (x, ·)
theorem Reads.mapKnows {g : D → Prog Q R α} {f : D → α → β} (hg : Reads cells a g)
    (hf : ∀ x, Knows cells b (f · x)) : Reads cells (a + b) fun d => f d <$> g d :=
  Reads.bind (f := fun d x => pure (f d x)) hg fun x => hf x Q R
/-- What a known value fixes is known. -/
theorem Knows.of_fixes {g : D → α} {f : D → β} (hg : Knows cells a g) (h : ∀ d d', g d = g d' → f d = f d') :
    Knows cells a f := by
  have : Nonempty D := ⟨cells.get.symm (Classical.arbitrary _)⟩
  have e : f = fun d => f (invFun g (g d)) := funext fun d => h _ _ (invFun_eq ⟨d, rfl⟩).symm
  rw [e]
  exact hg.map fun x => f (invFun g x)
/-- A brief program that a known value fixes. -/
theorem Knows.fixes {g : D → α} {f : D → Prog Q R β} (hg : Knows cells a g) (hb : ∀ d, Brief b (f d))
    (h : ∀ d d', g d = g d' → f d = f d') : Reads cells (a + b) f := by
  have : Nonempty D := ⟨cells.get.symm (Classical.arbitrary _)⟩
  have e : f = fun d => f (invFun g (g d)) := funext fun d => h _ _ (invFun_eq ⟨d, rfl⟩).symm
  rw [e]
  exact hg.use (f := fun x _ => f (invFun g x)) fun x => reads_const (hb _)
theorem knows_ite (A : Prop) [Decidable A] {g g' : D → β} (h : Knows cells a g) (h' : Knows cells a g') :
    Knows cells a fun d => if A then g d else g' d := by split <;> assumption
/-- The values on a finite set of places. -/
theorem knows_on {E : ι → Type} (s : Finset ι) {g : D → (i : ι) → E i} (h : ∀ i ∈ s, Knows cells a (g · i)) :
    Knows cells (#s * a) fun d i => if i ∈ s then some (g d i) else none := by
  induction s using Finset.induction_on with
  | empty => exact (knows_const ()).of_fixes fun _ _ _ => by simp
  | insert j s hj ih =>
    refine (((h j (mem_insert_self _ _)).pair (ih fun i hi => h i (mem_insert_of_mem hi))).of_fixes
      fun d d' e => funext fun i => ?_).mono (by rw [card_insert_of_notMem hj]; ring_nf; rfl)
    have e2 := congrFun (congrArg Prod.snd e) i
    by_cases hi : i = j
    · subst hi; simpa using congrArg Prod.fst e
    · simpa [hi] using e2
theorem knows_all {E : ι → Type} [Fintype ι] {g : D → (i : ι) → E i} (h : ∀ i, Knows cells a (g · i)) :
    Knows cells (Fintype.card ι * a) g :=
  (knows_on univ fun i _ => h i).of_fixes fun d d' e => funext fun i => by simpa using congrFun e i

/-! ## From one way to read cells to another -/
theorem Reads.lift {cells' : Cells D'} {φ : D → D'} {m : ℕ} (hm : 1 ≤ m)
    (hφ : ∀ z, Knows cells m fun d => cells'.get (φ d) z) {g : D' → Prog Q R β} (hg : Reads cells' c g) :
    Reads cells (m * c) fun d => g (φ d) := by
  obtain ⟨t, ht, e⟩ := hg
  simp only [e]
  clear e
  induction t generalizing c with
  | ret x => exact reads_pure x
  | draw l k ih => exact ht.1.elim
  | ask x k ih =>
    have hc : 1 ≤ c := ht.2.1
    have l : m + m * (c - 1) ≤ m * c := by
      obtain ⟨c, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_comm]
    rcases x with y | z
    · exact Reads.mono (Reads.bind (f := fun d r => onTable cells' (φ d) (k r)) (Reads.mono (reads_call y) hm)
        fun r => ih r ⟨ht.1 r, ht.2.2 r⟩) l
    · exact Reads.mono ((hφ z).use (f := fun r d => onTable cells' (φ d) (k r)) fun r => ih r ⟨ht.1 r, ht.2.2 r⟩) l
theorem Knows.lift {cells' : Cells D'} {φ : D → D'} {m : ℕ} (hm : 1 ≤ m)
    (hφ : ∀ z, Knows cells m fun d => cells'.get (φ d) z) {g : D' → β} (hg : Knows cells' c g) :
    Knows cells (m * c) fun d => g (φ d) := fun Q R => Reads.lift hm hφ (hg Q R)
theorem knows_one (D : Type) [Finite D] [Nonempty D] : Knows (Cells.one D) 1 fun d => d :=
  knows_cell (cells := .one D) ()
theorem Knows.fst {cells' : Cells D'} {g : D → β} (h : Knows cells c g) :
    Knows (cells.prod cells') c fun d => g d.1 := by
  simpa using Knows.lift (cells := cells.prod cells') (φ := Prod.fst) le_rfl
    (fun z => knows_cell (cells := cells.prod cells') (.inl z)) h
theorem Knows.snd {cells' : Cells D'} {g : D' → β} (h : Knows cells' c g) :
    Knows (cells.prod cells') c fun d => g d.2 := by
  simpa using Knows.lift (cells := cells.prod cells') (φ := Prod.snd) le_rfl
    (fun z => knows_cell (cells := cells.prod cells') (.inr z)) h
theorem Knows.at {E : ι → Type} {cs : (i : ι) → Cells (E i)} (i : ι) {g : E i → β} (h : Knows (cs i) c g) :
    Knows (Cells.pi cs) c fun d => g (d i) := by
  simpa using Knows.lift (cells := .pi cs) (φ := (· i)) le_rfl (fun z => knows_cell (cells := .pi cs) ⟨i, z⟩) h
theorem Knows.row {I : Type} (i : I) {g : D → β} (h : Knows cells c g) :
    Knows (Cells.table I cells) c fun d => g (d i) :=
  Knows.at (cs := fun _ => cells) i h
theorem Knows.of {cells' : Cells D'} (e : D ≃ D') {g : D' → β} (h : Knows cells' c g) :
    Knows (Cells.of e cells') c fun d => g (e d) := by
  simpa using Knows.lift (cells := .of e cells') (φ := e) le_rfl (fun z => knows_cell (cells := .of e cells') z) h
end Seed.Lz
