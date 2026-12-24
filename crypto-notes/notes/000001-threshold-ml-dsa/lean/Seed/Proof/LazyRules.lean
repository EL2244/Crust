import Seed.Statement.Lazy
import Common.Tools.Calls
/-! # Lazy tables: the general rules -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz
open Classical Common Function
variable {D D' Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {cells : Cells D}

/-! ## A table drawn whole is one drawn as it is read -/
section Whole
variable {Z : Type} {V : Z → Type}
def onTab (U : (z : Z) → V z) (t : Prog (Q ⊕ Z) (Two R V) α) : Prog Q R α :=
  t.via fun | .inl y => call y | .inr z => pure (U z)
def fill (T : (z : Z) → Option (V z)) (U : (z : Z) → V z) (z : Z) : V z := (T z).getD (U z)
/-- Swaps a value with one entry of a table. -/
def swap (z : Z) : V z × ((z : Z) → V z) ≃ V z × ((z : Z) → V z) :=
  ⟨fun a => (a.2 z, update a.2 z a.1), fun a => (a.2 z, update a.2 z a.1), fun a => by simp, fun a => by simp⟩

variable [Fintype ((z : Z) → V z)] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
theorem redraw (z : Z) (f : ((z : Z) → V z) → Prog Q R α) : (sample (unif ((z : Z) → V z)) >>= f).Same
    (sample (unif (V z)) >>= fun v => sample (unif ((z : Z) → V z)) >>= fun U => f (update U z v)) := by
  have e1 := Prog.Same.sample_unif_equiv (swap z) fun a : V z × ((z : Z) → V z) => f a.2
  have e2 := fun g : V z × ((z : Z) → V z) → Prog Q R α =>
    Prog.Same.sample_pair (unif (V z)) (unif ((z : Z) → V z)) fun a b => g (a, b)
  simp only [← unif_prod] at e2
  exact ((Prog.Same.sample_const (unif (V z)) _).symm.trans (e2 fun a => f a.2)).trans
    (e1.symm.trans (e2 fun a => f (update a.2 z a.1)).symm)

theorem whole_tab (t : Prog (Q ⊕ Z) (Two R V) α) (T : (z : Z) → Option (V z)) :
    (sample (unif ((z : Z) → V z)) >>= fun U => onTab (fill T U) t).Same
      (Prod.fst <$> t.serve (keeps fun z => unif (V z)) T) := by
  induction t generalizing T with
  | ret a => exact Prog.Same.sample_const _ _
  | draw l k ih =>
    exact (Prog.Same.sample_swap _ l fun U b => onTab (fill T U) (k b)).trans
      (Prog.Same.right (sample l) fun b => ih b T)
  | ask x k ih =>
    rcases x with y | z
    · exact (Prog.Same.sample_comm _ (call y) fun U r => onTab (fill T U) (k r)).trans
        (Prog.Same.right (call y) fun r => ih r T)
    · cases hT : T z with
      | some v =>
        have e : ∀ U, onTab (fill T U) (.ask (.inr z) k) = onTab (fill T U) (k v) := fun U => by
          show onTab (fill T U) (k (fill T U z)) = _
          rw [show fill T U z = v by simp [fill, hT]]
        simp only [e]
        refine (ih v T).trans (.of_eq ?_)
        simp only [Prog.serve, keeps, hT]
        rfl
      | none =>
        refine (redraw z _).trans ((Prog.Same.right _ fun v => ?_).trans
          ((Prog.Same.right (sample (unif (V z))) fun v => ih v (update T z (some v))).trans (.of_eq ?_)))
        · refine Prog.Same.right _ fun U => .of_eq ?_
          have e : fill T (update U z v) = fill (update T z (some v)) U := by
            funext w
            by_cases h : w = z
            · subst h; simp [fill, hT]
            · simp [fill, update_of_ne h]
          show onTab (fill T (update U z v)) (k (fill T (update U z v) z)) = _
          rw [show fill T (update U z v) z = v by simp [fill, hT], e]
        · simp only [Prog.serve, keeps, hT]
          rfl
end Whole

theorem whole_cells [Fintype D] [Nonempty D] (t : Reader cells Q R α) :
    (sample (unif D) >>= fun d => onTable cells d t).Same (aside cells.law t) := by
  let _ : Fintype ((z : cells.Z) → cells.V z) := .ofEquiv D cells.get
  let _ : ∀ z, Fintype (cells.V z) := fun _ => .ofFinite _
  have e : ∀ d, onTable cells d t = onTab (cells.get d) t := fun d =>
    congrArg t.via (funext fun x => by cases x <;> rfl)
  simp only [e]
  exact (Prog.Same.sample_unif_equiv cells.get fun U => onTab U t).trans (whole_tab t fun _ => none)

/-! ## Brief programs -/
theorem noDraw_bind {t : Prog Q R α} {f : α → Prog Q R β} (ht : NoDraw t) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (t >>= f) := by
  induction t with
  | ret a => exact hf a
  | draw l k ih => exact ht.elim
  | ask x k ih => exact fun v => ih v (ht v)
theorem brief_bind {t : Prog Q R α} {f : α → Prog Q R β} {a b : ℕ} (ht : Brief a t) (hf : ∀ x, Brief b (f x)) :
    Brief (a + b) (t >>= f) := ⟨noDraw_bind ht.1 fun x => (hf x).1, ht.2.bind fun x => (hf x).2⟩
theorem brief_map {t : Prog Q R α} {a : ℕ} (ht : Brief a t) (f : α → β) : Brief a (f <$> t) :=
  ⟨noDraw_bind ht.1 fun _ => trivial, ht.2.map⟩
theorem leaves_bind {t : Prog Q R α} {f : α → Prog Q R β} {A : α → Prop} {B : β → Prop} (ht : Leaves A t)
    (hf : ∀ a, A a → Leaves B (f a)) : Leaves B (t >>= f) := by
  induction t with
  | ret a => exact hf a ht
  | draw l k ih => exact fun b => ih b (ht b)
  | ask x k ih => exact fun v => ih v (ht v)
theorem leaves_true (t : Prog Q R α) : Leaves (fun _ => True) t := by
  induction t with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {B : β → Prop} (t : Prog Q R α) {f : α → β} (h : ∀ a, B (f a)) : Leaves B (f <$> t) :=
  leaves_bind (leaves_true t) fun a _ => h a
theorem map_of_leaves {t : Prog Q R α} {A : α → Prop} (ht : Leaves A t) {f : α → α} (h : ∀ a, A a → f a = a) :
    f <$> t = t := by
  induction t with
  | ret a => exact congrArg Prog.ret (h a ht)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (ht b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun v => ih v (ht v))

theorem onTable_bind (d : D) (t : Reader cells Q R α) (f : α → Reader cells Q R β) :
    onTable cells d (t >>= f) = onTable cells d t >>= fun a => onTable cells d (f a) := via_bind _ t f
theorem onTable_map (d : D) (t : Reader cells Q R α) (f : α → β) :
    onTable cells d (f <$> t) = f <$> onTable cells d t := via_map _ t f

theorem bind_congr_leaves {t : Prog Q R α} {A : α → Prop} (ht : Leaves A t) {f g : α → Prog Q R β}
    (h : ∀ a, A a → f a = g a) : t >>= f = t >>= g := by
  induction t with
  | ret a => exact h a ht
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (ht b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun v => ih v (ht v))

/-! ## A local reduction is a lazy one -/
theorem lazily {draw : Prog Q' R' D} {c : Q → ℕ} {e : ℕ} {B : Prog Q R α → Prog Q' R' β}
    (hB : Local cells draw c e B) : ∃ L : Lazy cells Q R Q' R' α β, L.Brief c e ∧
      ∀ 𝒜, B 𝒜 = draw >>= fun d => onTable cells d (L.reader 𝒜) := by
  obtain ⟨σ, first, h, last, I, hB, ⟨s₀, hs₀⟩, h0, hI, ⟨t0, b0, e0⟩, hh, hl⟩ := hB
  choose t bt et using hh
  choose tl bl el using hl
  let cut (s : σ) : {s // I s} := if h : I s then ⟨s, h⟩ else ⟨s₀, hs₀⟩
  have hcut : ∀ s, I s → (cut s).1 = s := fun s hs => by simp [cut, hs]
  refine ⟨⟨{s // I s}, Sum.map cut id <$> t0, fun x s => (fun r => (r.1, cut r.2)) <$> t x s.1 s.2, fun r => tl (r.1, r.2.1)⟩,
    ⟨brief_map b0 _, fun x s => brief_map (bt x s.1 s.2) _, fun r => bl _⟩, fun 𝒜 => ?_⟩
  refine (hB 𝒜).trans (congrArg _ (funext fun d => ?_))
  simp only [Lazy.reader, onTable_bind, onTable_map, ← e0, bind_map_left]
  refine bind_congr_leaves (h0 d) fun s hs => ?_
  rcases s with s | b
  swap
  · rfl
  simp only [Sum.map_inl, Sum.elim_inl, onTable_bind, ← el]
  have e := serve_abs (R' := R') (h := fun x (s : {s // I s}) => (fun r => (r.1, cut r.2)) <$> h d x s.1) (h' := h d)
    Subtype.val (fun x s => by
      rw [Functor.map_map]
      exact map_of_leaves (hI d x s.1 s.2) fun r hr => by simp [hcut _ hr]) 𝒜 (cut s)
  rw [hcut _ hs] at e
  rw [← e, bind_map_left]
  congr 1
  unfold onTable
  rw [via_serve]
  congr 1
  funext x s
  exact ((onTable_map d _ _).trans (by rw [← et x s.1 s.2 d])).symm
theorem same_run [Fintype D] [Nonempty D] {draw : Prog Q' R' D} (hd : draw.Same (whole D))
    {L : Lazy cells Q R Q' R' α β} {𝒜 : Prog Q R α} {t : Prog Q' R' β}
    (e : t = draw >>= fun d => onTable cells d (L.reader 𝒜)) : t.Same (L.run 𝒜) :=
  e ▸ (hd.left _).trans (whole_cells _)
theorem both_same [Fintype D] [Nonempty D] [Fintype D'] [Nonempty D'] [i : Fintype (D × D')] :
    (both (whole D) (whole D') : Prog Q R _).Same (whole (D × D')) := by
  obtain rfl : i = instFintypeProd D D' := Subsingleton.elim _ _
  have := Prog.Same.sample_pair (Q := Q) (R := R) (unif D) (unif D') fun a b => pure (a, b)
  rw [← unif_prod, bind_pure] at this
  exact this

/-- Counting calls under a host whose answers cost a on the calls o₁ and b on the calls o₂. -/
theorem calls_serve₂ {o₁ o₂ : Q → Bool} {o' : Q' → Bool} {a b n m : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o' (a * (o₁ x).toNat + b * (o₂ x).toNat)) {t : Prog Q R α} (h₁ : t.Calls o₁ n)
    (h₂ : t.Calls o₂ m) (s : σ) : (t.serve h s).Calls o' (a * n + b * m) := by
  induction t generalizing n m s with
  | ret a => trivial
  | draw q f ih => exact fun b => ih b (h₁ b) (h₂ b) s
  | ask x f ih =>
    refine (hh x s).bind_le (fun r => ih r.1 (h₁.2 r.1) (h₂.2 r.1) r.2) (le_of_eq ?_)
    rw [Nat.add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' h₁.1, Nat.add_sub_cancel' h₂.1]
theorem reader_calls (L : Lazy cells Q R Q' R' α β) {o : Q → Bool} {a b e n q : ℕ} {𝒜 : Prog Q R α}
    (hL : L.Brief (cost o a b) e) (hn : 𝒜.Calls o n) (hq : 𝒜.Calls (fun _ => true) q) :
    (L.reader 𝒜).Calls (fun _ => true) (a * n + b * q + 2 * e) :=
  hL.1.2.bind_le (b := a * n + b * q + e) (fun
    | .inl s => (calls_serve₂ (a := a) (b := b) (fun x s => (hL.2.1 x s).2.mono (by
      unfold cost; cases o x <;> simp)) hn hq s).bind fun r => (hL.2.2 r).2
    | .inr _ => trivial) (by omega)
theorem aside_calls {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {t : Prog (Q ⊕ Z) (Two R V) α} {n : ℕ}
    (ht : t.Calls (fun _ => true) n) : (aside ν t).Calls (fun _ => true) n := by
  refine Prog.Calls.map ?_
  have := Prog.Calls.serve (o' := fun _ => true) (h := keeps ν) (k := 1) (fun x T => ?_) ht fun _ => none
  · simpa using this
  · rcases x with y | z
    · exact (Prog.Calls.call y).map
    · unfold keeps
      dsimp only
      split
      · trivial
      · exact (Prog.Calls.sample _ _).map
theorem run_same (L : Lazy cells Q R Q' R' α β) {𝒜 𝒜' : Prog Q R α} (e : 𝒜.Same 𝒜') : (L.run 𝒜).Same (L.run 𝒜') :=
  (Prog.Same.serve (Prog.Same.right _ fun | .inl s => (e.serve L.host s).left _ | .inr _ => .refl _) _ _).map _

theorem rules : LazyRules := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨whole_cells, fun _ _ _ _ h => let ⟨L, hL, e⟩ := lazily h; ⟨L, hL, fun 𝒜 => ⟨e 𝒜, fun hd => same_run hd (e 𝒜)⟩⟩,
    fun _ _ _ _ => both_same,
    fun L _ _ _ _ _ _ _ hL hn hq => ⟨reader_calls L hL hn hq, aside_calls _ (reader_calls L hL hn hq)⟩,
    fun L _ _ => run_same L, fun O B B' E e => by simp only [odds, fun d => e d Unit]⟩
end Seed.Lz
