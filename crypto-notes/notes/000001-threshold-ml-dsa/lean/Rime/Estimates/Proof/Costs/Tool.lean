import Common.Hops.Proof.Eval
import Common.Hops.Proof.PassOwn
import Common.Hops.Proof.SolveSteps
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common Quantum
variable {I Q α I' Q' α' I'' Q'' α'' Z₀ Z₁ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}
structure Funded (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (Inv : L.σ → Prop) (Φ : L.σ → ℕ) (n : ℕ) : Prop where
  first : ∀ i, Law.Spends c (L.first i) n fun y r => Inv y.2 ∧ Φ y.2 ≤ r
  host : ∀ x s m, ¬ o x → Inv s → Law.Spends c (L.host x s) (Φ s + m) fun y r => Inv y.2 ∧ Φ y.2 + m ≤ r
  last : ∀ a s, Inv s → Law.Calls c (L.last a s) (Φ s)
def Free (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (n : ℕ) : Prop := ∃ Inv Φ, Funded L o c Inv Φ n
theorem Free.mono {L : Layer I R α I' R' α'} {o c n n'} (h : Free L o c n) (l : n ≤ n') : Free L o c n' :=
  let ⟨Inv, Φ, u⟩ := h
  ⟨Inv, Φ, fun i => Pass.spends_up (u.first i) l fun _ _ _ e e' => ⟨e.1, by omega⟩, u.host, u.last⟩
def low (c : Q'' ⊕ Z₀ ⊕ Z₁ → Bool) : Q'' ⊕ Z₁ → Bool | .inl x => c (.inl x) | .inr z => c (.inr (.inr z))
theorem spends_right {c : Q'' ⊕ Z₀ ⊕ Z₁ → Bool} {p : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} {n : ℕ} {P : β → ℕ → Prop}
    (u : Law.Spends (low c) p n P) : Law.Spends c (right (V₀ := V₀) p) n P := by
  induction p generalizing n with
  | ret b => exact u
  | draw q g ih => exact fun b hb => ih b (u b hb)
  | ask y g ih => rcases y with x | z <;> exact ⟨u.1, fun r => ih r (u.2 r)⟩
structure Rate (L' : Layer I' R' α' I'' R'' α'') (o' : Q' → Bool) (a : Q' ⊕ Z₀ → Bool) (c : Q'' ⊕ Z₀ ⊕ L'.Z → Bool) (k : ℕ) : Prop where
  side : ∀ z, (c (.inr (.inl z))).toNat ≤ k * (a (.inr z)).toNat
  call : ∀ y s, o' y → ∃ f, L'.host y s = (·, s) <$> f ∧ Law.Calls (low c) f (k * (a (.inl y)).toNat)
theorem spends_inner {L' : Layer I' R' α' I'' R'' α''} {o' a} {c : Q'' ⊕ Z₀ ⊕ L'.Z → Bool} {k Inv Φ n'} (rt : Rate L' o' a c k)
    (u' : Funded L' o' (low c) Inv Φ n') {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P : β → ℕ → Prop} {n N d : ℕ} {s : L'.σ}
    (u : Law.Spends a p n P) (hs : Inv s) (l : k * n + Φ s + d ≤ N) :
    Law.Spends c (p.serve (L'.inner V₀) s) N fun r m => ∃ j, P r.1 j ∧ Inv r.2 ∧ k * j + Φ r.2 + d ≤ m := by
  induction p generalizing n N s with
  | ret y => exact ⟨n, u, hs, l⟩
  | draw q g ih => exact fun y hy => ih y (u y hy) hs l
  | ask y g ih =>
    refine Law.spends_bind.2 ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' u.1
    have u2 := u.2; rw [Nat.add_sub_cancel] at u2; rw [Nat.mul_add] at l
    rcases y with x | z
    · refine spends_right ?_
      by_cases hx : o' x
      · obtain ⟨f, e, wf⟩ := rt.call x s hx
        rw [e, Law.spends_map]
        exact Law.spends_of_calls wf (by omega) fun r m lm => ih r (u2 r) hs (show k * j + Φ s + d ≤ m by omega)
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show Φ s ≤ N by omega)
        exact (u'.host x s e hx hs).imp fun r m h => ih r.1 (u2 r.1) h.1 (by omega)
    · have := rt.side z
      exact ⟨by omega, fun r => ih r (u2 r) hs (show k * j + Φ s + d ≤ N - (c (.inr (.inl z))).toNat by omega)⟩
theorem mine_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' a} {c : Q'' ⊕ L.Z ⊕ L'.Z → Bool} {k Inv Φ n'}
    (rt : Rate L' o' a c k) (u' : Funded L' o' (low c) Inv Φ n') {p : Prog Q R α} {s : L.σ} {t : L'.σ} {n N : ℕ}
    (u : L.Mine o a p s n) (ht : Inv t) (l : k * n + Φ t ≤ N) : (L.comp L').Mine o c p (s, t) N := by
  induction p generalizing s t n N with
  | ret b =>
    exact Law.calls_bind.2 ((spends_inner (d := 0) rt u' (Law.calls_iff.1 u) ht (by omega)).imp fun r m ⟨j, _, h, e⟩ =>
      Made.calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (u'.last r.1 r.2 h) (by omega)))))
  | draw q g ih => exact fun b hb => ih b (u b hb) ht l
  | ask x g ih =>
    unfold Layer.Mine at u
    show if o x then ∀ r, (L.comp L').Mine o c (g r) (s, t) N else
      Law.Spends c ((L.comp L').host x (s, t)) N fun r m => (L.comp L').Mine o c (g r.1) r.2 m
    split_ifs at u ⊢
    · exact fun r => ih r (u r) ht l
    · exact Law.spends_map.2 ((spends_inner (d := 0) rt u' u ht (by omega)).imp fun r m ⟨j, h, i, e⟩ => ih _ h i (by omega))
theorem own_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' a} {c : Q'' ⊕ L.Z ⊕ L'.Z → Bool} {k n n' A}
    (u : L.Own o a A n) (rt : Rate L' o' a c k) (f : Free L' o' (low c) n') : (L.comp L').Own o c A (k * n + n') := fun i => by
  obtain ⟨Inv, Φ, u'⟩ := f
  refine Law.spends_bind.2 (spends_right (Pass.spends_up (u'.first i) (Nat.le_add_left ..) fun y m m' h e => ?_))
  exact Law.spends_map.2 ((spends_inner (d := 0) rt u' (u y.1) h.1 (by omega)).imp fun r _ ⟨j, v, w, l⟩ => mine_comp rt u' v w (by omega))
theorem free_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' a} {c : Q'' ⊕ L.Z ⊕ L'.Z → Bool} {k n n'}
    (f : Free L o a n) (rt : Rate L' o' a c k) (f' : Free L' o' (low c) n') : Free (L.comp L') o c (k * n + n') := by
  obtain ⟨Inv, Φ, u⟩ := f; obtain ⟨Inv', Φ', u'⟩ := f'
  refine ⟨fun s => Inv s.1 ∧ Inv' s.2, fun s => k * Φ s.1 + Φ' s.2, fun i => ?_, fun x s m hx hs => ?_, fun b s hs => ?_⟩
  · refine Law.spends_bind.2 (spends_right (Pass.spends_up (u'.first i) (Nat.le_add_left ..) fun y m m' h e => ?_))
    exact Law.spends_map.2 ((spends_inner (d := 0) rt u' (u.first y.1) h.1 (by omega)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := Nat.mul_le_mul_left k v.2; dsimp only; omega⟩)
  · exact Law.spends_map.2 ((spends_inner (d := m) rt u' (u.host x s.1 0 hx hs.1) hs.2 (by simp)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := Nat.mul_le_mul_left k (show Φ r.1.2 ≤ j by omega); dsimp only; omega⟩)
  · exact Law.calls_bind.2 ((spends_inner (d := 0) rt u' (Law.calls_iff.1 (u.last b s.1 hs.1)) hs.2 (by simp)).imp
      fun r m ⟨j, _, h, e⟩ => Made.calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (u'.last r.1 r.2 h) (by omega)))))
def Rich (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (g : (x : Q) → R x → ℕ) (n : ℕ) : Prop :=
  ∃ Inv Φ, Funded L o c Inv Φ n ∧ ∀ x s m, ¬ o x → Inv s →
    Law.Spends c (L.host x s) (Φ s + m) fun y r => Inv y.2 ∧ Φ y.2 + g x y.1 + m ≤ r
def Earns (a : Q' ⊕ Z₀ → Bool) (g : (x : Q') → R' x → ℕ) : Prog (Q' ⊕ Z₀) (Two R' V₀) β → ℕ → (β → ℕ → Prop) → Prop
  | .ret b, n, P => P b n
  | .draw q k, n, P => ∀ b ∈ q.support, Earns a g (k b) n P
  | .ask (.inl x) k, n, P => (a (.inl x)).toNat ≤ n ∧ ∀ r, Earns a g (k r) (n - (a (.inl x)).toNat + g x r) P
  | .ask (.inr z) k, n, P => (a (.inr z)).toNat ≤ n ∧ ∀ r, Earns a g (k r) (n - (a (.inr z)).toNat) P
theorem earns_of_spends {a : Q' ⊕ Z₀ → Bool} {g} {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {n n' : ℕ} {P : β → ℕ → Prop}
    (up : ∀ b j j', P b j → j ≤ j' → P b j') (u : Law.Spends a p n P) (l : n ≤ n') : Earns a g p n' P := by
  induction p generalizing n n' with
  | ret b => exact up _ _ _ u l
  | draw q k ih => exact fun b hb => ih b (u b hb) l
  | ask y k ih => rcases y with x | z <;> exact ⟨u.1.trans l, fun r => ih r (u.2 r) (by omega)⟩
theorem earns_inner {L' : Layer I' R' α' I'' R'' α''} {o' a} {c : Q'' ⊕ Z₀ ⊕ L'.Z → Bool} {k} {Inv : L'.σ → Prop} {Φ : L'.σ → ℕ}
    {g : (x : Q') → R' x → ℕ} (rt : Rate L' o' a c k) (z : ∀ x r, o' x → g x r = 0)
    (u' : ∀ x s m, ¬ o' x → Inv s → Law.Spends (low c) (L'.host x s) (Φ s + m) fun y r => Inv y.2 ∧ Φ y.2 + k * g x y.1 + m ≤ r)
    {p : Prog (Q' ⊕ Z₀) (Two R' V₀) β} {P : β → ℕ → Prop} {n N d : ℕ} {s : L'.σ}
    (u : Earns a g p n P) (hs : Inv s) (l : k * n + Φ s + d ≤ N) :
    Law.Spends c (p.serve (L'.inner V₀) s) N fun r m => ∃ j, P r.1 j ∧ Inv r.2 ∧ k * j + Φ r.2 + d ≤ m := by
  induction p generalizing n N s with
  | ret y => exact ⟨n, u, hs, l⟩
  | draw q f ih => exact fun y hy => ih y (u y hy) hs l
  | ask y f ih =>
    refine Law.spends_bind.2 ?_
    rcases y with x | w
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' u.1
      have u2 := u.2; rw [Nat.add_sub_cancel] at u2; rw [Nat.mul_add] at l
      refine spends_right ?_
      by_cases hx : o' x
      · obtain ⟨f', e, wf⟩ := rt.call x s hx
        rw [e, Law.spends_map]
        exact Law.spends_of_calls wf (by omega) fun r m lm => ih r (u2 r) hs (by rw [z x r hx]; show k * j + Φ s + d ≤ m; omega)
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (show Φ s ≤ N by omega)
        exact (u' x s e hx hs).imp fun r m h => ih r.1 (u2 r.1) h.1 (by rw [Nat.mul_add]; omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' u.1
      have u2 := u.2; rw [Nat.add_sub_cancel] at u2; rw [Nat.mul_add] at l
      have := rt.side w
      exact ⟨by omega, fun r => ih r (u2 r) hs (show k * j + Φ s + d ≤ N - (c (.inr (.inl w))).toNat by omega)⟩
theorem rich_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' a} {c : Q'' ⊕ L.Z ⊕ L'.Z → Bool} {g n n'}
    (f : Rich L o a g n) (rt : Rate L' o' a c 1) (f' : Free L' o' (low c) n') : Rich (L.comp L') o c g (n + n') := by
  obtain ⟨Inv, Φ, u, w⟩ := f; obtain ⟨Inv', Φ', u'⟩ := f'
  have h x s m (hx : ¬ o x) (hs : Inv s.1 ∧ Inv' s.2) : Law.Spends c ((L.comp L').host x s) (Φ s.1 + Φ' s.2 + m) fun y r =>
      (Inv y.2.1 ∧ Inv' y.2.2) ∧ Φ y.2.1 + Φ' y.2.2 + g x y.1 + m ≤ r :=
    Law.spends_map.2 ((spends_inner (d := m) rt u' (w x s.1 0 hx hs.1) hs.2 (by simp)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := v.2; dsimp only; omega⟩)
  refine ⟨fun s => Inv s.1 ∧ Inv' s.2, fun s => Φ s.1 + Φ' s.2, ⟨fun i => ?_, fun x s m hx hs => (h x s m hx hs).imp fun _ _ e =>
    ⟨e.1, by have := e.2; omega⟩, fun b s hs => ?_⟩, h⟩
  · refine Law.spends_bind.2 (spends_right (Pass.spends_up (u'.first i) (Nat.le_add_left ..) fun y m m' h e => ?_))
    exact Law.spends_map.2 ((spends_inner (d := 0) rt u' (u.first y.1) h.1 (by omega)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := v.2; dsimp only; omega⟩)
  · exact Law.calls_bind.2 ((spends_inner (d := 0) rt u' (Law.calls_iff.1 (u.last b s.1 hs.1)) hs.2 (by simp)).imp
      fun r m ⟨j, _, h, e⟩ => Made.calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (u'.last r.1 r.2 h) (by omega)))))
structure Aided (L : Layer I R α I' R' α') (o : Q → Bool) (a : Q' ⊕ L.Z → Bool) (g : (x : Q') → R' x → ℕ) (Inv : L.σ → Prop)
    (Φ : L.σ → ℕ) (n : ℕ) : Prop where
  first : ∀ i, Law.Spends a (L.first i) n fun y r => Inv y.2 ∧ Φ y.2 ≤ r
  host : ∀ x s, ¬ o x → Inv s → Earns a g (L.host x s) (Φ s) fun y r => Inv y.2 ∧ Φ y.2 ≤ r
  last : ∀ b s, Inv s → Law.Calls a (L.last b s) (Φ s)
theorem aided_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' a} {c : Q'' ⊕ L.Z ⊕ L'.Z → Bool} {k n n' g Inv Φ}
    (u : Aided L o a g Inv Φ n) (rt : Rate L' o' a c k) (z : ∀ x r, o' x → g x r = 0)
    (f' : Rich L' o' (low c) (fun x r => k * g x r) n') : Free (L.comp L') o c (k * n + n') := by
  obtain ⟨Inv', Φ', u', w'⟩ := f'
  refine ⟨fun s => Inv s.1 ∧ Inv' s.2, fun s => k * Φ s.1 + Φ' s.2, fun i => ?_, fun x s m hx hs => ?_, fun b s hs => ?_⟩
  · refine Law.spends_bind.2 (spends_right (Pass.spends_up (u'.first i) (Nat.le_add_left ..) fun y m m' h e => ?_))
    exact Law.spends_map.2 ((spends_inner (d := 0) rt u' (u.first y.1) h.1 (by omega)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := Nat.mul_le_mul_left k v.2; dsimp only; omega⟩)
  · exact Law.spends_map.2 ((earns_inner (d := m) rt z w' (u.host x s.1 hx hs.1) hs.2 (by simp)).imp fun r _ ⟨j, v, w, l⟩ =>
      ⟨⟨v.1, w⟩, by have := Nat.mul_le_mul_left k v.2; dsimp only; omega⟩)
  · exact Law.calls_bind.2 ((spends_inner (d := 0) rt u' (Law.calls_iff.1 (u.last b s.1 hs.1)) hs.2 (by simp)).imp
      fun r m ⟨j, _, h, e⟩ => Made.calls_of_spends (spends_right (Law.calls_iff.1 (Law.calls_mono (u'.last r.1 r.2 h) (by omega)))))
abbrev every {Z : Type} (o : Q → Bool) : Q ⊕ Z → Bool := Sum.elim o fun _ => true
theorem low_every (o : Q'' → Bool) : low (Z₀ := Z₀) (Z₁ := Z₁) (every o) = every o := funext fun | .inl _ => rfl | .inr _ => rfl
theorem rate_of {L' : Layer I' R' α' I'' R'' α''} {o' o'' c' k} (pr : L'.Profile o' o'' c') (h : c' 1 ≤ k) (one : 1 ≤ k) :
    Rate (Z₀ := Z₀) L' o' (every o') (every o'') k := ⟨fun _ => by simpa using one, fun y s hy =>
  let ⟨f, e, w⟩ := pr y s hy
  ⟨f, e, by rw [low_every]; exact Law.calls_mono (Made.weigh_plain (w 1)).calls (by simpa [hy] using h)⟩⟩
theorem live_of_own {L : Layer I R α I' R' α'} {o o'} {D : Type} {data : L.σ → D} {ans c} (fits) (i) (A : Quantum.Attacker I Q R α)
    {q d h n} (u : L.Reads o o' data ans c) (hA : A.Caps o 1 q d h) (w : L.Own o (every o') A.shadow n) :
    ((A.wrap (L.wrap fits ans data i)).tree ()).Live (every o') A.start (n + c 1 * h) := by
  have k {p : Prog Q R α} {s : L.σ} {m : ℕ} (e : L.Mine o (every o') p s m) :
      (L.wrap (fun _ => True) ans data i).Own o (every o') p s m := by
    induction p generalizing s m with
    | ret a => exact ⟨trivial, e⟩
    | draw q g ih => exact fun b hb => ih b (e b hb)
    | ask x g ih =>
      unfold Layer.Mine at e
      show if o x then True ∧ ∀ r, (L.wrap (fun _ => True) ans data i).Own o (every o') (g r) s m else
        Law.Spends (every o') (L.host x s) m fun r j => (L.wrap (fun _ => True) ans data i).Own o (every o') (g r.1) r.2 j
      split_ifs at e ⊢
      exacts [⟨trivial, fun r => ih r (e r)⟩, e.imp fun r _ v => ih _ v]
  exact (builds _ _ _ _ _ _ _ _ (L.wrap (fun _ => True) ans data i) A A.shadow _ _ 1 _ q d h (Made.ok_wrap u _ i) hA
    fun _ => .refl _).2.2.2 n ((w i).imp fun _ _ => k)

variable {G : Setting} {ι Λ : Type}
def offers (l : List (Note G)) : ℕ := l.countP (· matches .offer)
def commits (l : List (Note G)) : ℕ := l.countP (· matches .commit)
def Settles (c : Q → Bool) (room : Room) (b w k : ℕ) (p : Prog Q R β) (rank : β → ℕ) (notes : β → List (Note G)) : Prop :=
  ∀ m, Law.Spends c p (room.offer.toNat * b + room.commit.toNat * w + k + m) fun y r =>
    offers (notes y) ≤ room.offer.toNat ∧ commits (notes y) ≤ room.commit.toNat ∧
    (room.offer.toNat - offers (notes y)) * b + (room.commit.toNat - commits (notes y)) * w + rank y + m ≤ r
def load (rank : Λ → ℕ) (links : ι → Λ) : ℕ := ∑ᶠ i, rank (links i)
def Few (rank : Λ → ℕ) (links : ι → Λ) : Prop := (support fun i => rank (links i)).Finite
theorem few_update {rank : Λ → ℕ} {f : ι → Λ} (h : Few rank f) (i : ι) (v : Λ) : Few rank (update f i v) :=
  (h.insert i).subset fun j e => by
    by_cases a : j = i
    · exact .inl a
    · exact .inr (by simpa [update_of_ne a] using e)
theorem load_update {rank : Λ → ℕ} {f : ι → Λ} (h : Few rank f) (i : ι) (v : Λ) :
    load rank (update f i v) + rank (f i) = load rank f + rank v := by
  have s (g : ι → Λ) (e : Few rank g) (t : (support fun j => rank (g j)) ⊆ ↑(insert i h.toFinset)) :
      load rank g = rank (g i) + ∑ j ∈ h.toFinset.erase i, rank (g j) := by
    rw [load, finsum_eq_sum_of_support_subset _ t, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self ..),
      Finset.erase_insert_eq_erase]
  rw [s f h fun j e => by rw [Finset.coe_insert]; exact .inr (h.mem_toFinset.2 e), s _ (few_update h i v) fun j e => ?_, update_self,
    Finset.sum_congr rfl fun j e => by rw [update_of_ne (Finset.ne_of_mem_erase e)]]
  · omega
  · rw [Finset.coe_insert]
    by_cases a : j = i
    · exact .inl a
    · exact .inr (h.mem_toFinset.2 (by simpa [update_of_ne a] using e))
theorem few_start {rank : Λ → ℕ} {v : Λ} (h : rank v = 0) : Few rank (fun _ : ι => v) ∧ load rank (fun _ : ι => v) = 0 :=
  ⟨by simp [Few, h], by simp [load, h]⟩
def purse (b w : ℕ) (rank : Λ → ℕ) (log : List (Party G × Note G)) (links : ι → Λ) : ℕ :=
  (G.W.qOff - offers (log.map (·.2))) * b + (G.W.qC - commits (log.map (·.2))) * w + load rank links
theorem settle {c : Q → Bool} {b w : ℕ} {rank : Λ → ℕ} {log : List (Party G × Note G)} {links : ι → Λ} {gid : Dig} {free : Bool}
    {k : ι} {i : Party G} {p : Prog Q R β} {link : β → Λ} {notes : β → List (Note G)} (gain : β → ℕ) (h : Few rank links) (m : ℕ)
    (u : let r := room (G := G) (log.map (gid, ·)) gid
      Settles c { r with offer := free && r.offer } b w (rank (links k)) p (fun y => rank (link y) + gain y) notes) :
    Law.Spends c p (purse b w rank log links + m) fun y r => Few rank (update links k (link y)) ∧
      purse b w rank ((notes y).map (i, ·) ++ log) (update links k (link y)) + gain y + m ≤ r := by
  have e₁ : (room (G := G) (log.map (gid, ·)) gid).offer → offers (log.map (·.2)) < G.W.qOff := fun e => by
    refine lt_of_eq_of_lt ?_ (of_decide_eq_true e)
    simp only [offers, List.countP_map]
    exact List.countP_congr fun ⟨_, n⟩ _ => by cases n <;> simp
  have e₂ : (room (G := G) (log.map (gid, ·)) gid).commit → commits (log.map (·.2)) < G.W.qC := fun e => by
    refine lt_of_eq_of_lt ?_ (of_decide_eq_true e)
    simp only [under, commits, List.filter_map, List.map_map, List.countP_map]
    rw [List.filter_eq_self.2 fun _ _ => by simp]
    exact List.countP_congr fun ⟨_, n⟩ _ => by cases n <;> simp
  have l := load_update h k
  simp only [Settles] at u
  generalize (room (G := G) (log.map (gid, ·)) gid).offer = ro at e₁ u
  generalize (room (G := G) (log.map (gid, ·)) gid).commit = rc at e₂ u
  have a₁ : (free && ro).toNat ≤ G.W.qOff - offers (log.map (·.2)) := by cases free <;> cases ro <;> simp at e₁ ⊢; omega
  have a₂ : rc.toNat ≤ G.W.qC - commits (log.map (·.2)) := by cases rc <;> simp at e₂ ⊢; omega
  have g : rank (links k) ≤ load rank links := by
    rw [load, finsum_eq_sum_of_support_subset _ (s := insert k h.toFinset) fun j e => by
      rw [Finset.coe_insert]; exact .inr (h.mem_toFinset.2 e)]
    exact Finset.single_le_sum (f := fun j => rank (links j)) (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self ..)
  obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le a₁; obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le a₂
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le g
  refine Pass.spends_up (u (x * b + y * w + z + m)) (le_of_eq ?_) fun t j j' ⟨p₁, p₂, p₃⟩ e => ⟨few_update h .., ?_⟩
  · simp only [purse]; rw [hx, hy, hz]; ring
  · have q₁ : offers (((notes t).map (i, ·) ++ log).map (·.2)) = offers (notes t) + offers (log.map (·.2)) := by
      simp only [offers, List.map_append, List.map_map, List.countP_append]; congr 2; exact List.map_id _
    have q₂ : commits (((notes t).map (i, ·) ++ log).map (·.2)) = commits (notes t) + commits (log.map (·.2)) := by
      simp only [commits, List.map_append, List.map_map, List.countP_append]; congr 2; exact List.map_id _
    have q₃ : load rank (update links k (link t)) = z + rank (link t) := by have := l (link t); omega
    have r₁ : G.W.qOff - (offers (notes t) + offers (log.map (·.2))) = ((free && ro).toNat - offers (notes t)) + x := by omega
    have r₂ : G.W.qC - (commits (notes t) + commits (log.map (·.2))) = (rc.toNat - commits (notes t)) + y := by omega
    simp only [purse, q₁, q₂, q₃, r₁, r₂, Nat.add_mul]; omega
theorem purse_start {b w : ℕ} {rank : Λ → ℕ} {v : Λ} (h : rank v = 0) :
    purse (G := G) b w rank [] (fun _ : ι => v) = b * G.W.qOff + w * G.W.qC := by
  simp only [purse, (few_start h).2, offers, commits]; simp; ring
end Rime.Estimates.Costs
